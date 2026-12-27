import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s28954 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981890280943468608) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 8855337977568157040698) (lf 1368227) (lf 1368227)) (node (lf 936859236700815496) (lf 7231817306008113594376) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130857655943338) (lf 891813892429758502) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 900799099506311300) (lf 1117015860944044039) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702695) (lf 8486421118188385828936) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 6124985642184786214924) (lf 53331750395977) (lf 53331750395977)) (node (lf 135255098540210) (lf 8781560015069509140550) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 11879587985) (lf 123151745466392) (lf 11879587985) (lf 11879587985)) (node (lf 1368215) (lf 1035944469373567060) (lf 1368215) (lf 1368215)) (node (lf 52232909840411) (lf 8191075026037589147668) (lf 52232909840411) (lf 52232909840411)) (lf 3326231)) (node (node (lf 2080595991) (lf 7379562419573154644020) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 9150639026026098540640) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 7305631313796454940698) (lf 15772459235) (lf 15772459235)) (lf 109960491499544))) (node (node (node (lf 1597573) (lf 1035937874786959432) (lf 1597573) (lf 1597573)) (node (lf 101166882275492) (lf 8855464078357723643962) (lf 101166882275492) (lf 101166882275492)) (node (lf 129207314768067) (lf 7231871349203642138632) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090831) (lf 8781442906086034505770) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 774698310208405636) (lf 1117019160754192486) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11216124835161333661712) (lf 1035937872303800392) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 132506252353741) (lf 7305604284502109274124) (lf 132506252353741) (lf 132506252353741)) (lf 8121139304)) (node (node (lf 14161240211) (lf 1080989262411497496) (lf 14161240211) (lf 14161240211)) (node (lf 3959832602) (lf 8855491114249139077204) (lf 3959832602) (lf 3959832602)) (node (lf 1794253) (lf 936849887495585812) (lf 1794253) (lf 1794253)) (lf 3195179)) (node (node (lf 4362346521) (lf 8412670159695316156468) (lf 4362346521) (lf 4362346521)) (node (lf 125907840344261) (lf 9150666053121420951658) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369781444) (lf 7674593220167616217120) (lf 15369781444) (lf 15369781444)) (lf 131950455947288))) (node (node (node (lf 4630618117) (lf 1053958870366240852) (lf 4630618117) (lf 4630618117)) (node (lf 129205167022243) (lf 9150503900445091135552) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027432139) (lf 891813890416492552) (lf 14027432139) (lf 14027432139)) (node (lf 8855513644349823500462) (lf 8781541988576371720240) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187975) (lf 1026919677798285336) (lf 1187975) (lf 1187975)) (node (lf 8855301943827497320592) (lf 9371954905720602493000) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839151123) (lf 8781415867995595816972) (lf 5839151123) (lf 5839151123)) (lf 17114783967)) (node (node (lf 47830836387863) (lf 9150449846254446313516) (lf 47830836387863) (lf 47830836387863)) (node (lf 1532079) (lf 1144039658134208598) (lf 1532079) (lf 1532079)) (node (lf 140202833862863) (lf 936830093333495828) (lf 140202833862863) (lf 140202833862863)) (lf 3260743)) (node (node (lf 6644080675) (lf 8855419039062914973748) (lf 6644080675) (lf 6644080675)) (node (lf 98531217785703672605851654) (lf 5534689829625983565832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846534) (lf 882793494874718240) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1116987274648551468))) (node (node (node (lf 188423) (lf 136348770959446) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 9371954901322555981888) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 972886380290555912) (lf 6375989323) (lf 6375989323)) (node (lf 132507124760752) (lf 14497022056) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 2214731789) (lf 981894675969933336) (lf 2214731789) (lf 2214731789)) (node (lf 3557179412) (lf 9150539935839179931724) (lf 3557179412) (lf 3557179412)) (node (lf 972894631594852500) (lf 972859992816402452) (lf 972894631594852500) (lf 972894631594852500)) (lf 3326217)) (node (node (lf 981871590588432522) (lf 8412724198492798189612) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115288670369) (lf 9371972930014716657754) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321433) (lf 936849887629803542) (lf 15101321433) (lf 15101321433)) (lf 3228009)) (node (node (lf 12148056227) (lf 9150639001836842729524) (lf 12148056227) (lf 12148056227)) (node (lf 57729259986953) (lf 6493929528659879837704) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860044900) (lf 7453277329477995986980) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 918836587893719098)))) (node (node (node (node (lf 548869) (lf 1053947875249963072) (lf 548869) (lf 548869)) (node (lf 15503515811) (lf 9150539925943575281722) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 828750301493461000) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 999900283486847014) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 352267) (lf 1035953267681312868) (lf 352267) (lf 352267)) (node (lf 1433771) (lf 954873077937373256) (lf 1433771) (lf 1433771)) (node (lf 101553310987325458780586000) (lf 7231790286609372577804) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147479) (lf 999917877820375110) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 136347495612440) (lf 1204243) (lf 1204243)) (node (lf 12953526453) (lf 9150566961834990714964) (lf 12953526453) (lf 12953526453)) (node (lf 50033282596890) (lf 6493992585651732906004) (lf 50033282596890) (lf 50033282596890)) (lf 3244321)) (node (node (lf 10805829783) (lf 7822320306140008218676) (lf 10805829783) (lf 10805829783)) (node (lf 55530505183301) (lf 8855473108646722584676) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 828753601236353050) (lf 15504007363) (lf 15504007363)) (lf 116557561364504))) (node (node (node (lf 1335435) (lf 1117002667811340360) (lf 1335435) (lf 1335435)) (node (lf 101166882259080) (lf 9150666026733141884986) (lf 101166882259080) (lf 101166882259080)) (node (lf 8634058123378647646346) (lf 8781397851398063046664) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192058031) (lf 101166479114282) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918828891447050372) (lf 1117021359777448042) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16174686383) (lf 8265123239698251857992) (lf 16174686383) (lf 16174686383)) (node (lf 132505178546321) (lf 6272613637970259607564) (lf 132505178546321) (lf 132505178546321)) (lf 16712122584)) (node (node (lf 3556974613) (lf 1080990361923141656) (lf 3556974613) (lf 3556974613)) (node (lf 12550824091) (lf 9372026969911710318676) (lf 12550824091) (lf 12550824091)) (node (lf 123159933780172) (lf 7305793440084505690132) (lf 123159933780172) (lf 123159933780172)) (lf 3211569)) (node (node (lf 87046201075363972919787536) (lf 9150539922645040398388) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840311429) (lf 5460866824533992112136) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369535652) (lf 7305676353091263610912) (lf 15369535652) (lf 15369535652)) (lf 136348770959384))) (node (node (node (lf 9463472261) (lf 1117009265149542484) (lf 9463472261) (lf 9463472261)) (node (lf 8633913990596238000266) (lf 9371900858127027437632) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13758980237) (lf 999900281473581064) (lf 13758980237) (lf 13758980237)) (node (lf 1974385) (lf 909834889216999492) (lf 1974385) (lf 1974385))) (node (node (lf 1302667) (lf 1116991671687872536) (lf 1302667) (lf 1302667)) (node (lf 3557187603) (lf 9150611991234194735176) (lf 3557187603) (lf 3557187603)) (node (lf 14698569875) (lf 909828289194442764) (lf 14698569875) (lf 14698569875)) (lf 3187075)) (node (node (lf 10256777031044682629126) (lf 9371846803936382615596) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 17114292383) (lf 1080992560946430038) (lf 17114292383) (lf 17114292383)) (node (lf 1144037465621479630) (lf 8781650059574266019860) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3195211)) (node (node (lf 12013838499) (lf 8855446060660679245876) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 6272559592575707807752) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720617126) (lf 891800694129475616) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 918833289358835764))) (node (node (node (lf 1237127) (lf 1035947767908483083) (lf 1237127) (lf 1237127)) (node (lf 792728653582860428) (lf 9371972915721065496640) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 7674755336560062316552) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 130854232637544) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 1144024264971190296) (lf 3288473609) (lf 3288473609)) (node (lf 101716973625493) (lf 9150593979034708475980) (lf 101716973625493) (lf 101716973625493)) (node (lf 531476438915366934) (lf 6272586620770541846548) (lf 531476438915366934) (lf 531476438915366934)) (lf 3326221)) (node (node (lf 2214813717) (lf 8486529189186280128556) (lf 2214813717) (lf 2214813717)) (node (lf 5033730115) (lf 9371999951612480929882) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179297) (lf 7305793441184017317910) (lf 123710025179297) (lf 123710025179297)) (lf 3244399)) (node (node (lf 11611185285) (lf 9372062981116543303732) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874249) (lf 7453160220494521352200) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 999900283352629284) (lf 1925227) (lf 1925227)) (lf 1008908580441292858)))) (node (node (node (node (lf 286739) (lf 1116998270033264704) (lf 286739) (lf 286739)) (node (lf 12416589991) (lf 1116994970223034426) (lf 12416589991) (lf 12416589991)) (node (lf 99740291179273090748661770) (lf 8191075019440519381000) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574767) (lf 7674737338654227218470) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1400971) (lf 1080989264223535204) (lf 1400971) (lf 1400971)) (node (lf 1958063) (lf 8486457146985404858440) (lf 1958063) (lf 1958063)) (node (lf 114912858317001) (lf 972858892767887372) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114800375) (lf 999917878491463760) (lf 17114800375) (lf 17114800375))) (node (node (lf 10134659219) (lf 1117012562409111576) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 9371954912317672259668) (lf 16711688377) (lf 16711688377)) (node (lf 14698504347) (lf 828753600833699860) (lf 14698504347) (lf 14698504347)) (lf 3309861)) (node (node (lf 1302683) (lf 8412616116499787612212) (lf 1302683) (lf 1302683)) (node (lf 97926090784102505085681668) (lf 9150639028225121796196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8634112179769926238370) (lf 101165405372442) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 123154362794008))) (node (node (node (lf 1597603) (lf 1008918476045942860) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 900825484362317888) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 7453250292487068925960) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411994831) (lf 891806191687614506) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 253963) (lf 1144050654123114616) (lf 253963) (lf 253963)) (node (lf 16174686381) (lf 8855419050058031251528) (lf 16174686381) (lf 16174686381)) (node (lf 8855378520966094717072) (lf 972865489837752332) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16711876792)) (node (node (lf 117110136283283) (lf 1117024657037197336) (lf 117110136283283) (lf 117110136283283)) (node (lf 1581243) (lf 1035951066443415638) (lf 1581243) (lf 1581243)) (node (lf 69825498701911) (lf 7674737328758622568468) (lf 69825498701911) (lf 69825498701911)) (lf 3350935)) (node (node (lf 123158188531870) (lf 1026919677798563892) (lf 123158188531870) (lf 123158188531870)) (node (lf 8412634141899923931268) (lf 6051162634893771505672) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 909828290536620064) (lf 57731273252903) (lf 57731273252903)) (lf 864785695783780396))) (node (node (node (lf 10000375941) (lf 125353654517846) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 1080969471202082880) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758931085) (lf 7453367386077380771848) (lf 13758931085) (lf 13758931085)) (node (lf 62129454063665) (lf 936857586492899398) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1433735) (lf 900825483422728216) (lf 1433735) (lf 1433735)) (node (lf 12148170899) (lf 9150620998433449492552) (lf 12148170899) (lf 12148170899)) (node (lf 5704925252) (lf 101164465848332) (lf 5704925252) (lf 5704925252)) (lf 3293443)) (node (node (lf 13745439023113) (lf 8633995055385167888428) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581121) (lf 1144046255204073558) (lf 1581121) (lf 1581121)) (node (lf 1144037465621381278) (lf 972865490508840982) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3211601)) (node (node (lf 15235113123) (lf 8855464075059188760628) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177416278150) (lf 7453151213295266594824) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 57731273498697) (lf 118757994070048) (lf 57731273498697) (lf 57731273498697)) (lf 1026919680415924276))) (node (node (node (lf 9739988966106397196292) (lf 1117012562409111563) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433647) (lf 9150639008433912496192) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 118756383457288) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 891820485338775620) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 981901273039798296) (lf 5436219409) (lf 5436219409)) (node (lf 101167217803412) (lf 9150611993433217990732) (lf 101167217803412) (lf 101167217803412)) (node (lf 136904298930377) (lf 972862191839690772) (lf 136904298930377) (lf 136904298930377)) (lf 3260687)) (node (node (lf 2147696660) (lf 9150638997438796218412) (lf 2147696660) (lf 2147696660)) (node (lf 14161584323) (lf 8634103170363527299168) (lf 14161584323) (lf 14161584323)) (node (lf 15101206689) (lf 972886381230080022) (lf 15101206689) (lf 15101206689)) (lf 3252619)) (node (node (lf 15369281669) (lf 7527172404258653405242) (lf 15369281669) (lf 15369281669)) (node (lf 119311039013063) (lf 675614717875765256) (lf 119311039013063) (lf 119311039013063)) (node (lf 60480320782378) (lf 828755801064947750) (lf 60480320782378) (lf 60480320782378)) (lf 1080966174479351866)))) (node (node (node (node (lf 1106053) (lf 1026930675263766600) (lf 1106053) (lf 1106053)) (node (lf 11879620745) (lf 8412724206189379584058) (lf 11879620745) (lf 11879620745)) (node (lf 129206375243971) (lf 8191093033839028895752) (lf 129206375243971) (lf 129206375243971)) (node (lf 110620845065368920025317422) (lf 828759099868315690) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81000834017446539126980612) (lf 1053968765970890854) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446929) (lf 9371900862525073948744) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353743) (lf 5903651734897633214476) (lf 132506252353743) (lf 132506252353743)) (node (lf 2089207) (lf 1071978771601277022) (lf 2089207) (lf 2089207))) (node (node (lf 10403111059) (lf 1117015860944044056) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 9371972926716181774420) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 972874286467776532) (lf 120410684874907) (lf 120410684874907)) (lf 3260711)) (node (node (lf 1826975) (lf 9150485879449511854132) (lf 1826975) (lf 1826975)) (node (lf 125907571876035) (lf 9372063007504822370404) (lf 125907571876035) (lf 125907571876035)) (node (lf 57181383442468) (lf 999917874867585050) (lf 57181383442468) (lf 57181383442468)) (lf 126452897726488))) (node (node (node (lf 1409359877) (lf 116557292945492) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 8486403099391829803072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 43985633099788) (lf 972874285662470152) (lf 43985633099788) (lf 43985633099788)) (node (lf 140203773452495) (lf 1071957878195994672) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647199) (lf 1144008871808172056) (lf 647199) (lf 647199)) (node (lf 12953460881) (lf 8486511190180933402696) (lf 12953460881) (lf 12953460881)) (node (lf 1728595) (lf 828753600296828940) (lf 1728595) (lf 1728595)) (lf 8523792478)) (node (node (lf 116560313360530) (lf 9150395803058917769260) (lf 116560313360530) (lf 116560313360530)) (node (lf 1581215) (lf 1035953265466703958) (lf 1581215) (lf 1581215)) (node (lf 69825364418591) (lf 7674755343157132083220) (lf 69825364418591) (lf 69825364418591)) (lf 3342661)) (node (node (lf 1335331) (lf 1116991671688151092) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 7453115184498247565320) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 7305793446681575456800) (lf 127008828350631) (lf 127008828350631)) (lf 1008900883859898412))) (node (node (node (lf 13221666949) (lf 131950724382806) (lf 13221666949) (lf 13221666949)) (node (lf 26391299309580) (lf 8634058116775067467840) (lf 26391299309580) (lf 26391299309580)) (node (lf 5436465223) (lf 882780300735184904) (lf 5436465223) (lf 5436465223)) (node (lf 62129386946608) (lf 936859785516154954) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 1695919) (lf 1144019866924613656) (lf 1695919) (lf 1695919)) (node (lf 12550824099) (lf 9371999941716876279880) (lf 12550824099) (lf 12550824099)) (node (lf 14564368581) (lf 891789699013197836) (lf 14564368581) (lf 14564368581)) (lf 3211529)) (node (node (lf 6107389979) (lf 1116987273641639980) (lf 6107389979) (lf 6107389979)) (node (lf 4362469408) (lf 8486529214475047567450) (lf 4362469408) (lf 4362469408)) (node (lf 6510329936) (lf 972874286601994262) (lf 6510329936) (lf 6510329936)) (lf 3162463)) (node (node (lf 55528894341157) (lf 8855473082258443518004) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259987013) (lf 666607518621007880) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 7305676355290286866468) (lf 66528037642341) (lf 66528037642341)) (lf 1116991672695062580))) (node (node (node (lf 9740205143287027277830) (lf 1035951068658057312) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3154468903) (lf 7822338331533634011208) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 5534689831825006821388) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 118760409989188) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 1080980466318344216) (lf 14026940557) (lf 14026940557)) (node (lf 2023609) (lf 9150639015030982262860) (lf 2023609) (lf 2023609)) (node (lf 136354006204616) (lf 7305631310497920057364) (lf 136354006204616) (lf 136354006204616)) (lf 3211543)) (node (node (lf 1302559) (lf 837768492509249588) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 8634112177562782056544) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 118757322981398) (lf 6913040483) (lf 6913040483)) (lf 94567328481304)) (node (node (lf 1324083581831888902) (lf 8265042167208377647162) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 114912455598217) (lf 6125012661583527231496) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411765419) (lf 8781415882289246978086) (lf 131407411765419) (lf 131407411765419)) (lf 900825487650652224))))) (node (node (node (node (node (lf 90117) (lf 981890281211904064) (lf 90117) (lf 90117)) (node (lf 15503515811) (lf 9150485882748046737466) (lf 15503515811) (lf 15503515811)) (node (lf 972888033719779464) (lf 7305604282303086018568) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 129207784521898) (lf 909828290939273254) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1138699) (lf 1117015861950873696) (lf 1138699) (lf 1138699)) (node (lf 1450159) (lf 8633995070778330677320) (lf 1450159) (lf 1450159)) (node (lf 62127843418185) (lf 6272559594774731063308) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023543) (lf 972891882009526342) (lf 2023543) (lf 2023543))) (node (node (lf 14027071633) (lf 125351037157400) (lf 14027071633) (lf 14027071633)) (node (lf 2023591) (lf 1117009263874195540) (lf 2023591) (lf 2023591)) (node (lf 51683154083914) (lf 720657311219318804) (lf 51683154083914) (lf 51683154083914)) (lf 3195163)) (node (node (lf 6375596059) (lf 8412580087702768582708) (lf 6375596059) (lf 6375596059)) (node (lf 46734412128323) (lf 9371999954911015813216) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789635) (lf 7453205266386399789082) (lf 15369789635) (lf 15369789635)) (lf 112159246352408))) (node (node (node (lf 1204359) (lf 1080973870792310856) (lf 1204359) (lf 1204359)) (node (lf 96768164659336) (lf 9150611983537613340730) (lf 96768164659336) (lf 96768164659336)) (node (lf 8043708269824413548682) (lf 7674593206973476683784) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192090799) (lf 891813892698193962) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 918813498284261508) (lf 1144040758250029158) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702701) (lf 1080973869248593992) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579089) (lf 7453178237092054122508) (lf 132505178579089) (lf 132505178579089)) (lf 991350)) (node (node (lf 7748434236364146507923) (lf 1117018059967332376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959767066) (lf 9150639019429028773972) (lf 3959767066) (lf 3959767066)) (node (lf 1843413) (lf 118759605043220) (lf 1843413) (lf 1843413)) (lf 3244331)) (node (node (lf 6509830169) (lf 8486457135990288580660) (lf 6509830169) (lf 6509830169)) (node (lf 125908377215173) (lf 9372026982006338224234) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369781412) (lf 972868789714862112) (lf 15369781412) (lf 15369781412)) (lf 131950724382744))) (node (node (node (lf 2483200005) (lf 1117009263874179079) (lf 2483200005) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 8486457142587358347328) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 909828288926007304) (lf 114912724082829) (lf 114912724082829)) (node (lf 9372026984762365821102) (lf 8781560002974881234992) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1302673) (lf 1035926877187244056) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 8486529204579442917448) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 972874285930905612) (lf 14295916739) (lf 14295916739)) (lf 17114718431)) (node (node (lf 10256524826167014998022) (lf 7527172396562072010796) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1532063) (lf 1080990361923141718) (lf 1532063) (lf 1532063)) (node (lf 140202833862815) (lf 8781587009179482718228) (lf 140202833862815) (lf 140202833862815)) (lf 3293511)) (node (node (lf 2886000675) (lf 9150566944242804670516) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 5903624711100845686792) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846502) (lf 7674737335355692335136) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1116987274916986924))) (node (node (node (lf 319495) (lf 139647037456470) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 8486529200181396406336) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 8191246156226359771144) (lf 7449731147) (lf 7449731147)) (node (lf 132507124760752) (lf 130856380727406) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 3288473613) (lf 1008916274136809496) (lf 3288473613) (lf 3288473613)) (node (lf 29140413874196) (lf 1080976068271849548) (lf 29140413874196) (lf 29140413874196)) (node (lf 47834326425623) (lf 675621314945531924) (lf 47834326425623) (lf 47834326425623)) (lf 3178765)) (node (node (lf 981886983952621706) (lf 8486511174787770613804) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115221553312) (lf 9150621008329054142554) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101321425) (lf 118759605059606) (lf 15101321425) (lf 15101321425)) (lf 3309929)) (node (node (lf 15369281699) (lf 9371999930721760002100) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874309) (lf 828744803935240200) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960349040712) (lf 972874287541518372) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 954865384912748602)))) (node (node (node (node (lf 548871) (lf 1080969473014235200) (lf 548871) (lf 548871)) (node (lf 11879637157) (lf 1008908577555529786) (lf 11879637157) (lf 11879637157)) (node (lf 58829040083011) (lf 7231844327605877866504) (lf 58829040083011) (lf 58829040083011)) (node (lf 69826572574827) (lf 101166210678822) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 614411) (lf 1035953267949748324) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 8043735289215570313288) (lf 16040452267) (lf 16040452267)) (node (lf 101553901283135817486237712) (lf 7305577262904345001996) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800679) (lf 118760544206918) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 139646433148952) (lf 1543675923) (lf 1543675923)) (node (lf 1515701) (lf 9371927890719907987540) (lf 1515701) (lf 1515701)) (node (lf 14967070923) (lf 828752501322055700) (lf 14967070923) (lf 14967070923)) (lf 3277089)) (node (node (lf 1319071) (lf 900818887292551220) (lf 1319071) (lf 1319071)) (node (lf 55531042054213) (lf 9150621013826612281444) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 8781442897289941483546) (lf 15504007331) (lf 15504007331)) (lf 9060401176))) (node (node (node (lf 1597579) (lf 1117002668079775816) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 9372062984415078187066) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 6494019600652427411464) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203907735759) (lf 7305793452179133595690) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 253969) (lf 1117024658043895920) (lf 253969) (lf 253969)) (node (lf 132504104607919) (lf 8412697192288196706376) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353681) (lf 828750301761896460) (lf 132506252353681) (lf 132506252353681)) (lf 16712122552)) (node (node (lf 5704458261) (lf 1117019159478976536) (lf 5704458261) (lf 5704458261)) (node (lf 12550758555) (lf 9372062998708729348180) (lf 12550758555) (lf 12550758555)) (node (lf 1826911) (lf 972885281584218132) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 123708011454609) (lf 9371900851529957670964) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182341) (lf 5534653800828964536328) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 7305703374689027883040) (lf 1892455) (lf 1892455)) (lf 139647037456408))) (node (node (node (lf 10000343173) (lf 1144030862645379156) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 1026926274868330560) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027432133) (lf 101164197412872) (lf 14027432133) (lf 14027432133)) (node (lf 62129856913489) (lf 936856486981271620) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1433739) (lf 1144013269854748696) (lf 1433739) (lf 1433739)) (node (lf 1482931) (lf 9371972920119112007752) (lf 1482931) (lf 1482931)) (node (lf 981901281160872082) (lf 936849886958714892) (lf 981901281160872082) (lf 981901281160872082)) (lf 3195139)) (node (node (lf 10671546515) (lf 918828887755554860) (lf 10671546515) (lf 10671546515)) (node (lf 2089135) (lf 1117021358502264918) (lf 2089135) (lf 2089135)) (node (lf 1008928926708908190) (lf 1071938082557460500) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244363)) (node (node (lf 15235063971) (lf 9150593965840568942644) (lf 15235063971) (lf 15235063971)) (node (lf 927851487757353094) (lf 828743704423596040) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870067985174806694) (lf 972888580924456992) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 954862086377865268))) (node (node (node (lf 1368199) (lf 1035947770391609434) (lf 1368199) (lf 1368199)) (node (lf 96768634470540) (lf 9150620994035402981440) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027448523) (lf 972891877848776712) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 7674737355146901635140) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 1026932871938015256) (lf 5435957257) (lf 5435957257)) (node (lf 101167217918116) (lf 8486529206778466173004) (lf 101167217918116) (lf 101167217918116)) (node (lf 123709622493385) (lf 828747003763834900) (lf 123709622493385) (lf 123709622493385)) (lf 3162383)) (node (node (lf 2214813709) (lf 8634103141776224976940) (lf 2214813709) (lf 2214813709)) (node (lf 5033746499) (lf 9150666044325327929434) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 7674728322658879438870) (lf 123710025113761) (lf 123710025113761)) (lf 3285391)) (node (node (lf 15369347237) (lf 7379562422871689527354) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614661) (lf 7674521149379438624776) (lf 114912455614661) (lf 114912455614661)) (node (lf 61030076604459) (lf 101166076461092) (lf 61030076604459) (lf 61030076604459)) (lf 1026922978950807610)))) (node (node (node (node (lf 548883) (lf 954873081494143048) (lf 548883) (lf 548883)) (node (lf 11879637129) (lf 8412697184591615311930) (lf 11879637129) (lf 11879637129)) (node (lf 99740291233317385855918090) (lf 720650714149552136) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324327) (lf 972886382303821862) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1663115) (lf 1117018060974129252) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 8634031099575349706824) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 8191020978444014092300) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712130791) (lf 118761215295568) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 1144034160575987736) (lf 10403094675) (lf 10403094675)) (node (lf 2039993) (lf 8634103163766457532500) (lf 2039993) (lf 2039993)) (node (lf 122610245066955) (lf 747678908983590932) (lf 122610245066955) (lf 122610245066955)) (lf 3162407)) (node (node (lf 14966579355) (lf 8486403092794760036404) (lf 14966579355) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 9371999957110039068772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 882790196339834906) (lf 1876069) (lf 1876069)) (lf 123154631229464))) (node (node (node (lf 7158066364012550996100) (lf 1053954472319729740) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 8043681241621995257920) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 8191120055436793167880) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411994799) (lf 8781541985277836836906) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 385035) (lf 810742494416699416) (lf 385035) (lf 385035)) (node (lf 106114751766673) (lf 9150566955237920948296) (lf 106114751766673) (lf 106114751766673)) (node (lf 8855446076609906966672) (lf 8191075021639542636556) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2089087)) (node (node (lf 117110136283269) (lf 1144050653250650136) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953542815) (lf 1080987063388209238) (lf 12953542815) (lf 12953542815)) (node (lf 53332690001951) (lf 972886381095862292) (lf 53332690001951) (lf 53332690001951)) (lf 3178821)) (node (node (lf 1008911880453079184) (lf 1035926877187522612) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670170696942895236) (lf 6272523563778688778248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808136231) (lf 118759605141536) (lf 61029808136231) (lf 61029808136231)) (lf 918828891043889196))) (node (node (node (lf 11074117765) (lf 126452897726550) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 1116998268757917760) (lf 24741897609229) (lf 24741897609229)) (node (lf 936861435992506508) (lf 7674728314962298044424) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129789796432) (lf 118760544862278) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 1695879) (lf 1026926274868150296) (lf 1695879) (lf 1695879)) (node (lf 1532083) (lf 9371981927318366765128) (lf 1532083) (lf 1532083)) (node (lf 5704925204) (lf 7305793435686459179020) (lf 5704925204) (lf 5704925204)) (lf 3318163)) (node (node (lf 18143619768329) (lf 9150503889449974857772) (lf 18143619768329) (lf 18143619768329)) (node (lf 532528) (lf 1144050653250650198) (lf 532528) (lf 532528)) (node (lf 1144036915530023070) (lf 8191075027137100775446) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3244369)) (node (node (lf 8338730055520019054755) (lf 9150611980239078457396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 7674512142180183867400) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642343) (lf 8781650066171335786528) (lf 66528037642343) (lf 66528037642343)) (lf 1035926879670681652))) (node (node (node (lf 79791760533807327459983364) (lf 1117012563684425818) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 9371999937318829768768) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 1071975467697684488) (lf 13893198023) (lf 13893198023)) (node (lf 64877763379250) (lf 972891881875308612) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 9731940489) (lf 1026937269984591896) (lf 9731940489) (lf 9731940489)) (node (lf 1515699) (lf 8855473095452583051340) (lf 1515699) (lf 1515699)) (node (lf 1117015867454554312) (lf 6051252713483388846100) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3293455)) (node (node (lf 2147696652) (lf 9371999926323713490988) (lf 2147696652) (lf 2147696652)) (node (lf 15235326147) (lf 8855464099248444571744) (lf 15235326147) (lf 15235326147)) (node (lf 123709622460577) (lf 891795196571336726) (lf 123709622460577) (lf 123709622460577)) (lf 3187075)) (node (node (lf 125906229502117) (lf 7822320309438543102010) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614601) (lf 8781325793804024987656) (lf 114912455614601) (lf 114912455614601)) (node (lf 58830449360938) (lf 7231889380094826070054) (lf 58830449360938) (lf 58830449360938)) (lf 1116994970222804999)))) (node (node (node (node (lf 1138821) (lf 1026930672914726923) (lf 1138821) (lf 1138821)) (node (lf 12416491657) (lf 9150593969139103825978) (lf 12416491657) (lf 12416491657)) (node (lf 129207314784459) (lf 8781388844198808289288) (lf 129207314784459) (lf 129207314784459)) (node (lf 110621361578709332299202606) (lf 7305703380186586021930) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 95117487743109) (lf 1080990363466727526) (lf 95117487743109) (lf 95117487743109)) (node (lf 11215908654132681342992) (lf 981894675970048072) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085556937) (lf 6051225687487578062860) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023655) (lf 130856380121192) (lf 2023655) (lf 2023655))) (node (node (lf 12013723795) (lf 1144037459110920216) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 8634112170965712289876) (lf 1531963) (lf 1531963)) (node (lf 999919527894007962) (lf 882806691967041556) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309863)) (node (node (lf 1318945) (lf 9371846808334429126708) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 9150639029324633423974) (lf 125907840311491) (lf 125907840311491)) (node (lf 55531914428452) (lf 7305649331493499338784) (lf 55531914428452) (lf 55531914428452)) (lf 126450682494987))) (node (node (node (lf 2483101701) (lf 1026937272601968724) (lf 2483101701) (lf 2483101701)) (node (lf 129204361732267) (lf 8855337980866691924032) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336164282380) (lf 8191147077034557440008) (lf 42336164282380) (lf 42336164282380)) (node (lf 140203773452463) (lf 7674737344151785357360) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 647215) (lf 900818886352863256) (lf 647215) (lf 647215)) (node (lf 16174817457) (lf 8634085142770878251080) (lf 16174817457) (lf 16174817457)) (node (lf 5839167571) (lf 828755799320117260) (lf 5839167571) (lf 5839167571)) (lf 8523726942)) (node (node (lf 954862087049461892) (lf 9150422824656682041388) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2089153) (lf 1053967664244621398) (lf 2089153) (lf 2089153)) (node (lf 105784551419033653416149022) (lf 972888580119150612) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162439)) (node (node (lf 2617548835) (lf 1144013269855027252) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 972854494452875272) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726941383) (lf 7453367399271520305184) (lf 135805726941383) (lf 135805726941383)) (lf 1035922481624170540))) (node (node (node (lf 13221798021) (lf 136347495612423) (lf 13221798021) (lf 13221798021)) (node (lf 24741830492172) (lf 9150566950839874437184) (lf 24741830492172) (lf 24741830492172)) (node (lf 6376005711) (lf 8781532959386884407304) (lf 6376005711) (lf 6376005711)) (node (lf 132507191877809) (lf 118761215950928) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7600842271574581133446) (lf 918844280247222296) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824083) (lf 9150666034429723279432) (lf 12550824083) (lf 12550824083)) (node (lf 14564368533) (lf 909804097522712588) (lf 14564368533) (lf 14564368533)) (lf 3227913)) (node (node (lf 85232590957989897410068490) (lf 8486484153190006341676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526449) (lf 8634103167064992415834) (lf 12953526449) (lf 12953526449)) (node (lf 6510329888) (lf 8781442895090918227990) (lf 6510329888) (lf 6510329888)) (lf 3244383)) (node (node (lf 55528894275589) (lf 9150620987438333214772) (lf 55528894275589) (lf 55528894275589)) (node (lf 40136939708425) (lf 5682272789415183171592) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454227529) (lf 7453250307880231714852) (lf 62129454227529) (lf 62129454227529)) (lf 1116991671687872523))) (node (node (node (lf 9731907717) (lf 1035951066443415563) (lf 9731907717) (lf 9731907717)) (node (lf 7449468971) (lf 918844280918343752) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 5682263784414951669772) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 999906876395864132) (lf 1859795) (lf 1859795))) (node (node (lf 10805715081) (lf 1117009263874179096) (lf 10805715081) (lf 10805715081)) (node (lf 12416508055) (lf 9150666036628746534988) (lf 12416508055) (lf 12416508055)) (node (lf 136354476007624) (lf 7453205263087864905748) (lf 136354476007624) (lf 136354476007624)) (lf 3227927)) (node (node (lf 2214846491) (lf 8412553066105004310580) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 9150621011627589025888) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 6051252716781923729434) (lf 7181475939) (lf 7181475939)) (lf 98965375057944)) (node (node (lf 10847144907794593103878) (lf 8412616119798322495546) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502109321) (lf 6272586614173472079880) (lf 119310502109321) (lf 119310502109321)) (node (lf 129207851638955) (lf 828759099599880230) (lf 129207851638955) (lf 129207851638955)) (lf 918839886428602432))))) (node (node (node (node (node (lf 155653) (lf 1026926277485690944) (lf 155653) (lf 155653)) (node (lf 1433767) (lf 9150503897146556252218) (lf 1433767) (lf 1433767)) (node (lf 972891882211819656) (lf 7453178234893030866952) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1071985919098699946) (lf 936849888703545382) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 106507) (lf 1117015860944044043) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 8855355999663247949896) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192781) (lf 6493920523659648335884) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523817079) (lf 8191291226307494019142) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027202705) (lf 126450683002904) (lf 14027202705) (lf 14027202705)) (node (lf 2023575) (lf 1144030862041071700) (lf 2023575) (lf 2023575)) (node (lf 51683154083866) (lf 8781370836397368541204) (lf 51683154083866) (lf 51683154083866)) (lf 3244315)) (node (node (lf 6375596055) (lf 9150449850652492824628) (lf 6375596055) (lf 6375596055)) (node (lf 55530505150531) (lf 9150666047623862812768) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789603) (lf 972865490777276442) (lf 15369789603) (lf 15369789603)) (lf 112159514787864))) (node (node (node (lf 1597575) (lf 1080973871060746312) (lf 1597575) (lf 1597575)) (node (lf 101166211170440) (lf 9371972912422530613306) (lf 101166211170440) (lf 101166211170440)) (node (lf 8634004080183119200394) (lf 972868788104249352) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735783) (lf 118759605223466) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7527046280383705464964) (lf 1144040758518464614) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030849709) (lf 1117002666804428872) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353737) (lf 972862191302819852) (lf 132506252353737) (lf 132506252353737)) (lf 991336)) (node (node (lf 1220629) (lf 1144039658134208536) (lf 1220629) (lf 1220629)) (node (lf 32438948806682) (lf 9371999948313946046548) (lf 32438948806682) (lf 32438948806682)) (node (lf 1843405) (lf 999900282278887444) (lf 1843405) (lf 1843405)) (lf 3309867)) (node (node (lf 6510092321) (lf 8634031088580233429044) (lf 6510092321) (lf 6510092321)) (node (lf 125907571875973) (lf 9372063010803357253738) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909249589412) (lf 8191102054232423186464) (lf 125909249589412) (lf 125909249589412)) (lf 136348502523928))) (node (node (node (lf 4630683653) (lf 1117009264881107028) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 8634031095177303195712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980293) (lf 936849886690279432) (lf 13758980293) (lf 13758980293)) (node (lf 9372026984762097385646) (lf 1071953475720249392) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1433745) (lf 1053941275965161496) (lf 1433745) (lf 1433745)) (node (lf 3959857203) (lf 8634103157169387765832) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 8781442889593360089100) (lf 14295916691) (lf 14295916691)) (lf 140204243271902)) (node (node (lf 84023517438318590189256710) (lf 8855337969871575646252) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2089147) (lf 1117019159478976598) (lf 2089147) (lf 2089147)) (node (lf 140202699612367) (lf 118757188763668) (lf 140202699612367) (lf 140202699612367)) (lf 3342663)) (node (node (lf 11208532131) (lf 8412724202890844700724) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 6051198663690790535176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071983720075411622) (lf 972886381901168672) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 864790093561856052))) (node (node (node (lf 581639) (lf 1008926172627337306) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 8855464081656258527296) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 891787499989942280) (lf 6375989319) (lf 6375989319)) (node (lf 16174940336) (lf 122058139566174) (lf 16174940336) (lf 16174940336))) (node (node (lf 5435957261) (lf 1026930672914726936) (lf 5435957261) (lf 5435957261)) (node (lf 3557064724) (lf 1117004865827684428) (lf 3557064724) (lf 3557064724)) (node (lf 52232641372183) (lf 5903651739295679725588) (lf 52232641372183) (lf 52232641372183)) (lf 3195149)) (node (node (lf 981886983751221386) (lf 8634085127377715462188) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1597507) (lf 8855491117547673960538) (lf 1597507) (lf 1597507)) (node (lf 15101321377) (lf 999900282413105174) (lf 15101321377) (lf 15101321377)) (lf 3342697)) (node (node (lf 125905692565667) (lf 9150666023434607001652) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 7231799291609604079624) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196226605860044872) (lf 8781442902787499622436) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 102263641784378)))) (node (node (node (node (lf 286731) (lf 1116998269764829248) (lf 286731) (lf 286731)) (node (lf 12416508069) (lf 1026922976333447226) (lf 12416508069) (lf 12416508069)) (node (lf 58829979623499) (lf 7305631303900850290696) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574823) (lf 1071957877524906022) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1155211) (lf 1053967666459263076) (lf 1155211) (lf 1155211)) (node (lf 1433767) (lf 8265096218100487585864) (lf 1433767) (lf 1433767)) (node (lf 101553901350691461298454544) (lf 7453151215494289850380) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523800663) (lf 999907975907491910) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111379) (lf 1008926169741606936) (lf 1812111379) (lf 1812111379)) (node (lf 16711622837) (lf 8634085149367948017748) (lf 16711622837) (lf 16711622837)) (node (lf 14967070875) (lf 7305649324896429572116) (lf 14967070875) (lf 14967070875)) (lf 3178789)) (node (node (lf 14966595743) (lf 8043681235024925491252) (lf 14966595743) (lf 14966595743)) (node (lf 55531042086981) (lf 9371981942711529554020) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442819) (lf 118759605092378) (lf 15772442819) (lf 15772442819)) (lf 9328836632))) (node (node (node (lf 1335443) (lf 1144024265575612488) (lf 1335443) (lf 1335443)) (node (lf 58827026571307) (lf 7527172407557188288576) (lf 58827026571307) (lf 58827026571307)) (node (lf 1679437) (lf 828755799051681800) (lf 1679437) (lf 1679437)) (node (lf 140203907735727) (lf 7453376411968333201450) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 385041) (lf 1117024658312331376) (lf 385041) (lf 385041)) (node (lf 12953460909) (lf 8486484168583169130568) (lf 12953460909) (lf 12953460909)) (node (lf 8855446076609906966728) (lf 7305631306099873546252) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 136905708208312)) (node (node (lf 46732801155093) (lf 1080992560946429976) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816351084699) (lf 1080983764853276758) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034775) (lf 8191237155624174780436) (lf 53332690034775) (lf 53332690034775)) (lf 3309873)) (node (node (lf 105563922088080) (lf 981883680853770292) (lf 105563922088080) (lf 105563922088080)) (node (lf 8412670172896167502018) (lf 5682227753418909384712) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029942616135) (lf 972874287273082912) (lf 61029942616135) (lf 61029942616135)) (lf 810742500255236140))) (node (node (node (lf 11074084997) (lf 123154362794070) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 1035933474257289280) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 1071957875511640072) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913457) (lf 118760410644548) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695883) (lf 102260353220632) (lf 1695883) (lf 1695883)) (node (lf 12550840499) (lf 8634112164368642523208) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 118759604977676) (lf 1744981) (lf 1744981)) (lf 3227907)) (node (node (lf 86871553228934) (lf 8412634126500250615852) (lf 86871553228934) (lf 86871553228934)) (node (lf 2089119) (lf 1144042956669141078) (lf 2089119) (lf 2089119)) (node (lf 1144037465621479582) (lf 828750302432985110) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3342667)) (node (node (lf 11476983971) (lf 8486529193584326639668) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 7231790284410349322248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243941) (lf 8191291205416773091360) (lf 62129454243941) (lf 62129454243941)) (lf 98965106901044))) (node (node (node (lf 1630343) (lf 1053962168901124186) (lf 1630343) (lf 1630343)) (node (lf 95119165653132) (lf 9371981922920320254016) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027448519) (lf 936823496263729160) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 972886384317087812) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 1035940071326973976) (lf 3288604689) (lf 3288604689)) (node (lf 101167217918100) (lf 8634103159368411021388) (lf 101167217918100) (lf 101167217918100)) (node (lf 136904298930389) (lf 7305604288900155785236) (lf 136904298930389) (lf 136904298930389)) (lf 3211535)) (node (node (lf 1812111373) (lf 9150611975841031946284) (lf 1812111373) (lf 1812111373)) (node (lf 13356277955) (lf 9372063002007264231514) (lf 13356277955) (lf 13356277955)) (node (lf 15101272273) (lf 882787997316579350) (lf 15101272273) (lf 15101272273)) (lf 3309935)) (node (node (lf 12148056197) (lf 864793388808405050) (lf 12148056197) (lf 12148056197)) (node (lf 119310502125765) (lf 972859992011096072) (lf 119310502125765) (lf 119310502125765)) (node (lf 60480320979018) (lf 7674737337554715590692) (lf 60480320979018) (lf 60480320979018)) (lf 1035930178205564986)))) (node (node (node (node (lf 548899) (lf 109960223178824) (lf 548899) (lf 548899)) (node (lf 12416508041) (lf 8634058113476532584506) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233317385788735498) (lf 6272631650169745866760) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833839) (lf 891803992664358950) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1155085) (lf 1117018061242564708) (lf 1155085) (lf 1155085)) (node (lf 62126769446959) (lf 8855392028460266979400) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085573321) (lf 666609717644263436) (lf 123709085573321) (lf 123709085573321)) (node (lf 2040055) (lf 8781650092559614853200) (lf 2040055) (lf 2040055))) (node (node (lf 12013707411) (lf 1026943867054456856) (lf 12013707411) (lf 12013707411)) (node (lf 12953526453) (lf 8855464092651374805076) (lf 12953526453) (lf 12953526453)) (node (lf 122610245066907) (lf 828755799856988180) (lf 122610245066907) (lf 122610245066907)) (lf 3211559)) (node (node (lf 1302679) (lf 8633977045384704884788) (lf 1302679) (lf 1302679)) (node (lf 97926681115941660810297348) (lf 9150666049822886068324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731139018789) (lf 7674737332057157451802) (lf 57731139018789) (lf 57731139018789)) (lf 125353386082328))) (node (node (node (lf 1089541) (lf 1080976070084001868) (lf 1089541) (lf 1089541)) (node (lf 58827831861283) (lf 8265042170506912530496) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388872717) (lf 8781415865796572561416) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485263) (lf 118758665158698) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 385031) (lf 954857684640038936) (lf 385031) (lf 385031)) (node (lf 132504104607917) (lf 9371927884122838220872) (lf 132504104607917) (lf 132504104607917)) (node (lf 8855446076609906933904) (lf 7453223273088327909388) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 69826908110942)) (node (node (lf 98966046916740) (lf 7822230229749414133804) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114341563) (lf 1117015860944044118) (lf 17114341563) (lf 17114341563)) (node (lf 69825498701855) (lf 8191246162823429537812) (lf 69825498701855) (lf 69825498701855)) (lf 3195205)) (node (node (lf 1008911880453079184) (lf 1053941275965440052) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 6493884492663606050824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 4353927054535982596166) (lf 999900283084193824) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 918828891312324652))) (node (node (node (lf 13221601413) (lf 126453166162006) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 1144019866924793920) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 972885280778911752) (lf 1695823) (lf 1695823)) (node (lf 62129789796400) (lf 108864000032838) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1433759) (lf 1035933474257109016) (lf 1433759) (lf 1433759)) (node (lf 1466531) (lf 8855491107652069310536) (lf 1466531) (lf 1466531)) (node (lf 46734747664404) (lf 882782499758440460) (lf 46734747664404) (lf 46734747664404)) (lf 3326211)) (node (node (lf 18143619751945) (lf 9150539918246993887276) (lf 18143619751945) (lf 18143619751945)) (node (lf 532512) (lf 8634085152666482901082) (lf 532512) (lf 532512)) (node (lf 1843297) (lf 828753600967917590) (lf 1843297) (lf 1843297)) (lf 3293521)) (node (node (lf 1351717) (lf 9371972909123995729972) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 972858892499451912) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 828753601907441700) (lf 62129454243913) (lf 62129454243913)) (lf 1053941278180196404))) (node (node (node (lf 9740205138888510980100) (lf 1026943869403299936) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 9150666030031676768320) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 999873891047030792) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 936856481612562500) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 1035944469373550616) (lf 10805715085) (lf 10805715085)) (node (lf 1515687) (lf 9150621000632472748108) (lf 1515687) (lf 1515687)) (node (lf 123159866671304) (lf 6272613642368306118676) (lf 123159866671304) (lf 123159866671304)) (lf 3326223)) (node (node (lf 1744994316) (lf 9150666019036560490540) (lf 1744994316) (lf 1744994316)) (node (lf 13624729795) (lf 9150612004428334268512) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976446263456) (lf 936831192845123606) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3219847)) (node (node (lf 125905692565637) (lf 900822185827434554) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502125705) (lf 5903651732698609958920) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407411962059) (lf 7305676356389798494246) (lf 131407411962059) (lf 131407411962059)) (lf 1116994971229945914)))) (node (node (node (node (lf 1204357) (lf 1026930675532202056) (lf 1204357) (lf 1204357)) (node (lf 12416589961) (lf 8486529196882861523002) (lf 12416589961) (lf 12416589961)) (node (lf 129206509461699) (lf 6272640657369000624136) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090855) (lf 7453277332776530870314) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 112711552868493) (lf 1080990363735162982) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124826914795126800) (lf 1008916274136924232) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178579145) (lf 6272586616372495335436) (lf 132505178579145) (lf 132505178579145)) (lf 2039929)) (node (node (lf 14161207443) (lf 1035953265466703896) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 9150621005030519259220) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843419) (lf 891813891221798932) (lf 1843419) (lf 1843419)) (lf 3326247)) (node (node (lf 4362346527) (lf 9150503893848021368884) (lf 4362346527) (lf 4362346527)) (node (lf 125908377182403) (lf 9150666050922397696102) (lf 125908377182403) (lf 125908377182403)) (node (lf 57181383196708) (lf 828753601639006240) (lf 57181383196708) (lf 57181383196708)) (lf 126453166161944))) (node (node (node (lf 4630585349) (lf 1035944471588290644) (lf 4630585349) (lf 4630585349)) (node (lf 102815948431523) (lf 9150485886046581620800) (lf 102815948431523) (lf 102815948431523)) (node (lf 43985633050636) (lf 8781442887394336833544) (lf 43985633050636) (lf 43985633050636)) (node (lf 9372026984762366017742) (lf 972886382974910512) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 81605370723245044590002182) (lf 98961818288152) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686353) (lf 8855446071655795523656) (lf 16174686353) (lf 16174686353)) (node (lf 6107603027) (lf 7453250294686092181516) (lf 6107603027) (lf 6107603027)) (lf 140204310388959)) (node (node (lf 954862087049461892) (lf 7379562415175108132908) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114341551) (lf 1080989262411497558) (lf 17114341551) (lf 17114341551)) (node (lf 105785658228184424664121374) (lf 909808495569223700) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211591)) (node (node (lf 2885984291) (lf 8412697181293080428596) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 8190984947447971807240) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 972885282389524512) (lf 131407143297191) (lf 131407143297191)) (lf 1053936880133685292))) (node (node (node (lf 1105927) (lf 136348502523990) (lf 1105927) (lf 1105927)) (node (lf 26391299260428) (lf 8412724209487914467392) (lf 26391299260428) (lf 26391299260428)) (node (lf 7449747535) (lf 7453376393276635529224) (lf 7449747535) (lf 7449747535)) (node (lf 16175186128) (lf 114361558171728) (lf 16175186128) (lf 16175186128))) (node (node (lf 1187857) (lf 954873077803057176) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 9372026963314640552008) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 999917873928060940) (lf 119311307415701) (lf 119311307415701)) (lf 3260681)) (node (node (lf 120409073868947) (lf 8634058105779951190060) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526433) (lf 8855464095949909688410) (lf 12953526433) (lf 12953526433)) (node (lf 53332622835744) (lf 882806692101259286) (lf 53332622835744) (lf 53332622835744)) (lf 3318163)) (node (node (lf 10773348923200854310916) (lf 9371981916323250487348) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874311) (lf 5903633718300100444168) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738633) (lf 972870989006585892) (lf 66527500738633) (lf 66527500738633)) (lf 1116991672963498036))) (node (node (node (lf 13490004101) (lf 1035951068926492768) (lf 13490004101) (lf 13490004101)) (node (lf 7449468967) (lf 8043699260418551283784) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 5903624713299868942348) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 972888583474593862) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 1144030862041055256) (lf 11879456905) (lf 11879456905)) (node (lf 1466535) (lf 9372062994310682837068) (lf 1466535) (lf 1466535)) (node (lf 1117015867454554312) (lf 7674566191972782178324) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3277079)) (node (node (lf 2214846487) (lf 8633913994989921583156) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 9371981940512506298464) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 6272613645666841002010) (lf 7181492323) (lf 7181492323)) (lf 102263909990424)) (node (node (lf 1324114368157466630) (lf 8486403096093294919738) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 119311039013001) (lf 6493947543058389352456) (lf 119311039013001) (lf 119311039013001)) (node (lf 130857656139978) (lf 8781442903887011250214) (lf 130857656139978) (lf 130857656139978)) (lf 954868683179196480))))) (node (node (node (node (node (lf 286725) (lf 1035933476472012864) (lf 286725) (lf 286725)) (node (lf 1892519) (lf 8634031091878768312378) (lf 1892519) (lf 1892519)) (node (lf 972891882211803272) (lf 6125039683181291503624) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1957999) (lf 118759605190694) (lf 1957999) (lf 1957999))) (node (node (lf 221195) (lf 1117015862219309152) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 9150503904843137646664) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 828743704692031500) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147495) (lf 936857581124190278) (lf 8121147495) (lf 8121147495))) (node (node (lf 7674638256168252833928) (lf 131948912230424) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107986675349635222) (lf 8634058127770183745620) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 51683154018330) (lf 6272631656766815633428) (lf 51683154018330) (lf 51683154018330)) (lf 3326235)) (node (node (lf 10805829787) (lf 7527172400960118521908) (lf 10805829787) (lf 10805829787)) (node (lf 46734412161093) (lf 9372063005305799114848) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772475619) (lf 8191075029336124031002) (lf 15772475619) (lf 15772475619)) (lf 116557292929048))) (node (node (node (lf 1204363) (lf 1117002666804314119) (lf 1204363) (lf 1204363)) (node (lf 101166882275464) (lf 9150639005135377612858) (lf 101166882275464) (lf 101166882275464)) (node (lf 8634058124478226456714) (lf 8191102041038283653128) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507192058063) (lf 999900283755282474) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 918828891648401546) (lf 1080992562758418538) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12953460911) (lf 1144024264971305032) (lf 12953460911) (lf 12953460911)) (node (lf 123709085524113) (lf 6051252709085342334988) (lf 123709085524113) (lf 123709085524113)) (lf 136905775325369)) (node (node (lf 3556941843) (lf 1053968763756265496) (lf 3556941843) (lf 3556941843)) (node (lf 12550824107) (lf 9150666041026793046100) (lf 12550824107) (lf 12550824107)) (node (lf 1745101) (lf 101165002719252) (lf 1745101) (lf 1745101)) (lf 3178801)) (node (node (lf 53330676293657) (lf 8855392017465150701620) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377247941) (lf 9372063014101892137072) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909249589412) (lf 828755800662294560) (lf 125909249589412) (lf 125909249589412)) (lf 136347495104523))) (node (node (node (lf 4630814725) (lf 1117009263874179083) (lf 4630814725) (lf 4630814725)) (node (lf 8633913991695816810634) (lf 9150539929242110165056) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 112713566560397) (lf 118759604944904) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372022478413690945710) (lf 891820490707484740) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1695889) (lf 1080962874132037656) (lf 1695889) (lf 1695889)) (node (lf 3557187619) (lf 8855464086054305038408) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 882806691430170636) (lf 14698569923) (lf 14698569923)) (lf 3162371)) (node (node (lf 10256777027746147745798) (lf 9150485875051465343020) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 17114292399) (lf 1144040757645852758) (lf 17114292399) (lf 17114292399)) (node (lf 140202699612319) (lf 999880488116797460) (lf 140202699612319) (lf 140202699612319)) (lf 3162443)) (node (node (lf 11476967587) (lf 8634085131775761973300) (lf 11476967587) (lf 11476967587)) (node (lf 127007083520195) (lf 6124985639985762959368) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108012517094375590) (lf 8191246169420499304480) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 900818890849321012))) (node (node (node (lf 1122439) (lf 1026940571136852058) (lf 1122439) (lf 1122439)) (node (lf 96768634470564) (lf 9150611986836148224064) (lf 96768634470564) (lf 96768634470564)) (node (lf 7449731143) (lf 8781541966586139164680) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 1071978769453793374) (lf 974947) (lf 974947))) (node (node (lf 2214731785) (lf 1117002666804314136) (lf 2214731785) (lf 2214731785)) (node (lf 99517816152213) (lf 9150566957436944203852) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 6051225691885624573972) (lf 65426780905495) (lf 65426780905495)) (lf 3244301)) (node (node (lf 8043618172539877081226) (lf 9150593961442522431532) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4765294659) (lf 9150639022727563657306) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 101165136936982) (lf 123710025179345) (lf 123710025179345)) (lf 3162479)) (node (node (lf 12148121765) (lf 9372026952319524274228) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 7305586267904576503816) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860028488) (lf 118759605174308) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 981886982677020730)))) (node (node (node (node (lf 548875) (lf 1116998268757737483) (lf 548875) (lf 548875)) (node (lf 11208532105) (lf 1080966172667199546) (lf 11208532105) (lf 11208532105)) (node (lf 99739700883462732043010058) (lf 972865489569316872) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856897071) (lf 7453376409769309945894) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1269899) (lf 1080989263955099748) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 8412670170690432434248) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461164236816) (lf 7674512144379207122956) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7986798679) (lf 1071965570348154950) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 1026940568519524376) (lf 1812127763) (lf 1812127763)) (node (lf 1581241) (lf 9150593983432754987092) (lf 1581241) (lf 1581241)) (node (lf 14698569931) (lf 738671709728833556) (lf 14698569931) (lf 14698569931)) (lf 3195173)) (node (node (lf 10671579287) (lf 8265042163909842763828) (lf 10671579287) (lf 10671579287)) (node (lf 46734412128261) (lf 8855491123045232099428) (lf 46734412128261) (lf 46734412128261)) (node (lf 15772442787) (lf 999900282681540634) (lf 15772442787) (lf 15772442787)) (lf 119856096296984))) (node (node (node (lf 1597587) (lf 981896878281670732) (lf 1597587) (lf 1597587)) (node (lf 58826892337187) (lf 7822320312737077985344) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535388921925) (lf 7305676339897124077576) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773485287) (lf 7674737340853250474026) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 647185) (lf 1144050653854679160) (lf 647185) (lf 647185)) (node (lf 11879686289) (lf 8634058121173113978952) (lf 11879686289) (lf 11879686289)) (node (lf 8265082710607389065360) (lf 7453205258689818394636) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 136905708208312)) (node (node (lf 5704687637) (lf 1117021358502264856) (lf 5704687637) (lf 5704687637)) (node (lf 102816283967642) (lf 1117012562409111638) (lf 102816283967642) (lf 102816283967642)) (node (lf 69825498701915) (lf 882786897804951572) (lf 69825498701915) (lf 69825498701915)) (lf 3326257)) (node (node (lf 123156108132496) (lf 1008905279020646452) (lf 123156108132496) (lf 123156108132496)) (node (lf 7822338331541218279556) (lf 5903588682303826657288) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029942616103) (lf 891813892027105312) (lf 61029942616103) (lf 61029942616103)) (lf 837764098019508268))) (node (node (node (lf 13221568645) (lf 125353386082390) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 1053947873035206720) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432077) (lf 7305793433487435923464) (lf 14027432077) (lf 14027432077)) (node (lf 62129856716849) (lf 107764488405060) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302663) (lf 1116994970222805016) (lf 1302663) (lf 1302663)) (node (lf 12148170915) (lf 8855473093253559795784) (lf 12148170915) (lf 12148170915)) (node (lf 46734814781461) (lf 999900281742016524) (lf 46734814781461) (lf 46734814781461)) (lf 3252619)) (node (node (lf 18143619768341) (lf 8486421102795223040044) (lf 18143619768341) (lf 18143619768341)) (node (lf 1144019870952046750) (lf 1117024657037197398) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 9371954918371161129118) (lf 7305631311597431685142) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3178833)) (node (node (lf 12013887651) (lf 8634103146174271488052) (lf 12013887651) (lf 12013887651)) (node (lf 1035937878814244998) (lf 7305577260705321746440) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500755045) (lf 999917875270238240) (lf 66527500755045) (lf 66527500755045)) (lf 981883684142137396))) (node (node (node (lf 1122313) (lf 1080983766665396314) (lf 1122313) (lf 1122313)) (node (lf 96768634421388) (lf 8855491103254022799424) (lf 96768634421388) (lf 96768634421388)) (node (lf 14966989007) (lf 999917873659625480) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 8191246189211708604484) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 1117004865827602456) (lf 5436088337) (lf 5436088337)) (node (lf 828761849185206420) (lf 8855464088253328293964) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 136903762026697) (lf 7453178241490100633620) (lf 136903762026697) (lf 136903762026697)) (lf 3244303)) (node (node (lf 2214764557) (lf 9150620983040286703660) (lf 2214764557) (lf 2214764557)) (node (lf 13624713411) (lf 8486529217773582450784) (lf 13624713411) (lf 13624713411)) (node (lf 15101272225) (lf 7674737329858134196246) (lf 15101272225) (lf 15101272225)) (lf 3342703)) (node (node (lf 15369412773) (lf 9150449853951027707962) (lf 15369412773) (lf 15369412773)) (node (lf 110514274869385) (lf 8191029983444245594120) (lf 110514274869385) (lf 110514274869385)) (node (lf 60480320978986) (lf 891802893152731172) (lf 60480320978986) (lf 60480320978986)) (lf 1053944576715079738)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981894679258415176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589989) (lf 9150566947541339553850) (lf 12416589989) (lf 12416589989)) (node (lf 129206509478091) (lf 6493992579054663139336) (lf 129206509478091) (lf 129206509478091)) (node (lf 110621361578709332567834670) (lf 8781559997477323096102) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5167751181) (lf 1144039659006836836) (lf 5167751181) (lf 5167751181)) (node (lf 62126769446957) (lf 9150539933640156676168) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178595529) (lf 8781316788803793485836) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114783975) (lf 122060287049822) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161191059) (lf 1035951066443415576) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 9150611997831264501844) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 828759098391920660) (lf 122610245001371) (lf 122610245001371)) (lf 3227943)) (node (node (lf 14966579351) (lf 8855337974269622157364) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853827) (lf 9372026978707803340900) (lf 117111478853827) (lf 117111478853827)) (node (lf 57181383442500) (lf 891797395594592282) (lf 57181383442500) (lf 57181383442500)) (lf 125353654517784))) (node (node (node (lf 872488965) (lf 1117004867103031372) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 8412616123096857378880) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 43985633099844) (lf 7231916385199915925512) (lf 43985633099844) (lf 43985633099844)) (node (lf 140203773485231) (lf 118759605272624) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 385055) (lf 1116987273641295896) (lf 385055) (lf 385055)) (node (lf 132503030833297) (lf 8412724213885960978504) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609772716176) (lf 972867688861040652) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8523792494)) (node (node (lf 116558232961156) (lf 810742496698466348) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581231) (lf 1144037459110920278) (lf 1581231) (lf 1581231)) (node (lf 69825364451415) (lf 891794097059708948) (lf 69825364451415) (lf 69825364451415)) (lf 3227973)) (node (node (lf 123158188531856) (lf 1080962874132316212) (lf 123158188531856) (lf 123158188531856)) (node (lf 8412670172896167501956) (lf 7305541231908302716936) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143526599) (lf 101165808025632) (lf 131407143526599) (lf 131407143526599)) (lf 981879286095626284))) (node (node (node (lf 11074183301) (lf 131950455947350) (lf 11074183301) (lf 11074183301)) (node (lf 26391299309604) (lf 8486484164185122619456) (lf 26391299309604) (lf 26391299309604)) (node (lf 5436465227) (lf 8191237149027105013768) (lf 5436465227) (lf 5436465227)) (node (lf 62129789599792) (lf 1071965575314260038) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1695903) (lf 1116998268757737496) (lf 1695903) (lf 1695903)) (node (lf 1466515) (lf 9150639012831959007304) (lf 1466515) (lf 1466515)) (node (lf 5704810516) (lf 7674737324360576057356) (lf 5704810516) (lf 5704810516)) (lf 3178761)) (node (node (lf 1269787) (lf 1053936877918928940) (lf 1269787) (lf 1269787)) (node (lf 4362469408) (lf 9150593986731289870426) (lf 4362469408) (lf 4362469408)) (node (lf 53332689952801) (lf 972868789043773462) (lf 53332689952801) (lf 53332689952801)) (lf 3342673)) (node (node (lf 55528894275619) (lf 8634112153373526245428) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453701) (lf 8191020976244990836744) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755017) (lf 828755800930730020) (lf 66527500755017) (lf 66527500755017)) (lf 1080962875944468532))) (node (node (node (lf 9740205143286557491204) (lf 1026943869671735392) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449485359) (lf 9372062987713613070400) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 1071931485487693832) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 999917877686157380) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 1053958868151468056) (lf 11879456909) (lf 11879456909)) (node (lf 1515671) (lf 9371981929517390020684) (lf 1515671) (lf 1515671)) (node (lf 136354476007636) (lf 828750302298767380) (lf 136354476007636) (lf 136354476007636)) (lf 3162391)) (node (node (lf 2147647500) (lf 9372062976718496792620) (lf 2147647500) (lf 2147647500)) (node (lf 14161600707) (lf 9371972933313251541088) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 999917874599149590) (lf 1859683) (lf 1859683)) (lf 9059893259)) (node (node (lf 8412526040113556504708) (lf 8043681238323460374586) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311039013061) (lf 6051225685288554807304) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407411962027) (lf 7453250308979743342630) (lf 131407411962027) (lf 131407411962027)) (lf 1116994971498381370)))) (node (node (node (node (lf 1335429) (lf 1035937874518523976) (lf 1335429) (lf 1335429)) (node (lf 828759099600830600) (lf 8634103149472806371386) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129207314800843) (lf 828753600028393480) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203907735787) (lf 972874287944171562) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112711552835717) (lf 1117019160485757030) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124835161333678096) (lf 1026930672914841672) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 114912724066449) (lf 828747003226963980) (lf 114912724066449) (lf 114912724066449)) (lf 8121139304)) (node (node (lf 12013756563) (lf 1053967664244621336) (lf 12013756563) (lf 12013756563)) (node (lf 3959832618) (lf 9371981933915436531796) (lf 3959832618) (lf 3959832618)) (node (lf 1794261) (lf 909828289731313684) (lf 1794261) (lf 1794261)) (lf 3162411)) (node (node (lf 53330676293663) (lf 8043735278220454035508) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111747322053) (lf 9372063008604333998182) (lf 117111747322053) (lf 117111747322053)) (node (lf 125909316706469) (lf 7305658338692754096160) (lf 125909316706469) (lf 125909316706469)) (lf 128652189450264))) (node (node (node (lf 2483134469) (lf 1035944469373550603) (lf 2483134469) (lf 2483134469)) (node (lf 129205167038635) (lf 9371846814931498893376) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082885) (lf 882806691161735176) (lf 114912724082885) (lf 114912724082885)) (node (lf 9372026984762366017710) (lf 891809490222497840) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1187979) (lf 981883680853491736) (lf 1187979) (lf 1187979)) (node (lf 132504104607889) (lf 9150593976835685220424) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107619411) (lf 972870987395973132) (lf 6107619411) (lf 6107619411)) (lf 17114783983)) (node (node (lf 116560313360516) (lf 864785692227010604) (lf 116560313360516) (lf 116560313360516)) (node (lf 17114341535) (lf 1117018059967332438) (lf 17114341535) (lf 17114341535)) (node (lf 105785658223678075989245982) (lf 972891878654083092) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3227975)) (node (node (lf 3422855203) (lf 8634058110177997701172) (lf 3422855203) (lf 3422855203)) (node (lf 98530627489893313900199942) (lf 8781280757807751200776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 8191237162221244547104) (lf 135805189808295) (lf 135805189808295)) (lf 1080958477897957420))) (node (node (node (lf 73735) (lf 136347495612427) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 9150593972437638709312) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 7674737322161552801800) (lf 5302214727) (lf 5302214727)) (node (lf 16175186096) (lf 122060287705182) (lf 16175186096) (lf 16175186096))) (node (node (lf 1140957193) (lf 109956934729752) (lf 1140957193) (lf 1140957193)) (node (lf 3557179428) (lf 9372062992111659581512) (lf 3557179428) (lf 3557179428)) (node (lf 14295802005) (lf 828744804740546580) (lf 14295802005) (lf 14295802005)) (lf 3293449)) (node (node (lf 837756402512576650) (lf 9150566939844758159404) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953460897) (lf 9150612001129799385178) (lf 12953460897) (lf 12953460897)) (node (lf 6510215200) (lf 891813891356016662) (lf 6510215200) (lf 6510215200)) (lf 3342687)) (node (node (lf 11611185315) (lf 8855491096656953032756) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453641) (lf 6272568599774962565128) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642313) (lf 8781415881189735350308) (lf 66528037642313) (lf 66528037642313)) (lf 864793392365174842))) (node (node (node (lf 13490069641) (lf 1053965467436007520) (lf 13490069641) (lf 13490069641)) (node (lf 11879702699) (lf 8412634141893413404744) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 6051198665889813790732) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 909835983359918150) (lf 1728691) (lf 1728691))) (node (node (lf 14026940553) (lf 119852807929880) (lf 14026940553) (lf 14026940553)) (node (lf 1466519) (lf 1008922871206690900) (lf 1466519) (lf 1466519)) (node (lf 1794139) (lf 972865490374623252) (lf 1794139) (lf 1794139)) (lf 3293463)) (node (node (lf 6375612447) (lf 9150422829054728552500) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 8855491120846208843872) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 828750302701420570) (lf 15504023779) (lf 15504023779)) (lf 109960223064088)) (node (node (lf 1324114368627269638) (lf 8633977048683239768122) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 972891882211819716) (lf 828747002958528520) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 130857656139946) (lf 882806693175001126) (lf 130857656139946) (lf 130857656139946)) (lf 105562176667712))))))
set_option maxRecDepth 524288 in
private def p28954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d743b647358eba1d8a388c75d0e211c2e3b5870a8e1f1dd439a46d58eea1c3a00bc6d5002d1b4636880168d9b1b3400b46c78d8e005a7d0c0631f413d0608780611e8112de04884b69def024477b4ebb80ae3aea761c1031d85108e04984228153023405440a5811a0292212c093084910a604984288497024412542438122090a122c0910489091e04882469d5b02447564249812209221e6c06d0799020603380808147023405140a1811a0282053c08d014d0536034814c9d53023c7544161811e05820afc08f02bd05960478164879f01b41e743d180da0f427e2c6930d513b5e1ba8ed69d93013c7644fc385223daa38fc71f04713f062c680329eb303a47ac4cfb99f605ac0b48c8c99f732bc0b68cfa9d9b15ac7664fbf8ae612d27dec18d0ad206ba1e9c06d07a53d0e2b4818d0aa11d36398874c9e533ca41188f429f7700bc1da4fb98312036a7afc3dd1ebd3abe0488eae9d6b013c75a4fb78516191a29dc53b1f6b1a3435b4fb388f2172a0fdc06303f51b3e03186ce9f63041423680da9f5f12fc7584fad820a3eae23780da9f530a9c06d4fa78552036a7d2c64f09153e8e39d86d68df71bec0d44f8986d63e227d0c2791e513e7e08286ea8e931dd43a446eb812209fc06d44278126109a05ec05f017a1bac3b986d700ea001c79642b7856e036a7cec101035d3d2e05e8f4b028910ae049842a9f370f942444f9988de154a7cbc03701313e5636d87228e7f03a422f873e9f27115c02f836b07be0f027c8c0e908ca16c439f4f8f8e9e122a37ac6f501793e3605e86eb0ee61b5c03a4f8b80be054c0a24f898bd6105275fc5571d7d3e1e36d87528e7f0f8402f873e863b0c743394f858dd602f2796cf2d03f53e0602f8f809f07039c03cc05f00f13e0601d80709ea7054c07382750e353cee02f803d07ce01ca79cc55709191c6e02f8f3b0eba1c6c0fc8011000e3ce279dc05f0dbe1bfc7a946cb802e02f479d86ca8e4b1d743924f7f82223dea7bec2850c8d3dee034819702991cde3b887368e8b1cc43a246ed8dda02f275fc0bd091a3afc3754f79850a19727bbc6db0dcd3dd625f852d0a093dce141834e846f022411b46fb8df61c22374c7570e621ba2377c08d01ee099437748c591ee231409589a491ef04a409788f69ee31a1435046f38de602f2773c2c505c11c7e38f8ee705353dbe34685310d713db61b180f51e453c7e78f895e9ed711c406d46d381e61b4a7b4c2c505bd3d9e3b9871e8e2f1dc438b46db8ee21b6a7acc0631eb13d9603080bd1e9605227a8c1030ae606d2390c7211ea20a727b1c04b1dc13d6601c80708dcb1dd43724f279e4e0a72377c05301411b3e05e86ef0d9e1c5c0ff4f498eea1c82389c0631eb11b4e046804901411b26389871b0d921b4c36b87431e913d8637780bc8e7f02f437586ef0d921b3c36b873f1e933d2403a4f5f817a0f043778f5d8ee21cfa7adc71b0eba1d0a7acc1c303f53d5e1b584e507893d5606d802702993d4e038800502853d463ba87289e9f024c7a6c46b01b51bc637880bc8df71dc437d4f4b8df61dc437746f18de23b740a1472d8da61cb27a4c00907813c8e0468f228def1dcc37b4f4780c200ec07381531e8b01c4792c0bd1e4a1b5a7a1cee905351c66031871901793cd679a87129e8306040a14f3f8ee61c4a79ec30f06c51c0e3ba87028e771dcc39d4f3b8eea1bb2799c35f069d1c6679986f282c7023c0b146fd8dfa1dac38c4f39828601c479bc6f71e6b1dcc36b4f2b81223caa76ac0931da93cce0fc8f318da61c6a797c57b0bd93cb638d80bd0da61bca795c289048d059e04781669e53070c0fc41678232059a793c0bd0e4e3c963b986ea9e4701440504f218d0a1ada78fc53712b13c7634586b69e37023c0b34f198bbe1a7a78bc4ef0d513c560d1855a9e271a1c2eb869e9e2305640b84f0f8d0a1ae2786c29306a53c2e25d84d29e131a54188c3110d553c1e16582ec8d5b1a543564f05839600ca781c1a706a93c060d283549dff11fc32e46ad86321ab277ecef90d013bee15f82ab01b53be6016802f0b213bde1448242896f0a1c12244ad895a031c25b4ef589761342779c01d005e0eba778c32f0122071c14482449ddf148c0c581ae9d770b9c08a813495e70dd475d4aef812611cc1ba842a95d72bac57785cd0bb22bd2577cafb0b9e2bca575caf115de174c5754eed98d60f746304eeb853a3ba63898ee78ee61c9a772c0c3018e152a771c0c701ae06ba1e5c06d07953b8603380fb01013b7e3a08edd8ed61bf276dc2cd05d53b6606680d30065072e0e481cb0d013b5e036847307953b5623a842a9da7019c08183fd01013b4632e8665050a3b3e23e80da8997045c2654ecd88de3b2e0c6854a8d5f1a4c3574ec981f6019c1fd80808eb31dcc3ac41b7822204da0d8c1b7018606c2763c4f10d613b1634886ac9d8715ac23784b49d83122439d8ebf8ee61d3a75ec2850c893aee049847308453ace0f785a88a9b024c1b78eb28a93153406b85489d7306342b5846f0a9d3ade033846d07e60f3275ac06701fe0fe40404eb3887e11ac2114eb1881a140a757c28b048d3ab60e68242894f10342844495892a129c06d4eab8d121a8a754c12102c13a9e26184c500653a96351866b05bd3a8e2968ea1897e140a74fc29704ad3a76241848715d1) (ReplayFast.packedGroup 6 0x38028a1c57b0b3107ce046809103e609b2824d04900e945060958f0a9977095465d513f8af219ca89ec6910d5544ee34986aa8f271e3c2968792a27312142ac5137871a165a89ac1d91ed144ce15d8664a263181c35b512f83de168a896ccf719d605ac64348519d562142895c1eb04d144a60468091056a09aa67accf302d631fa674c2310f97024467487cb02d605b467a47cb99d202340488c8302d232a23c4c40d0bd91dee3e5877b025e1e223e5c12b02521f2a893c57b046210342f95125825a134a674c08d0122023c64e8d7d02de33a2891c03720df117c837512181260244818511f83ce09b288ec08d011e35fc64f816f19d5446e01b80731eee1daa88cc4bd09a5445e30f8660a22b05b465851139e6e050a888c0550149443e3098f1ca21b08c418f510b839e07443405109811209cc379510780c606ec3635105811611843b3510381ee0984052510183220cac0af50ff820243f60c580daa1f7040487cc18d01b543de26e857309e943d623d83d0a1e709fc12f90f1838e090a877c04d010143b62ee85d9159d43ae2e985d70b9e2b1a874c60d15b5439e25e8504a1cb15ec2cd50e3a1a6036c047832ea1c310c42178c88a1bf0a5c1a95063a0c60efa86ec10301ea323a86dc24f046d1c862f58720a1b3140420750d780ae04ea86acf870915434e048828901b543460748070a19f042c0878c7aa19b047c78d4f4b80c23d2a7cacf95046d432e12881c3046d432602d8032a18f1624862c69b0d01430e06380c50d86190a860c273037a093c11c50bf88ce16b41e050bd8c9e0a7a1dbc473076d42ee1958ef6a17303dc05250b78af2166285ac2ad06c542ce0f382eaa1631a54355413f8226057a09cc13f003a04e241fc60b0d6d1e6e41f8087010a1e6c0b950af8d2a1aa23cdc1a30f350ede1ba83cc875b0eb401083b6a15b0dbc1d750ab8d5219d42d150a9859a0cba853c2bb0cbd0dc633d85a30b42016c1b883aea14b0b2c17750a3847e0cba850c60b0be1427e2c085fca13b0e8c2d0509b8b0a00ca84cc6850d45425e15d8362a12b0a241a7509389a619a435150918b0a160c01942b7854a0ada43dc62d01b520fe41f887aa11f04bc0ba508d83de0baa41fc08701161474291883ea11708fc2ff48698b02168a41fc83f20f621a2844c2b50cc1421e1628324a10b071c12250838116022483e50818d061a8a83fc1a502e541f62bd85f2a0f712f4284507980c61d0c7ae8f311ec200340fd5077811a03d406d507586da0fb41e5507380aa028a811c103204541c6372873ca0df0dac1f0906d87823e8c03a505d830e4172835c18d02063eaa3b9c06109ca1dcc76f8148a0d300f407483e700e9419e2c385fca0cb00f41ed83c120c73e8c0394dbb995e10d46dd50618092028a82fc18f0232057a82ec5151d51416e06380c51fe641662c38642a0af192c2d68618a0ab047c166815e80830394020843501311c8612781bd0e41414e0ca814ca0a3136c27a50098c8a40243214fc18b1e3f02827c46f0aa141360178115022e0f4c2dbc5b70b761a02825c6990d890dde1bc83770d01412679a81faa08f0dcc1d7504588da0f32821c5250145410631586c4a07f12f42814f5b9eb607f281ec2cb05d540ee1fa8080a0731b5c81bc45b0ecd40d631a86c4a06716042d050318c3e1802817d01f069d1c6613c81c301121c62816c2ad0da53ee60348fb8a05703540d650298af2166a813c27b1ec140962b884aea04715ac0d95021831606b280fc2d3065d407614181991f593b3e0cc8ecea037191432190198b0e180a80bc367077d405631080daa02706540348fc2a00b11f4802501188f20f4a807c2750b5e193430c4ecf85223b3a806c47907a1402e2c086029eb73d6c1e150098b0e171a803c1951f2d40163618ff2a0070b1418f4ffb88da3fea7a0c0371e81400623683ca9fff11b42574ffd889e028a7fdc36d07953fe61b683ae9fef00241df4eeb84ea16bc3268eeb03f53fd627281489f1f1d9c7c74ff3852219127f8c02d03ed3fbe36185531fdb14742a84feb86da0f4a0e5c1cb03ed3fa636d80749fcf11ec1b683cc9fcb1b5c79f81f89fc70d9c1e04fe188da0f4a7efc4a50cc93f761488fdb88f6036a7ecc49d0cc91c86139872104713f5e3a784889fab00b408d82ed03ed3f4e14880da9fa31b6c03c4fcf8db601c27e6cf9500e13f2e08181ae9f933cdc0384fc78a4a06ca1b9c37306e21a027d8c1830ecd3d060388f371e813e6e08184ae9f2f04440a64f918e461c5c7d04f8b82a63d027c4c3d509f53e167ad83c09e53018c794471f84e61c7a796c0631e591cfe045873e9eaf09d47c846c980ca1b227a3c17d1e8d3d4e0758f9a9e73116c79c477581163e223b9c4611ead1dc60368fb08edf05f47c5476d82fa3d4a3b5c0851f2d01d602f807480e3017c038407780be01da039c05f00e507e603181f88133021404c4239811208e20adc08702b50f0603283c08823022c20843bf80ca0efa1e2c06507890f0e03283c283fb018c0fe41ff80c607fa0a4c061029105160308144828f01840a3414380c2050a207c08b081d104e0458412882b022c20a46cd8ee21b323b0c7710ec11d9e3b98f848d8f1dcc36347658ee61d9a3a3c7730e8d1cc6398876e8ec71cc43b2475f8e621d7a3abc7310ead1ce639887388ebb)) (q (ReplayFast.packedGroup 6 0x47448da4e7787b60f8473c4d2f80da019c6304c3fa37a47448df45c987aa34bc2e48c3f232647341ef83db236239dc2b18e72a3a7070c79651d187c20f7c74951cd987e464c0368d350b9230fc2b191cc8e2709e438951cf91560a5c40651cd80da3a228dfc06d1a69464e61f9193237b01b403391b59dda31c28d8c0250032137c8d7c525075d464e2e48c3f0ac6464a394c6d50e5146066308c5398aa0f646384c3f8b9234bc0368067187e314c2b38c6318ea0f646a38c5698a730fc69780672302314c63a85610b91314e03383dd07b2351c6295181987e34bc036806718be46041f18d47189d460661f806700da319261fc5c91a5e01b40348c3f07ca0f9c1ed91c709da46047428d6f0ad2370c0a987a50f1646b6344869ea30301b42b38e8c987f34bc2e48561187d41461f48e709a8f13748e34c3f80da008c00c8d47187e39ba6a3c3e1238e137473d4c3f89ba04da2e4d1b50b9121d662583d9187d172643a85c920a20f7c1f08d47237a21e2828c5c9230e220c033905110f2175c638505187aa034c06780c100da019c8c9855118e2461425a8eec9a8f0ef4426487580da019c43a8d4723623184745ce6d07ce3a2a6a3d1b500da019c630887507aa034c060806d1cda0f947418527095d21d62e49187110634bc036918120a221d423f918700da019c8d68d46a0a317248c383d5235e13cc1ea9187110601b474590510bae21e28d7c5c91a5e461c441918100da21d626e83a710ea177474551a78cd60b828c0c3d501a60304257802500320ebc26e806d00ce351e6308d359d060fa47454d2f80da019c6978bcf1a6a34c46a2c3e91a6d34d669785c900da34d41ea80d3019e030469b8d330ace461c44184b50bae46fc43c4d2f87aa034c060918107be0f6c1f08d451a8234bc6a38567238146060338bd707aa46048c384fb17a946060338bd50ace469c5e945c987aa034c06080670aaa3e242e4918723022f4c5ea84af0a4e13ca8c0c555230e17241ea806d00ce46bc27d8c60900f181c036806b0b5a17143cc81a7214e201a63bc3d918a5316e63b83d918b53c4e3d286a31e261a9434187990bba46028d7c5c9235d472e2bf85a2a35f0f548d791c981a603042578527238f008c00c8136a35f3e240338c6b00ce3e241ea9187235e314c1ec8c6ca38b1d2438a51bd87aa034c0608e931d2e46f425a51c382fa1c6a828c0d3019e03040368e891d0646fc25a45c98b923e241ea80d3018201b48e191c507ce414473691c11d0547161ea806d230e3a2c26d84fca3870f548c383db07c2470c27d8e78a3870f842e48f8907aa461c06980c1235e470474945c99f120f5406980c10b920f6c1f08d411a5e470622584aea37b034c06791be8b933e241ea918701a6033c060806d1a6234d469b84b5095e0f9c6998d29237a17248dfd1850aa146f61ea85d10bae224c1d384fc8b93227c2ee8889074e424c41e45c58b9219d42e251b9819e03040da4e4f9ca60f847304d819b020f9c1ed8e549b03391c1f08e4e994332846c0816d195932860b7816919413e268dc83e91f120f548c3806d09f63a2a6a7c06d00d2353c0a88cf8a3771a1435a51b980da3e2403391b798c246d61ea91b3a30e13ea8d8c3d5230e13ca7c4d1871f1146be26e84fc9f13019c1ee83df1f1231c28c2c697230946b61ea84f297eb0dac2074bafa35a2ebc0b68bf4a35b05bc0b48baca357033c06081b5231d46a6036806718820f7462551a780da019c5ec83dd179d41b600a800720d9469618986aaa34701b4034806717e20f745f351a180da019c60983dd1819467e01e807307261c3c36c519d8af2165a8cdc2b506c52f360368bcd07be0f946944bcd80da019c5e783d71799463e0348067231d466634686b8a32f04b426b519580da01a41ef8d7102a63712832c36720c9355e035806900ce30946ab81531b45464e0338c6ea0b3171c82c85c8a31f46348c78bcb00d2019c8c8c14f17c5463e034918d00ce30228c6d18d02a6055466f518d99ee05446a64d6182a235828c5c1531b693046034806717de30440a78bd6a3130c5c09d5187862642c28c2c06d00d618942e45183a2f60eca8c0d17b0f29357e036806900ce357c62081531b5d45fe3cc877f077a1e2a8bec06b00d20b2c183517b80da01ac8bcc57f0b8d45de0968f0aa2eb1b743a083df077e0024039517384ea3cb2364c6c903f545c60c7814ca2df06ec8b6c27d03f545ae2448fe99fd21d4a8b4c04901e60202270c021004a00ac0188ea709c1459e39b874aa2cb11ec1e651638b0e18128b0c0d7018e06d28afc6310b0e17028aec4471e370dbc21145158a2a3c6a0adc50102b52d2603081850de52cb61be868095c7145c57948f388ee17d41be8424863f1a2418f851d16590c7e3438689168619ac3348345141e23cc29586c315c6161c18f85030456102430248f38d061b14303862f169223cc333878895c72d2475888f38a4a2b8a460c8c1025204bc47948c1918204ac4d04f5580d23d528adc09702ed456634886a8a2af18948aac6970d89454e343869e9fc3100c7f08406a2a30e2c8a7c57b0b2d133e33684cf0b3545362bf85a0a15b168c2d0805b2159452e04b843ca29314bc28143a58c1215f42f6439987320e940194fbb803a3eea8a3c0550151406604980912031451660f8dff07b6) (ReplayFast.packedGroup 6 0x1e1c3c84c3f89b20eba612c05d04c213641ef83d5004a00641d780cf018214940d791a098430dac8834be38c3a17125e3c51702c108de11b872522112eee0b78cd48eef039c6108fc90f0639ea1ddc16f02d2329202ec3bb00ba17240a891870f490eee130805d07c21a9202ec261178e01741dd878a80bb2f1c03385c917c6303c43a82610eee05f4033810b07aa017461286f101de03846358c53177530960358067184a09d413e8c3918e630fc32d8c710f420c4c2ef87a497c709848c98bc704c22f8c8df4c539842314a5f1c0670ad6340c6374bc780ce09842e4814f181e2f1c62a83d718d615c48df4bc784c20f548c987871a6521d62e4806710f221d45e38151188d2f1e43a80691ac521d62e4812510f2463c033826107aa01a443a8be307b60f7c6ae8bc71ac121d62e4887902a221d403388790b920544092918f07aa316c5e3c0d301822f1a62dd1a91889308606980c1089a1e1c2574879a30e3c4a3c1c1850a9b13940a2426180da1e0c2a68d8110f21e0c036854d04c20f5406980c11caa0fa47288bc78ae6470243cc78300da393c2a6c2610f0601b45e388791c7a21e461082610b921e0c62d83d500da34d42a6815101d2033c036806b00ba384c73e82751eb20d7436b902318c23a222a6c025003210fc2a6851f075d31860c2910498b701b40348d7090f317243c1826117ce21e261bc185028521e65e3806d00d621e40a8877706ba46e42b48c3707d2384471d8e8504ea03a40c2871a986f0544036806b00ba38547438e3f1d1a09d40758f59030a40e243cc06d00d221e2610c2610f0601b47458be71799303614b835897cf033c0608573035d2f366a283e507ce3a1a5e3c06d07aa034c0608bcd178e409469a4bd9842e168a5e3c361178d2f361b080cf01823f1a5e3c56f237109863c185c900da09846d78bcd1b562f645e38dc900da0f5406980c107d237146e1856d095d2f1e0368bc71b912f660368cad024a353c01c8ca10046033c0af831b00da44046d48bd904a6085c6cd4bd980d601b46cf81c304f2037c7e68236979b1724036826100d6367c09287831a9e033c0118f5904ea1b5c7b38bcd195a3284880815f1b520c6c8654bcd8b921e0c130806d024a353c0358d9f1eb21b7c396827501d2030400c80a1049a0d5414d4bc787d20f9c6e1844d1b7121e66b783e91ae5201e2aa8f8884c3201c3c185c902aa039c06780c100da01ac0348023003205bc0b488791c2235bc66b8d9502fa02840af824d06362f1c37782611bda38bc7c081bb04f23e525e3c06900da35bc0358bcd1c2121e63c1806d00d20fa46b9878307d201b40358e150b921e0c1f48bc702de01b466c80cf004605843c185c90182006405180a117b21bbc13083e907ca01b46068c21088e2f9c6f78e31011621e2610c3e907ca34c2606c06d08b6115c5f384470a2e39ba5f3c06d1cfd2f660be815501ce2f3638d806d004609d413c91011c352f1e0b4806d1b2d21e613c8f46900f1e0c2e483d501a603040368807095e21e42258bc707ce05bc66c4bc780da05bc669487981a603041ea844f095d1c267e78708900f033c011806d0b92201c65088538a3a0582403c0c10032410a3c1c06700da1e0c6304787804a006429191ae8f07019c03688070b9201a45f38783029e15bc6064783900e148c292878707aa01b4033802500321e0c1d78387189d201e033806d236d172603680670b9234bc4298bc7179a34a44038d69179d201e1ea80d3018212d4036806b00d2019c2328bd918422f9462c91bf030a13942d88c0b1cd630dc32d85c518b6201c43c4e6b8b6209d40769079078a003c00a917297b3019c1ec8d6917b121d6036806710e934a64298bc700da019c7238d29189d391e5e98c5907ae31b2694cc5f07c6319243ac87518812f365e388531a5e008c00c856d0a4604dc5e64c7780d2019c5f283d717d52f4e1ee8c76979b019c5e68bd297e32f941ec8bf0978f34a41f38bc71a5e01b469b8d6989b6471a6a3c255013134a65e3885300da34a46a2d0511cd534a60368853178e391c0348d691a5235140a991bf1b7135160368e711a8e0c4c3d24d2980da214c5e38e471a5e34a40348d69004600642b98db902a635146a387a509da46226a3c5d70bba1e648a687949a8b214c5e38d3180da39c25e3c3e107be0f6c4298e751a5e35142b98d3107c20f6c4298bc702a637026a2cd3107c20f6c42980691a8a054c6b64d45a37e3702698c5c910a60f6c1f08bc71a0713943c54ce38ebe1c025e3c0691ad9214e69785c907aa034c0608069004a00646988d45075e137442983df07c2338c6a084e5095e15cc3c581531a05214e03383d5004a00641d784dd076201ac0348bc1178e2f6427285b110a61a6c8bd4d459a5e351c6a28d311d060f842258d409d07019c2258bd29a8b34c403383df07ba2f62698c06d00ce3a0c8ca8d311a8a2f3a8cacd471a5d3a0e697856d07aa34ce06980c1238134be1ea80250046006469785250a460ebc09b8d329a5f34bc1ea80d3018212bc2258e831a6701b40338bd51a660f6c6954e8387aa4724697c5c900da46c48de91bf232634bc7418dc5232a155c3c851bf819e03040d751bd804600648dac523026d3d2e07482750ece3d2c36b800500e146c603691b11a660f7c69f51b180ce2f528c9c06d00ce))) (q (q (ReplayFast.packedGroup 6 0x3ce44e049c788120d1429289c696ab18347904b4d831e04640b04b218ce2134a589c12f0be615dc336866f05c613540ea83810b4d2aee296855a93bf0dbc2d049cf86663a34290822b08120d1473889df139e2aec5898b4d025e2c825a6c5d91ee23c4a590d11916b5273e4f189e11c26273a4efc9df16422d945d1911896272e945b384bd0a0614dc5a54abb964a2c4c5914a698bb21a7a532c5d90d4929668d3869e948b0e846f64995834a05da47bc5790b9a165a199c33308ee11ac06b80c70a423bb47468aef081214942248445132a37b41158a4514d23854696907d14ca23dc5cb8b69159529160d98b4d14b22c845868b07148a14bc0d28dcd1ba6193c1ab4a5984562de45a681b31a5a296455d8b7116aa0e2c5c1c12f14df12f426a4a5994de3ce452c8aaf16d306946dc4a6f94de2e3c56a8dbf16c92d365b48b831d462d325bccd8513422de44f149958666035c063899496ff0ab46e149c7938e278c4d28b799e7226fa539c68b0c1a1ad24cac525055a0c640d7836291ef428483e8f3916b90cce290842b005e008409e836f06fa3bb47468d7915de08ac20485250892110419985a11a5a35245c6899511ee2aec5bc8b71161a2e0c5bf85db0c1a04bc6a548f791ee13d435849d7844e097c11248f79a0a06c447b8a7313ae33f45668bcf090e35026a4c6930b8134b620090b11a0b086c10e826e971b39ac5c68e1520fa29a48508b5d171214bc309812f1a9133f65c78ad516422d946968ba3825e2c82539cba314e6069467e4333855a0cca4ebc9d71a09350e3058613159d2f3e5e98bcd179d275e6a485571a850cce215836f004a2bbc18c83630d620ccc86980fb080213d24cac9df13c6275c4df89c7132a183429784871d293bb634886c508ee10ac1bd837d1dd93d1e265868098170ac43314bf198162fc279cc4bd229136fe29781a5071636fa789cb691cdf12f47374eed8d220c9c3404ead81e23e3a746c2b11d1934b6297838b1a593a3622086649d1711dc3304a1da0fa17c4510860914393a1685085f10c122c7a2dac3bd0b692e3683e8b97171a18242f84e6ba0fa39ac2f84acd959a2b525d1cba3090e2b62741c12f1e1539f609790929cf712843324e77838e168a589ce13162539c67388eab20fa2e648508b949ce341f459e90a1168139be09784d29cd7275430589d09c9f0ea4723c1f50b4d38fe33782e09c7b04bc5934e3b8c1a3c7270dc18701b5385683e8b7321422dda709c5d91ee1384609782e49bdf42841d289dc9bdb07ac2d44a69a0fa2c648508b1494cb41f453490a114c937260f585a29b8707ac1374dc18346234a6dcc4870abd36ae145865e850f0734143824a9b5304bc0d28cfe9b3f044c09e4d9b834a29d26cbc1870365365615886649b0b271483e89c69343268483e89a49b0319c41704d798516190a192c5f30cde15ec192897a9aeb06942af4d7381d645aa6b8c1111fa91c7e044871e9adf173c8a94d6d81d645d26b5c0f1217935a61fb90f68ee706143b94d6188ce415a6a3c47b2099308e23f8c22807f00fc6a34bd387c22f4a6aece771d15056e0c1815a9a9f173c8764d45850643fa69ac0ef1e711dd622f87748f23115c3c846cb83261b2a699c189029934c608c91709a5f173485b476b81be1daa28ac1930a2934a61438eac9a0716cc3644cd98cda142266bc57d0be5335623c907499a71a3435a4cad8d260c42652c693234931de83681fc98eb19f42e34c7381d21b22630c67f060d316e07c80a698af11dc14585f90c811b2683686c898a70e3487243bb877644546c24c3f8d1e1a243468b9e984b176c2ea85df1715308e1ef8bcc98272b34569860915b12b36306860b1599302e5f38eec980f0cbc12f8ef097e331c45f3d1d11a692eee58e838d15e921e62e685db0bb22b4243acac921d62b0a28ac1210a2920f61fe9168900f03cc83047958b1600ca3c8c369085e103a25bc1cd096d1dde02383e30b2a0e4a365c4750a2e153a31fc03921a118f631e80d90c7d1a9e11f82668b93345c5e582191a15112e043810f03021b2a130c5b322d90176034826100ba112c2e483e11af11726034806717d9112e353805d04c217241ed83df07c21ddc0348791089635b23c8c0691ae91dde1ea83e107be01a406980c1095e35d22e4c6a700ba09841ea80d30182009400c8777095e30fc2e4477780ba01a403386a704c23e245f5844b17e11a9e2b6806900ce017435391a317d51a9e130805d00d20f7c1f08d748b9301a463b83db07be35aa02ec2610f220f6c1ef83e10d4e39d402e8be700ba0f548d985c90f22054413083e107b600e4353805d02160f542b38dc10eee2eea3c8c6a700ba17241308791029e019c723847f17ce1e541ec8c0a8f2301741ea91b30d4e017413080671c8e1e2c2b384e518ae0f6463a4787897a1342353c78707aa017443a82610b921e4443c815109b2009400c83b3100e45ec35384f8900f01ac0338795100e16c46118be7180d201e095883c8f2b019c6368be718251e4602e83d50f2215548d947918b92053c02e887504c20f5401280190f221e5435384ed230645fa3cac5c9029e0f5402e87a509f2201c130878b074e139c3ca85dd0d3d201e13083d500da01ac012801907621e2c8bf84e509ce17148bd86070d2e1ad43d5478787aa1724612814f100e) (ReplayFast.packedGroup 6 0xb82850c0c70aa1426e23a8424935b270c75589aca10f181c362506d8c56125c32e5061834e0d6282bc52b0a05414609688e6a09b103421b50438afe4312812c1f10b511dfe02e877e9e7315f430485ee942b103450a49938bbe264a77fc2d905b600ca3e0d1cf0f8116960f885a49ddb0dbc2124e8b8a621562669c53119a539de29891ba9cdf1a6c103857f0b8535262068e6a9a8314dc6694d2d8b8e170c67ec47b0795302e29b86b4942b12fc50a4b93852e2d725c7c1d50b492d86242809708712d760d2835896b709541724b5986de10a256acad50bb2177c5624ad5971e177456a4b258a5e1ae258cc46b19f92c461d385a096170aa410f4a83842617124f1c0f70cc126fe29b852f166925ce8288113065d2576197828904890c964ae8325084e11dc2358c0b12e50c96293832492e710a4018842701b2091401780d716b9257628f83248b0b16140f185a28a1f469c351443b8b0a07942d143258a1e2574192843b164642641a28b24887710ec287895d9a5a2574215496586320aec110495d86f60df416986950d0110ee1a2850f204a2594287843b12ba102473b4965864a143c204896516122c3c7518b0292cb2594204897321322c424b9c9730a5e3c3a4b9cea31609259684c8b0a92bb0c944ae4963897e2c0a4aecb1921322c5a25dc4bb165d0c961a2832492b70e341c58a8292a31ad46a085588be70e34268443b88d610ea250c6870d4511060969092864b143c81283248877128421343258882143c19285f3025e102421d896312a21494737895d1e7225924a8c52512b510ee0978409087625424b1cb931cde25ca2f9c409137e278c25e85f30a050c9628783252085256e5ad8f3916e125261c684d48883143c8129057209a0c94220850f12921494097840916b23cbc30386131cde2bbc2048eed1a5a10ac1be8d4912c63ce44ad4b5995de10245b08d2d08560df47358b590c0e343671f85ec96b335245ac8f3916dd2d865ba8f3916bd252682b904d064a110428789490a4a2d824a4c12f15de1024797860720c210ac018802f00420dec09e81f71292197424e8e8b03b243941718d0d07160b0c2d690c715a53a2e0978efe9293450c8a881d91d162522830c4091e5e181c249865c96c310245b08b771d462d0282bce7d088141461698b28a09b143c82150238256232a220c50f2086408c2048f2f0c0e110432e50439a5a109a81cc6790cfa1702811c50f0812408c812c9c91a5a10aa811c9bd13aa12f4281853713613f56252866292a304bc4a84fcf8e6a1d0a7e6c12f071a2e8a7e4c2170cc939de73b8f2e8a1f148428745b58afa184c2da4fb786b23edc12e4fc78b52168c1d4909a9f6f05bc1724f799ef219927bec65d1efa19927d3c1a70abd3e5634d83069f1315fc6dcc69b1b713d6628c86809e330aec7ec4f1383b2384277fd1871ddb3a2c4a3838b09ad3a568c389e09d1b0af47d34e8b893a1972742c6910d8939de303865c967713c43544b2d80a602a24b5c60712d52bb6303847f12d70a4c331495786f62cb24a8c95112d60e3426a84bb12ad10ee576809708760e3459d4aed9cde2bb2738d1cb0b8a082c3314e6f83b20b92735c57d0c2617b2287c50f0a22407a70ac38d1ba537be252865c8a1f143c6968425006226864d0824484b7025c12d4dd3812e10ea6e6c053014536166c282e29b7f0ac4133450f8a42143c6c04db9840e171a6d5c0210145361633884d49b030ac46bcc26704d619940f48d4b81f2028a6a0c6071dfd34b623584770cb934160ea82de99fb27242124cd988d63a2a5e7c09504dd143e1a2850e9747360426a4b3b9d062cea5c6c38d1de9143e290850f0562199423584250cbe3edc16990c696f314c42ad4b6986ea11cc2124b6783d6099a192c32508922c525aec161203d2ca61978b1b8322058258ac2b104d52c4e04a907e94e7021c042908e943b06940d08914942b14dc2814a078bb217744cb49df8d1a14dc35c49c18bb2176c56b49a580ba20a23fcc05d0ff125f60c8834e8be714dc4da449f893e036a2f8c29306b10cce10385c4864b1484199822b0812269419285f10be625f483e89c12142277c0ac8a248be717c4539828715de08ac204897d13be17cc2bb89cf02b228724e0cb15138228822f8c22b081217c44be907d16ba42845b045f194e60a1c577822b081225f483e8b5d0be217cc3048577139e2d62192c333064a28541158a07160f05648434a079cde281a50ac52106660c9450a8b07161b04bc77349a594e6197c32e827f08d62692539c477051626924efccd90be50c96290833312fa0c924e7c6970b9525f64be824b01b210ac4e4c37d13bd268613f8daa92fb074473b4325845610244d0897d20fa0c944bd8159137925f64be89bf1383056483d49a5849600c421543339d1a148419989cf068a08ac20489a51382272453990a11d0a17cc5b286671e322a62539cb25160e29cc2928b0c94e71a142978f1915262d945398b1a93932c8c8508b2a93832ca484c8b26934b26942908333139e0d14115840913822c4c2f9857713912c4e84c8f12938f174c8a949c1845610245898e6f16cd26967468345045610244e089a5135642844d349c1881208ac7468521139e0d144e3852513812d961d0914c938327046f785f30afe272633684d1070216824e0c9e71392)) (q (ReplayFast.packedGroup 6 0x49521fcc2bb2396199432f85a30b5211c42c0864723ea0a3c111804f07f2020292dc3091e0d4956184903ca4a7016c65f4cb58456094c65a4c7384ea31ca7a6c187011e040c7a64fa581e23e92799c18b1e653e3602f8f8ca31710bc3bb4fab81fe019c0cc8faaa1ff117c1b583be83a3091c12181d10bf93fd60c28ff49e8303e42358443014600842114d538c5e3e12608c5810bfd203630f865e8fcb187c2ff47c58f8a1f3443183450fca48cc3c5480183ee088a3fcc0e900e91f166a987c50a56461c42687f921fe1ff6755880c8ff30cec43147c590c60cec42688631822354c7a087c523161fe440084ef22ee1ff2400c84d0a5a20048dcc51f09ed462e4268f031aa51f1678187c49aa306d40d38d509e830cec426852d019e03040348067004600640da8bd5027635440d3851f1001354603680691aa213946e24d53a30e354a608d1871822354e75587a49823461c4318d531d560cec1a28c110fea04947734d53a30e3aac3ec48639aa63aac4314e758b0e422a431cd532132218a6a9d253109a461c73a4c11909a033c0608069036a203460881a71a0205446a94e759ede22ba6e3c0df1e8136960a98dce89d31a646d292552102462c06980cf0aa2461c274884d00da39d46e381a70f4939d692a91b89b4b4954840918b01a6033c2a8918709d22134060806b1cea1e940da81a71b4939d6840918b230e39d44575253a30e21728c5d081109a1a5434c925289d3461c40644c1821613042744d659aca462c624426188ce06ec13052598bf2109292bc1d91a5d3dd60ac8f74a4ab420492a4321858a0c8273ac6830d6a16cc34d889e87b70f6c73a5255a30e0c3c42680d301a2033c92a88ab0d32154445792530d36227c322860d1ccd495603580670576089a929c8af0a622172441c12f05c12136441884ca4a338042728e08a49f19f433a83069107461c7558882a49b147c2a5524b89ca1dba924c22b04cd491e15a865ea48b028c13750638d3645f27c2c06d00d61712794c3a3229935ae13b8d6a807f038c01f46f180c21bc2119c2331e5109862d98f8504c135b61f2803d00e51dbe0a98d6d07be3b743b78013000a418a5adcb5b06b1490e02c8ef3026d49062c483caa47f07ac8e5523d8096020291dc5a10b0a0e6291cc059075d48de0818f6aa46b06ac9165233858a48c609482e090f718ac43d44d3897a04ac269522f850a43ea916c33f067a036a915c57f225d169616b82d50d3645ec2bf83c7073216947a551819a46311c0a88d629abb35748c05229855218a433152278cee19e409143a987524092817c08f01220324065902ea42f15fc8f2c69b040e34b28c8c0f3014946362c1839d0b41448e2d485a30b060eba7fcc0df2245387e1d590248e071c0c36c4e198d0a47926f1d1cb0afe081c6f081f11ff1378634d85c6987f016409d4b47987e2d1a6eec2cb218d095e11882569813463460491911795376e30e85fe9baf023c048832e996b32d46f082511bb532ee70c8cbb1bad330e7128e3704a2333265fc093242d32de65b8e1f1986094c6f14cb7996e093c12a8cbe996f32dc1288ddca44b19dc696522384fe0a142ff51d7a3ae21a2910c27f048545260619148a43f47cc8fa865ea43b47d48f9521b80b61682906c2cd05d9475e2c090ad24192cbe59791d71695485e1b7803299c310a42c1836f0b4d2f5690b8cff17aa054c67052198216051290bd21717da05546a85217829e054460752158512092a4f0c9e112710dee1bd8422a0a7414c1835213937e2cbc2988b56a393030c8e451e5987e4792908c2910c8d483e8878b44a3fb47f44bb520d8b02427c30181c723ed12ee4b184bb161147ce33291f30cbd482e34d8f4b0d01482612491f7213d481e162910ca40b0c1c901c11d0d01480606280c3069d47fe71b8de7049e38924f0c97f046227828fecba5046228aa8fdc3dd07d231028fcc5a30cfa0baa8fbc6030c46090a168c2cf05a200ca7a5c2d51e9547d606280c70c8d47ce23884ae9e970b5c019490d88de12ba480c0631e9523fe47f890d0a6e2402489c9130a5a242a8f8c115022e1a028f7c5811b912d1e3438b46a3db07ac13651eb80320094033806d076a100a8f4c4790809479e2e785d913b147963458b44a3c70db41e751e1893212ac87151df93ca176c4cc51dd844e43bc11051db8ba22e728ecc4a50809475e2068ae4a3ab0c5484b51d1a36e0baa5a8c6850d122d428e3c38d238d473e34a8b3aa39b1a4c59d51c9818e154a8e3c38b150d47061c6838b14f9258e25e8962a37f173430491a896ef42645bb51bd8afa17ba5a0ceab16813bee77d83628f2b16243ca50878a56421a8dbc1e103da00ca1e3c69b040e16241e385c6a3633a943c385950d4946be31291570cbe407432e51a9a28619541279192846f09cc11b51a7857a12a433151a58d2a0c3435551a3890a157a8d0c12d16432c8417048ff8a5e14c447f519587161e1a8c9c57b0bdd127e23a854a8923124424f4fdb80da3f6a8c4c1d905bd460e1c68786a2ff0c5c89e51758cca0864200517186ee0f4a8b6c38d229d3f262d085a307ee3f228b5c12509a5452606b84aea22b11f42a5510986160bb2883c475084d43fe0d3855aa1ef12042af49518d1a14c44a850ed87321682682c2c31a0943461bb85c6a18b0a5c32a50bd825a) (ReplayFast.packedGroup 6 0x4b5c4534bab8126024471685b11bed229e21688950056006c0488849076a0e3471585b11be5139e0468091042a084c10782690f8608c465d4083914e0d144538083176e024427385b10b5a461c44a87f70ba2173441588ad224222a45d58bad0a7e30725d6c08d01222c561188b150f8514fe3598093012230c461a845f06021b0c5ef8c33021e060427285010a7e338c7fa4bab81260234048808f17f62eb4602823125b61f0c60092c3086620da453c08309ce2edc2d691870d573c7445846938122023c80f44e7a30e22821d9c0930122180a1d8cc1d0bd630a213dc207019a032c82c40838106229c5db91871162218427384e50d71020e45380cd0192020c7f688a725a5020e0498091011e020c5fd8c3117be30cc28083b0810709ec04143b18126023c34d82f70602378433d851b0d5621ca13dc0c9004e0532041c5ab176e024c046802b0036023c5ed8bab17de2fa4280846506d6020c13d827317e62f841d8840f0e963d741e0816d07aa0f645e08bed17ca13741d943b197de024c5f4808f17b614040468bab0056006c216843108662fac5f2865b0d260ec460188728107024c5f4836b011e2f6c2328501011a2eac2d58083177a1054207842d08661a4c96c8be4977b060c2328bbd17d601943a5874d1eba1bd41e0816d01c20f645e08bdd17da35a45f246938d26024c5f4808d175600ac00d842d08662f941d88f1707692ef603280e51ebd2ee60488c2c914f1704453913d1152024c0488c2d18862ee42f58c4c9773229c0498c43011e2ffc89e88950d86189445685db1056300c6248872975f024404790a8914f0c4c5d747bf8f7e229c11887f0975f17045db8895115215ec5dc86070c4a22b42ed85ed0b8222a45dc86c30c4a20ac60188730b56023422f836b07821cf43a186e51e622ebc389840d177e14045de8c27041a084460c803f18752efe046808f17f22eb4106821117ee00fc5fe4baf8122023c5d78bfa9773023404885c5041a084413487c317722efc2f58bb39766305412a8c2a977f2efc61e825518352ee6049808d01222ee465a8c308b831a5c2c385c0975f455c45680cd017e024c80c88a9180621cc5d785230a4e221c2598837090a10346344baf819202fc04680270036023c6208525110e05643fb83351bae20440d982cd034a2ebc09e8bc29883212444a80930056006c41b83b5071a10346284c03819a02fc015801b0a3a147c29084b3076a10025dbc0930122023c62e8c2f18062edc6528895203222a42f58c4118ce1b0c94188730a3e148494a8848a5a703340648552a52b20dc96c92d298c71034292883698830244617809318ba17ac6338895019a032c631901b0a4a4a5441b92d910560e246274bb79882461c0468bb70126317444a85d10b9a20ac456929518c6448445492db189e1004219849d106d4b6e1c092d9073e2124290878710e54b66015801b106e0ed496bc40d25ab147c43952958056006c2528525080a4a542004c639162033406488870aa2318a969c38d189d318e631853110c13106450831318814b462c0802f047e0b6c845900b065e11dc0ae8422a59f0244049900a9c8f0eac72352cd847e1a9c164c26d01ee028a093c2c9024e0b827f9c4771fe54b2e96589a8a3cf03ec87749cda3ce27342e989d0a5970e344ce52c98a2e3b2a0a3c10b028d4b1e0dd81fca58b19bc16f4fa39f4643fa961c2b11fb14b067d180769227100c2028913257f113483952bd81d635b295dc1c724a54ae601583d2a56f10c46b952b5825e2c3a959c5d312414ac646481d9124518b6316865ea55f07547b452ad8552081411352aba45e197248dc4a90cc9244e07c80f3080923fe47f89131235498e304926307494aa62c3862f0bfd4a9e3039192a54b0d340a652a38a26152a94fc2070c5e161c94f52a1860e0654902814ca53f1a5c2e145c18c5e170294ec051015148be23e922ea53718bc7425295876a13ac1d8516786d210448b38392a32301248c84f599eb20cba6edc47d251135fe2c38dda993f4a546bf8c9ea07b0c2c81e52998c3a419a94bc091051648da94ac16f193d4a4e71d8932a4d716c49354d0388ce340a948c0df00e94a3e145824aa51b11b41e84e81861e385e10382209c1f0e242cb4cf98bb2453a678ccf11c1e16b470b4cf18b6216bc7404cab9956322a676cc9119e205ac67f4cab99f205ac6764c9f995605a464f4d7f82da35fa945c8950f8607643ee52898522190a6accc4702a6358a61ccc3902a635620a2c10f02894a1e8858242a50b11d428b8f1a98931404624528398c6140462e528188ea3c6a93fc4ff02c149f6128827305353fee8858ef68e131c240d443eb87d63fea93dc36b08be0f0293cc03700e549de06180d7096149d627686ac9ddb11ac7765273812e22da37dc17d24e61bec0a15273829e321a938c273053d49be239837507a549b62d7916f0e3a1d8c2f1526ba0f20f04934c00f14c30054796494f929e29840d188d8929f06940d0891a929b0dbc84d494ba30e250e4a98eab12951ed622b848a8f671ecc8d289528f670b2c18587b324d2253a3d9c30b05961ecc3da869b040e0c1c846894d0bba250c1e382eb03da35c48db52698b9e42344a6526788ea108a932c0fb035d498e2178652a3af16848fb843f23ad49862c385c2a4bf18842ff525d83de)))) (q (q (q (ReplayFast.packedGroup 6 0x1ea40418887019a032405f808d004e006c04781a3035e2f0c45488011162153c2978cb31b0e05b40ac8bbf1a012f0e8c387a90106221c0d180c9017e06bc0468091011e2f0c6be8bcd175e1fdc118911f0f852f363d480270036023c3ee8135025233925e1c7a9110e068c06480bf035e2f0c27f80cd004e006c28081590fee2ebc3ee81350252152c6804bc381260234013801b011e360c0ac8cfb177f1fdc5d78134975b0ac40fb45598a5a1562456c093011a0e842294801a30e4b3c8908895115a1734450862f100128560d38b78845b094c1288d088107020c066802b045a0f2c8e683d2845b020c1168bad142a2efc01582bb0cc612948004a15975a08b43128525106e02446bf88a91162218428e8a1510e52efe81780cd0056189432e84a507952ef628f8136975b2ef419d822d11622eb445488010c0e3ed44304bad915a2eb44584bbd819603245df822d203222a440888ad019602fc0498091068a1fdc5e18bbd0a3a21cc1168525106e218425f8bcd22aa14ac7584bcd8c0e2f347978894979b07cc5e64bc38a3a21cc116901918c622a25dec7c305820a5c1188e1c975b20fc3468860845b020c06692b8810708b48d28bad045a020c450881124ba22542e688ad067622c45f290a6975b08b418582cb2166020c5d780cb0192024c0488351234a1fdc45087c3069e2f0c44a85cd0ba222b44159031115208c45d682eb03aa082c7ec8837177a335a5e1c22d045f0c2c165908c810708b404183172275020e116808300de08ba400c0930122458a117cbaf0fee0c2c16582072166378411382250f86161c14981d504ae22a2116c08300de03340659187045a20441178bc30d36081c40085c505760cec8044bc38106461c117822d10220c3c03780cd0196006c0148bc3057608a40fb92cf17bd2f0e8c388a1045e1f0c116881106621fdc45685cd112a4b3c45483b18afa182412cc2310bdd08be0419187045a2044187806f011a0ab48948dc3044e22b444a82070b9a2282116d1870fba0234048822d045e1a4c1588bc30fed08be1168351045e081c2e28625205d08be04191870f8608b4324809111422f842c992cf045e2f6c454829317ba1fdc11883b104b2196c22583e107d238ba5f0d187045a024c00d80910052225494581f717c222a489088b10c022f963038f1c97c3461c3e1809117ba1fdc1188dd90b5a464a5edd1870f86164c96788a9045e0a4c1088bdb04621a4c3fb4bdb845a1924041809104b2112c1f08e22889700dc2f392910ec61b82117d18711424b3c454857d045a2f943fb82310cbe181c2f7422d86a2020c8c3805f00de033406580bf01260234048808f115a2f6c3e182c1052e200445085cd112a4b3c45486410c12390c7208e211b163314355845f06d608b411780df006e112c1808d5a9003006c014869b040e45e44004bdba30e1a4c3fb8bcd8fba023404883531ed20a4c0ea826897874abc1344bc1811a02441354bb9a03618025dac3e117992ec667a8ce6962b329c6bd816d19e5020e8c3808290db1f9c118886c8a7f08c43f3840d0fc10ec629f85af0b5a37d2041c0830762229c5e092cf012222a445087c3162a1a4c3fb8231176a2f6c3328bc304363ad42d44b1597c2204404183b1114e1f0c5e088a1259e22a406680cb011a024458a8641115a182414b8e21198a30f4129820f1bc92c5604183b1114e1f0c96788a917822f943fb8231162a2ec41068bb8962b0234048821516292f9606683452422197a5f0c0830762229c3e192cf11520244198830f0fee08c461680830762229c3e192cf11520cc43fb82311782228406680cb011a02445f0820f17ca190445686091c42330412a8dde97cb16a475a866497c3020c1d888a70f864b3c45483310fee08c45e080cd01962f6c5efd0a70676191a5edcbc11142020c96788a9019a032c0488641115a182429fc53f1c650ec65e08083259e0334065809107623c2419882bb055a22a445087f70c8222b43e182310c1230d471982130a7f16c46fc43b19782020c9678091011e461c45488a117b60ac43e183b10b4619f419787f7046214fc109821d178514fe06680cb0122023c5da8bfb185e16b461a853f0c8d0ec6041918717822f6c15887c311424b3c45480cd012602441058219176a08c43fb8345242222c46788613076216c46334bdd868a443c4584bdb819602fc046809123da0b025e1cdf10b62388a5e0cf8901052ed661785b118392ece6508caa976302340488bb317822ec41278bb4978309441298c16914f0234048912a8d5737f42d88e4089cf19e463a427b98fe16546444083a30e020c27388950d5622b42e688a10d3609ea355c08309ce024c04888a71afe180445086070d55229e04184e7114e0d448174bbf8d260d3a5decc53081a4b5442448a79152020c27388b1019a032c00d80910052204419882bb22521fdc3e18231114e4a2c0fb8e811142191c3098dde914f204419887f722521f0c1188083112a475492a925b041e3d8c78c8837114e228495385c4962b083c65d44e7868a461c3fb8699019a032c06480bf09ce22841038de10cfa2c545dbcf55060d2c560468091043a086c18582690fba4a2c7b444e7868a023404888950fee173445691211152139c58a8bad912a173445685d11056229c41b8bab893a4a9c32e48a79756) (ReplayFast.packedGroup 6 0x10b4646909b19251f561068c868fa711642338c8f192e3b3c36188f30946416a3e8c2bd0cca03fc11447cf85d63c1c02b81368f97327c89647c9948e04bc4c247c78f3e23f23dfc7bf025204ac49a47bf916a04bc45947bd81d63fa43d847bb86ce42fa3dccbbb17151ede2a090408f6b037c88d47b380a204f23d8c42f0f691ebe5e6826c8f5b3e1c03947a38c3a4982009c013077d1e7e09790228f2f047c0af479381fe48f23c6d2230c46197a3c2c0fd0f03013c040477d87be0f5c62c4779a15a0eb2222c4450a164a022a7c12f174514fe2be87888a1f0694788439f857608a20f9c207044d020e041839f0a1e14fc3c992cf0a9e1df40f987cf0fae1f5445885d30fa615fc3e58dc904621eb20f9c54f0f2614fc04181f311621de443785d3239621aa0f9c79303e61df418d92cf0a7e0e7c3c280828efb153c3c08baf0fce22c492d877d0fbd1e062a7850f073e020c3c687ce8a9f009c00d84ff0a9e04d43c0454f8a9e1e4c29f8083175e1fc42e9922b0fd9153e27f854f0f2e1e061cf8793259e14fc28787c70f011e5e1cf854f06361e4c967853f010607cc3c2c7970ba648ac44c8ce90f751de60f787928a9f049418d8793004e006c0ac8135026e07cc2938f1102ea153c3c280970ef1153e29384ff259e1edc0d1879f24ba153a3cfc1f30f711e4e29f8083019a032c06480bf0f261e7c5d7889d0f5e229c3d885d90f4605643d981250f6e202c18a82cb0d36081c5db47b7834205c23d9c53f0f5e229c3cf8baf113a05641cf830b22391ec642880828f5f0e7c3c680828f3f14fc28780830fae17643e847978f7e1f2a3c9c0830f2622442e9888a8f272124041453f873e020c3c6853e8f1f0c2c783478d9162147c34e808d011e0eec28e84f68efb0e7c5d788b10a3e1f8c3be812b03420c2c67b454f9012200c3fd879d0fbd14fe1cf854f0a7e1e343c9878f0f922ebc3cb91d51012200c3fd8805224e1f7a3cbd1d50f611e3e1cf854f0a7e1e343c98baf0126023c3e4878f0f661ef43db87790fd21eba3c7c79f0f1e1e5a3cfc091011e20bc3f08785106205640d08d7c8f1f023404780970f1e1fac3cf87ef0342056464c478f811a02443c7886d034232a23f5c09701260234893840d0efa068465747978126023c43387eb0f2e22343f4c159034210346c1479d84621e723e4c08d0122447a3c9c083012602448188d7f0c021e4c3038f208f1b14fc2a7850f073e020c013801b012204d43e887810b9e35fc3e9453f8a9e143c1cf802700364b3c29f81350f0114fe29f92cf0a9e0e7c0f9878d175e0e7c049808f0f921ecc3de87790f5e10340ac8d8303461ee629187b88f932ebc1cf8093011a1f24418809710021df43f7840d195e068c29187e890030e7c046808f02b208c464c879f0346148c40048318fc208c441947c9975e0244047879d0fc21e140ac8d7d0346148c418479d81260234048808f012e32f464e840d02b21fba3c6cbaf011a02443c7882f0f6e025c4368ca90346148c432453fa59e153c287839f004e006c09b8781175e07cc29f87b710da1f2a29fc39f0a1e153c00d8027026e1e045d7839f011a023c3e5878d0f3a14fc42088330fde1ef4095809702b231ea29fcbaf0a7e10343d947818f9e1f243ea840d0f19153e046801b004e149c09b8525073e020c34e808f09ee0eee1dd8cec8a1f1e0416e839f004e006c287851f026a1e342a785270f39153e094854e9003020c048887f259e35fc43b85cf10f91e7604180910f1e1e14206879f259e1e723c6c093011a023c67d878d1b0605bc651479d8f2e35fc2e7879c8f27020c45285cf112d143e28780828f1b024c046808f19f633ba3c0c0830f02143e16e877b0a1d1e0604188010bbe174c41a851f259e20ec28781290f3e1e043ce8b650a461e343c287931f5d20ee40b878e906b020c40085d90f2e205e094850e9003252c2a7c50f01050e7e5e1839f01063aac42c439f90022f0c41a87c70a9e066c0418093011a17642ef85d3102e1e5c40e88ad10760e7c229847f0936157c43b48ad8882020a40bc8ad1042205c2bf85a107020e9c3c38812915b032405f88ad093606ba3e3c0830fae17642ef85d30fa21f1c5b287d2906b2f0c400854f0106024c046802700362f6c41a87d70f9e1f242ec85d30fa21f4c967857f0faa372420687ad026a148c04b877b191920d606480bf106a06b2453c08310de1764433483597b620d445388010a461dea4a5c1290f45229e00d8027100204d42a7830f06be023464380931a3e024468a92cf1a2e229c12887bd0f6e10344a548358036009c40081351786153c049808d011e2f743d1886f106a04a41878ceb1a3e321c0ac8501086222746928d21066a3ae25eec54f0336020c2ec879710ce04a41708f110586375c3f54bdb819202fc0d74bc3819202fc5e181ae979b006c0148bac9787032405f81ad0576006c4008bc3005244a40fb80bf1fbe0204187822897872f0c19d82bb259e0334065802b1fbe197c90b86469787032405f81ac9003032405f880103592efe25e8948913b020c3f585d90fe121262e785d91139200692d80c9017e009c00d91b5035d153e06480bf0a3a06ba041c0c9017e020c8c388870a9e21cc8dc81af0f52147c42488b103462002458c51f004e006c09b4801825633fa2a7c4ff230e)) (q (ReplayFast.packedGroup 6 0x21c0c88c7a817b062c63e827b191e222c3b787d5190205e40cc80bd192609d42ab88ad00f21b7438583530351222e07580ef11611fee0088c7c8edf16ac14e8c8b0ede2ea43fd881b87ea32423fdc29d1916035c1e8476f915a24d4445429d853a065463c472787ae405a14ec29d09ca0f0e0cc8c92853b09ec647818b18fa03bc22c87d51902018c0bc819118f6021c393829d1ec23d7441783c2853b1f546408275190a09ec647818b18fa1164077876f05391c9e3ea8809190109ee13d8c850a9a0a763fd8ba884f715345d4827b07fa324213dc0d7018609ec25a852524ed09ee2a68ba9002231f407687d5190209d464a806302f2030c32487e118fe0a740dd8eb5010209ec2d4802110362394453872b0e4e1c5c3b381fb116a16ac75b8c8a914f31f407687d5190209d40d0829e8dab0f44645429d8c9215345d48eb5192a09ec3ea8c8118fe06ec2a68ba9002231f40768275192a030c644829d008e0f646418c8b0102007c0108eb70b5607ec38a86d503ba09341a18ef68a9b32542a680e7114d1f9e32d84b48a9b1f9c64583e1115a153449acf3700f11f9e3f388ad8316065463e815318f11f9e06b8c91115a3cec3f348fda216092a45ac0bb0faa32042d881fe8fab229c44b87d502a620d2459c0ed01d222c663e8011175115360bc81950322066463c90cf0a9a324a446d07519151f563ea8c7f111a07f45d4803b01d201c4456c6d70dee222e0c58195032231f44458c78914f062c63e48a588ce11742318c8b191e323444ec3f11dad226627283c2912f07f45d4488d90ee3212445cf8b18f521de1088c868fcf41d4644446980da020c06d90d304e20a341418c831902321404481c310ee07ec07491730e3a11a439883e9201e323c2f587e7191914d613e845508f211b4239861b1926323c64683e901d614cc29a848c90fb03ac7c648338b7a200e23d83d28ec70f842d88c768e5304047dc45e388ae0da420845e199120d9c2f14011802207f610a8c8680231784008887d19150046648883319263b2464485e11902325404180fb00ce16c41ec836708ca0f043a18f5d1e621d4c3898c830516004463c81891f7248dc23b8c8f191a1fec64280f10ca21ec2008cc81192a16c46488ec919120f641b38833192611941e087431e621d0476e81fd00223fd214ec1c304f2322463f827b008e093c14e872903b917862f08ec9192117866488c97111a322464a8c810b5e200c63f827b111645bc1ea83e30e3a323c3b185730bc2224634e84fa9007325407d804d21de3b4c1fa8c8f1006322a446cc950c9a2002445cc7f04f649b243fc3d507ce0f341b68c8890fb32441fa8ee1004233f243bc0830b6216bc6458fdd192d21be3278eac90db046c901486b9e6a01d2433c45b1d7d21960cc8fee90b3019c07e80da90a302bc05c845908ae116c22e8c8b191a324c64b809324de48bc00a8c84909309d413c8c851f3e320a420c4710d86159c2a8483b86e6432241acc8705f631e2419c0fb1f7920c608c814c905f0f7464a480b878220262d88c948bcb11942f28c92900b03ac03a480399223b246448367192e00243258c850432178a400cc850ff7087464347f181e2194424647ef87be0f5c5d48c911d92322214ec24f0539178e2d68c8904f60f6485f8fcf0bc51fb68b88c8a8fd70bd464347e98112474a3f1cee903fd1f7e078827d07be340a30cc43f1dd9185e0418c948bcb117c22c8c8d191e024c7d54469815616bc389871d0e6211a42f485eb191a1f7c57744698c9a16bc13a900f0c2e11a40ff871d0ec63c3c2f242478c9a16bc13a87e30112021c0068c8318f63bac0fd832b0512093438e82470e6217a430c47e384ea018c79686f31e4e06e40e1875d049a320c30c90bb1dee17a4193895c8fbf05e405c87df08fe1f9c86e8c7d02f605fc3f147e788e601b432685af04ea434c64181c30e263bac38e8f3f049e1cc436b8c7f0c3217a45b4843f191241a45d487e18436321a3efc0b9191e002464587df0fc11f8e649851718f51f861ba84730c9a2bcc215842d0bd2122c807875d0ea91f7e3ef8c7b0306142c64947df8a2e1f5e6498769830a31e439ac2f7190d18ee64785ab04ea1114041806f052602f422c845d08b6322c64b8c9300da00540838ece888b000c0069048802b16ac0c6847900da16f46408c9504ea020c00a906b01b6323c07d8ba907d214cc64684451dad14ce04584570179111607d84790d863d0c2228406802b32542de8c8104ea16ac145863b0c6618a4641808903861c4c796871d0eae00547618c8f091f115c0cfced7191900560c6847907aa15442aa856b191e194422b848f191a10b45b4400f8d661542004c7d71ad616b41ee82770c9e03c422c806500120f043a18f5d0e6a1d743a985e30bca358430d848d210600547b040098c9e09dc07885ad07ba1164032800f00120f0c3a18f5d0e6a1d743a98f610bca186c24680158a6a3c3a004c00f0c9e09dc07885ad07ba116403280090ea61da47b0848d0c3614cc8cc4009802a0024007864f04ee03c43eb829d049a16b41ee845900ca1b6c38b807503f62ea4640820f18fe093c64184b70bd2358439887650dea1d3c246819f0a66156a3ebc5ad07ba09dc32780f108b21cac393872f1eba1d943ab90bf0786358430d8fa5091a0d941b585310bd2) (ReplayFast.packedGroup 6 0x7fc64b828b06b507fe0078c8b016616cc0ff46f1856631ec0078c8b09fe145c3ba8c8c8b8f11f43618f428b7f11d496442b78046009c05e80dd1116036c2378c8e848b16fc640828d0e6a31e40c2800f191613941598c7b0242047c0598109048a3d94044808b1906323419582870bf60a761818680848b003c64582b7192e091414e45bf8b8e32140078c8b0de2325c2d985bf001e322c39a8c79021209fc64186fd1fe916fe14e85be8de3171c642873518f206140078c8b09ca02cc0848285056e3d942dcc2b318f600bc01680890116320c2dc8c8c8bcb17e494744c98b6613222e3c8b30b7f1cd463c8185001e322c27280b3101213222dcc4770bf2092c0ae842a899341e493483c48567003c645873518f20184059808703021fac64084c9190a16e445985ab0b7e324c27284650dea1d1415945bf804e132401185b90fd61cd40ab9227001e322c2df845f191a1f4c2e345bf810e1fac640873518f206042648c85116616e42d580b30d9d13262648c970e6a31e40c08087001e322c05981090046009c05e8285056e16fc06d8859020204145d48c7d191e054c22c86f08b7f132464b873518f20604043800f19160184059845508ee11f423886f5191a324c647874506d6139441783be8b7332142dc87eb1902003c645873518f2008c01380bd0de6115422c85e50b7e036a379cc851166132464b873518f20604043800f191602cc08480bd1eca13946498c91200a210433245bfa1ba2ea43b68c7c8b7316e4264c5bf190a22cc26445bf850616fa264c00f1916119c39a8c79030202cc04387eb099232022dfc00f1916119c3f58c810b661cd463c8181010e02cc367829d801e322c39a8c790212008c01380bd01ba222c06d8c8f08de11ac649877319190a0636191c883fb07f4640415b807a222c3de848b191a10b457141498656320a007c73518f20184059802f001e115423c847308da11ec6498c8d191e325c0c2808b11161bd43ab8c9102920f3c1ea83ed1912325432587b08293003c23c8c930e6a31e422a818508da323c4458109016611cc646808b1eca018437a87570de61d7423d8c97018e00742d583c901022ea464a83e90c961234298861a801f00bc1e5800f1dba1b7440d8ba902b632040a48c8519220fb42df8c88829302f43828281053a05220adc81b1752003c76e86dd0dfe3cc41ea80b30e0e056c64280af0e09056e1ea80b302b601d2383c7f902b7001c0fc400f87aa1cd463c802f017a1c1c05580b9030a05f40c08c9318fa31ec008811f02422ea40ad8c8107a6003c2db90dd082b105464b400f8e0a3214059802f017a0f4c2d585b703fe325c38e864f0eae1cc4246861b0aaa003a383c3d50e6a31e40598109005e008c0a1881b07a62ea42d58c9102a60fc463e8c87191e222c428870705ea3202383c4450d9d1c1614187048dfb1bf438947058e6a31e405981090046009c05e80db0ee2216406e8101191e2ea463e815302fa050c3788edd00061b7403983e91929056e39a8c79005e06140be8181192631f463d905d023e056a381c877190105260a48c968df7040463e81530e35056e0ad83d28b7f41a464a45b98522325a264c5b30d9d11a605e841588d23252209cc8d0b5649ba1adcfa119050ade0118027017a037444580db08e2323a159ca610789097e2d78c94848b16b464a415b8b7216fc34040b38fd602ca0a4c02f106502d60a48edf21fd02ce0568271021200bc00e8023004e00b405e8c8104fa09d413c8c97190a320c38a8c8f0166351406d885918fa2ea405a831b1dfe0cac63d825f048a301c15b8c7f2186190c320803b19261afc2ab82b3023a132463c842b02a632347c0870302b50ace2d580bb015a1a042db8c8b192a0f7c8378d73191a10b4479425f990202cc13e8c9704be2194649425f990209e4641827d192e17e464685e9016a0cac63d831b0166008c38a8c8f01760424280815b0e0e1d3420a841306d643846459075192102d66408275190a02f40138271016621645d480231a8a31f406d8715191e09e4641827d192e02ec056802f005a092c77b82b3212a0b5c361854d0c5e324c08e880318f2492c64540b38046320438a8c8f04f2320c13a8c8504fa325c0568271021200b405e847d192602cc05a8f33069e092c16b8c7d06a20d6c2fb8557240a0c1437d8c78816b09f464b8477191a11ec645836b08fa324c0118715191e09e464180bb02120c6c1958c7b02b61c147ae882f101502ce13e8c9708ee323423d8c8b06d611f464980230e2a323c13c8c8304ea321405d80b7016a02cc1388109005a1acc31a82450496097c18d832b18fe31ec0dd850102b61c1438386cd0ebe00ec29e8ba90aae1fea38ac27d192e02f423888488a9b1afc2fb86808a6b1b1433a85fc88c705fc43343c38b5e09f40fd871d0eae1cc429a429d88ba119c2318c8f191632340498770833f09d40088c7d01da11ec0be806307ea067c2d583cd076e40341b2836d191a324c644910521c21ccc3bb8c94833f09d407681bb03f61c54798870f053a324c22d8b490116067a14ec47b1dae33541e58c8d19120d948c58c9484f70a147b540bd8a9a2ea405e83d5053a1dbc64540bd84f6323c05e845b078502f664880bd17520a7464583f50edf035c061876e8fab0fd43b7c3cb02f3008404040bd817a))) (q (q (ReplayFast.packedGroup 6 0x7ee02d836d006606e40fd85ab1fd502ce002873518f205f463e90dd030a324c0088ba907ca02cc64441c3800a1cd463c817d18fa43740c28c9301ba00445d48d6d00f232243f78c8b0167335464840b1802a321439a8c79000a037406380111752017c3b38f611e8a240436b8717000e01e40fd83d5077a16ac36a40af8e6a31e400280dd00222ea4058871a802b1cd463c800501ba00445d48101238631f2004c5690b7d00160048c8b000a005423c87d6802b002464580111752001439a8c79002a02f40c08c7b011e01b40c28c931d9e1052002c0af191e00540048c8b03860014640827500222ea445980b3191200f41f28f8d088a022c20940b3851a320c04880150012322c03681c3000a320413a8011175222cc02f80bd06da02cc7b0808b191a11cc06d828b192e091c2d5844507aa3b5a123c0051902097c3cd40b38012322c12383cb048e00246458473191a022c1e785ab01650a3600a81c3000a32044598718848f00445d481c3000a32041ea8360828300f41f28804815f02bc0048c8b00da11b405e8c9501063f4a059c01503860014640827511661b3a057cc970012322c2368015002211a45d4401599221cd463c84550012322c03681c300222ea405e88a5192e0054649845b08c2323c64683f11e9e0edc05986291f7e31f200ac8a5192e1cd463c80b90012322c0e188b3002233546448141191e0fc4057801521e905060088ba90172002464581c3000a320422b83e5191a0d6c9374009801e02f40a080b9029a00220a0c0111752070c4598005190209d44048247192900d600780bd02820aca004c009191e070c0028c8104ea00445d488b318f200d42d5828d192e3254123873f08ca323464980af0012323c2858ecc851b00d42d580111752070c0028c8118f200246478275116602f46818467099201743f484e51906324c23790d2806b070c0028c8104ea22cc01a8c970b66119c3cd86ce806b31e40048c8f03860014640827500222ea414980bd192a11c42d883e10f3631cc39f8f57191a324c057856b006a320c3898f3f0dae41a46488c8907ee10fc2574035a52e315c2fc8025103e3f6484d400983860014640827500222ea445983df08b220243644005851a01ac05e8005191e3d3c64680350012322a01ac005191e01ac05e846d006900260028c8f00d602f40048c9308de00d630b80da80130014647806b192a070c0088ba9017a020c06d8471192e16b413b87690e7d001603581c3052600445d480bd192a020c1f480db006a322c0048c9708fa11dc6498c8d0b7220d427280b521fe00143a286e103f909fe01e83e50f79070e0e18c8483fb0f7c40241c3992a1c0c0e18083017a16bc2d88c97191607361428fda8387070c0088ba900da322c1f0806b190209fc0e68c7f042e321a0e6d2c7007621aa0e1c1cd192e020c05e81fd1902070c14180da83fb081c38181cd192e00445d480bd04fa070c3758c83051e1c4c79f86d703fa322c233824683fb00445d4887f00222ea403a803d191232441b683ed0799070e13e808300222ea405e80d908aa07f41238c8b0ee211e42398c8f1926323432583e90a660f0c0c181c318f6320c19590f3037631fa123c3e10d9107f6008828e839b020c0088ba9017a09141428c8f01b6222c22a847b08ee322c6468f930e863cc4837803b18fe082c64080110ec62ea20cfc2771ec1004640087e1192a073464b808300ce004464780ff017a067c23680db18fe07f464a88b303763bac12782891905073664a808300ce004464780ff017a067c2368fd2833f004464780ff192a020c03380bd033e3f0c64b419f991600446478c950c9a1f8475a85e0802307f400780bd056609d44598c95002231f40be819f191611641ee926a833f004463e817d192a22cc64883f5091e321c123821b192e067c63f41c588b20f5c7f14035990a1944459847b08e6325c6468035038a073463f8721190500d62398c8d08f2324c23d8c971166003c2dc889707d200d22dcc185106900d602f808b04ee11544378f8d21c200d41b68ed88857194464a436184ea1b6c38b870686b711fc459863b19290ade2c085a68567053463c428f975209fe0738c7d116632144458c8f017a321c1b08f51192109ee0bf9104848b041413d40af98fa2ea40a980af017202ec122806b0e363202122c617017a09141428fac848b31f45d48c850eda07fe3f58c8081670a3c3b68c80801f00bc0078c8b056631ec08f812101661154233846508be116464b8c93191a323c28b842b0bea1a0435e86cb0ace3242059c7eb19020914649800f191602f464880b3111622cc15b8c8f190a03642b3828504fe152c64b8c830b661c4c8e286f08167003c645873518f232443f58c81048a324c1598c7b0046009c059817d18fa00442b485c71752325c0ff906b191e1f7c64290fb06be45820ffc569018a03647a1833d1b2d02ce0078c8b0fd632040ff835b192e16e440480b30fd61b3c640435b83fe1fac640800f191602cc2d986cf001e322c3f58c810b66181c1228c93056631ec0178023004e02f4044808b0f36320c64684750a2e10ac06d91c90bf6273a0ffc7eb1902091464982b318f6003c645802f017a03640ff80890116320c646828b0a2e10ac64b85530bf616cc4e7879a83ff1fac640873518f201840598f610e2e) (ReplayFast.packedGroup 6 0xacc3bf4b478c12194a3ffc3a320651ff63ff91870ff91df6120832e865b1a04196928687b71df463683db1d0d20d614488348efb308c3be8c64965310c43b54b2596e208c450c4aef95de2ec256ac525100d270656a8b9113822e8258ac08f1c352bbe58a816f02d2326a571c09700092ad61b683ef018e0f2a553c51308ea0dea13dc55704f5193e0648baf069d186e22e82770c9e186a05ac4e501691ba622b843109121ba404c443d871a10f2530c1630245281e731864f1c6d273e22e864f0919169e86b8c3f0b4d11462289072936b052423b908a934f12ac33049a3877a2eca4cfc0750fde00e4002494b847e09aa49ac47724b124063939071008123f60438fb084f7115c077827b1fad23c606f8d02896b030c06b84b4918f14bc2968aa6917f10bc2f648b58cea17fa459c97512ee38ec4b7471f84a21c7a458c25f025e231a116c22d000922b65cf8ba70b9a2e6238cc03901ce0554038443b811209cc7b043998e361c620fac1f508760e62453c23f1821229633c867d0b85226606380d70359225e23b8f1a911b1a2c592488b9e222442287c1290a1d1c36363870d03b91f1e0f582b10b5219943f4826e83eb07d42d0479f8f3e1f1c09489aa90ff00bc010813c83eb42440fa85a890f310ec8764877801e398243ac1df03d200ca437cef3187d091e12388f1025e22fa435c86b025604a44d4486b91f604bc46441fd83fa24c2433ca0723bd214616290bc9093366c5c2484182d20d5241ac6790cfe23f2419d21316d91cfe081873e905f09d4865481b83322102405c46511311df61ee877c9013038c93e480581d201e2263c67b098d200622f8bf48faf0fc43eb45e3885e178a38ac1050e291c9e22c8726806b041401a47fb8d86376a3fcc0df24f11fbe01b92908fdb0a0c79947eb8d663862342c69d0d091e4e1fe879282cf063c0b347e981f24afa3f3c2d72409131e26392248fc346148d747df803a35c2342c685168d1f5e23686f08fa72a6c55a853115511ef607a80a283f7145c0fd47bb80ae3c123cdc51f027105160c081448eeb0f643dd47738cee3182313c4970c4e0f24738476f8cea19f4215476d852a183c32a4769874e37b23b1c2bf12351bd692386f506b51d7e2a290408ebb101c7f584048e871d0c74a474d82b214123a1ceab13691cfe23880b88e6b17442bc8e0e8e63378c8a647218256456a38ec2ad16cd1c6e38d8b9d0c262e8238dc60b0c1a2e6a38ccb9f174e18245d2471588e21f9a383c09704b91c1631790668e071a6495283068dff008480046fd8b0e162c12546fb89ee129427c46f588e2425c08180b883f318340fc46f3a5561992378c5731f351bae185813885c70b1417146d59b3a35540a98c1e8d9f15e489b46cb82d2156a364c4850cb118ee22c848a8c5b461c4ac46238bb6176456f461785720d8a2fdc69b201117d633e82d705aa43b22f0c3a10b51171e1bb83ca8b7f007c01681368b73031481545b38b6604ac09788c28b6723d409489a28a6711ac21144c988c243620d9c0bf019206ca24fc23f25a22ca2247c11302c111a60288d4a88cf044c0c38160888b0144051430d861a3c1a215c377079d1056301826d08ee4572209d213170d003e0078c25082617742eb8b88882730945ca8593184a476a1e1c23f04d90d86242865285530aa4316435da4761614848839920490d6e15a866485e7188c80a42b383420d52157c2af04450a3e0f3903c851b00bc010813484bf04ac09489a6848f04ac094899e83ff024c23a90f883fb04a44f241fb8326127a0fcc5cd0ca5070e13c87e8833f35646d9415b833215420a4c23f0c0502f620d86028177484c35a40b9852243f2059c139181102c6076819e815f012c81d4035850a196c160401581de40da008c52115dd003e43a8d4f10f22b6a006c055197d001e31e864508ee180a002c00d0e06321c0038c950e6a31e40088ba9001e31f40a9800501ba005463f8f810dae3cfc05d80c705f20bcc96387630b561fb200ac00704ea085c642400f800a0404006cc85000e09d40ff4007800e02e439a8c79000a03740088ba90fd6320437d80070fd63204006847f000a03040088851020d003639a8c79000a00445d48c8f21ba041463e876d1909001e0ff800718fe06ec7f2800718fe00445d4803b0e6a31e400280dd018e01c4648815318fa43740a081fd111a3222003c73518f2001406080111752003c00a815318fa437400686d702823224003871d0e2e3cc43a280350112022c64192bb191900d60088ba9000a1cd463c815318fa43740a08c891922037402f8f61169200d46498cd519160f7c7fb81fc800f001439a8c7900222ea400a815318fa437400686d70282322402d81f900222ea40a08c89000a030405f800f0372001c01981fd06da322a006c01117521cd463c800501ba017c0078f3f001a1d9c0c08fa118f64404641400d801a07e200ac73518f2001406e80111752017c00a80b10dae02bc63e817d0ece021c0ba40b1800a03740088ba900e2070c00180b0815f0d746434015802a321439a8c79000a03140088ba9017a02bc0588181030a05f463d8c9318fa43740e186d70dc23cfc3ab80b319161f7c64b86c3069e3e840a440b3800a1cd463c817d18fa43740c28c93030231ec06380c1017e00445d4800f016607ec644842b02b5)) (q (ReplayFast.packedGroup 6 0xc360b8830d06221e2c0b8830d06220e3421b8ab319f22aba21bc171061a0c441c68437138210341dfc3bf1e5d10de1c6914f0d522b5a1dfc64b086d0c465628aab097a0564253430d93fe27ec5008a030bb245b20b8c4e9077e133428a830d077e1a442a88171062228ba0b8c551077e05c428a455189d20efc2668551071a19648c185518bf60efa28ac4e9077e13342a889f0899b1a4494d858709990efe2748515077d17ce5c68a9a8a2b18bc2c386970d8a13360cc8515219a1a0224dc52b00d10efe00784cd001e0efc007849b0c3217ca354d1370cce1a822f9c38d233a2b3a274c4e90d821c142f986a9061a27c2354c4e90be61b0433d85510bfa180c31a80910efe05c43548a2e8eff1dfc30c877f0f17460c5584619871a460c30c477f8bf617ca2a8c9fb0aa227ca2f9c5f30b822bcc38245f3801e133400785f3077d1b0633b837b154e40d22f9c4e9097217cc24d430d94f229f425e8a7f150215e45428d2f03aa0c344c382c50ce61a3c53d430d862e45ac1784171951623740ac81a102e20494094830d131113a68c384e88aa30e342a88a008bf717ec55546a980320c6491682b906c648d429444e989d21a5c2c3862f0e0a1a04579903889d3003c266800f077e003c1d6849b071a364c27486598c322ac2274c15909d1186647b8aac8bf712f48bf8991224a23922a8c8f713f913a61c68ef513e9133654391531501127653f8d6f1501126e5648ac7138e2b0a1dfca9722a62a421d0c38d11ed0b6e054914700a60ada160ca97238e2b2213ec1a70d0106d616d82cd0269069e00c8fc081a718bc73a40d180324742060c58d24cd01ae8ab89fc80d318bc8aa40678656058a02ecf91105d00962728900804721b40a64019a30e0e8401280230032017409a82c1099a0d7c8c7405d804a0c541d082bb01a6034492a81a720c6191403383bf00ba39a2033c3a1004a0aec45588af1c76227a02ec025062a0e8492a835f20c6069c1df801901820e8401282ad01420aec0da806700d201746af8cd104fa312a034c06b00d2019c36a427d84fa23c2202c36707210efe0f78025057610141df884b080b173c2ec889a877f009415d81ef111d0e8603580670582089a189c30f044d0b061878024836b1e943d087ab16aa1e620d3c33b004904ee0ea8868819f11641df406d89fe108a012c06d0efe0094067884d09e21334036877f004a033c42684f1027620e4422413b80da1dfc01280cf109a13c4095813b1e16217209dc12b2125033e012813b0aaa1f1418b84f680db1dfc012813b0616218a012c02500ba01b403381a705821a5c8bd80cf036a1014411881510321a2453441b5819e01b403581a7004a0b0434b85c50c0e11fc0da8eab0d82194a0daceab10ad033e036806b034e009416086971aa645ec8ac85c510ba0e843fd91590f4a033c060806900ce35dc1898c6f036a36921d0d1590f4a1ff406780c1062635444264313a2b2019c036805d1052101424d852323d50b06035806d0b8a034c06885fa83f307bc43441a7804a07e40d388a3230e0c4a0d3c7fd0f3206848ac81a700ba207c033806d080a15c48ac806d00ce017440f840311361e640348023003237445ea87cd11120e8c09b41a780ce01b402e881f080a100c44d87990ffa034c06780c1109a06d425981a7074237443e68888804b07e402e87fd00da019c0129185103e1e64202855108fe3e9c426402583f204ec02e806d00ce0b04012882d11461eac20184050aa23e14427865b0c3213a2012c0250aa21272012c025093b42644d24025909a07e4069806d00d6019c0128405093a0c4c42785c5084a181c32d84e90f4a39dc3c544e9819e03040da884d03f201743fe81a700da019c6ab8c0f1b8a372c6d6845f18e50c4e84c889e858301747e2881f0aa20c5c3e241f983f20c4c09d41f989d2128402e87fd01a20304034806710521e9444981f90d52069c426855105821f0461c41f980ce01b402e8829080a11fc2d5806b0cb2088c0ea81e70fb207e445585510f8907e60fc8f69115e0d143fa465985260ac445587cd0cb11aa6449857900ce1ff403586a90be2088a354c89300ce01b402e882908060e040ea859a89d31284036806716ce100c1d184e910ba21141c08ef489d32d9c274806700da101420183a10182034c8e784b289d32d9c250855109d2033c06081b5109a1ff4036806b0f4a069c5b244e989d21aa25b3c4a1230e26925b2cda31b8a16c46e8484f80da01ac5f1484b8ba622223e6c5d90b9a227a360c5d922f6213a055c0ab00e51546036806723b104ee09d90b1099b1e94755878a827742c4036806900ce008c00c85510d82133409d9181181246ac2b487cd0fb221740968cdf1a3a139469247cd88821f32360c84b0d8220e675588388d83212c36085510efe218c0348067230204945b287cd9d561f325b2c06b00460b841618702909715443bf90b1108a212c431c4eb0f89212e3fe806900ce35641aa46c18efe42c406780c100d2019c360884510c606b40cf46c18efe01a403386c11096067c431c4eb10c5212e06780c10a4606d2360d099109515468588b6510ba42c42a88b65108a3c1c0928f0a8aa3033c06081ad0efe42c43fe80d3019e01a4033819f1abe13ac42681a71a9a2d9442e84e51aca45f4360855096cb42048be477f8ffa) (ReplayFast.packedGroup 6 0xc2c14789611e562c940d889150342369a44fc89f0a07140c19d9099172d140e2ef8503061e081c34d887901060f1c19d88af11a228644e288e3858a48c448a48d191a2289450f860b1cee2832468c8d121322752468cee7025242644924639879218e419948af8596496c3cc88a382220c1a44dc33901b521e634e8879001e081c34d85870b86181c44d88a30bbe188c73b8a9e91471a6c2c382070b86181c94f8b971cee2cf244dcab70bbe2dca43cc879114621ec444889f0d36161c44d82070b86181c5a08e77141a22ae4d882c52462240a44dc0831135228e43c8b768f331e6492a489f9d563c04525489ba4aa496c34d8587078e47c43cc4879867621e2449c87b1113174c447487990f2222494f887b0ba6298c5c98968911322242e9929f111f3aac59c4889851e28844e882c52462248243dceab167921e65b985d3253e2dba30bc1ab0c2d21d6089813690db281c72d486788420522319c4210bf914be3e9852f0a6e2a72311c06b1596188c56e46318c6218cc06d484f8c62457c239906680d7461c035484b834a456a186c61f061915460ec859880d70cec0354509881a12fc0ac850880d7212c03588d11e02238a24ec40d1d4501ae425849d157e28f40d0806b154a2aec28f8ab2893b1274159881713011276427884b093a0acc51a81a30aa2156a427c84b036228dc0d0830b09f636ca186c30d0181213642b8ada893b0cec4269159109e21348ac884b10ea212c4368ac7093a218c55b484d80d6219c51b884d09da28c44688a350346156c296851f1465219e035886709da3c0415988e290cf219c425886d10eb3c0455e486d94ca2172433c51500d613b455b8f0311c9218e0d28d750ca20d6242ecf01157d215e7558aa2909f28dc426ca3b14ca28f2425c52300d52116422884b086210bc663484b9c9210d46644845999639642198e4a907709cc6f848398a5a44e2417c225105e08823c2c2250f0a0882417c0fd0101126e24d8a02816b061408580b48fb30ae43ec482d81ee029a00cc01916291eee00c87ba9053006443a41f5803207d2411c01910f11cfe00c873e8de7006437946f580321bd240fc0191d1917d600c85f483ff00640ff479580321e52179c01905e5206600c8f4e801b00640064815803220ea409c01924a5091600c82448173006405c47fd8032482a3fac01921211f6600c8fa88f9b006491647c580323d323e0c01910f50d7600c835c85a3006416847ab803247823d2c0191e95124600c84908f43006477d4799803246da3c5c0191dfd1dfe00c8fc68d83006487d46a98032434a348c01921c519a600c8d448cb3006483b4655803241aa317c0191d9d186600c901c8bf7006476840db8032036a24ac019092900ce00c80328be7006475345358c3e422c11f867d0cea40c419781fb0d8901ae1a2806a899b3aac4c544a791ce10de75588de825704bc09588ba82e306948d1406ba30e01ac2908171152e3aac544432398b6278c05341718a2a0c8c26886690d4605c2191c2c1071a3aac53d4171950e2e34552406ba30e0cec0b8832300d628bc54b8a8f0a4a2a340d2855b0a5635bc8ab8a9080d71334035832302e2129c21b8ab314662aa40d2855b0a5635bc8ab8aac886f12f429a8a3d157e05646ba878708fe0e04284843720fd14d629a815921ce154629591571ade28e229ac4bd0f0e0e046b7853508fe1d346ba852b22ae2ae229ac1590e9a1424295840922ae114c5898ab8894f2aac55b8159094e439a274c61f209501ae19189fb140627ac03584cd8a4a05c2035c9f9034a156c2958d6f00d5129e2968a9e8647461c191449b93f61764500432386760c8c54a8a8f152e1764350868915110c8e19184e9155510de04a840908a50c8e24d8437097a145425389c1001e13342bd832315b6081c29a8947052e08c412b85ef03aa16540ec860709aa2664452812506160bba29ac4bd051e219c7b4859520a21352191c5d92362219c14789450462056419144a7886e126c28a86a515b62b5c8a181d5094d145656485039d562a7a24ec6a51591126e24d89fa886f10dc24e84e995622994559449d893a4a7c00744cd9476176451e449d886e126c26686a515a218bc24e44cd893642dc0ea8d6f15b6129e51e84a7093b1a6425e849d0d89129e30390c50caa251c149826f012a0a3c0ac908f1331126e5008a65140510de555843715861c1420484bd0936140a21bcac921d6454a186c28903a21b047fd4171a30e05c2060d03101821f920b8c171061a29e453e84bd13e210dc8ab849d8a561d3221bc49d150d0c361868aab0be62a2a186c171061a460c4098a971ade1f8454843bf8c0e3cba18ec40d1e5d0c5e00c861f0cba2034890901d0a690c361868171151e2b2425e8317158a10342538eb10a56455c56186870afa0c7466b43178c3e2074406865d0623006434c901d0d890c364fd89f7230627ca0b8c30d02e229f453c84bd227a236c18b9125130d05c6186831102e22a2c8e0913d062e135c470812d131905c6188830d02e2460c2068f2f0c0e13347424171862205c4549895b0f0d0c460b883bf06222a3a1dfc9ff13f627cc4fb8a01081a0e341df916c861b0c345438a8514fe1764350868914f50c360b8830d15162a4c547840d086e2a4434b8f2f0c0e1b14266c52b1d422a2221bc3a51529))))) (q (q (q (q (ReplayFast.packedGroup 6 0x177c18f80a10bea133217dc31f045e0c7c050812d0f0a279c4ec910f0e8504b618f82dd088221a40ea839b063e110443481f10b0240cc21b814b01061a6c1038e6f109e45e483a83eb06da1cc48f287fd1a8e1f9c17d811d061e085c0968bd52132066c1aa8a48825b04b469f86511a31110621b814b0ba61104050831f0f0b1a6c2bf82070bea45e48f2877f86da168221bc14b086e1dfc469428b851643c23bfc31f0b023724819869b040e45e41b687310fce0c3c84c88b921be236221bc14b11a6028418f84370beb081c2fa44378bbe10da0a5c0a1029511062209099163d1cc604191cb0c4f16140f880328beb15fc34d91790b860f24944439b8d4642643bf414b96a21a8a050c31f01420e6c7ef84a5010617d47bc88d3057a0d7434d91cb0c4e081c10b814b01b50e6e1cd85230141052e0a5830687370c7c1cd88d28937429c468866487371a6c8a6857f040e1cc41cd8d2c8143126c050831f1e52234a24dc49b11a512e60cf88ff19ba31bc6bb8dc71b31126e050831f010617d48a691cb070207540f790430972134424d477f8cd61a1c16f89dc8943188478d449ba1323a944d542fb87de083c8bc40a18412028424d9099111e0bec2508ad285df1614041830b059607bc75985a305de160c2639238894706840d289168937020c18782bb214e19948a484711f361e8217dc5d716fa2bdc0d290f6842b426c19240b59b9a09aa050c209063e224429383a911c606c405a830b0dd61fd410a8bd51a620bec24d822303d6199425180a089370af415880a181420eea10ac21b0102085410e85a910d247d424d40b584120c7c2c283a90efe224429388e3036202d469881110f0a07bc3fa88d522d20eea3c2c31f0b520d3e1808784816b0c7c2c283a90efe0b5c10488910a4e238c0d880b503de07ac09c87f5181245a48778219041e03140618773069e048c1958d2319861efa3fac7f50bae23d44618e8312091fd645d88df1d0623723bfc0830fe902d618f91f9063e168c2d48785040a19f433d820923c61dfc43488910a4e238c0d88139024625f40ae85491a460c942d988c50bae443c05a48e38752020c18782bb0cca128c04092ad0672232a46acc471a4605546d947f580661fd41cd85a08eff020c2d4839b0efd1cfe923873f06b5232e251849301b5223e53685d7147d082618f80830d3645348e5857f00b6223c8c68d2d0412227a447c31f0e620c7c1f9d14d0afe0e6c8f2431f87e60c7c250888e8bbb2c0473e89b2863f177447883f311c60c7c34c87b7094a0d34041881f0cc61f0403f8e7b1126232c46a8903020e066c1aa49079df247c246ac5cf11aa29348a085231485240e8a39191014e02a420091a70042200a480d1472322101a2eec8e307e601ac2ee85d7111d23c647884a107e6223a478c5cf07e623c47558b3091e323c478085cf11960fcc46a81a3149a156c296851f14ad23c62e788cb07e61a740d8890109ee23c4481830b034a36ca481ceab1365240646a8a4322822932478c5cf1d5639f458048e588de1972471c3f311a71a1435148cb863e232c15d866501060c3c15d88d18e7e0d8a465d0a7063d07460e886008deb1bd418348af81864282455c34d0696222244fc5f30ff9222624b84a901b51bf614486fc90f70d2c06d479586820d0c06d40b58272253c6da8daf1a9a36c405a8cf68deb0b2c17b814d02220bb22e2c5630cb9131e09984c68b1317142e184792481126e3318eb504450fce18f85890dea22241f9849b21321e5224dc2070d3621ea1f9c889063e162437a849b07e6148c84c88cb137645044d5489385623f7a444d099063e162437a849b0a463aac485844116091bd6103869b01060c3c15d86f51d0207cc02688931112479c8ea81f69127013418782070d360f1c457888903ed1626103869b010618948ab834d0696170c2e2858908f20f2c8d380da90f70b2c185887a8f2b266c2ee89d487e7081c34d82cb06161e541f983068937426424d90991d56242c7818b36911300b416a8817060d21ee3ca8307240206547b991dc90c711b42e34857a1323aac4dd43f3832a3dcc1a781f30c5248a41f9833289373aac52a431f8936176442b86a3063e2d4242bc49b0b9e176442b8eab16850a1623e828501b5215e24d85d90bba215c24d85d910c63aac5994863878e081c24d85d90d36020c755890710c6176448381a306aa2942431c30f066222bc5079233136d188e75589b68937126c43d450386ee100a263c1310065126e444849b0676224a24dc69b0bbe020c449849b153e081c1878331078e283445788aa8937224c34d85df0a061a740418207061e0cc44318623093623949198991115e131c4ef8aaa898f131c6ee486386620c3c103869b01060f1c457851d113e218c4de874d12f5218e19888d110c6284a468c2c52462277c487489f93aa24949198a248e9b12fc29b874c91273aac52582b3120521e6103869b05960c2c1838195029a044478348638a6e3c3a40bc33902990abe03f82ae8a07140c4318b730ba62dbc44989c5102e2452431c8630a0621e42508b8890f321e44e8889386161e5243cc8171241218e28185d310c60c2c3ca888e90c7140c19888631306205c46947959db607b414782d301061a6c10383070fbe03443ca90d08a07224c2818879113e286452e88e3138a) (ReplayFast.packedGroup 6 0x7840688799102a140a20cc4190c051a1634286a091b3028425888331159230e5c28b0f15d22dd41d08b7a917734bc491489187f6089a41ac4131cbd1bd637a8976906738ec40ec92b102f2c742698b628ee72bec5ca8b9d0d9e2c9a37ac89122b62bf22dec38d164d137e5b191191639054e6258db702a6359a258cb2716d6134c4984413a426104c419852d16a510767f38bf085e3106480542ed9716443c5cc429d91ba0a741f183e518e10a7663583e71d25086e56d8a87090a2afa068c3150436034446182b901f60d8a068c21b01a2149c8ea82bb0a4620d2068c0d10436137c92d40d1a4aa0bc410d81d503da078420e82270dea496c16582ed0262024c0d380d105390bb6113903305da00ac05f80cd079e149c25883db10390bb692d813101a20bb40d3837f0b7a17f237ac1f3083b0bc437a821b03c207b404982ed083a40cc76b8419057212c41ed806b054e22c4017833121e622ea37ac20b03c207b4178821b24b61bd4098833121e6205c16583070ee619d41d988d906fe0bb246cced711e11cfe39f919a904b497c211482191c6307a40ec81d104a34bc41042f18436148c17848d19e3e25da462c909122214dc49946ef8dde3db2178d25504360bc429391d5057620d67718f9b0cc90bc610d88d911a23c240f788c5001e0bc4638883523c62f9a46cc1f304161bd2468cf0909f520d6035863d1d361336266883485e3147c468806b0a5e152474b42ed85a20bb210dc3150436236417582f10cf219f402585d691b3086c18a821923ce0d8a10dc8f9043647540c588b90cc9086e47c831504523c2410d81ef062a236443b48df8a92237a184c4f51ab9086e10d8587061123e647c9254920721f47c680df1995240648085af0b62395a480ce010b5a383247cc20b03de0aec18a8f090dea13e443b48f5999e37a41298e2691e343d430248e39c020f7c70245ff800e17fa46fc52f1cbd22ee1cf8ebd000e163476c439f8bfe180404981a6843722ec10d839f23aa0c547b182f0873f086c45d8315073d237673c8e7307d2315210dc8bb11ba086c8f3909691bb0c5445d82bb03de07b4113925b0dfe07cc1818ef90bad16f62de90f491b33c2427c48b98ae23f2a39fd1290e7d21964968865124d0c2618488b8908321045a548bb91761a7427c80a1062a3982468ce7918e235741f2928d1d251f4e0178021026d00966618d631cbe33347298e5b004a393237ac33905961a6c37a452f8a5e1f4c4638ac0911f00e401b8004899b304c44743db899a0f6a2f5ce8f1cfe17ac71848c3a1de020409982f087570eac46148c58a4e12b2461cc4b1cba0f7c72a42ed898e0bb245dc31506763c2427c88b10fc122e692d86ff0d3647c2458c2cb0d360ce410386f4912324cc0d18b86911f350c56e47fb9212068c59a41df8ff6077c2ba448189022bea0dbc2eb05da015c0db48659a5e247a42bce571c1a16c4734484f83aa34ba3f0c3990fc121067858b228b2f0e2c2cb866d09a120d65668ad88b131a6410391570c4a1622190c32110823b9a3d7c091011a1ebc13543259daa0c923fac907026d097e458825f11f1121e2438b468fc318f473147cf8b7219623e6c1ef0bc11efe44486648f6f0ef471847a1943a370452e478581e2273a033c19100cd1ce61938834882b10542ff46ff85961f3a151c47d10c900560bf801484df09bc13682a304951a9602c83b48d2313e4730466789f63982327c0cb0c9d130e27b8e60868f0d241a3869081a30c5433f84c5098603421cac0a10d49080e0f582ad0451074e10181d284cb182c669423d84ca42e20e9c23d03a5005e00b8739072919362958fae8bbf0e8c6f641df88e2190a0cac67b0cfa0654091401f803e077c92245dd98b6240205ac0b504cd174e3e69210899b2ed45e98c4f07c6317a1d5d1fb188a0f84728434f81f2373218fc40d0462025c65e414b82522372096c6ff01010286041831f01421a642ee812d0b0240cc8c683ab0f4a1a042c285f2825b177418f812d074637b418f80a10bba04b40a583a31d660d3c0ea833b068a3a942e984cd0d46193434489b6869f0c7c2ee812d04130e8c2d4414b8746020c3f083110b52463440188ab22e904b62ee8523063e04b40f585de825b08242ee831f0cce07541a7814b0259199e2ee85230bbf0c7c8e580a106761a8c3448687149a3c04598434f863e17740a580a10106387c188918d0b0a1e9401985f30c0e199c2d4851f09be0d141a6834f14c11776050831f0bbe4a7c43481ef0bb9177e18f822f0bbd174e1a985d28bbf177c2eec6a30d121a1c2ee439b85521edc1cd80da8e63200c80886c4825b3a9409645df863e15fc89780a1063e39bc303923f0bbe199e0ea83450999177e8e5831e8baf47c409b45d38d463aac3358a4f13da443449f44cd9d4a1d0c35186670d1217bc4bc8231126d11062bf917906da34b2188c0830cba0c4432f42f584520bd41114437857a246a1a7c2f7069d0e6e40f82ef895619920a5c52705dd04b609685d3132504b64cb85d713b1028609680a1063e052c1d190330bea234a17dc1d50b51052e096831f02960e7490b88d28297052c2ef85d3025a0c7c81982fb15422b4c60991bb0a6e147c55642fba29a0c7a096c31f05f621a40f7812d10ad0bee18f822f05f6174c096839b213227721cdc2fb025a)) (q (ReplayFast.packedGroup 6 0xddc3dc8d2f06fd036618590b10f1e40f40ea813106160bac14781f9072a04cc06c8395051e07841d6800705961f4c0db84f9106a137c1078d5d154a277c55944df860e19d477b83b3904a1bfa099c00f0b3a1ee485b88b082630e5418582eb051e0b2c3c781330262001c32781a707661a5434181250a46104c35c86f489971e8c0d08dce87674a8434082010765131e56f8aa518162aca201cb45163a2e3457a43a1967e3c2c58b437f8b7a2bea1bbc59b0cda15e426a8b1c86af23745c842eba2fe1e3c175835705961a6428f828f024a001c28e81b106160e5442584f7045e100c3fa804b0602067a1abc30b227a0e8434c82eb05960d5c2df87d309961a04117859086af0e54175828f09be0e8494e8125000e1a6418582cb1e560d5c0d8813102661c0c1008377098e17cc4ab837306fe160c37784e9060217ac27d8545033e25041078213196d17ae4558401041e40f22a2c1a100d613ec6de8dcb1b8a32c421983d71aea2ba2274c6ef118606844838177012e2bec57a8a0507622be226fc8a90fee1f0c41b879d10e50e8618582cb051e001c1ab81b105d60e5485281ef0806083c89e86ef060230221abc523045e0bac18582cb0d32100c100878f0fa60de2186c3bd0bd50bae165830b227a0c3417581f909d2001c1ca87cd061642cc1ff83a1115a0a5c0d08356861b147c175c30b2166442409285450b7e1f4c18681f9227a0c2c8598007072a134c3e683ff09be34bc0ea82ea8a8b4424092830b072a001c09881330a8a44f43d487f7102221cc0d08f1087ff0ffc49848bb926222ec49545ed8c9617b22afc55f15d22cd45c68b0e922f166c872857917350e8649888ef125623ec1d08922920f2564478c95f1576259a425c84b11ad1f363e68a7487ff06841ff484b916e23bc4258918918729d4533890714d51e8e3d18940915b254c4b78955074225b2348d0df0d220d523e6ca6714d629041d08a468f4729043c3915a8d4b06440b14691834222da2fec30b0a4e1f3434844078d36081c3d144038d321c0c77c92a086f316447a34035806a1f4c35240358432001c4568403080e3f849378379006a17f2456c4f70df637bc8ba87d3100518ce10c88ad080618cc7f048ad89ee1bec4788dee8fcb3f7c27b87d31fc118ce93788c28c333eec1da8813118512e62a484b8873f0e7c04881a70c6600ca2a3c6990a67187c89086c50cba1864406430d8c3e14cc18686610cea48843f244e9a24213a2299c30d0a6622b22a2c699034e1a0495082010be513a627485470a8a245a186c61f061a1b1248bc81f101924565c88af117162e646a48b5e8c272b5c3098ad0921f25741a1848e8f0f205446b44cf899e1e1c5af490b95ae2a1c2068ab2920f29c48df8940906b24cc4bb8a77034220d2269c923162e134c5af4905813e00ca47cc92f1262182c49943b79262437c46b40d9876e036401888c291e345d4937880308f600c41bc86ff1ef9238e877821905dd0bb62c782ec91bb288c118896c85db069c1768091073d236649788ef1246314c47d437786ee3b648b844d195ca3c2c57044cf89ae133c26842ed8c7a069c2fb80cb05d916762ce88b09187163437f48b98bf20922432c6070cbd0b26593860b1655099e1648266870f21941c38b1691632e545cc8e3b171522b633a86fe91172d4c57e8b8d16550e1e1c3838b15e121961c4838b15c121063e182310fed086e74e821a906724c4949892a902b068c0d08a5e8e43173449843b38cf60ecc2f943cd9232069446b40d9879a45941db80d903a11bfe8fb85fc800f0cec00346ef925e2444467892311de449c45b45d78b9a25ba1ffc9750e4224c218ac3991ccd079e12185fe800f034400381e704af0aec7ef41e7a4b6001c292831510821bfc01380d1000e495419b8339092a185c06d8f0903de0cc441981e703da04947dd82570a3a0ffc23c83c90aea3be40cd85d70d06234c459839911161adc41a4257800e0c5412b856f06c5095e92a81d503de210418a800705ce06dc06888b1066220cc37f8fbb004e0cdc19c84950c2e036c0f386ef1e120a4c10c835f080211cc40a886511a622cc12b88ce9067001c292925503de079c0f083150c2e034441988410dfe009c7dd8339066e3bdc06d849507fe11ec23986009083148c0034833a4aa07bc0f380070a4a034478482e703c2049418a861709d61bfc0db88b1004e3eec19c83371dee036c24a851d10820d8c0cd88d31166222c41a88330e432bec3908b269117222c46748418416086418384010cea11ec302c4730c0920d657e8721165520560a9884515d51e6626b8b0316562c243a68a08800f496c0688315000e0aec84b8339123606ba3b9c4f70a07152441a42ed8b1a0e7c76c8644800f0344784925505ce04940f781e703c20c542818331036e22c427b8339066e3bdc40a83070cea1a0c2ff800705da14842a488d90f310bb617680a1115a230c1cc884119a6483a176c6a10ee60e64459884123520bb240ac20b041e0d8c77188b90eb91e6635087988a070cc4293813109b64954281868303de1ab418a88b1102a0284456851f08261ae240ac13109b649540f385030d0619d435683151162078419b8ef70a3e17fc00386a10a921e6620983991d31140e18a88b124aa0b9c0688339029a0c1c1078503017e0334259875c8a07) (ReplayFast.packedGroup 6 0x7c839903306f10e6e34c834d073516f6291833b04b20b8e784886b02721494171897715fa025c00286d3105a2cb411442e39e120b8c1cc85bc8bef45dc59345bd8fd61ada171cf09206621a41c081d5066221ac1718d850b7917d61c085eb83aa0ada1d9c59d076516964e5891903ce2e045c38b850c162cd434686b522ee104c28f8b0e8b3b0aec19b83390f7d096634d85a5040e15fc95040d983ce17d419883990b3a096466980d912b1079e434858103c60d7419881e70d36081c3f341e7866e079a2cecba523fa46f45cf43b3867611041d943578d32187c1ab86c5213e0d341a28ffb08ea4a8a1d9c58505760cc4853866508e20ecc2fb864723ea08148ee43b38662147c8c690a70b0a17ac293859d0b020eca03dc2070d360aec22281f323ba0b5403d81f688831a6c220914c8bef16048eb4441840e11022f5ceaf0bee22e49044259973a25d45d083310e3615f412c8a288bb7160458845d78676175a243c5d5090d175e34d857f1cde081c6f0847b0bae0a9c32184412065175e103857f0d361f9c6f08e170efe189a08bc58d10ce045a2e1c12f12a908b62c3863101b618142e54029811a006c0488029011e4a2c3e181f715de341c1af822c8b7f04a445b45af8b5e257a2dec8c9228226e22dac5d712e916be4bb893b0e9a2562171c9a905c628222d3c8fb03462c3a2cec2bb243a429a263c967034622da0e8c0db05e633640e844ad895a0cec20984c7170e3c5449944ad880e0cec256848100fe0ae40f944ad8a92104c256821b09f63a422ccc67b0cfe4a822cbc5d122a1157e16b81110abd16464f285cd13b5153657e838d165512062c3854c8437086c5c2848115b5162e5728ae9140a3dd4573455f840e3e522a8c05703ed153634d82070c62170a2a2c34d119507be17981ee8a5f1f8c14d44e981aa035c32342d5805a0b541009052882f3e1c03c43479eee1fba04ec23f0786027c04e8317011a1e2c1a18347047a105c30044df84564aa2269c1d50995134602b8ff1026909be204822b0c05092e125826e899f0d3440f44cb9e1a1a9a258c5870ff9128627f8af288c7025c2068cda889f15e42a8444585763a0220cc8c114ca097a0e9c58b03a50c5e2c684188397001c0e542bf81de118a0e9c2d903a50aae18b880d0c3e0aac15f865d067e206220ad2cd003a008428f84150cfa2c6c8514415829226d42114403847e422c1a186310bfd0ffe19387aa87bf039437443bd8d121a1c42a424b80a2092a1d4c5810c0612846084387a3e2169a1bcc33124290dde2a48e5f1ca6396c62383df0a5d0d5e30f8c10864708fc20a4311a59a01541e1424b84ce1114062824a814f029c8fa832286170f6c200806a860f4b3c11e42eb869a21ea152c911081a23ba147d26f1006180211ec6370c6a036a029c05304790a262568e5a845f08ac204900a83f303141528289016a09ac227866083df222484441ed820a12ba0f0cb0f071a2ba20dbc5db0b2d001e43c91a5000d067e29085028263232c3324117847e25ca003c131022e0c2c00383950a4a14843b94137877a239a08bc0070a42045c34c878f000e067c09882cb026e1f4c2df8378826f0c2c08b878f026207bc00387d1075204dc2fe802706220d343e0419f86960d3430f912111961972099c2bd134d045e0038395207a07540f781310a42134c2588117117642dc40b41318a4e001a08bc4d30b9a207206ccb4514220ec45a540bb85262f3a01ad1e90eb9001e18580d9230e001c05d80350a3a3b6c0f78117072a0b34859920d024a07b40ea81b710ea13dc41a81b110961e8c19787eb0342067c11581f9041e1adc3dc8e610b5e368a08bc51f006b461c1ca8117026614a409880bb059a0c2c906897304563b6c0f090b3121e07bc0ea8007045e00d47ef422f8f9a22cc74f83fe822f04cc294813101760c2c76d81e1059a42cc906890f03da07bc1ca800712e604dc08b854d1bde1f3434883fe826302ec1858edb241a04940f781d5072a04cc09841f986ee2bc412d896c82670e5418580bb059a42cc003920d024a148c26d81b110960d142a48413099504c616084cf06ee2c5a06cc3450177461c05d830b05d60a3c1ca878f024a4a7428f851d045e40f40ea83a106ee0e0406c81f908120e54117828f000e0e8481e81d511b21e8c0d084d108fe157a06cc39506160bac147822f0176147c3c78125074240f40ea8377070204c409981e1060e0364319820f0fc90c1e1ca82eb051e08bc05d851f0f1e04941d0903d03aa222c3f581330cea1e348789131116907e60fc888b080639ac5918af91c2a25c2098d187072a04c427c822f075a0b043c781250fa60f3c73684d716062c741de8a9683f32e445c5835719ad04c628f80ba81b30b2c0db83068177461c003830b05d60a3c26f903d03de0e5406c89150f1e0754092838703f204c43dc85790b3204cc94e87d3106a10a43f584d1094a1bec24b80bb082615241e985ad1d11134642284d0870f0e1c3cc44df872a0bac147878f024a148c20986f5098f1fac35c4387922a0e1c3f584c707122bd457c8ae50ba216d2263c7eb0c26131a1c3cafd15be1cd45cf42c1870e0b020fcc3810263245c48a40d9a30e03641ca82eb06160a3c0fc81310f1e049481e81d5026607b40f0861905961f4c31981b70fca083c26f41339162))) (q (q (ReplayFast.packedGroup 6 0x96007830f040e00ec109820f10d2009403f85e1072a029c05b833b04ae007c17140b7840e3c2418784f7016e0cec39f87e0816f167405b40a7861e029a012c20f10d2084c784830f22d22dfc25b802509f239848ff80a100f724e44ac88b722ee255201dc00f007601ec09c830f0406148c06cc59d072a02de784830f067603642d2407b8076009409c405d84360a2201dc207001e0c3c01d820300ba0e54187807b0167095c2de407b9e120c3c27b833b0766079c3f0405d801e00ec1ca83a30a3e40cc29182071e120c3c03d82bb00b901ee28f82071e120c3c24d805d867601ea01dcf09061e009427c8d2300760c3c074403b9e1221aa012c5231e120c3c27d851f0676040a007c0b70272003c012830f067602dc0b1803b066e0ce424a807f01b6017415683311e1240b41ca829300fe036c22a849500de0f544358d110b923484693800500c606ec07280b30b561a6c24083c9250e2a0c68e8d150c5e3d6c0e191fd0a723492059cd111a460fec1fa8d1b1a3a16542d88b8a80bb115418783310aaa3c241ea805d0142349c3cf8f210c0e3f540d583c906650176187835110d6344468b8d2104ea03c402e824d05361cbc3ab87f11a4d01761878d171a4203c4688833706a21b4c002822103be43c40dc8d1500ba08cc38f403b801e009405b8163067208043ec835f05760ab419b8495061e0cc419d8f090076028469388c10f3e384c12f403b88aa0f544358d111796348467b8063007602cc0e8403b9a620c140a687df19d64a1c685808702f6345401d827910f908061898163816e00940078139040a080418785551e120f541a8816300fe084c19c849501b6115419881df04530e5443541df9a2e348469380f10ca21fc43aa872d054249c41268ef71a29074643588cf1dce23220b1c20506720c3c19d82071e12058c05082571a4e06ae3cf85b31e41058e180816305760d7c604883282c712544358d2104ae21ac68b8d270ca220cc4f285f7169d054e4358d22816f148c012c025027202da081c0e90a0502de1878f09004a13dc691830f1e1213dc05b8e6081d3028473040258676003c012807f00fa3c2418780e90d360f1c19882d5113e1bf428f80a7205a0ab410c810281d3003c012807f1e1203a209fc8d3073103a618785270a3e029c15d8395067212b403d40a79dde0d8a012c33b001e3c2418780250d36081c19881f305aa0ab415d82a7044a090c2a881f701d2007428f90530a4e139c45283c915e6406a012cf09061e009415d80a7027203a627b8d23083221aa053c30f01d20cc401282ad014e134411240a7855a0c3c19c835f044a12e405340e9804a0aec1568f09061e082c0748125027e13dc7308de701420e842da81d90b2104fe19880e9004a082c1568d2905720ab47918f09061e147c081c3950a92104c47a85ae81d33c24187810309ee398469180b7814221aa03cd2b1116d00961878025044d018e33b8598804b003c78483d5061e0d44180806309ee04e46238e3701d2358c0129181016e061403c8e5f0dbe056c237847d0e5a21b414f4063861e018c081800f0b3a0cc4180830304020ce419b8f09051a04fc28f82290aa220a48f88ef902a6098c0b180a11b6e36440b58cd082c715242098d651065054e135828f12261374200849108d1040e031833106020ce418780a78a3e058c30b407b8c7a1524209831480c70c0c17e8339001e3b8c0d7917102061d7426c8400804b358c62391811a4618fc0859112801f0cec1878339001e081c03180250572020400e8021029a493c8f24025861e00941b14063861e003c34d82d506620ddc01290b51dee01ec1038339066e3c2403182b90fb208b4053924f02a618640ef85750ee2172a0a9c47d1f65029e187800f004a42d41038339029a00743ef882e80c70c3c0f94025801e081c1bb830f03560d7c8ee400f86ee3c24187802500c645a479e82bb0572003c0408db719a2012c0b78d2680c7029c1988339061e089c15d87d9001e11547058225189636dc03190f301ce38a40448fa104f21c5c7b0817d02f6359c6988d90814f0c3c053821306c5029e18783010aaa0d8c1a882bb0416003c6db8c4b1ace054c6f580e7007605f4384402586ee0c3c0d5835f23ba3c24187863310ee1cfc1bb8339066e06ac06d830f1e120d7c319887709320cc4180830305fa34a40e885230a4a159421583ad014e0092319c56f06ed186629184f88a5f38042328e0889731f7c0a6425384a623421bbcf0909f60c3c1a8837722d2333419b8339066249946d980e1097216ac34d820705aa381c30c824d055a38dc13a852e8c330c3c1a882431c4a1c4c38b872b101238dc10c8de71cc2094c05084c6897313ec932909710ed0dde78484fb061e12e443b8339212e13ec77181af07a2040c1bb851f0272348c2afc86b21321e7a25cc30f0d36081c19882d5097238944eb8ef689730ce418782071c0e0cc462383511f421c5c79f872b0dae18646d987191a46157c7cb813f026a1e6c02884b88c333e740d780f51c6e202466645b384be1e7c30685b28c2f152460488ff1b6a363c0b48d248c27033401583d3010602444508861105618143db430d819a00ac1e980830126024445488a110c20c344154605908222a2301c67b1c8e17ca2fec28d09c10de61158f38803f0ab438e8b7f0c2e) (ReplayFast.packedGroup 6 0x380c6ff8f1b09fe14ec29e414180de066c1d980c3060d005603281051c0a116c1d980dd1c1a05046fd810101fa367460f80151c060dac218848904f61d4c3a883030e920a2200ace0d028237ec07e8c1f0202367403283b3020a3814061801502a634d43a983078db60c1a0a9c1411bf604046ce817f01fa307c0828e0508b60ecc06e80c70c1e18440a98dff06061d4c3ad84890a7a10b427f8f1a86070ecc0618f5d0db6202c3fc83031aa900566ce8085020a38141d980c3002a1b5c1884141810a01940828e0508b60ecc06e82770f0a1d3c3b388fd030a0dda008c6511c15000e07b80f3044d00060828e051c12116c00080031c060dd40088cb901e603dc60f8dfb04ee09cc03a8e0d1be21d4c49a86db088e0502008ce090002000c70183750792307c07e8dfb04ee09cc7068df1126a17e400843c9820a381422d83f91bf604046ce83c906010fe61d980750ea60f9e36d87ee87930414702845b0766037406383d10dc21d5c1e443df82d636221e8c06f0766030c1ef87f880070414702845b0766030c00187530ea21b6c3a483d11bf603dc08080fd062232e21efcf970da90f461d981051c0a09cc6f883d119720f7c6ff87ef156a307a1efc79109fe14040338d8887a30ecc07980f5183e367440287190daa401c6884141828237fa001c3b3020a381406e8489086232e407b807f1bf500060828e051c12116c1d98001197203cc07b80f51bf601fc60f805f1b3a0414702845b076603743a7800311fa1b546988d888007017c3a9874f0db60054001807280eb0ecc082807f1c0900060828e051c12116c1d980dd018e02140008d5500c206143b383d0800304147028e0908b60ecc06e80c7018a02fc0008d9d01f61ca460f8dfb006e01d4370875700ff1fc4705400b983e00dc0828e0508b60ecc95b4001810a04147028e0908b60ecc06283e70e8e005402f80010016307c07e8dfb00fe380c21883df0822093412a82510bd237548428df080ff017c60f807f1dad0f9e1d981051c0a037406383d18e9e0f2624484351bfe41d470343b38766381a1e3cd110646380a1d9c1051c0a031c1d98e0b07c641d46ff43b3820a381470083dd1c150e86376839982f605f41bbcd8906bf34c46aa4339983e3804199c3e11c150ca61f38e0a864705ac6c48113178d041607f8105044d0c560bf881b1c110c4e36a81551efe3442188cc1f1b3a0c1e3fc86d5060705547cb8d10860305bc68842fd8b0e36e2091c8990b7200647dc812285e328445818b0d13710ab632283070c810a9e1568a6b054e0bc205dc1a506b202ec4ca42f19e022dea171cba30bea38420bbcb5b02ed0b5e7b481d506a6400c1499248854f148c58e82a7168a45dc49542b99c7e17ba156c0071142003a153c00713b50a8620e829c853f001c0a5403188ee23cc21185a1006200845d6414b872a0a84153829e8257052c0958988829704ac0a542a78cca085c358429f853e14742918525054e164c16082ad05722b9c5c18ae08573148c292829f054e164c16082a103aa21ac15c89490cda166a15cca9721ca1cd4591861d16390ab6153851d0a4614944e1899d13520ab45df42a7854214942ba819b054e274c4ce82ad22b607ac49c42ad8a4621aa153c523054221ac0ea82e485430a7c28e85230a4a181c15390ab10d216a489185a323963f9c15042a7a15e149414f8523075a0b0409c886b1a550a86027857717e22a1c559878915ad0a7e2ba8fdf057a0aec810429b8a2e499a147c59113a50226044902684c30ee41478213043224046f58e0b04c239a2147cc4d0b5a312a144c615082109e6325848a84eb13fc2a4426ba59e095a014c007001e001c12c801b004e4b3c09a826b1782461c1ca85230ef600a2135c08d011e0cec18787ed0f95097e2e1893884b30b4c6eb8257800e003a119ce7515ad08c68c3884c845b16047278521047e422c0a482f10f163fcc85183431d5212c2102c581047e0adc19180bd0621080e8748ad08403461c1ca8aa483cf1a7c7b8868715a5077e6668db302d636320e8c10b186d070e4478072837724f43838a2c836f0194045845f1ec106ae26388f0833f4594822865c82f307648144163916e08c44674153886a3b040e240e381c610ea0a6c457085e3d4a09bc3d70c7503a60788f271f1e0934216919081b30ca486640b78e8e1e42009c6f70e76139423280130f0500f601e8073257a039c6d040b3853a218c6ae40a787a20f3c063817880bb036400780b300d6029c2c4918709f601740d88db30a4e1e8442481b70b4d029e0598699001e02dc76280a6816f44f427d40b3a36602dc35785030f361abc05940b7a366003c07480b7236642ba081c28d026a1e9445140e9a15e02ca06cc69d09f603a2053c0d9014e394a06cd00d21ea1b1205bc4fb014e0a341e78e528167140c28f8152814f13ec0d88db30f0e1fec0d08137094500962388644803f0b5c77e400f801e0094053801f072a02ca00fc30f148a007a059c30f0165029e19d80a70b3a0c3c78484c3014213dc12c87e123de079a053c3a31bda0362012c30f004a0cec00780a7014202dc08185d70d09040e1fc82bb11c6089a05bc0a701420c3c7848666814f0c3c007833b014e3c2429184f90272054a053cf09061e13ec053873f0765029e784830f033e017201dc5b11ff1)) (q (ReplayFast.packedGroup 6 0x38142ab800d08b600041d980dd01863e0c36b86dd0dc21c2c3ab80d9035234d46c4829511f9004600a8d110016367400680c302d6004200ac00b02de3672005c0c70186031432c8101197237ec00a8d110016041c011c16d1b11002e00586e7018603140638659197203ec60f8037001a041470280dd00822ca404c8dff1c0610b478d400b802a344406180c5018e196465c80fb183e00041d986db0ff205440058d54802b00340018e0908ce36240c18001002a072406180c5018e196465c808501f6307c01b81011bf6041470280031c12116c1d987ef12061b6413b82730dca38346f88739064e090c2fc824d1652380a00ac0c3018a031c32c8cb9010a03ec60f8037020237ec0828e050006382422d83b301ba37543f7890304aa1b6413b82730dca38346f88b29013209ec701400d801a362400a8cb902d605b46ce8d1101f604040118057043d008e000800d1b12005465c816d1a2204545de40158006000433f800d0a42147c28d8d89017e03d46ce81691a220454028929d0f660b9c16682d1059e1084125400d8002030c08f82d302bd002e08d8d328007000c0068dff07660414005805b0046307c01e86d70e8e36740008e05018605ac00a8d891c06047c0b0807f89fe1e4202dc00b1b3a000406180f3197205ac0b78d891a221e5c02581b4801b002c6ce800d183e013c0798cb91c0e0004061816b02de3624688905509ba367a02cc17d05fe3552006c00d1c0d00560b78014807f05a46c4400d8016367401f8d5502fa01bc011805f0002041470280dd19aa380422c80e301ee37ec03f86db087637c40e780590116021c7018d89023e003202cc06f0016367466a8e0101c603dc6fd805f007e35540be81051c0a1164011807f0db602c41518e0c807f000408d8f7a8047002c000867d0cf2030c01186d48017000433e8679018e030c07d8c1f001637fc01f80231aaa381c0a88f430ad2344426e913d09ed00fe0058dff017e031c06286c11bf6030c32c8cb901f6307c00086790cfe0ecc0828e050ff21b5c7b3803f085a10c4701836f0536426c6c485e902da344408a805900661eec0e78dd5218237c201fc3b30ff21b6437280010cf219fc06280bf0f6a00fc1268251020e37546f88d890392016c0e5824302da1e2c1ce82cd10fe3442005c0bf018e03143608dfb0186196465c80fb183e000433c867f0766041470280dd086a05046c4800b0f6a05b412682551a22375408a80570f76072c1b28593233d002e06180c5018e196465c80fb183e02fc3608dfb000219f433c80231aaa0544688800b04aa3aec6ea400b820a381421a800a8283030c06280c70cb232e40828e05086a02fc3608dfb01f6307c083876b0dc6381c3a385691dca07ec27f8140820f000433e86790cfe03141268251020d05063c88e02820f0cb46f8407f87663e0a03ac4571c0500561918d10800300047034011891e3622000c001020a381406e80751c02004465c801501fa03ec6fd8d9d00fe37fc21a8e0b0ca204dc3a987511eba1d240e2815b120213fc140407f802a0fec07e8dfb076604147028e0b0ca219941184015802232e40828e0500ea380422c8001018e031405f8c1f01c636743608dfb002a004460f8cb907660f9c2168001002232e40828e050862380c21a8dff129a02fc06380c500ea38040718d9d0d8237ec1d9875300fe12147a19117112208c203fc1051c0a01d47008459076601fa071ccb9183e04147028459076603740cd814101c61d2c3a981071bfe059c244816b085a10c46c492851c05059e0828e050aaa3b9427f815b0862380c28b83de82b7030c0b78801078d041e3fc86d90e1e1b5c39d8037086a1c9c0b78f0b0809004600083b301e603d460f8d9d01c63e0c0828e05000201d470080f71bf611641d980dd018e1b5c37087650eae004424685551c16056c35986c31c1a240430d401181ee37ec08280111c09038e6ce8313183d01d603a8003800632e203ac0c70002382c66a8dff0766041470280dd086a01d46fd810101fa307c08381531c1a038c93791711c061af43d886491d79054e22e827881c737fc0828e05086a00041d980dd0b6e038c70184570912155436188ae820f36743a986db07a20c02071c513154e14947724075800233546ff81051c0a10d404a80c71c160ecc149865100ea0fd460f8107002a15a4765827f08ba380c706926f0a2616da03ad00d0b8e08c42dd8662802b0ecc0828e0501ba382c3f7865121a9000600081051c0a38242ab8d9d01f60404113400b87660d1c3b540019c1200047008003197201d46ce80fb002a002c701401581f6307c01b8015020a381422d83b31ae604046fd80fb183e021403281051c0a116c1d980dd018e030c216843504f637fc6f8836f04e610942f480e31e921c943768b49030635544188d8881c709441398065047243040dc8dd510260f9c0718183030a362408c8d5480eb021403281051c0a116c1d980dd02fe01d415f8f610282307c07e80111bf501d600a81051c0a116c1d98153183e03f46fd82731be201d43a987511eba1d2437281c71c060dac21890ff0992103c2728d8909fe35541958166838f0414702827b007e37540e385e506560f7a13dc42d086a24d41b78dfe82a705fc00a8607020a381422d83b301ba031c0a087530eb612242168431086a) (ReplayFast.packedGroup 6 0x64c01f403d808237fc0048e031c0a10bc0778e011c1600f46c48193009204dc3a987511eba1d240e28791120213fc88a404981060004328864b1bf60a14706403d801600f2020c0091c06002c6888003000233546ff80111c0a01041fa8c1f022a4af42aa86d70e8e01fc01f404180020044020852300b50106806913b09f5004623c856707e212bc29081508013002c68880091b3a04d422480091b3a05346ff800b1a22000c00080111c0a03bc02080d708aa11cc23a84771c02382470683d702fe155c0b488070146362460f801d257a419408281610dae34d427f87590c1a14f2020c04100123674049800b1a22000407181691b12145c14d8553084e00bc010837d047a059484580a4808300246ce80111c0a05346ff800b1a22000c0008e0908b605fc2ab8169100e028c6c48c1f00420f9495e8105084634d436b84ff0e761d6429e80411c0238ec0e240419c0a05346ff8191022100660538040802300246ce8e07113a01ba004c00b1a2205346ff80451c0e00040048cb9002211ac22185730fae1bc42598e0107aa0ff4705801901aa017c70680490ee9017e221846b01260bcc6d584248093307c00192c08033381c008846b001232e422186f107aa1f5c700814d1bfe024c0058d11000600040ff87c51f7238242978d891aaa1394086814f0f0500460498e0500320044700847301310046001814d1bfe006460f92bd0dc21d5c36b873b0db603ac02f80091972381c00081c5002235546998167031200746c480870092060c704847503fe0d2c7a1404988b205346ff809300023d8413880db08ee3834044860f04ee37c409b8dfb004710b4881401188b2381c0088003029a37fc00c8c1f257a1b5c37b86db01d6017c00087831c1215a40fd81ff1b1209c404381811ec100460058d110212042c0084019801232e40a68dff1c0e024c000804901020f541fa8e011c160d9c22c801901e20f0448084770171006600080091972012421680a28013002c6888023029a37fc703800b1a22000c0b38d5502160024704801900c23804297878309ca1c043a2901701cb0f647054061913a381a00cce0702ce35540048e09030a002c688810b00c202140a68dff008a000c0008e0501ca05ac22d8e0108e63b5c00c83d507ea09c4792810682d70f5c22c815b8f0613940a7c7010e8a405a0a6ce0700163444001815b1972053c700814d1c0a03940b7816d1b3a36247648c1f1042070c36b81671aaa004c0048e0882cf0464699414d9c0e053c23583f70299056e02a8001088e028a0a0c00b1a2206240c7814082ab1d4c3b085e682a311e40cc854a829f0fb476b414d887e01bc3788d9c81bb00047ff890d24a101be235800100de307c1fe84af01ba201c65c406f829a38040058d1100060004037814f0dae05bc65c8f410fd2145c8a28e09002635540c7905f068220620a7c00b0e3234420a6c00b008104d60b78cb881bb043c06e8d9c821f002c18040a789ca0d7a02dc001014e016c027810e80b7029c1b685551c0a002c6888003183e00e4075805b0796035c22a8e0b07d21eb40418001091a1fc43258dfb039a3832071c00b1a2206340a640a79c0a002c6888dff1c0e029c09a80e308b638242b4814d8326050601f8d9c81c7382c0018e05183e4af437087570aaa0f947a987f1085a10d46fd80e3197104d606b80010fa9029e7038dff0aaa381409a85691c12116c0888c1f07ea13e489d80a68223000c00083e5257a03ac08a86e11c061d5c049926f1ea612342168e0b02222da209acdff0aaa381400180011b3a04d460f81151c06024c23980db0506089a09ac00b1a2205bc56a8cb8823f45a465c4115a57a3e1c0a641118c9618c47064075885a111c03a8488821f0fbc0404107983e000c03b410581de000c20b407f88f207ec0c98e0300fe152a058c001016218bc70640f5983e000c7e8400b81ea002a07dc8eb11de173c47640f186ce1cf47ae870f0ea61ddc6ea82191bf603c4328813681ef03dc959892281ef173c39040f589b6381a079cfa30ff103a66ce80011c0e0ff48778573035e06c425a896509f5038e029822481bb15cc70340d9a2d202be1fe8e068007000c6ce8001015e06bc2b78e06815f000c0c58d9c813319a4113405b87da381a025cec91c0d005e1f18e0a802334cc6aa400d87ea381a001c003183e00446aa814f1a22012c003805b1b1200340088d55029e34440018c1f0096000470380151bfe1e4c70280af1c020d9c1eb800700b63624087808708b205f4030801701b2026436940d9802235540a78d110006307c02580011c0e00546ff87931c0a02bc7008367000e016c6c4810f010e382c03082191baa011c3bb87330e761b1c39381c5037e070434784e30ce5005e7058001085a029412680990432440c00b8dd51be20e341c781bd0e1902667058dfb0442194407482631075005e10c91031baa37c40238595037a005a02dc113026900466988d89002200f2020cd89007b05a4688401587f6013c417821923b900460888003183e012c0038134800701bc0cd81551a221b5408880031b12001c09a8051001b05ac65c400b800e04e2001c06f033634c436a4001817e000433c800b1b3a004465c80f3183e000c0aa8d11059601440814003802232e40798c1f00be03dc6fd80031c12002c6ce817f020a)))) (q (q (q (ReplayFast.packedGroup 6 0x5c69880631b12146c2808e0b07d2238200bc01307d6381400984791c1235540058d110006005c36b86f703a1005e00a8c1f01d6002c6888039000601c200ace07002a3814009800d1b3a002400183f51d9245a46ff884508a6005c46d4015801a03a2009c00d1b3a004c00580011a66009c08e811b04ae048a009ce01001a36740008d55002613947048fbd1c0d004e00a80131aaa00247018e01003243fc01186f90e92200427f80251c1214046c4800d1b3a061c1ea8161003a3b82012ce010012380c1b5845f1aaa004c00c83c500461be43a484110bd216ac012847d0d864842012ce010012380c1b5845f1aaa006402d83c4804700247018e011aaa00641b5845f078a002c688810b000600043c181451c123624047862f00b500660058d1100061d0476e8146802b355470080091c06002c6888003183e00e400a8339003243fa00ac025183e004c6aa8e0109ca38247038333001a36742b4818d0016344401c80091c0638041b5845f0006005470280eb00e61b5c370873b0e8e1d5c93d88010822008c24540159c0200346ce80091c06000c766801509fe11344008cb90e961b6c3fc40258016344460f80390026355408580091c06380422f800d1b3a000c6ff914502b638247038569004a381476684ff10021d2c36d8076804b00346ce818d0012380c22f8003257a03ac36b86e120ca1d1c3ab85e30f221ec4011c60909fe44547064015801a36742b4818d1c020024701800108de3b3482784b309fe382c40080830e961f047ae890124f5004e0058d111aaa042c0048e031c02117c0068d9d0006000421680151c0a004c6ff84331972023406c914502b63824237856b0caa12cc1a78b0a80331d043a28edd0dc202ac90c40139aaa0054702842d1c02006465c800d1b3a004c70380091c0600346ce800307ee15cc06e833301e5006600a87e91c09005621680091c0600346ce8431085e32e46ff80550f79004e0258c1e801b043c65c800d1bfe0004228400d801a004c0878cb9002a38142ab80091c0611840058d1100060da42178115183e005c003804501de12243a98737072204bc56a898e801b00540098e050aae00247018003003238040118dff022a003460f401987aa00646ff80238046381a00cc0091c060dac00a80131c0a155c0778461085e12243a980191eba033a011c3d50026043c65c80151c0a155c077800107f603d43a98022802700540bf80091c06002c6888003007a37fc02280131c0e00941ea83fd07e2307c70080e700e61b6c0db40258016344409a8e07007a00fc7008025107a4512012c013002a05fc0048e03004a06dc7ae801921fd00fe000900100423ff2012ce0701c2039c65c883d183d004e0098c1f008202bc0008019025a380200cc01500160062009c0ad0016344401e8dff008a0024701801508c2000c01283d500e61b5c02c8e0120ca004c6aa803f0282382c6fd8083048a2402012c03d1bfe0ca401e8e07001634446ff801500020094700846d00be148c003812a80bf12bc29384f4804b000c0058d11008a02b403986d704e20024701846100020ee483280130b56355401f8dfb0282016c238865b004a0ab4035405b9202382a020c0ad007a37fc0208c1f00b60ca4100405b8016344401e8dff008a0024701801508c2000c1ea80730dae1cec80b8e0100b30fc4703404180163444703883d026900fe000827304ee37c47068091202500f60058d1102de1fa465c4015802a381a011c07520e500560118e090082380400a80e51bfd005670480010046010470080150666307a011ce09007a002c6888001007e008c2378567095e113409a40238006002c6888e0900b6307c01c80e700e61b5c37b80231aaa042c0be81428047382401f810f197201540468e05007a08040208e010012380c22f836b0006002c688805b183e00e407380730dae1cec1e0868f0dc21d5c36d80650116065c011817b00b2362408c830506e600cc0dc84c10d8d008e04680091c06117c1b5873b0782019404580010ece09c405880db1bf611f470680890c1e37c4011848a80b7000400a803f807a002470180411c020dac22f8dff00b60f0402f8061007e039c0768dfb0e2a098201fc06108de002470180411c02117c1b5803d1bfe017c01f86f900163444032808b000600041cc86ed04e201bc6aa810b028501be0cb8f5480c3002470180411c02117c1b5803d1bfe017c01f875100b60f04032808b1c0a03bc21787b1074219242d5800b1a2201140048e0304e2183c706847d0c8219142f4806b0b26459a02fcdff007a0024701800b1a22000c2aa85671c0a045460f816f023d016e01e80091c060104700836b08be1cf47ae8753007e15542b38e0501de10bc244403f8e1e1d240058d11008a002470180010092381423784af085a00fc20740498e1e1d242178791007f0e4c27f859300d6152201ec03f007a002c688803f1bfe01141ea80091c060104700836b08be000c2aa856709e23814077842f09121d4c7ae87371c1607141c985ab0b26149407d403f87aa002470180411c020dac22f800b1a22000c00083f707f6381460f8e0b01de00e403980830dae1cec1e0862f120100f60048e030082380422f80650116002c6888003000237fc01e846f07fa307c70580e720ca3cec04189010dae0c543b3827101b6) (ReplayFast.packedGroup 6 0x2b5c88782a680c3016403085a10046018c033857f00020cc42d487c7243e075414983530375018602c802300c60b4c030857f00de14842d48ded00e2085c105924f169a3bc2038c6650cbe124c908406f80b20184033c5a90afe008c31e84cd0cea461c03182d303d6019c0378e691c72028410582a70ede215a037c217041a391405082a708561aaa033c63d099a08c4038830f00de019a038ce6906620284033ca3d052e251a030c5a100b1008e8c3802300020e5456f80611f6a0802030c6071cde080a011c063230e008c1008eab0bb62a1c2c088690b4237240ea83810096251a011c25905a60184100802307e6019c037c0a103cd019e55f8adf147a285447340238b0240cc01182f9208d01862c0820109e6237c2d1806703e2078c1cf860700c239840508cd3157d019e27988df0a423bcc8194063a30e018a032d2af10d1018e1ca8a031dce04a4473406195be39f454c405f825e38445d181d5070216a202dcba307022e3c1724059a30e1452029c84f0139013e8a080048097096c1378dd2809326bc7559187139500fe0ec829704ba0b940b78c0c807300e405091ad141500e68c38a1a806313bc01c84eb16ae00640d184ef006200e45b584eb0a4e2d5c8d18ae6807300e42778007003213ac024855b0a5a00fc4dc404989de00e4003801909d600fc4e5403989de001c00c84eb0072068c4e540398032068c01c4045800e22540078a66807313bc00c84eb102a04a47738331143500c62778007003213ac01c804516ae00c47818a5a808b13bc275801900720114003804913962aec4dc404989de13ac00c8039007e011640a9129056a0cf419f87be807f04a4788834514222aec50d403989de13ac00380190676205401f83450ab6149c2c58039008a14b452989b90a1e2842022c9c30252456a020cb5b132900fe4e58a5f12ce00ee0948176807306ac4ac4031a252003a00cc019072a13bc018892f09d6242448c895112662034155829316ba235a018c4ef072a13ac48489190a4e147c2f48911006e3a8a00cc39509de13ac48c89311212147c488852d2272149c47740158a420c92005c4f10d59001600580a1235a22f2000c51d230e0064002852500020e5400a8031121600e48a685a107b6160c0cf4039800214941ca8031000e148c4358381007600e44ce854f15c100ee3a1854f164500e620684d7161100c60008525000e005432e866500620e54291886b0272181c00280190076266401c8ad6806333845ac8030807734f469c83e917a100e64358d0c802b148c0008525072a00e401b80070032001400a813909f2235417b8bd4807314940008b19072a001c002852310d604e427c8d3a806f0a944974025800e2662011d21b0b450066002852511c6168c2d48583009e148c1d7400580320054252802309e23f7c2918def07aa149400085930c92001c2c28893027226844168039000a00ec0428fc9042e087410885830afe23cc1ca8803004a0d741cd8109007e037c01b899f08961b5c69b8d3d1a1e3084689403f97ae2f141298bc88073001c3bd8038807734946908d2719ee34d405081548073001c43580a11ee20e6c3cf4019807637bc21b8019007203243174019807637bc21b852b0a861af459d80188077149400091070ac200ec2a0854322b21f1c01f881f105a00f201fc5630cc900f61ca80248077000401c844109d2171201cc039019a154a01cd1c91f3217ea00ac56f002a00e42b586f30cca020c10b8e60807315c4011402581061f0c454883708c621ca011c29f0cb900568c38014803300043e08525072a22a441b88731f5e218200ac019000e005200cc0192396000425284990cb60e541868668802b005432e401980323f7c0688571002a1982010c0cb019a191a00cc2ef2041000629280010cca12ac2c085a110d23f7c28e85230ada15c4228801900420eec174886e804316042d08067075100662c085a10a3a0ea403380010cca12ac2c08fdf0b4211442b8852324861f2a00bd27311dd00062c08001002e37bc2d0851d112d005e00085810b42148c3bc4001a59e427c310881f2532427c31085810b423fac434821900a6082c0ea865b0c3e0a4c0038bd9002e3b1c29181390002157c0028d270b92347c01d8d1c802f18842c085a11fd60eac06192cf002e18bc0a5401790d207542c085a10b26192430c869d09da21bc09580051a4e112c2e440158ade15940a540138a323aa2008c1eb0409003615485450cc1002e8c388c8801327341474003a30e2c3c05086a10d122bfa000ce0700160f5400a8c1f002600346ce80091c06000c00083f107da38147058dff01d64af421780830dc21d5c0a98e0d08f602e2005c0130002008c7028017001638240088e06802f005c6ff80150652307a005c00b1a22005460f8039000601dc10080091c06118400c80171bfe0da40058d11002a307c01c80030dae1b643a3870f0726103c2c9853700d623a200cc01300320f2c01080171bfe00247018001085a10cc0518cb88047002470180171bfe0da40058d11002a307c01c800301d60f9495e8115085e467c36b86d90aaa164c3a3804900d61e444638e088033005c6ff8015183e004c0048e03000611b423c8e051c120f9495e811504021b5c29680b6802f004c1b683cb08f238241f58e05002a307c0048e030006)) (q (ReplayFast.packedGroup 6 0x153c29282c0817f217451e4067817e251c3e3806700d62b7c5018ab30e9a080205fc0071406093405f8999019f44d402c40bf8b26033a033c02500ce164c16e80bf019f00f40114067817e251c02c8f1300cd02fe01287c700b214845438fcd00cd02ee16c877c816719d405940b78a5a439c3658f0a81671afc84540af82520122053ca2303b225fa052c4fb015d022e2c092d1047e402c41190ac80f70e042a74073872a461c523403da30e000401e84f7016e0d14045844100e6184c1de86a280e70d3434c80b1068a02dc01e800101160aa440f80db0cca04c458c8f9b01f20dc403985290f2e029c28d4073807a022c15486990162207c098837101b6199407f80f900023e6c05b8b19000e0d1479586810b0601ec77980b3014a1a643408345007a022c053851b05ea417c0af81130b3e2f540598072814f14340ef86eb077501ee3138395196e01ea045c34520da0aa405b8f2b072a022c21b834d01b5022e04186051c6900f629380b7230e02fc836918d084a00f434c808b017e149c05b865f0a3e246c8c387c11e52463484e82090746001c70f835d01761a940ca84db014e3f841078102817f147c04586650a4e00048f980ff05ea000404586650a4e47cc07f80bf0d3246348c380b71c3e16142f987a50d02167c05284fb0165022e34c8001231a02c40458f29074608243989175019b196c36281992499022e28f808b0a4e000434c80b103da197431280b7230e029427d82a101fa48f2052c2011d560292045c51f0a4e000434c80b1230e02dc8c68425079603340458395007a02942938699016200040f6882d1ef21f2c1d586a50692216201ec08d0a3e00f2066c0010d3202c419d80ca8117000434c80b10676022c065c1b30cd1022e05b833b0a4e461c04540b18c562394820408ba31a000427d84410a3e02c410b82bd043a10a42d4839522220a9c0078bd501922d340458dca81770d243e040a5814a080205bc00106ad02a630181e503a502162c9802280ff02143684079810a1b3203bcc09001d017e1a98a3c8097150435440379dce04a400740198332455a00bc01704b2285a00bd187002e0b140674017800e461c4d64015870229ba007c01511ae001c3d4800e802b00544918007000a005c00c88ef1f9a01fa00cc525002f0d440654015802a012c4988007000a0d440008919002e23bc0d8876911f604e452284fd1b51005e06c8911009624c40008919003224bc2068ea3121100560258931003224bc06c800706a222dc02f88ef006e01dc00b8dd308720e0423f80790002005448c80c9036236ec4ca80a91c3e21aa03cc8b7000e248c03c8f2f12d61c1a03fc52311f501de00c80d900be00dc4978007000a01fc0b180771ed2335c49181d50143472c153405f800e0014050892300be038a050c8b7000e001478980e280ef22dc0038005226a01fa025c0770096248c3248019125e036448888ef006e3cbc30388f90c120a9c484864d22a901de03b800701c901de0038005003224bc05b82e10cd60d1441f89328097001c002804b00ee039417281d50176149448c40778096006449780d9006e0e94066404b916e19241a883b680330364003800506a2037c06e80770032039c050886903aa0b7c161849f0095028615388ef000e24c449180a11a5e1b3c0ea8079082a23ea073c58701b2037c00c80dd00ee0d4417e8af30292012e1db88b68033101c15380dd00ee037c477835100320044491873511ce224c065401981ce037c02588b7000e001447780d906a2248c39a817911ce0e3447d80190a46177446285491232025c0d281b11965012e45b88ef0b0221a42d081d50702012a073c0dd068a01da06ec007000a03747b482d700f1037e06f807f000e001458680e281cb149c43540df81be038e29388fa81bf001c00280df12463c4c45b80e189a6384206fc007000a04bc17140d98a3e23ec28e891906a2001c00284f701b103760038065000903660d881391b51033691f82a68197235c0648354814f078c0f5824905d22cb409281d5051a10a41ca82e50e8626744e1897f063e24e2052ca8715662b5c24e8abe81172cbc4d1890a802b272400a4085872a0212043c23f214614448988600810b461c045880f010e02140b981a10f4d0186030814881173c24052808701161474291887120f6211a052c0a5014e3c24438808b1d46217a053cf091109029678480a5000e1f6a052ca730a3e211a010c02100520aec1b1818b035e02fc007404d866e226a010c021014a029c39f804d0889029e8998eb522990136026869b014d029601082bb03e5008619d800f0042429a049c0a5009102460488093019603345dc40238046266206aca41034a2ba2062c20315bd030e06280c30f7d033e9188910819320541e640b98b7e24e205bc0051dce01fa058c3cf23c61382057cbf123c60a72056c269050e088a055c00700dd029e0fb830f05a902967738038814303dc494891d013317641534089a58a166a040c273037a436a038c89900e101fe8c38077919e3aac4664075868a08b2039d187094d01c60c387ce802b005410a406f8c462792031c29103f101862c382ec804701648c3802300c20e0403183a700de02847b88a59025e2a62037c54f152d018e1c0839500c6251c5438dd31216153c033c51f152d018e91f839515be) (ReplayFast.packedGroup 6 0xf62918048807714c40a34035817a02ea018c12301be03a435b866b221900ae2428134804f10f46f68044803f00ec007401b834a043a00cc389004500368c3801f0a8e006c00b83450d3200640c280df004e011401a800d005603cc22791890ba219c40118fd9006214fc8438eb08057012c0138045006a003400f801b002e44d4088866508fe15640b2400d8036005c0038035068a151c0c080270056037c0228019030a15f400f85ef20fa181c206800d006100d61a2801f1782199434c80b10a8e037c01380450032061417588ab01f203fc01185d122860754056401f804e461c158801f006a01142a380df000e0d1400c8185028e047c0c08597171a008c5d58030806b0d140228007006a03cc07780a71c2100d689a8b0d023500c6003894301ea44d409a401f8a8e0ac434c804b003e00d405880cc803f0d1434c91870056006400f80070036012c10e805d05aa00c403e8033072e17f201ad1870032012c01e801b0d320064018875d006a410201ec0a50045006e28f801a8057001c022810b01da44d40ad401b8036009e3e3803c8037001c01380c10035009e00383450d3214cc00d918701da037c085920702b5006e00d86990ebe0aa400c804b069a0bac45588cb01fe008c94683ad0611006e34c875f0cca133c34c8d95007a19943af80190096001c047801b004e00ac04683d30a420ed4185813d0676032c10e87ca81831f1c3d740198182461c149801906760d4c0a740198b12006431c881e8183189432f404ba30e012c0038525026a148c09b8b0d068a03d204ccee70252003a025c04b0a461a648c3851d002e037c206816b0132415c3624099a30e147400b80df081a00041df80448097187c216851d0d32026406081330095022e09a81d91285018e06b80630a4e3602043cdcd0829018e06b8dbf01aa018c02681d5010e14d4061408781aa035c03180d1010e4b3c04540879afe0614022857903aa021c0be859a810f01146bf81850d1615e40ea859b0d6e05cc303888d2116005c33e808681a3013403180d503aa030e06f87c7008a030c62980d081ab001c06a411d85a60cbc1a9815702c605d206ad2c30046018c06a40d78562035a068c0d10005035e11f80df04561f1c0228865232503562908017009a1f1c293804501aa0124001818907162e8a06ac045232a03467808072818703541aa813080c70ac41a180630a4a35e41ff8664803f131400f404d809a03441878020809b047406f80c3031e08ec0c880d7225201320c8d12903dd063e06182b51fb202d2061d129056a030a08ed247023a17a41ad9129092e12a42e9411d8ec6491c314912906b6125c44d40df81be04740c6c2b3001d01060d28040831748fc0c24189872a4ad2022c395008902f61ca80bc804b0e5401240a7872a029a050c395014102e61ca80b880ef0e5403b40d5872a0352018c395006103261ca80c8830f0e5412f4185872a0a9a0c1c39505e106061ca89e082fb0e542a6417b872a169a0bcc3951c7905de1ca92ca82e70e540f0416f872a086a0b6c39506fd05ae1ca84ba82d30e541644167872a07f20b2c3950c59058e1ca87c882c30e544b1415f872a26fa0adc3950fb905561ca888082a70e544434151872a216a0a7c395102105361ca8b4e82970e545084149872a2cd20a3c395137105161ca89ee82870e5452f4141872a29d209bc39515c104d61ca899c82630e54520412d872a2bea095c39515d104961ca898482470e544bf411f872a26a208ec39514e1046e1ca8954822b0e544ba4111872a259a087c395128104361ca897682170e543e14107872a29da082c39515f9040e1ca8a2a81fb0e545a940fb872a2e1a07bc395165503d61ca8a0481e70e5449d40f1872a28a2077c395141103b61ca87f681d70e543f940e9872a27a2073c39512b103961ca893881c70e5442140df872a22a412b4089872a27a4044806e80ff1c4403f40dd8d0226d40a4837b029208fc7ac40dba18e12c2022c0db008900ee0d0803a81b70d540d0892281b3147c00b40cf872a2c9a054c69305a602a4821404b8a86012a062d187072a294a05fc51d002d02f6024897f1eea26e205dc521002d026630f86c48113182c3a140858baa008a03dc1d9011101ae241802280cf01ec6f6405f8716008a00bc0170a46461c00389ad000e091c8c3839516422c2200bd187002e017c1ca8a5a80bf3c041ca8b56802f3c241ca8016805b163c0168241017602f458d4059872a2c0a007c395001d00de2e68098804b28ac514860b144d008e8c38395004a00dc50183451406008c4a3806704622b7c02c86070c1608cc0624059940602fc55f8023128e01ac51e805915ae03842918a9680b3019c0358a3d1406021402c8adf004608c441391931e5e017c35d86b706aa0a64230866b033a08dc0eb82de817f01ac7808a3c810b0b74042402385ba019c0358a3d046200fc1a2802280d703444cc806b152e04bc77380d880d701ac4a380d11332096450180cf04d609645018ad70a4e2a1c28f8ab30a120802035c0d900d62afc06889990a462c3454b406b81a2266405f8ad701b62b7c035833500ca280a06dcf6f040102fe03380bf0461036612c8a0281433da40ea83b1014102fe05f806b15be099410040bfa47e1c741bc82a680cf019c19880bf0a462a5c00080071332))) (q (q (ReplayFast.packedGroup 6 0x2601780090066011494f8185006e036405e403386760034032402f802a001c0048049058a0cec006802f030a052434784bf227e0194022403182de0214329402f8e0a12842e04009800e0014004833b049a0034291803080130cec003802f00920054003800d024a00240198044805f0054003802f006601147738f6903b202e2019c00d01a100be18d812b0222050c773803f012e062402287ff0066036200ac34506760054006802f01e203cc01c8145052e02b2019c06b229610e41c080190812103402280df20160adc145909e805f001c091814b0a4603bc016d177001d00960ec806c802b005401280f50676037c0a2802d00723c0c007402d801a03c405f840d074a061434b923f008a3cbc30386c50c9a052a014c00d000e003c0648167234602ba013c6990d8a058482b4015868a009c07a800d01e2052c00a88390071005629180f5000e048c013869901de12f407c801512920112013d1ef008a0d1407a80d901de2e340a54025a30e0cc400ec3450027018c008c01105a6428c00e83c3004a044c02b8012804b004400e894b0786085c008801d12960d041e182190122009403b81010806082c9274025802200741e182d3214604640f48012803b004411f8095003a00947838027013e026c04380b505260472013c011004a007416990a3047e0d0404880130242046406d85ff249e009c0388076804f084c10786a680270b4c851823f06820d0c04881a700c217fc00980da804b0b4c851823f06820244089811700a200cc0d3802d0bfe1a6c06e401d80220b4c851823f01220be400e8113004a014413e807500c1007600882d3214608fc1a08091004e0074017803d0052028c063804c80530044048802705a6428c01e81570a4e14940b080a70a09009e11f8027005a0c5c482402785a6428c11f834324fe0bdc17c80dd100e069c02a809b0f2a021c03e8601001e06b4238847b10a600ec5ea401180d2019c008804501be001c305824d0636009c7979193107e19ac34682df018a054435d835306aa06f423082990051019e0c681408023008c008808d00d10046033801101be03dc887818a811b004406f80a9221e0612034c18d020d017617282e10cd60ae4127883f06a6041a025c2b70089002601a81350b2601bc072804b030a002404786cf00ba0122025c035026a01bc0728297009602b4024404b817e4a7c89380de806b0c6c2928034806300c40328045009605e4067816d1745012e025813712862c3407080f4809702cc0258069011902ce7e6811a80d3075c0ed81d50bd2012c0c2803711ee1b3c3b6838502e6038c05f812700f21c8c11c8b07099603ba025c70500d2034c204852b0096033481f80ee8063001c0328045026200c40a18523017e058c5df8072806304c40038065008a02cc08781d90062096c26f8184816705040988065008a02cc0a280d71f9a01ca06bc0d91eea0312059c13101a6061401b8d2f0d9e075420a807280cb001c0688065026204940a1814110d2035c08780b3255e051206bc86903aa2d84117825a80cb035406880651e020d1401c40b3816603b2068c52301a2035c00385810d320e1c0b18131028a004416d8ae3021d035e06a80d10a461a6405f80d7002a03b407cc12f01dd03b62c080dd1a0a081200ac58105c20b9416181d501ba0adc00a80ee81af035406880070b02148c34c838705b6035c096817915c6045206bd0df068a03ca06ac007000903460038065000903360ac85068197465c007402b80560122061d0df01cd02f60b9919c814b03a40248b79028d023e14b80370d9102366978184805700ac037406d90d20112026c06d177100ee20084f28063043c0a09257024900a60bf8236804b0d0c197811324fd002e12c833b0062002c01480bd004900c619d800b000e00ec0728029017a0964018403b80160cec0148331000e0014026802581863b9c1708103004a19ac35b4023800e00ea005c00b24ea32b418c8007018604e4693808d1a36478c68e80a500462f2c69080ff0f010236047808d1a424a3468e40c38a46001c8c38228818304bc07440bd861e0082058c12d0c160412056d061001d029e0af80fb0a5a03f2027c147009e047a018c0890061005e074806f0c0e02243068185002e419a002c0a7024a0acc00240a7867600ea011c3dd004502961f08022811f0f8c011408d87b2008a00bc41b002d01f620f801680eb146400b404b8a16005a01ec15d002d00860038020804f009c2908017007a047c0138525009202dc0a3403d8a4e009e01d800d00de04d40138049066a05c40924027804e011409a803d01be00ec006806f0a3a005c02581850c120c7202ec523023d012e09a803d01be147400b840d004e01141df803b007a037c09a851d002e45543268146804f062c09a803b001a01bc01e80df0096047c0f5805d0092121479c822b04ce09b402a8095004d017601d800d00de00f406f80538c12147429f8016809700ec006806f007a037c2918049090e177c011403d8076014c025860701a6004409a8185001a01bc022800911ee0d8401e817680a7056c01d800d00de034c0c28075013a213c022404b8076003403780d3030a02cc11f88a721161804022867d0b1a0cbc029829b0d8900ee074805d0092012c01d86b880bb051c07489df017d012e074868d028d) (ReplayFast.packedGroup 5 0xa5c00e811a8007001c02780150046006c011800301aa037c014860b000900a65868102800b1adc33588828007001c01180df0002004400180050162250c09a812f00b9001600380010022037c0148045000a00dc018803f01cd00de01f810c8063182c6a080ba8053001c01180df000200a40028001002204bc785805d01cd00a600380df0c1604fc04480c10afe016a011c0df01ee00040b48fb500b1000e00080df000605a400680110236001c08f822900b90036077800700e60c8408f40038002037c001860b001a00a407580070246220c07c8e110a9e049c33882c700460ae4023838300f2195c39180808053006c000800301be004441f868d0185008e26a82e10cde22fa00dc00f01890036000800301be0c6c41f868d000e060a001c00302062c340114003820e004486f810c8003003400380310002000c02481a50149000e0188001003600342a780f7000601640d2868d0a621ad42ae8aed06b100060188007001a00a408f80010236004c16b80ee800300a4003811f0002011400d807a8053001c0148004801f45040074031800e049403980298196006e003801b024a01cc01680c4803700c401b803b070200e4014800d021a006c5bc80e68053001c01c8029000900ee01b8001008a0e3402f8031000e003c114803b000201141728525011500ee09a8fd9034217c201cc007009204447898e1105f6011201bc031000e046c00f811e8063001c0068013000a00c419080ee806300340098007000a00c4019c0f91e16052a018c00705ae0012017c1491e020312014c12f008100660c48092802b003c8d0801509ee001c114813902f63b9c67f80ef066a06c200ac52500130cec00480330aaa005400c80291dcd00660178009003200cc0038839028d00be06c801501aa009e162800704520b82004c00900330034003801500de059c7734009805e002400c80df0062011401980bf081a3cbc3038523004d00ce003813501320052018c015000e00c404c81348063037c029818a8033001c00a802f049a002406f8049025605540a98ee71ed2010c0ea8019006201148e581851e72021401983a4806300640038049002a3da4095800901be15ec2ca803101b2000c428800e806310342f6904c8033001c02480151ed20754773804302a604ac017800901be0034018914f24c600640c282070c720abc175403183aa054c0aa812b049a01148e581850c123ce41d28031006708d420581f503ba042403f402f8012037c00a8007067600cc0248111005e02840224033802a00cc01b8ee70a46001c0c340378066037c90380148067001c09290df01c900be02491350221)) (q (ReplayFast.packedGroup 3 0x401080cf001e0532000c001000602ac0028001000605e4773800d01e1001600080030156045400f814080070014008810f01aa01cc001854f1e2638441c085eb0089004606a82dd000a058c0008ee7028a00361a28010800b003406a8e110009003600280d503aa0034009804503b200b407340138276000a006c0d5001a004c0018005002a04bc4418b0d174619c407a83811292012a00ac0d5001a0014292801300520b7400c8f6f005d003600a80d4800b0354001800d000a075400d8009013a009408d401b800a075400680d500060004008811b007e01b2002c005001a0354000834500223edc08d4005801a) (q (ReplayFast.packedGroup 2 0x63406289df01b1000e0018008800b0004002800b061e000406c80a704ea095c0418e64800b149c00440038a4e00060028001000e000c00480350662048a001c001000e002c00280e9028e1a340018649023e01242988e8b0d6a00ac05b8016800b00141988000800b009c01980ee8007000c18780008007) (ReplayFast.packedGroup 0 0x461c00280030002001c08385231e0203ea003c0050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28954 : (runProg 6 (evenMask 217) (s28954,get4 s28954 0) p28954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h58 h61 h64 h76 h78 h84 h91 h95 h107 h110 h116 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s28954 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4438,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5529,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R Z1867 u116 116),Z6771,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7590 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z189 u76 76),Z4665,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1161 71),Z5658,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,Z6888,Z2041,Z2041⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7822,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4869 u76 76) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z5756 u107 107),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨Z2310,Z7079,Z2310,Z2310⟩,Z3430⟩,⟨⟨(R u7 Z716 7),Z5340,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z5848,Z1712,Z1712⟩,⟨(R u121 Z2538 121),Z7300,(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4496,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5574,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1914,Z6810,Z1914,Z1914⟩,⟨Z2854,Z7642,Z2854,Z2854⟩⟩,⟨⟨(R Z294 u78 78),Z4704,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1208 u20 20),(R Z5675 u107 107),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2070,Z6925,Z2070,Z2070⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z431 65),(R Z4891 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z5783,(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z7132 u28 28),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3519⟩,⟨⟨(R u14 Z770 14),Z5376,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1750,Z5869,Z1750,Z1750⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7418,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4576,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1067,Z5606,Z1067,Z1067⟩,⟨(R u110 Z1952 110),(R Z6841 u28 28),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2874,Z7717,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z319 71),(R Z4793 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1232,Z5692,Z1232,Z1232⟩,⟨(R u57 Z2099 57),Z6981,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u95 Z3256 95)⟩,⟨⟨Z500,Z5245,Z500,Z500⟩,⟨(R u95 (R u91 Z1590 91) 95),(R Z5806 u107 107),(R u95 (R u91 Z1590 91) 95),(R u95 (R u91 Z1590 91) 95)⟩,⟨Z2435,(R Z7165 u116 116),Z2435,Z2435⟩,Z3647⟩,⟨⟨(R u1 Z821 1),Z5394,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1788,Z6731,Z1788,Z1788⟩,⟨(R Z2660 u116 116),(R Z7466 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4246⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4616 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,Z5637,Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R Z6865 u44 44),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R (R Z7764 u28 28) u44 44) u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4841 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5715,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2186 u122 122),(R Z7049 u44 44),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3359⟩,⟨⟨(R Z647 u78 78),Z5292,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1649,Z5827,Z1649,Z1649⟩,⟨(R u110 Z2481 110),(R Z7252 u28 28),(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3795⟩,⟨⟨(R u84 Z892 84),Z5413,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1828,Z6753,Z1828,Z1828⟩,⟨(R Z2688 u20 20),Z7516,(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4456,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z958 91),Z5549,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1871,(R Z6783 u28 28),Z1871,Z1871⟩,⟨Z2826,(R Z7594 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4674,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5663 u107 107),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2052,Z6893,Z2052,Z2052⟩,⟨(R u57 Z3021 57),(R Z7827 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,(R (R Z4874 u76 76) u107 107),Z387,Z387⟩,⟨(R u91 Z1421 91),Z5766,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7084,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3471⟩,⟨⟨(R u71 Z736 71),Z5353,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1724,Z5854,Z1724,Z1724⟩,⟨(R u121 Z2547 121),(R Z7322 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4506,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5584,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1922,Z6817,Z1922,Z1922⟩,⟨Z2858,(R (R Z7650 u28 28) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R Z298 u78 78),Z4716,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u84 Z1215 84),Z5680,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2075,Z6934,Z2075,Z2075⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u14 Z452 14),(R Z4895 u76 76),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u95 Z1485 95),Z5787,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u110 (R Z2396 u78 78) 110),Z7145,(R u110 (R Z2396 u78 78) 110),(R u110 (R Z2396 u78 78) 110)⟩,Z3546⟩,⟨⟨Z783,Z5380,Z783,Z783⟩,⟨Z1757,Z6713,Z1757,Z1757⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7427,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4584,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1074,Z5616,Z1074,Z1074⟩,⟨(R u110 Z1959 110),(R Z6845 u28 28),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2878,(R Z7742 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z324 71),(R Z4797 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1245 57),Z5696,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2128 121),(R Z6995 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3318⟩,⟨⟨(R Z519 u27 27),Z5257,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u95 Z1595 95),(R Z5811 u107 107),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨(R Z2448 u107 107),Z7171,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3663⟩,⟨⟨(R u65 Z845 65),Z5400,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,Z6736,Z1797,Z1797⟩,⟨(R Z2664 u116 116),(R Z7472 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4272⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4631,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1125 u118 118),Z5642,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1997 7),Z6869,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),(R (R Z7768 u28 28) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4848 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1328,Z5736,Z1328,Z1328⟩,⟨(R (R Z2212 u44 44) u171 171),Z7056,(R (R Z2212 u44 44) u171 171),(R (R Z2212 u44 44) u171 171)⟩,Z3380⟩,⟨⟨(R u14 Z653 14),Z5298,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u1 Z1666 1),Z5834,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2487,Z7265,Z2487,Z2487⟩,Z3821⟩,⟨⟨(R u84 Z902 84),Z5417,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1837,Z6758,Z1837,Z1837⟩,⟨Z2719,(R Z7528 u28 28),Z2719,Z2719⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4464,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1001 84),(R Z5557 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1894,Z6790,Z1894,Z1894⟩,⟨Z2834,Z7613,Z2834,Z2834⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4684,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5667,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2057,(R Z6897 u44 44),Z2057,Z2057⟩,⟨(R u121 Z3045 121),(R Z7843 u44 44),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4881 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1427 91),Z5773,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u110 Z2330 110),(R Z7097 u28 28),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3495⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z5357,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1734,Z5858,Z1734,Z1734⟩,⟨Z2556,(R (R Z7360 u28 28) u116 116),Z2556,Z2556⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4528,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,(R Z5589 u107 107),Z1032,Z1032⟩,⟨Z1928,Z6823,Z1928,Z1928⟩,⟨Z2863,(R Z7671 u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z308 7),Z4732,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1221 84),Z5684,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2079,(R Z6942 u44 44),Z2079,Z2079⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨Z476,(R Z4901 u76 76),Z476,Z476⟩,⟨(R u95 (R u91 Z1580 91) 95),(R Z5797 u107 107),(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,⟨Z2407,Z7153,Z2407,Z2407⟩,Z3613⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z5384 u107 107),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1761,Z6717,Z1761,Z1761⟩,⟨Z2623,(R Z7447 u28 28),Z2623,Z2623⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4600 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R Z5622 u107 107),Z1079,Z1079⟩,⟨(R u110 Z1968 110),Z6857,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2897,(R Z7749 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z328 71),(R Z4826 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1271 121),Z5700,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R Z6999 u28 28) u116 116),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,Z3325⟩,⟨⟨Z548,Z5264,Z548,Z548⟩,⟨Z1606,(R Z5815 u107 107),Z1606,Z1606⟩,⟨(R Z2452 u107 107),(R Z7198 u44 44),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3690⟩,⟨⟨(R u65 Z856 65),Z5405,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1816 u107 107),Z6742,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2669,(R (R Z7484 u44 44) u116 116),Z2669,Z2669⟩,Z4292⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4643,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1129,Z5648,Z1129,Z1129⟩,⟨(R u71 Z2013 71),(R (R Z6879 u44 44) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),(R Z7801 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4860 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5741,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2285,(R Z7064 u44 44),Z2285,Z2285⟩,Z3386⟩,⟨⟨(R (R (R (R u14 Z675 14) u30 30) u46 46) u142 142),Z5308,(R (R (R (R u14 Z675 14) u30 30) u46 46) u142 142),(R (R (R (R u14 Z675 14) u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1694 65),Z5839,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u110 Z2495 110),(R Z7274 u44 44),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3854⟩,⟨⟨(R u84 Z906 84),Z5521,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1849,(R Z6762 u116 116),Z1849,Z1849⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7568 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4490,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1008 84),Z5566,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1903,Z6803,Z1903,Z1903⟩,⟨Z2848,(R Z7633 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z270,Z4696,Z270,Z270⟩,⟨Z1202,Z5671,Z1202,Z1202⟩,⟨Z2064,Z6917,Z2064,Z2064⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7850 u44 44),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4887 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1438 84),Z5778,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2339,(R Z7124 u44 44),Z2339,Z2339⟩,Z3503⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z5361,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1741,Z5862,Z1741,Z1741⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7392 u44 44),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4554 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,Z5593,Z1046,Z1046⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6835 u44 44),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2868,(R Z7696 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z315 7),(R Z4783 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1225 84),Z5688,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2083,(R Z6961 u28 28),Z2083,Z2083⟩,(R (R (R (R Z3234 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨(R (R Z489 u76 76) u78 78),Z5206,(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨(R u95 (R u91 Z1585 91) 95),(R Z5802 u107 107),(R u95 (R u91 Z1585 91) 95),(R u95 (R u91 Z1585 91) 95)⟩,⟨Z2420,Z7158,Z2420,Z2420⟩,Z3641⟩,⟨⟨Z811,(R Z5388 u107 107),Z811,Z811⟩,⟨Z1765,Z6725,Z1765,Z1765⟩,⟨Z2655,Z7461,Z2655,Z2655⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4612 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5628,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1984 7),(R Z6861 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7754 u28 28),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4837 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),Z5704,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 Z2173 110),(R Z7020 u116 116),(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3352⟩,⟨⟨(R u14 Z609 14),(R Z5283 u107 107),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5823,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z7244 u44 44),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,Z3750⟩,⟨⟨Z882,Z5409,Z882,Z882⟩,⟨Z1821,(R Z6746 u116 116),Z1821,Z1821⟩,⟨Z2677,Z7505,Z2677,Z2677⟩,Z4306⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4654,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1141 7),Z5653,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),Z6884,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),(R (R Z7813 u44 44) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4865 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u95 (R u91 Z1374 91) 95),Z5748,(R u95 (R u91 Z1374 91) 95),(R u95 (R u91 Z1374 91) 95)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7075,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3424⟩,⟨⟨Z705,(R Z5331 u107 107),Z705,Z705⟩,⟨(R u65 Z1701 65),Z5843,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),(R (R Z7288 u44 44) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z3984 u76 76)⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z5525,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1857,Z6766,Z1857,Z1857⟩,⟨Z2761,Z7577,Z2761,Z2761⟩,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4440,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z947 84),Z5530,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1868 u116 116),Z6772,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7591 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z194,Z4666,Z194,Z194⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5659,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2042,Z6889,Z2042,Z2042⟩,⟨Z3018,(R Z7823 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4870 u76 76) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u95 (R u91 Z1385 91) 95),(R Z5759 u107 107),(R u95 (R u91 Z1385 91) 95),(R u95 (R u91 Z1385 91) 95)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7080 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3443⟩,⟨⟨(R u7 Z720 7),Z5346,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1717,Z5849,Z1717,Z1717⟩,⟨(R u121 Z2541 121),Z7301,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4502,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5575,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1919,Z6813,Z1919,Z1919⟩,⟨Z2855,(R Z7645 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R Z295 u78 78),Z4706,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u84 Z1209 84),(R Z5677 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2072,Z6926,Z2072,Z2072⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z436,(R Z4892 u76 76),Z436,Z436⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),Z5784,(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R (R Z7133 u28 28) u44 44),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3521⟩,⟨⟨(R u14 Z771 14),Z5377,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1752,Z5870,Z1752,Z1752⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7419 u44 44),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,(R Z4040 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4581,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1070,Z5612,Z1070,Z1070⟩,⟨Z1954,(R Z6842 u28 28),Z1954,Z1954⟩,⟨Z2875,Z7722,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z320 71),(R Z4794 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,Z5693,Z1235,Z1235⟩,⟨(R u121 Z2117 121),(R Z6988 u44 44),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u95 Z3257 95)⟩,⟨⟨(R Z514 u27 27),Z5247,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u95 (R u91 Z1591 91) 95),(R Z5808 u107 107),(R u95 (R u91 Z1591 91) 95),(R u95 (R u91 Z1591 91) 95)⟩,⟨Z2437,Z7166,Z2437,Z2437⟩,Z3649⟩,⟨⟨(R u1 Z823 1),Z5395,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,Z6733,Z1790,Z1790⟩,⟨(R Z2661 u116 116),Z7469,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4618 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,Z5638,Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z6866,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2929 u116 116) u128 128),(R (R Z7765 u28 28) u44 44),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4842 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5722 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2204,(R Z7051 u116 116),Z2204,Z2204⟩,Z3372⟩,⟨⟨(R Z649 u78 78),Z5293,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5830,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u110 Z2482 110),(R (R Z7253 u28 28) u44 44),(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3799⟩,⟨⟨(R u84 Z894 84),Z5414,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1830,(R Z6754 u28 28),Z1830,Z1830⟩,⟨(R Z2689 u20 20),(R Z7518 u44 44),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z4384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4460,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z997 84),(R Z5552 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1877,Z6785,Z1877,Z1877⟩,⟨Z2827,(R (R Z7595 u28 28) u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4676,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),Z5664,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2053,Z6894,Z2053,Z2053⟩,⟨(R u57 Z3029 57),(R (R Z7828 u44 44) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4875 u76 76) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5767,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R u110 Z2323 110),(R Z7085 u28 28),(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3472⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z5354 u107 107),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1726,Z5855,Z1726,Z1726⟩,⟨(R u121 Z2548 121),Z7352,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4508,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z5586,Z1023,Z1023⟩,⟨Z1923,Z6818,Z1923,Z1923⟩,⟨Z2859,Z7660,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z304 7),Z4722,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1217,Z5681,Z1217,Z1217⟩,⟨Z2076,(R Z6936 u28 28),Z2076,Z2076⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R u14 Z453 14),(R Z4896 u76 76),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u95 Z1487 95),Z5788,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2401,(R Z7148 u44 44),Z2401,Z2401⟩,Z3547⟩,⟨⟨Z804,Z5381,Z804,Z804⟩,⟨Z1758,Z6714,Z1758,Z1758⟩,⟨Z2613,Z7437,Z2613,Z2613⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4586,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1075,(R Z5619 u107 107),Z1075,Z1075⟩,⟨(R u110 Z1961 110),(R (R Z6846 u28 28) u116 116),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2884,(R Z7743 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z325 71),(R Z4798 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5697,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2131 u107 107),(R Z6996 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3319⟩,⟨⟨(R u91 Z531 91),(R Z5259 u107 107),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u95 (R u91 Z1597 91) 95),(R Z5812 u107 107),(R u95 (R u91 Z1597 91) 95),(R u95 (R u91 Z1597 91) 95)⟩,⟨(R Z2449 u107 107),(R Z7172 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3665⟩,⟨⟨(R u65 Z847 65),Z5401,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1813 u107 107),(R Z6738 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2665,(R Z7475 u44 44),Z2665,Z2665⟩,Z4276⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4632,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5645,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2007 71),(R Z6874 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),Z7798,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4853 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5738,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2279,(R Z7058 u28 28),Z2279,Z2279⟩,Z3382⟩,⟨⟨(R u14 Z654 14),Z5299,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u1 Z1672 1),Z5835,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,Z7267,Z2489,Z2489⟩,Z3823⟩,⟨⟨(R u84 Z903 84),Z5509,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1845,Z6759,Z1845,Z1845⟩,⟨Z2735,(R (R Z7529 u28 28) u116 116),Z2735,Z2735⟩,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4476,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1002 84),Z5560,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1895,(R Z6791 u116 116),Z1895,Z1895⟩,⟨Z2836,(R Z7614 u44 44),Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4686,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,Z5668,Z1182,Z1182⟩,⟨Z2059,Z6898,Z2059,Z2059⟩,⟨(R u121 Z3046 121),(R (R Z7844 u44 44) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4882 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5775,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2332,(R Z7105 u116 116),Z2332,Z2332⟩,Z3498⟩,⟨⟨(R u71 Z746 71),Z5358,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1735,Z5859,Z1735,Z1735⟩,⟨Z2560,(R Z7375 u116 116),Z2560,Z2560⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4540,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1038,Z5590,Z1038,Z1038⟩,⟨Z1931,Z6826,Z1931,Z1931⟩,⟨Z2864,Z7672,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z309 7),(R Z4768 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1222,Z5685,Z1222,Z1222⟩,⟨Z2080,Z6943,Z2080,Z2080⟩,Z3211⟩,⟨⟨Z486,(R Z4903 u76 76),Z486,Z486⟩,⟨(R u95 Z1582 95),(R Z5799 u107 107),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2408,(R Z7154 u44 44),Z2408,Z2408⟩,Z3632⟩,⟨⟨(R Z808 u78 78),(R Z5385 u107 107),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1762,Z6719,Z1762,Z1762⟩,⟨Z2632,(R (R Z7449 u28 28) u44 44),Z2632,Z2632⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4602 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R Z5623 u107 107),Z1082,Z1082⟩,⟨(R Z1973 u118 118),Z6858,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z7750 u28 28) u44 44),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4832 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5701,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z7009,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,Z3326⟩,⟨⟨Z551,Z5266,Z551,Z551⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z5816 u107 107),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R Z2453 u107 107),Z7199,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3691⟩,⟨⟨Z859,Z5406,Z859,Z859⟩,⟨(R Z1817 u107 107),Z6743,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2671,Z7487,Z2671,Z2671⟩,Z4296⟩⟩,⟨⟨⟨Z163,Z4644,Z163,Z163⟩,⟨(R u7 Z1132 7),Z5649,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R Z6880 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7808 u44 44),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4862 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u95 (R u91 Z1368 91) 95),Z5744,(R u95 (R u91 Z1368 91) 95),(R u95 (R u91 Z1368 91) 95)⟩,⟨(R Z2289 u107 107),Z7068,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3388⟩,⟨⟨(R (R (R (R u14 Z676 14) u30 30) u46 46) u142 142),Z5309,(R (R (R (R u14 Z676 14) u30 30) u46 46) u142 142),(R (R (R (R u14 Z676 14) u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1695 65),Z5840,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2498,(R Z7276 u116 116),Z2498,Z2498⟩,Z3866⟩,⟨⟨Z908,Z5522,Z908,Z908⟩,⟨Z1851,Z6763,Z1851,Z1851⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7570,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4491,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1010 84),Z5570,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1905,Z6805,Z1905,Z1905⟩,⟨Z2850,Z7636,Z2850,Z2850⟩⟩,⟨⟨Z285,Z4698,Z285,Z285⟩,⟨(R Z1203 u20 20),(R Z5672 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2067,Z6918,Z2067,Z2067⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z7851 u44 44) u116 116),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4888 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,Z5779,Z1447,Z1447⟩,⟨(R Z2347 u125 125),(R Z7129 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3505⟩,⟨⟨Z758,Z5362,Z758,Z758⟩,⟨Z1744,Z5864,Z1744,Z1744⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7404,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4568,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1053,Z5595,Z1053,Z1053⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6836,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2869,Z7713,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z316 7),(R Z4787 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1226 84),Z5689,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2086 57),(R Z6972 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R (R Z3235 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨(R Z490 u76 76),Z5233,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u95 (R u91 Z1586 91) 95),(R Z5803 u107 107),(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,⟨Z2423,(R Z7159 u44 44),Z2423,Z2423⟩,Z3642⟩,⟨⟨(R u1 Z814 1),(R Z5389 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,(R Z6727 u44 44),Z1770,Z1770⟩,⟨Z2656,Z7462,Z2656,Z2656⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4613 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5630,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1986 7),Z6862,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2914,(R (R Z7759 u28 28) u44 44),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z333 71),(R Z4838 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1280 121),Z5705,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 Z2175 110),(R Z7025 u116 116),(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3353⟩,⟨⟨Z625,Z5287,Z625,Z625⟩,⟨(R u95 Z1637 95),Z5824,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z7247,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,Z3753⟩,⟨⟨Z884,Z5410,Z884,Z884⟩,⟨Z1822,Z6748,Z1822,Z1822⟩,⟨Z2678,Z7506,Z2678,Z2678⟩,Z4307⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4655,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1145 7),(R Z5654 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),Z6885,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R Z7815 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4866 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1375 91),Z5750,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7076,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3425⟩,⟨⟨(R u7 Z707 7),Z5334,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),Z5845,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),Z7293,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z3988 u76 76)⟩,⟨⟨(R Z940 u20 20),Z5526,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1859,Z6767,Z1859,Z1859⟩,⟨Z2764,(R Z7578 u28 28),Z2764,Z2764⟩,Z4428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4448,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5540,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R Z1869 u116 116),Z6773,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2771 u125 125),(R Z7592 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4667,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),Z5660,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2044,Z6890,Z2044,Z2044⟩,⟨(R u57 Z3019 57),Z7824,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4871 u76 76) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u95 (R u91 Z1386 91) 95),(R Z5760 u107 107),(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7081,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3445⟩,⟨⟨(R u7 Z723 7),Z5350,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1718,Z5850,Z1718,Z1718⟩,⟨(R u121 Z2542 121),(R Z7303 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4008 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4504,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5576,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1920,(R Z6814 u44 44),Z1920,Z1920⟩,⟨Z2856,(R (R Z7648 u28 28) u44 44),Z2856,Z2856⟩⟩,⟨⟨Z296,Z4708,Z296,Z296⟩,⟨Z1212,(R Z5678 u107 107),Z1212,Z1212⟩,⟨Z2073,(R Z6928 u44 44),Z2073,Z2073⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z440,(R Z4893 u76 76),Z440,Z440⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5785,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z7134 u28 28),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3524⟩,⟨⟨(R u14 Z774 14),Z5378,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1754,Z5871,Z1754,Z1754⟩,⟨(R (R Z2610 u116 116) u122 122),Z7420,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4582,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1072,Z5613,Z1072,Z1072⟩,⟨(R u110 Z1955 110),(R Z6843 u28 28),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2876,(R Z7732 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z321 71),(R Z4795 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),Z5694,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),Z6991,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z515,Z5255,Z515,Z515⟩,⟨(R u95 (R u91 Z1592 91) 95),(R Z5809 u107 107),(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,⟨Z2441,(R (R Z7168 u44 44) u116 116),Z2441,Z2441⟩,Z3651⟩,⟨⟨(R u65 Z840 65),Z5397,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,Z6734,Z1791,Z1791⟩,⟨(R Z2662 u116 116),(R Z7470 u44 44),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4262⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4624,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,Z5640,Z1114,Z1114⟩,⟨(R u7 Z1995 7),(R Z6867 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z7766 u28 28) u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4843 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5723 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2207,Z7053,Z2207,Z2207⟩,Z3373⟩,⟨⟨(R Z650 u78 78),Z5294,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1659,Z5832,Z1659,Z1659⟩,⟨(R u110 Z2484 110),(R Z7254 u28 28),(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z3800⟩,⟨⟨Z897,Z5415,Z897,Z897⟩,⟨Z1831,Z6756,Z1831,Z1831⟩,⟨(R Z2691 u20 20),Z7521,(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R Z4386 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4462,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z998 84),(R Z5553 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1879,Z6786,Z1879,Z1879⟩,⟨Z2830,(R Z7596 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4680,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5665,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2055,Z6895,Z2055,Z2055⟩,⟨(R u57 Z3030 57),(R Z7830 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4876 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1424 91),Z5770,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u110 Z2325 110),Z7088,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3488⟩,⟨⟨(R u71 Z740 71),Z5355,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1729,Z5856,Z1729,Z1729⟩,⟨(R u121 Z2550 121),(R (R Z7358 u28 28) u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4510,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,Z5587,Z1027,Z1027⟩,⟨Z1924,(R Z6819 u28 28),Z1924,Z1924⟩,⟨Z2860,Z7667,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z305 7),Z4724,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1219 84),Z5682,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2077,Z6939,Z2077,Z2077⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨Z456,(R Z4898 u76 76),Z456,Z456⟩,⟨Z1490,(R Z5793 u107 107),Z1490,Z1490⟩,⟨Z2402,Z7149,Z2402,Z2402⟩,Z3550⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z5382 u107 107),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1759,Z6715,Z1759,Z1759⟩,⟨Z2619,(R Z7440 u44 44),Z2619,Z2619⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4594 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R Z5620 u107 107),Z1076,Z1076⟩,⟨Z1963,(R Z6847 u28 28),Z1963,Z1963⟩,⟨Z2885,(R (R Z7744 u28 28) u44 44),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4817 u76 76) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1268 121),Z5698,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2136,(R (R Z6997 u28 28) u44 44),Z2136,Z2136⟩,Z3321⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5262,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u95 (R u91 Z1598 91) 95),(R Z5813 u107 107),(R u95 (R u91 Z1598 91) 95),(R u95 (R u91 Z1598 91) 95)⟩,⟨(R Z2450 u107 107),(R Z7192 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3670⟩,⟨⟨(R u65 Z849 65),Z5403,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,Z6740,Z1814,Z1814⟩,⟨Z2667,Z7480,Z2667,Z2667⟩,(R Z4278 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4636,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5646,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2010 71),(R Z6876 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),(R Z7799 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4854 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5739,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2280,Z7061,Z2280,Z2280⟩,Z3384⟩,⟨⟨(R u14 Z657 14),Z5301,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1689 65),Z5837,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u110 Z2491 110),(R Z7270 u116 116),(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3824⟩,⟨⟨(R u84 Z904 84),(R Z5512 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1846,(R Z6760 u44 44),Z1846,Z1846⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7547,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4478 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1004 84),Z5562,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1897,Z6794,Z1897,Z1897⟩,⟨Z2838,(R Z7616 u116 116),Z2838,Z2838⟩⟩,⟨⟨Z247,Z4688,Z247,Z247⟩,⟨Z1191,Z5669,Z1191,Z1191⟩,⟨Z2061,(R Z6899 u116 116),Z2061,Z2061⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7847,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4883 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1431 84),Z5776,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2334,(R Z7108 u28 28),Z2334,Z2334⟩,Z3500⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z5359,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1736,Z5860,Z1736,Z1736⟩,⟨Z2576,Z7378,Z2576,Z2576⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨Z35,Z4544,Z35,Z35⟩,⟨Z1041,Z5591,Z1041,Z1041⟩,⟨Z1937,Z6828,Z1937,Z1937⟩,⟨Z2865,(R (R Z7683 u44 44) u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z312 7),(R Z4774 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1223,Z5686,Z1223,Z1223⟩,⟨Z2081,Z6953,Z2081,Z2081⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z5198,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R u95 Z1583 95),(R Z5800 u107 107),(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨Z2411,Z7155,Z2411,Z2411⟩,Z3633⟩,⟨⟨(R Z809 u76 76),(R Z5386 u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1763,Z6720,Z1763,Z1763⟩,⟨(R Z2634 u179 179),(R Z7450 u28 28),(R Z2634 u179 179),(R Z2634 u179 179)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4604 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,(R Z5624 u107 107),Z1088,Z1088⟩,⟨Z1977,(R Z6859 u44 44),Z1977,Z1977⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7752 u28 28) u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4833 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5702,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7014 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3327⟩,⟨⟨Z557,Z5275,Z557,Z557⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z5819,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2454,(R Z7217 u28 28),Z2454,Z2454⟩,Z3694⟩,⟨⟨Z864,Z5407,Z864,Z864⟩,⟨Z1818,(R Z6744 u44 44),Z1818,Z1818⟩,⟨Z2672,(R Z7491 u28 28),Z2672,Z2672⟩,Z4300⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4650,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1135 7),Z5650,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R Z6881 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R Z7810 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4863 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u95 (R u91 Z1372 91) 95),Z5745,(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,⟨(R (R Z2290 u76 76) u107 107),Z7070,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3390⟩,⟨⟨(R (R (R (R u14 Z677 14) u30 30) u46 46) u142 142),Z5310,(R (R (R (R u14 Z677 14) u30 30) u46 46) u142 142),(R (R (R (R u14 Z677 14) u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1698 65),Z5841,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2505 u128 128),(R Z7285 u116 116),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3868⟩,⟨⟨Z909,(R Z5523 u107 107),Z909,Z909⟩,⟨Z1853,Z6764,Z1853,Z1853⟩,⟨Z2757,Z7571,Z2757,Z2757⟩,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4492,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1013 84),Z5572,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1909,Z6806,Z1909,Z1909⟩,⟨Z2852,Z7637,Z2852,Z2852⟩⟩,⟨⟨Z289,Z4700,Z289,Z289⟩,⟨(R Z1205 u20 20),(R Z5673 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2068,Z6920,Z2068,Z2068⟩,Z3071⟩,⟨⟨(R u65 Z428 65),(R Z4889 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1464,Z5781,Z1464,Z1464⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z7130 u28 28),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3506⟩,⟨⟨(R u14 Z761 14),Z5371,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1746,Z5866,Z1746,Z1746⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7413 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4032 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4570,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1054,Z5596,Z1054,Z1054⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6838,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2872,(R Z7714 u44 44),Z2872,Z2872⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4790 u76 76) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1227 84),Z5690,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2089 57),Z6976,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3254⟩,⟨⟨(R Z491 u78 78),Z5235,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u95 Z1588 95),(R Z5804 u107 107),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨Z2425,(R Z7161 u116 116),Z2425,Z2425⟩,Z3644⟩,⟨⟨(R u1 Z817 1),Z5391,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,Z6728,Z1773,Z1773⟩,⟨Z2658,(R Z7464 u44 44),Z2658,Z2658⟩,Z4240⟩⟩,⟨⟨⟨Z88,(R Z4614 u107 107),Z88,Z88⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5632,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1987 7),Z6863,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R Z7761 u28 28) u116 116),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z334,(R Z4839 u76 76),Z334,Z334⟩,⟨Z1288,Z5706,Z1288,Z1288⟩,⟨Z2177,(R Z7031 u44 44),Z2177,Z2177⟩,Z3355⟩,⟨⟨Z644,Z5288,Z644,Z644⟩,⟨(R u95 Z1638 95),Z5825,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7249 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3756⟩,⟨⟨(R Z887 u20 20),Z5411,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1824,Z6749,Z1824,Z1824⟩,⟨Z2680,(R Z7508 u44 44),Z2680,Z2680⟩,Z4308⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4656,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1148 7),Z5655,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z6886,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R Z7819 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4867 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u95 (R u91 Z1378 91) 95),Z5752,(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨(R Z2294 u76 76),Z7077,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3427⟩,⟨⟨(R u7 Z710 7),Z5336,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z5846,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),Z7295,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z3996 u76 76)⟩,⟨⟨(R (R Z941 u20 20) u27 27),Z5527,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1862,Z6768,Z1862,Z1862⟩,⟨(R (R Z2766 u118 118) u125 125),Z7587,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4450,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5547,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R Z1870 u116 116),Z6780,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2825,(R (R Z7593 u28 28) u44 44),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4668,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),Z5661,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,(R Z6891 u28 28),Z2047,Z2047⟩,⟨(R u57 Z3020 57),(R Z7825 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z386,(R (R Z4873 u76 76) u107 107),Z386,Z386⟩,⟨(R u91 Z1391 91),Z5764,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7083,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3449⟩,⟨⟨(R u71 Z733 71),Z5352,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1723,Z5852,Z1723,Z1723⟩,⟨(R u121 Z2544 121),Z7304,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4505,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5582,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1921,Z6815,Z1921,Z1921⟩,⟨Z2857,(R Z7649 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R Z297 u78 78),Z4712,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u84 Z1213 84),(R Z5679 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2074,Z6932,Z2074,Z2074⟩,Z3107⟩,⟨⟨(R u14 Z446 14),(R Z4894 u76 76),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R u95 Z1484 95),Z5786,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R (R Z7135 u28 28) u116 116),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3545⟩,⟨⟨Z777,Z5379,Z777,Z777⟩,⟨Z1755,Z5872,Z1755,Z1755⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7424 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4583,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1073,Z5615,Z1073,Z1073⟩,⟨Z1957,(R (R Z6844 u28 28) u44 44),Z1957,Z1957⟩,⟨Z2877,(R Z7741 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z322 71),(R Z4796 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1244 57),Z5695,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),(R Z6993 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3317⟩,⟨⟨(R Z517 u27 27),Z5256,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u95 Z1594 95),(R Z5810 u107 107),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2443,(R Z7170 u116 116),Z2443,Z2443⟩,Z3661⟩,⟨⟨(R u65 Z843 65),Z5399,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1794,Z6735,Z1794,Z1794⟩,⟨(R Z2663 u116 116),Z7471,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4268⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4628,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5641,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),Z6868,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),(R Z7767 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4847 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1322,Z5730,Z1322,Z1322⟩,⟨Z2209,Z7054,Z2209,Z2209⟩,Z3375⟩,⟨⟨Z651,Z5296,Z651,Z651⟩,⟨(R u1 Z1663 1),Z5833,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,(R (R Z7255 u28 28) u116 116),Z2485,Z2485⟩,Z3818⟩,⟨⟨(R u84 Z901 84),Z5416,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1834,Z6757,Z1834,Z1834⟩,⟨(R Z2692 u20 20),(R (R Z7527 u28 28) u44 44),(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4463,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z999 84),(R Z5556 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1893,(R Z6789 u44 44),Z1893,Z1893⟩,⟨Z2832,Z7612,Z2832,Z2832⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4682,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),Z5666,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2056,Z6896,Z2056,Z2056⟩,⟨(R u57 Z3032 57),(R Z7832 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4877 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5772,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u110 Z2326 110),(R Z7093 u116 116),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3489⟩,⟨⟨(R u71 Z742 71),Z5356,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1730,Z5857,Z1730,Z1730⟩,⟨(R u121 Z2551 121),(R Z7359 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1030,Z5588,Z1030,Z1030⟩,⟨Z1925,Z6822,Z1925,Z1925⟩,⟨Z2862,Z7668,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z306 7),Z4730,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1220 84),Z5683,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2078,Z6940,Z2078,Z2078⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u14 Z459 14),(R Z4899 u76 76),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5794 u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2404,(R Z7150 u116 116),Z2404,Z2404⟩,Z3551⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z5383 u107 107),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1760,Z6716,Z1760,Z1760⟩,⟨Z2620,(R Z7446 u28 28),Z2620,Z2620⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4598 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R Z5621 u107 107),Z1077,Z1077⟩,⟨(R u110 Z1965 110),Z6856,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2888,(R (R Z7746 u28 28) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z327 71),(R Z4824 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1270 121),Z5699,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2145,(R Z6998 u28 28),Z2145,Z2145⟩,Z3322⟩,⟨⟨Z547,Z5263,Z547,Z547⟩,⟨(R u95 Z1603 95),(R Z5814 u107 107),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨Z2451,Z7195,Z2451,Z2451⟩,Z3689⟩,⟨⟨(R u65 Z854 65),Z5404,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1815 u107 107),Z6741,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2668,(R Z7483 u44 44),Z2668,Z2668⟩,Z4284⟩⟩,⟨⟨⟨Z141,Z4640,Z141,Z141⟩,⟨(R (R Z1128 u94 94) u118 118),Z5647,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2012 71),(R Z6878 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z7800,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4857 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1338 u122 122),Z5740,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2282,Z7062,Z2282,Z2282⟩,Z3385⟩,⟨⟨(R u14 Z663 14),Z5305,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1692 65),Z5838,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u110 Z2493 110),Z7273,(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3825⟩,⟨⟨(R u84 Z905 84),Z5519,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1848,Z6761,Z1848,Z1848⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7550 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4484,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1007 84),Z5564,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1900,Z6795,Z1900,Z1900⟩,⟨Z2847,Z7622,Z2847,Z2847⟩⟩,⟨⟨(R u14 Z267 14),Z4692,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1197,Z5670,Z1197,Z1197⟩,⟨Z2062,Z6900,Z2062,Z2062⟩,⟨(R u121 Z3055 121),(R (R Z7849 u44 44) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4884 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1435 84),Z5777,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2336,(R Z7118 u28 28),Z2336,Z2336⟩,Z3501⟩,⟨⟨(R u71 Z749 71),Z5360,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1740,Z5861,Z1740,Z1740⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7381 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4548,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,Z5592,Z1044,Z1044⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6831,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2866,(R (R Z7693 u28 28) u44 44),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z314 7),(R Z4782 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1224,Z5687,Z1224,Z1224⟩,⟨Z2082,(R Z6955 u44 44),Z2082,Z2082⟩,(R (R (R (R Z3233 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z5199 u107 107),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u95 (R u91 Z1584 91) 95),(R Z5801 u107 107),(R u95 (R u91 Z1584 91) 95),(R u95 (R u91 Z1584 91) 95)⟩,⟨Z2413,(R Z7156 u116 116),Z2413,Z2413⟩,Z3635⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z5387 u107 107),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1764,Z6724,Z1764,Z1764⟩,⟨Z2651,(R (R Z7451 u28 28) u116 116),Z2651,Z2651⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4610 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5627,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1981 7),Z6860,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7753 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4836 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5703,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z7017,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,Z3351⟩,⟨⟨Z599,(R Z5281 u107 107),Z599,Z599⟩,⟨(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),Z5821,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2463,(R Z7223 u44 44),Z2463,Z2463⟩,Z3696⟩,⟨⟨Z873,Z5408,Z873,Z873⟩,⟨Z1819,Z6745,Z1819,Z1819⟩,⟨Z2674,(R Z7502 u28 28),Z2674,Z2674⟩,Z4304⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4652,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1139 7),Z5652,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),(R Z6883 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),(R Z7812 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4864 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u95 (R u91 Z1373 91) 95),Z5746,(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7072 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3422⟩,⟨⟨(R (R (R (R u14 Z678 14) u30 30) u46 46) u142 142),Z5312,(R (R (R (R u14 Z678 14) u30 30) u46 46) u142 142),(R (R (R (R u14 Z678 14) u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1700 65),Z5842,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,(R Z7287 u44 44),Z2507,Z2507⟩,(R Z3895 u76 76)⟩,⟨⟨Z915,Z5524,Z915,Z915⟩,⟨Z1855,Z6765,Z1855,Z1855⟩,⟨Z2758,Z7572,Z2758,Z2758⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4494,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1017 84),Z5573,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1911,(R Z6808 u28 28),Z1911,Z1911⟩,⟨Z2853,(R Z7639 u44 44),Z2853,Z2853⟩⟩,⟨⟨Z292,Z4702,Z292,Z292⟩,⟨(R Z1207 u20 20),(R Z5674 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2069,(R Z6922 u28 28),Z2069,Z2069⟩,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z430 65),(R Z4890 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z5782,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z7131 u28 28),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3517⟩,⟨⟨Z768,Z5374,Z768,Z768⟩,⟨Z1749,Z5868,Z1749,Z1749⟩,⟨Z2596,Z7416,Z2596,Z2596⟩,(R Z4036 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4571,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1058,Z5597,Z1058,Z1058⟩,⟨Z1951,(R Z6840 u28 28),Z1951,Z1951⟩,⟨Z2873,(R Z7716 u116 116),Z2873,Z2873⟩⟩,⟨⟨(R u71 Z318 71),(R Z4791 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1228,Z5691,Z1228,Z1228⟩,⟨(R u57 Z2095 57),(R Z6978 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u95 Z3255 95)⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R Z5238 u107 107),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R u95 Z1589 95),(R Z5805 u107 107),(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨Z2427,(R Z7163 u44 44),Z2427,Z2427⟩,Z3645⟩,⟨⟨(R u1 Z819 1),Z5393,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1787,Z6730,Z1787,Z1787⟩,⟨Z2659,Z7465,Z2659,Z2659⟩,Z4244⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4615 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,Z5636,Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z6864,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z7763 u28 28) u44 44),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4840 u76 76) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5707,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u110 Z2180 110),(R Z7043 u28 28),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3357⟩,⟨⟨(R Z646 u78 78),Z5290,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u95 Z1640 95),Z5826,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R Z7250 u28 28),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,Z3757⟩,⟨⟨(R u84 Z891 84),Z5412,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1825,Z6752,Z1825,Z1825⟩,⟨Z2683,Z7511,Z2683,Z2683⟩,Z4372⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4660,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1158 71),Z5657,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z6887,Z2030,Z2030⟩,⟨(R u121 Z2963 121),(R Z7821 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4868 u76 76) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u95 (R u91 Z1379 91) 95),(R Z5754 u107 107),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨Z2295,(R Z7078 u44 44),Z2295,Z2295⟩,Z3428⟩,⟨⟨(R u7 Z714 7),Z5338,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,Z5847,Z1706,Z1706⟩,⟨(R u121 Z2535 121),(R Z7297 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4002 u76 76)⟩,⟨⟨(R (R Z942 u20 20) u27 27),Z5528,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R Z1865 u116 116),(R Z6769 u28 28),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7589 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4434 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28954 ok28954)
