import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s20616 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412535047308448284716) (lf 155653) (lf 155653)) (node (lf 90068884478223274941366282) (lf 999876089398525960) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 696403) (lf 774704907143184412)) (node (node (lf 81605370723245044590002182) (lf 8265096207105371308084) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550856883) (lf 7969687071156861091852) (lf 12550856883) (lf 12550856883)) (lf 6510338139) (lf 918834388870463542)) (node (node (lf 14564139159) (lf 1026920777712959542) (lf 14564139159) (lf 14564139159)) (node (lf 864793395117523100) (lf 7010510430214329516058) (lf 864793395117523100) (lf 864793395117523100)) (lf 62129454243941) (lf 1080976070084001868)) (node (node (lf 15100813469) (lf 1008918473831350348) (lf 15100813469) (lf 15100813469)) (node (lf 125907840311429) (lf 999917876880851032) (lf 125907840311429) (lf 125907840311429)) (lf 3227907) (lf 8855211860285916020764))) (node (node (node (lf 1597587) (lf 9150503889449974857772) (lf 1597587) (lf 1597587)) (node (lf 26391299260428) (lf 891797393312530440) (lf 26391299260428) (lf 26391299260428)) (lf 118761551708356) (lf 85769020735499)) (node (node (lf 1140957193) (lf 8486529193584326639668) (lf 1140957193) (lf 1140957193)) (node (lf 34088551858198) (lf 8781442889593360089100) (lf 34088551858198) (lf 34088551858198)) (lf 1843297) (lf 1035927979182309430)) (node (node (lf 120409073885339) (lf 8265096210403906191418) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911309487) (lf 8781650062872800903194) (lf 105015911309487) (lf 105015911309487)) (lf 7584211047) (lf 1117009264881107028)) (node (node (lf 1351717) (lf 8855446078252865290324) (lf 1351717) (lf 1351717)) (lf 50032947060803) (lf 3293455) (lf 8412535038512355262492))) (node (node (node (lf 73735) (lf 9150611975841031946284) (lf 73735) (lf 73735)) (node (lf 11745452199) (lf 101166478606344) (lf 11745452199) (lf 11745452199)) (lf 6510288981) (lf 1035922481624170540)) (node (node (lf 3422740499) (lf 8855274924974350483510) (lf 3422740499) (lf 3422740499)) (node (lf 12953526455) (lf 6272613642368306118676) (lf 12953526455) (lf 12953526455)) (lf 15369789635) (lf 102263910383674)) (node (node (lf 88521223397525) (lf 8412634137495366893632) (lf 88521223397525) (lf 88521223397525)) (node (lf 869299194036617376) (lf 909828290939273254) (lf 869299194036617376) (lf 869299194036617376)) (lf 7584202800) (lf 1035951066443415563)) (node (node (lf 15369281669) (lf 9150612001129799385178) (lf 15369281669) (lf 15369281669)) (lf 42336164282380) (lf 3162411) (lf 9150503880653881835548))) (node (node (node (lf 1155211) (lf 8486340042399976734772) (lf 1155211) (lf 1155211)) (node (lf 16174686381) (lf 999903577189629960) (lf 16174686381) (lf 16174686381)) (lf 50033349713947) (lf 1008905281906409524)) (node (node (lf 12147925139) (lf 8043735279319965663286) (lf 12147925139) (lf 12147925139)) (node (lf 34638576050203) (lf 891813891356016662) (lf 34638576050203) (lf 34638576050203)) (lf 125909249589412) (lf 1026926274868150283)) (node (node (lf 10671579287) (lf 8855464081656258527296) (lf 10671579287) (lf 10671579287)) (node (lf 46734412128323) (lf 7305766430581369323562) (lf 46734412128323) (lf 46734412128323)) (lf 136356019617974) (lf 1117019159478976523)) (node (node (lf 12416589991) (lf 1080989262411546724) (lf 12416589991) (lf 12416589991)) (lf 14966972619) (lf 3342667) (lf 1035913683316555804)))) (node (node (node (node (lf 1106053) (lf 9150422824656682041388) (lf 1106053) (lf 1106053)) (node (lf 783720904639398026) (lf 101165136265224) (lf 783720904639398026) (lf 783720904639398026)) (lf 6107586627) (lf 819740897712504843)) (node (node (lf 1433745) (lf 8855392017465150701620) (lf 1433745) (lf 1433745)) (node (lf 29140480991253) (lf 7969714092754625363980) (lf 29140480991253) (lf 29140480991253)) (lf 6510338127) (lf 954863185889493046)) (node (node (lf 118757994446996) (lf 8855473083357955145782) (lf 118757994446996) (lf 118757994446996)) (node (lf 35738356211759) (lf 828759098794573850) (lf 35738356211759) (lf 35738356211759)) (lf 1621357445551800420) (lf 981901276328181844)) (node (node (lf 2885984291) (lf 8855464088253328293964) (lf 2885984291) (lf 2885984291)) (node (lf 6912794691) (lf 8191246185913173721150) (lf 6912794691) (lf 6912794691)) (lf 3350935) (lf 7822230220953321111580))) (node (node (node (lf 4630585349) (lf 954857686116761644) (lf 4630585349) (lf 4630585349)) (node (lf 3288719403) (lf 765699900402040840) (lf 3288719403) (lf 3288719403)) (lf 118761551593620) (lf 1116978477548142603)) (node (node (lf 3288473609) (lf 1035926877456089140) (lf 3288473609) (lf 3288473609)) (node (lf 100617327796375) (lf 999900281742016524) (lf 100617327796375) (lf 100617327796375)) (lf 6510329888) (lf 1116992772206690358)) (node (node (lf 8043618172539944263818) (lf 9150566947541339553850) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299327646) (lf 8191327234213792120864) (lf 864796144299327646) (lf 864796144299327646)) (lf 7449960527) (lf 1008926172627337306)) (node (node (lf 55528894341157) (lf 9150611997831264501844) (lf 55528894341157) (lf 55528894341157)) (lf 99739700883462732043010058) (lf 3293463) (lf 9150404801462079504412))) (node (node (node (lf 1237127) (lf 9150666019036560490540) (lf 1237127) (lf 1237127)) (node (lf 16040452263) (lf 999892582073188360) (lf 16040452263) (lf 16040452263)) (lf 15101272277) (lf 1116987273641295883)) (node (node (lf 10403111059) (lf 8265006136212335362102) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 6494019607249497178132) (lf 16711622839) (lf 16711622839)) (lf 1035953273856082082) (lf 1116994971229945914)) (node (node (lf 2214846487) (lf 8486457142587358347328) (lf 2214846487) (lf 2214846487)) (node (lf 6644359235) (lf 909818391173873702) (lf 6644359235) (lf 6644359235)) (lf 679987) (lf 1117015860944044043)) (node (node (lf 10847144907794593103878) (lf 9150666044325327929434) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 13758931085) (lf 3309867) (lf 8855392004271011168284))) (node (node (node (lf 1155085) (lf 8265006135112823734324) (lf 1155085) (lf 1155085)) (node (lf 8855301943827497320592) (lf 1071965570347876360) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 50033282596890) (lf 1035926879670681652)) (node (node (lf 12147990677) (lf 954863183674900534) (lf 12147990677) (lf 12147990677)) (node (lf 32438948806682) (lf 1071957876451164182) (lf 32438948806682) (lf 32438948806682)) (lf 61029942616103) (lf 1035933476740448320)) (node (node (lf 14966579351) (lf 9150620994035402981440) (lf 14966579351) (lf 14966579351)) (node (lf 14295802051) (lf 8781541985277836836906) (lf 14295802051) (lf 14295802051)) (lf 991320) (lf 136348770959466)) (node (node (lf 11812520100) (lf 1117019159479009382) (lf 11812520100) (lf 11812520100)) (lf 16174932173) (lf 3309929) (lf 6715425585324827770924)))) (node (node (node (node (lf 1597573) (lf 864785693569187884) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 999881586956746760) (lf 1417261) (lf 1417261)) (lf 14698569923) (lf 864776894657298443)) (node (node (lf 1695883) (lf 8486484157588052852788) (lf 1695883) (lf 1695883)) (node (lf 3557064724) (lf 8191102043237306908684) (lf 3557064724) (lf 3557064724)) (lf 778271) (lf 1008906381149601846)) (node (node (lf 118759605141652) (lf 9150666024534118629430) (lf 118759605141652) (lf 118759605141652)) (node (lf 4228341815) (lf 909828290133966874) (lf 4228341815) (lf 4228341815)) (lf 60480320979018) (lf 1026937272333533268)) (node (node (lf 11476967587) (lf 1117004865827848268) (lf 11476967587) (lf 11476967587)) (node (lf 15503843527) (lf 8781623065464292442182) (lf 15503843527) (lf 15503843527)) (lf 3293449) (lf 8855247889082935050268))) (node (node (node (lf 10000375941) (lf 9150566939844758159404) (lf 10000375941) (lf 10000375941)) (node (lf 4228243499) (lf 855774093314916360) (lf 4228243499) (lf 4228243499)) (lf 5973270551) (lf 837764098019508268)) (node (node (lf 1187981) (lf 1116991671688314932) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651925158) (lf 8191246158425383026700) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101321377) (lf 918836587893719098)) (node (node (lf 18143888236565) (lf 8486529196882861523002) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 7010555471708161441828) (lf 1581121) (lf 1581121)) (lf 131957436235950) (lf 119856096428122)) (node (node (lf 12148056227) (lf 1080980466318524500) (lf 12148056227) (lf 12148056227)) (lf 8043708269824413548682) (lf 3277083) (lf 7822284264148849655836))) (node (node (node (lf 1188959098322862084) (lf 8412535051706494795828) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 35737416605713) (lf 1071953475719790600) (lf 35737416605713) (lf 35737416605713)) (lf 16711885013) (lf 837768496066019380)) (node (node (lf 29139004465171) (lf 9150449851752004452406) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711622837) (lf 1071957876316946452) (lf 16711622837) (lf 16711622837)) (lf 57181383442500) (lf 954868683179196480)) (node (node (lf 6375596059) (lf 8412697187890150195264) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 828759099868315690) (lf 15235326147) (lf 15235326147)) (lf 2023603) (lf 1080989264223535204)) (node (node (lf 15503515811) (lf 9150612004428334268512) (lf 15503515811) (lf 15503515811)) (lf 6375989319) (lf 3162439) (lf 8486511165991677591580))) (node (node (node (lf 42334217805837) (lf 8855301945472603127860) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557187619) (lf 7453151215494289850380) (lf 3557187619) (lf 3557187619)) (lf 120410684874907) (lf 1080962875944468532)) (node (node (lf 14295670933) (lf 8855419040162426601526) (lf 14295670933) (lf 14295670933)) (node (lf 1532077) (lf 8191327228716233981974) (lf 1532077) (lf 1532077)) (lf 127008828350631) (lf 1080969473014235200)) (node (node (lf 35736342732817) (lf 8412670172889455689804) (lf 35736342732817) (lf 35736342732817)) (node (lf 125908377182403) (lf 891817192172601406) (lf 125908377182403) (lf 125908377182403)) (lf 136905708208312) (lf 6641602571436743295004)) (node (node (lf 1400875) (lf 693631310173929480) (lf 1400875) (lf 1400875)) (lf 1974477) (lf 3252619) (lf 8412526040109193527340)))) (node (node (node (node (lf 1204363) (lf 8412634126500250615852) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 747682203089190920) (lf 26941055082509) (lf 26941055082509)) (lf 48384216547348) (lf 1026906483658555403)) (node (node (lf 1433759) (lf 8486511179185817124916) (lf 1433759) (lf 1433759)) (node (lf 1499191) (lf 7453250294686092181516) (lf 1499191) (lf 1499191)) (lf 123160269373598) (lf 1026920779659116598)) (node (node (lf 85232590831888008332066826) (lf 8412580091001303466042) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405487) (lf 7305766421785276301338) (lf 106115691405487) (lf 106115691405487)) (lf 1957999) (lf 1035944471856726100)) (node (node (lf 12013854883) (lf 9150566961834990714964) (lf 12013854883) (lf 12013854883)) (lf 1777861) (lf 3162383) (lf 7527091322972686172188))) (node (node (node (lf 13221666949) (lf 9150593961442522431532) (lf 13221666949) (lf 13221666949)) (node (lf 11879702699) (lf 909818389160312840) (lf 11879702699) (lf 11879702699)) (lf 51682952757270) (lf 1008900880973791239)) (node (node (lf 1204243) (lf 8264979114614571089974) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 828747003763834900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7181475939) (lf 1026922978950807610)) (node (node (lf 17594132414484) (lf 9150620990736868098106) (lf 17594132414484) (lf 17594132414484)) (node (lf 35738289045536) (lf 8781415882289246978086) (lf 35738289045536) (lf 35738289045536)) (lf 131407076245678) (lf 1117012563684425818)) (node (node (lf 11611185285) (lf 8486511200076538052698) (lf 11611185285) (lf 11611185285)) (lf 1679437) (lf 3227941) (lf 9150449837458353291292))) (node (node (node (lf 106507) (lf 9150404814656219037748) (lf 106507) (lf 106507)) (node (lf 11216124826914795126800) (lf 118759604551688) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 2040025) (lf 954862086109429812)) (node (node (lf 46731190509573) (lf 8486421108292781178934) (lf 46731190509573) (lf 46731190509573)) (node (lf 16711688377) (lf 8191048005539336503318) (lf 16711688377) (lf 16711688377)) (lf 125909316706469) (lf 981890281211904064)) (node (node (lf 10805829787) (lf 8486511185782886891584) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 855785095679164458) (lf 14161633475) (lf 14161633475)) (lf 135255098540210) (lf 126450951569419)) (node (node (lf 127005875298467) (lf 1117015860944126048) (lf 127005875298467) (lf 127005875298467)) (lf 1695943) (lf 3342663) (lf 8486529180390187106332))) (node (node (node (lf 7526974222789667537028) (lf 8486421107193269551156) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959840787) (lf 8781325796003048243212) (lf 3959840787) (lf 3959840787)) (lf 120410617757850) (lf 837769590141796363)) (node (node (lf 10256632915856606773254) (lf 1008906379203444790) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581213) (lf 7969714100451206758426) (lf 1581213) (lf 1581213)) (lf 1108016365720846502) (lf 954875280517398604)) (node (node (lf 10625756950164884652048) (lf 9150539935839179931724) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14295801989) (lf 1071961177267748926) (lf 14295801989) (lf 14295801989)) (lf 901182) (lf 7822194192156302082076)) (node (node (lf 58827831877675) (lf 765688905285599240) (lf 58827831877675) (lf 58827831877675)) (lf 1843345) (lf 100064886702087) (lf 9150395803058917769260))))) (node (node (node (node (node (lf 286725) (lf 8486322023603420708908) (lf 286725) (lf 286725)) (node (lf 90068884532267569981440010) (lf 999880487445102600) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 6107603027) (lf 810733698323546123)) (node (node (lf 1187979) (lf 8412670159695316156468) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 6272613637970259607564) (lf 12282388643) (lf 12282388643)) (lf 6510338127) (lf 954863182198259719)) (node (node (lf 12416458901) (lf 8855464076158700388406) (lf 12416458901) (lf 12416458901)) (node (lf 1564735) (lf 8191102050933888303130) (lf 1564735) (lf 1564735)) (lf 66527500755045) (lf 1117004865827602443)) (node (node (lf 15101075617) (lf 9150593979034708475980) (lf 15101075617) (lf 15101075617)) (node (lf 125908377182341) (lf 1071975470918910040) (lf 125908377182341) (lf 125908377182341)) (lf 3260675) (lf 9150359765465805717532))) (node (node (node (lf 1597603) (lf 8265096202707324796972) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 909811792090447880) (lf 97318390292621) (lf 97318390292621)) (lf 118761551708308) (lf 85771235967004)) (node (node (lf 2214731789) (lf 1026919678201331764) (lf 2214731789) (lf 2214731789)) (node (lf 30239925518358) (lf 855785093665898508) (lf 30239925518358) (lf 30239925518358)) (lf 53332690018337) (lf 100064887128118)) (node (node (lf 120409073901723) (lf 8486457139288823463994) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911309471) (lf 8781415878990712094752) (lf 105015911309471) (lf 105015911309471)) (lf 7584211023) (lf 1117009263874179083)) (node (node (lf 29140078338083) (lf 9150593983432754987092) (lf 29140078338083) (lf 29140078338083)) (lf 58829040083011) (lf 3326223) (lf 8486322014807327686684))) (node (node (node (lf 188423) (lf 9150620983040286703660) (lf 188423) (lf 188423)) (node (lf 12819226795) (lf 855777391849848840) (lf 12819226795) (lf 12819226795)) (lf 8120901717) (lf 94567328989228)) (node (node (lf 10134659219) (lf 9150422830154240180278) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 7453205263087864905748) (lf 12953526455) (lf 12953526455)) (lf 15369789603) (lf 1080966172666970123)) (node (node (lf 10537361549) (lf 9150503900445091135552) (lf 10537361549) (lf 10537361549)) (node (lf 4765294659) (lf 999900283486847014) (lf 4765294659) (lf 4765294659)) (lf 16175186096) (lf 123154631311456)) (node (node (lf 8412526040113556504708) (lf 8855473103149164445786) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5167939596) (lf 3195179) (lf 8412670146501176623132))) (node (node (node (lf 1269899) (lf 8855274923874838855732) (lf 1269899) (lf 1269899)) (node (lf 12953460881) (lf 1071961172301299720) (lf 12953460881) (lf 12953460881)) (lf 51683154083914) (lf 1026919680147488820)) (node (node (lf 14295408787) (lf 8265096208204882935862) (lf 14295408787) (lf 14295408787)) (node (lf 34088820293674) (lf 909828289865531414) (lf 34088820293674) (lf 34088820293674)) (lf 15369535652) (lf 1026926277485690944)) (node (node (lf 12819095707) (lf 9150611986836148224064) (lf 12819095707) (lf 12819095707)) (node (lf 55530505150531) (lf 7453340383171314171946) (lf 55530505150531) (lf 55530505150531)) (lf 2039929) (lf 1117019160754192486)) (node (node (lf 12416589989) (lf 1117018059967381604) (lf 12416589989) (lf 12416589989)) (lf 16040714439) (lf 3318163) (lf 9150620974244193681436)))) (node (node (node (node (lf 1138821) (lf 7822284272944942678060) (lf 1138821) (lf 1138821)) (node (lf 837765199746654346) (lf 855766396733407240) (lf 837765199746654346) (lf 837765199746654346)) (lf 14698586323) (lf 819740903416971292)) (node (node (lf 1695889) (lf 9150539922645040398388) (lf 1695889) (lf 1695889)) (node (lf 3557179428) (lf 7010501415318493364236) (lf 3557179428) (lf 3557179428)) (lf 778331) (lf 981884780365135879)) (node (node (lf 972878685320429716) (lf 9150620988537844842550) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4362592311) (lf 7010555466210603302938) (lf 4362592311) (lf 4362592311)) (lf 1621361844068098148) (lf 1008922871206674439)) (node (node (lf 6644080675) (lf 9150611993433217990732) (lf 6644080675) (lf 6644080675)) (node (lf 6912860231) (lf 8781650082664010203198) (lf 6912860231) (lf 6912860231)) (lf 3178761) (lf 8264952078723155656732))) (node (node (node (lf 2483134469) (lf 8855392013067104190508) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 999887084514967560) (lf 3288719399) (lf 3288719399)) (lf 6376071251) (lf 1116978478823964700)) (node (node (lf 3288604689) (lf 8855473082258443518004) (lf 3288604689) (lf 3288604689)) (node (lf 105015642742935) (lf 1071957875780075532) (lf 105015642742935) (lf 105015642742935)) (lf 6510280736) (lf 1116992772475125814)) (node (node (lf 8043618171440365453450) (lf 8412724206189379584058) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864796144299262110) (lf 828755800930730020) (lf 864796144299262110) (lf 864796144299262110)) (lf 110620845065368920025317422) (lf 1026940571136852058)) (node (node (lf 55528894275589) (lf 1035944469642133588) (lf 55528894275589) (lf 55528894275589)) (lf 99740291233317385788735498) (lf 3162395) (lf 7084387479601361141788))) (node (node (node (lf 1368199) (lf 7527091336166825705524) (lf 1368199) (lf 1368199)) (node (lf 16040583343) (lf 1071950177184858120) (lf 16040583343) (lf 16040583343)) (lf 15101272277) (lf 1116987274916986924)) (node (node (lf 14161207443) (lf 8412580088802280210486) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 7453277320681902964756) (lf 16711622839) (lf 16711622839)) (lf 1876069) (lf 1116994970222805003)) (node (node (lf 6375612447) (lf 954868681233039424) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 8781559997477323096102) (lf 13356277955) (lf 13356277955)) (lf 6577340466) (lf 1117015862219309152)) (node (node (lf 10847144912193109417990) (lf 8486529217773582450784) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 112713499443340) (lf 3178801) (lf 9150539909450900865052))) (node (node (node (lf 24740957921293) (lf 8412580087702768582708) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 999910174259494920) (lf 1466419) (lf 1466419)) (lf 423388398255423514) (lf 98965107064884)) (node (node (lf 14295474325) (lf 8855392018564662329398) (lf 14295474325) (lf 14295474325)) (node (lf 855786745484361882) (lf 7305766419586253045782) (lf 855786745484361882) (lf 855786745484361882)) (lf 57731273252903) (lf 105560230330379)) (node (node (lf 14966841503) (lf 1080969471202246720) (lf 14966841503) (lf 14966841503)) (node (lf 15369543875) (lf 1071957878195994672) (lf 15369543875) (lf 15369543875)) (lf 16712122584) (lf 1117024658043895920)) (node (node (lf 12349391012) (lf 9150666050922397696102) (lf 12349391012) (lf 12349391012)) (lf 1843407) (lf 3342697) (lf 7084360466799689891884)))) (node (node (node (node (lf 1204359) (lf 9150449846254446313516) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 1071939182068416520) (lf 26941055131685) (lf 26941055131685)) (lf 14698569875) (lf 918820095219302428)) (node (node (lf 1302663) (lf 8855419039062914973748) (lf 1302663) (lf 1302663)) (node (lf 12148170917) (lf 6494019602851450667020) (lf 12148170917) (lf 12148170917)) (lf 123710025195679) (lf 1008906378532012043)) (node (node (lf 1269787) (lf 7527136375461634375738) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 972878684917268506) (lf 4228341791) (lf 4228341791)) (lf 60480320978986) (lf 1026937272601968724)) (node (node (lf 12013838499) (lf 9150666036628746534988) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177349128326) (lf 1071967769371410506) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3326217) (lf 9150395794262824747036))) (node (node (node (lf 11074117765) (lf 8412724198492798189612) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 765703198936973320) (lf 7449468971) (lf 7449468971)) (lf 6376022039) (lf 864785695783780396)) (node (node (lf 11879587985) (lf 9150666023434607001652) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925142) (lf 8781541968785162420236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123709958062240) (lf 954865384912748602)) (node (node (lf 18143888236557) (lf 8855464078357723643962) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 101166076461092) (lf 35738356162593) (lf 35738356162593)) (lf 1080995317645164718) (lf 1080983766665396314)) (node (node (lf 15369281699) (lf 1117009263874359380) (lf 15369281699) (lf 15369281699)) (lf 927853687049044106) (lf 3178785) (lf 8265006121918684200988))) (node (node (node (lf 145136138895364) (lf 8486322028001467220020) (lf 145136138895364) (lf 145136138895364)) (node (lf 62126769446957) (lf 104465953177608) (lf 62126769446957) (lf 62126769446957)) (lf 16711950553) (lf 864790088797028363)) (node (node (lf 46731190509587) (lf 7822338321638029361206) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711622837) (lf 6272586621870053474326) (lf 16711622837) (lf 16711622837)) (lf 57181383442468) (lf 954868679756480523)) (node (node (lf 4228112407) (lf 981890278997311552) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 7010555475006696325162) (lf 13624729795) (lf 13624729795)) (lf 1859795) (lf 1117018059967332359)) (node (node (lf 12282355879) (lf 1035951066711900256) (lf 12282355879) (lf 12282355879)) (lf 7449731143) (lf 3211591) (lf 1008892085552283676))) (node (node (node (lf 80999653353768227677749252) (lf 9150449850652492824628) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557187603) (lf 7969660049559096819724) (lf 3557187603) (lf 3557187603)) (lf 122060489244874) (lf 1116991672695062580)) (node (node (lf 117108525670533) (lf 9150566945342316298294) (lf 117108525670533) (lf 117108525670533)) (node (lf 1532061) (lf 6272613645666841002010) (lf 1532061) (lf 1532061)) (lf 131407143297191) (lf 1116998269764829248)) (node (node (lf 53328528777233) (lf 8486457149184428113996) (lf 53328528777233) (lf 53328528777233)) (node (lf 14295867589) (lf 909831590682116158) (lf 14295867589) (lf 14295867589)) (lf 16711876792) (lf 6715389547731715719196)) (node (node (lf 58827026571307) (lf 720652908340805640) (lf 58827026571307) (lf 58827026571307)) (lf 1679505) (lf 3187075) (lf 8486313016404165951532)))) (node (node (node (node (lf 1335435) (lf 8486421102795223040044) (lf 1335435) (lf 1335435)) (node (lf 26391299309604) (lf 765696601867108360) (lf 26391299309604) (lf 26391299309604)) (lf 46734747664404) (lf 1026906486276390940)) (node (node (lf 1695903) (lf 1008905279691817012) (lf 1695903) (lf 1695903)) (node (lf 34638307680279) (lf 8781415867995595816972) (lf 34638307680279) (lf 34638307680279)) (lf 1008928926708908190) (lf 1026920777309929483)) (node (node (lf 85232590957989897477251082) (lf 8486367067296275890234) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691405471) (lf 7453340374375221149722) (lf 106115691405471) (lf 106115691405471)) (lf 62129856929895) (lf 116557561544788)) (node (node (lf 12013887651) (lf 8412724220483030745172) (lf 12013887651) (lf 12013887651)) (lf 14497136836) (lf 3211535) (lf 7822239228152575868956))) (node (node (node (lf 13221798021) (lf 8486529189186280128556) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 999890383049900040) (lf 11879702695) (lf 11879702695)) (lf 48384015122454) (lf 1008900880973791243)) (node (node (lf 1543675923) (lf 8412553067204515938358) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 7453178241490100633620) (lf 12416639157) (lf 12416639157)) (lf 7181492323) (lf 1035930175722176523)) (node (node (lf 17594132414476) (lf 1116994970223198266) (lf 17594132414476) (lf 17594132414476)) (node (lf 4362469408) (lf 8781442903887011250214) (lf 4362469408) (lf 4362469408)) (lf 1974385) (lf 1026943869403299936)) (node (node (lf 15369347237) (lf 9150593986731289870426) (lf 15369347237) (lf 15369347237)) (lf 42336231399437) (lf 3162407) (lf 8412634117704157593628))) (node (node (node (lf 221195) (lf 7527109350565335220276) (lf 221195) (lf 221195)) (node (lf 12953460911) (lf 130854232637448) (lf 12953460911) (lf 12953460911)) (lf 1794139) (lf 954862086377865268)) (node (node (lf 46732801187861) (lf 918834386655871030) (lf 46732801187861) (lf 46732801187861)) (node (lf 2039993) (lf 8191075027137100775446) (lf 2039993) (lf 2039993)) (lf 15369781444) (lf 1008911878707740736)) (node (node (lf 10805829783) (lf 9150593972437638709312) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 891813892698193962) (lf 15235375299) (lf 15235375299)) (lf 16712130791) (lf 126453166194790)) (node (node (lf 8486322024707295297670) (lf 9150666047623862812768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1827023) (lf 3244363) (lf 1026906484061798428))) (node (node (node (lf 7527046280383705464964) (lf 918833287144243252) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282405043) (lf 6272586616372495335436) (lf 12282405043) (lf 12282405043)) (lf 999919527894007962) (lf 837769595577647158)) (node (node (lf 12282159251) (lf 8855446061760190873654) (lf 12282159251) (lf 12282159251)) (node (lf 1482925) (lf 828752501724708890) (lf 1482925) (lf 1482925)) (lf 1071983720075411622) (lf 981896878281670732)) (node (node (lf 12953329823) (lf 9150566957436944203852) (lf 12953329823) (lf 12953329823)) (node (lf 15369543813) (lf 972886383511928902) (lf 15369543813) (lf 15369543813)) (lf 770110) (lf 8264916049926136627228)) (node (node (lf 58827831894059) (lf 792710503452475400) (lf 58827831894059) (lf 58827831894059)) (lf 1974417) (lf 136348770959367) (lf 6863008545114027376684))))) (node (node (node (node (node (lf 286739) (lf 8855256905078282829868) (lf 286739) (lf 286739)) (node (lf 102815948431523) (lf 693636807732150280) (lf 102815948431523) (lf 102815948431523)) (lf 745555) (lf 810733704162213916)) (node (node (lf 1187975) (lf 8486457135990288580660) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 828750301761896460) (lf 12282388627) (lf 12282388627)) (lf 794719) (lf 954863185621057590)) (node (node (lf 14564139157) (lf 9150611981338590085174) (lf 14564139157) (lf 14564139157)) (node (lf 35738356244535) (lf 828755800259641370) (lf 35738356244535) (lf 35738356244535)) (lf 66528037642343) (lf 1117004867103031372)) (node (node (lf 8265006124671624773776) (lf 8486529206778466173004) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8412670172895966150788) (lf 122058139566174) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 3293443) (lf 6715425576528734748700))) (node (node (node (lf 7158066364012550996100) (lf 8412670155297269645356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 999883785980035080) (lf 97318390243469) (lf 97318390243469)) (lf 972894631594852500) (lf 1080949681804935196)) (node (node (lf 3288473613) (lf 8855464075059188760628) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 909828289194442764) (lf 105015777091735) (lf 105015777091735)) (lf 6510329944) (lf 1080963975187660854)) (node (node (lf 120409073868947) (lf 8855392020763685584954) (lf 120409073868947) (lf 120409073868947)) (node (lf 7084410014100092207262) (lf 1071957877122252832) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 7584210991) (lf 1117009265149542484)) (node (node (lf 55528894275619) (lf 8486529211176512684116) (lf 55528894275619) (lf 55528894275619)) (lf 58829979623499) (lf 3162391) (lf 819740901202378780))) (node (node (node (lf 319495) (lf 1080958476085968940) (lf 319495) (lf 319495)) (node (lf 16040452267) (lf 891806189405683720) (lf 16040452267) (lf 16040452267)) (lf 8120967257) (lf 1080958477897957420)) (node (node (lf 10403094675) (lf 7527136373262611120182) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 7969714097152671875092) (lf 136902151184567) (lf 136902151184567)) (lf 15504007363) (lf 1080966174479351866)) (node (node (lf 88521223348365) (lf 8265096213702441074752) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 8191210143922015158310) (lf 5033730115) (lf 5033730115)) (lf 811091) (lf 1080987065200279648)) (node (node (lf 1368103) (lf 9150621008329054142554) (lf 1368103) (lf 1368103)) (lf 13758980293) (lf 3244331) (lf 8486457122796149047324))) (node (node (node (lf 1400971) (lf 9150422829054728552500) (lf 1400971) (lf 1400971)) (node (lf 16174817457) (lf 909835981346619400) (lf 16174817457) (lf 16174817457)) (lf 51683154083866) (lf 1026919680415924276)) (node (node (lf 117108525670547) (lf 8412670160794827784246) (lf 117108525670547) (lf 117108525670547)) (node (lf 34088820293658) (lf 972878684648833046) (lf 34088820293658) (lf 34088820293658)) (lf 1892455) (lf 1035933476472012864)) (node (node (lf 14966579355) (lf 1035933474525855808) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 8191210146121038413866) (lf 55531042086981) (lf 55531042086981)) (lf 8121024600) (lf 131950724382826)) (node (node (lf 101166882275492) (lf 9150666049822886068324) (lf 101166882275492) (lf 101166882275492)) (lf 16040845519) (lf 3211625) (lf 1116978477548781596)))) (node (node (node (node (lf 1204357) (lf 8265006130714777223212) (lf 1204357) (lf 1204357)) (node (lf 837764100167843978) (lf 882787994900283400) (lf 837764100167843978) (lf 837764100167843978)) (lf 14295916739) (lf 837755296490422283)) (node (node (lf 1302667) (lf 8265123228703135580212) (lf 1302667) (lf 1302667)) (node (lf 3557179412) (lf 7453223273088327909388) (lf 3557179412) (lf 3557179412)) (lf 6376087631) (lf 981884783653765174)) (node (node (lf 118759605059732) (lf 1080963973644107830) (lf 118759605059732) (lf 118759605059732)) (node (lf 4362592303) (lf 8781442897289941483546) (lf 4362592303) (lf 4362592303)) (lf 61030076604459) (lf 1008922873824018516)) (node (node (lf 2886000675) (lf 8855473095452583051340) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 909835983359918150) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3211529) (lf 8412526031313100505116))) (node (node (node (lf 4630683653) (lf 9150539918246993887276) (lf 4630683653) (lf 4630683653)) (node (lf 7449485359) (lf 765702099425329160) (lf 7449485359) (lf 7449485359)) (lf 6376071239) (lf 810742500255236140)) (node (node (lf 10805715085) (lf 9150620987438333214772) (lf 10805715085) (lf 10805715085)) (node (lf 135801968320663) (lf 7305766414088694906892) (lf 135801968320663) (lf 135801968320663)) (lf 15101321433) (lf 864793387331960843)) (node (node (lf 8043618172539877081226) (lf 8486511182484352008250) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864796144030826654) (lf 7010528450110397169700) (lf 864796144030826654) (lf 864796144030826654)) (lf 132507192058031) (lf 1035947767908483083)) (node (node (lf 10773132750418740527108) (lf 8855473099850629562452) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 120410282221763) (lf 3195163) (lf 8264979100320919928860))) (node (node (node (lf 1630343) (lf 7822239241346715402292) (lf 1630343) (lf 1630343)) (node (lf 1450033) (lf 101166881308680) (lf 1450033) (lf 1450033)) (lf 16711885013) (lf 819754097288069172)) (node (node (lf 14161240211) (lf 8486367065097252634678) (lf 14161240211) (lf 14161240211)) (node (lf 12953526453) (lf 8781442893991406600212) (lf 12953526453) (lf 12953526453)) (lf 57731139264549) (lf 1116994971498381370)) (node (node (lf 2080595991) (lf 8855392024062220468288) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 8191327237512327004198) (lf 13624713411) (lf 13624713411)) (lf 2023651) (lf 1035953267949748324)) (node (node (lf 88859811120685952352403462) (lf 1026943867457142880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5302214727) (lf 3309873) (lf 9150566931048665137180))) (node (node (node (lf 24740957888517) (lf 8486367063997741006900) (lf 24740957888517) (lf 24740957888517)) (node (lf 3691421747) (lf 999917870841004040) (lf 3691421747) (lf 3691421747)) (lf 122610245066907) (lf 98965375500340)) (node (node (lf 12147925125) (lf 9150539923744552026166) (lf 12147925125) (lf 12147925125)) (node (lf 1581243) (lf 7969849206241004863510) (lf 1581243) (lf 1581243)) (lf 61029808136231) (lf 105562445267008)) (node (node (lf 1318945) (lf 1116998268758081600) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 8781541988576371720240) (lf 117111747289283) (lf 117111747289283)) (lf 16712122552) (lf 1117024657037197323)) (node (node (lf 12349472934) (lf 1117024657037197418) (lf 12349472934) (lf 12349472934)) (lf 1974479) (lf 3285391) (lf 7822230229749414133804)))) (node (node (node (node (lf 1335431) (lf 7822338316140471222316) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 720660604922314760) (lf 26941055131661) (lf 26941055131661)) (lf 1744981) (lf 954848892238331932)) (node (node (lf 1433735) (lf 9150566944242804670516) (lf 1433735) (lf 1433735)) (node (lf 12148056213) (lf 828755799320117260) (lf 12148056213) (lf 12148056213)) (lf 123160269373646) (lf 1008906381418037302)) (node (node (lf 50031738724379) (lf 7822284280641524072506) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309039) (lf 999900282681540634) (lf 4228309039) (lf 4228309039)) (lf 60480320782378) (lf 1035944471588290644)) (node (node (lf 15235063971) (lf 8265123246295321624660) (lf 15235063971) (lf 15235063971)) (node (lf 1630405) (lf 1071975465952804952) (lf 1630405) (lf 1630405)) (lf 3195149) (lf 6863008536317934354460))) (node (node (node (lf 13221601413) (lf 8486511174787770613804) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 855775192826560520) (lf 4228243495) (lf 4228243495)) (lf 6375923735) (lf 954857688331354156)) (node (node (lf 1319057) (lf 7527109351664846848054) (lf 1319057) (lf 1319057)) (node (lf 9076626847213796245654) (lf 8781650055176219508748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1859683) (lf 981886982677020730)) (node (node (lf 15944730714125) (lf 9150611983537613340730) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362584112) (lf 828755801064947750) (lf 4362584112) (lf 4362584112)) (lf 131957436039342) (lf 1117012562409111559)) (node (node (lf 125905692565667) (lf 9150666041026793046100) (lf 125905692565667) (lf 125905692565667)) (lf 981897982156300426) (lf 3244321) (lf 8412580074508629049372))) (node (node (node (lf 145136608681990) (lf 819754095341912116) (lf 145136608681990) (lf 145136608681990)) (node (lf 62126769446929) (lf 108863999754248) (lf 62126769446929) (lf 62126769446929)) (lf 1843417) (lf 864790093830291508)) (node (node (lf 46732801122323) (lf 8265060179407863906358) (lf 46732801122323) (lf 46732801122323)) (node (lf 1581241) (lf 828747003898052630) (lf 1581241) (lf 1581241)) (lf 55531914428452) (lf 954868683447631936)) (node (node (lf 6375596055) (lf 9150566950839874437184) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 7453277332776530870314) (lf 14161600707) (lf 14161600707)) (lf 1859763) (lf 1117018059967332363)) (node (node (lf 15503581351) (lf 8855473106447699329120) (lf 15503581351) (lf 15503581351)) (lf 7449862223) (lf 3227975) (lf 8855446047466539712540))) (node (node (node (lf 81000834017453136398098442) (lf 7822338320538517733428) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3959873587) (lf 8781316788803793485836) (lf 3959873587) (lf 3959873587)) (lf 122060489244826) (lf 1116991671687872523)) (node (node (lf 7822230220957683957892) (lf 8412724203990356328502) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1581237) (lf 828750302701420570) (lf 1581237) (lf 1581237)) (lf 135805189808295) (lf 1116998268757737483)) (node (node (lf 53330676293661) (lf 954875278302806092) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369609413) (lf 972881985465417790) (lf 15369609413) (lf 15369609413)) (lf 7449862207) (lf 7084324429206577840156)) (node (node (lf 32438613270563) (lf 738667307118723080) (lf 32438613270563) (lf 32438613270563)) (lf 16175079629) (lf 3219847) (lf 810742498040643628)))) (node (node (node (node (lf 1597579) (lf 918828889097732140) (lf 1597579) (lf 1597579)) (node (lf 26391299309580) (lf 101165404733448) (lf 26391299309580) (lf 26391299309580)) (lf 48384216432660) (lf 1035913683047514123)) (node (node (lf 1695919) (lf 8855446060660679245876) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 7010555458514021908492) (lf 34638307581975) (lf 34638307581975)) (lf 123160269275294) (lf 1026920779927552054)) (node (node (lf 85232590957989897410068490) (lf 9150449853951027707962) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691372719) (lf 8191210137324945391642) (lf 106115691372719) (lf 106115691372719)) (lf 7584211051) (lf 1080980467862077524)) (node (node (lf 15235113123) (lf 8486511196778003169364) (lf 15235113123) (lf 15235113123)) (lf 1663051) (lf 3244303) (lf 8043600157037493141532))) (node (node (node (lf 882795696851353733) (lf 1026915280154820652) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12819243183) (lf 1071947978161569800) (lf 12819243183) (lf 12819243183)) (lf 51682550005782) (lf 1008900883859898412)) (node (node (lf 1812111379) (lf 8486340043499488362550) (lf 1812111379) (lf 1812111379)) (node (lf 12416639157) (lf 7969687075554907602964) (lf 12416639157) (lf 12416639157)) (lf 7181459523) (lf 1035930178205564986)) (node (node (lf 15944663597068) (lf 9150666026733141884986) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115691323553) (lf 855785095410728998) (lf 106115691323553) (lf 106115691323553)) (lf 62129856913457) (lf 1026943867054456843)) (node (node (lf 12148056197) (lf 8486529214475047567450) (lf 12148056197) (lf 12148056197)) (lf 5167988804) (lf 3211559) (lf 8486421093999130017820))) (node (node (node (lf 352267) (lf 7822257255745224917044) (lf 352267) (lf 352267)) (node (lf 16174686383) (lf 891817184522125320) (lf 16174686383) (lf 16174686383)) (lf 52232909905947) (lf 981883684142137396)) (node (node (lf 46732801122309) (lf 8855355989767643299894) (lf 46732801122309) (lf 46732801122309)) (node (lf 1531963) (lf 8781442895090918227990) (lf 1531963) (lf 1531963)) (lf 15369781412) (lf 1008911876090232843)) (node (node (lf 12819112095) (lf 8486529200181396406336) (lf 12819112095) (lf 12819112095)) (node (lf 8338874188302428700867) (lf 999900283755282474) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16712130743) (lf 1080990361923141643)) (node (node (lf 11879637157) (lf 1035953265735155812) (lf 11879637157) (lf 11879637157)) (lf 1958095) (lf 3260747) (lf 8855464061865049227292))) (node (node (node (lf 7527046286980976582794) (lf 8855355988668131672116) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12148170915) (lf 828747003226963980) (lf 12148170915) (lf 12148170915)) (lf 1826911) (lf 864791188308672523)) (node (node (lf 12282224791) (lf 9150593966940080570422) (lf 12282224791) (lf 12282224791)) (node (lf 1482909) (lf 7453223280784909303834) (lf 1482909) (lf 1482909)) (lf 1108012517094375590) (lf 1035940073810214988)) (node (node (lf 15100813471) (lf 8412724216084984234060) (lf 15100813471) (lf 15100813471)) (node (lf 125908377247941) (lf 999907981276201030) (lf 125908377247941) (lf 125908377247941)) (lf 7382745150) (lf 8412490002516081475612)) (node (node (lf 58827831861283) (lf 101164465094664) (lf 58827831861283) (lf 58827831861283)) (lf 1080987069697327248) (lf 136348502523915) (lf 7822239236948668891180))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9150404810258172526636) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 765694402843820040) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 680003) (lf 819740903148535836)) (node (node (lf 1302673) (lf 954862084163272756) (lf 1302673) (lf 1302673)) (node (lf 1482805) (lf 7453205258689818394636) (lf 1482805) (lf 1482805)) (lf 6510338079) (lf 954863182198259723)) (node (node (lf 101165808402580) (lf 1035927976967716918) (lf 101165808402580) (lf 101165808402580)) (node (lf 4362592315) (lf 8781415875692177211418) (lf 4362592315) (lf 4362592315)) (lf 66528037642341) (lf 981901273039798279)) (node (node (lf 2617548835) (lf 1026932872340865100) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 130854232637544) (lf 1630279) (lf 1630279)) (lf 3318163) (lf 7527082315773431414812))) (node (node (node (lf 872488965) (lf 8486457131592242069548) (lf 872488965) (lf 872488965)) (node (lf 792728653582860428) (lf 738678302235164680) (lf 792728653582860428) (lf 792728653582860428)) (lf 117112082825364) (lf 1116978478555529244)) (node (node (lf 2214731785) (lf 9150611980239078457396) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841255) (lf 972878683977744396) (lf 105015642841255) (lf 105015642841255)) (lf 53332622901280) (lf 1080963975456096310)) (node (node (lf 6862900449933387776138) (lf 9150539925943575281722) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864796144299327662) (lf 8191246169420499304480) (lf 864796144299327662) (lf 864796144299327662)) (lf 7449960551) (lf 1008926169741606923)) (node (node (lf 29140078338053) (lf 8855464092651374805076) (lf 29140078338053) (lf 29140078338053)) (lf 58829979607107) (lf 3277079) (lf 8855256896282189807644))) (node (node (node (lf 581639) (lf 1116987273641803820) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 909820588183601160) (lf 12819226791) (lf 12819226791)) (lf 66526963769429) (lf 1116987273641295879)) (node (node (lf 14161191059) (lf 7822284278442500816950) (lf 14161191059) (lf 14161191059)) (node (lf 1515703) (lf 8781370836397368541204) (lf 1515703) (lf 1515703)) (lf 15504007331) (lf 1116994970222804999)) (node (node (lf 720662262378037388) (lf 8412670166292385923136) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033746499) (lf 7453376409769309945894) (lf 5033746499) (lf 5033746499)) (lf 811059) (lf 1117015861950873696)) (node (node (lf 10846928735012479320070) (lf 1117012562409242714) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 13758980237) (lf 3260715) (lf 954848890023739420))) (node (node (node (lf 1663115) (lf 7822284277342989189172) (lf 1663115) (lf 1663115)) (node (lf 16174686353) (lf 999907975236206600) (lf 16174686353) (lf 16174686353)) (lf 51683154018330) (lf 1035926877187244043)) (node (node (lf 10537312389) (lf 8486457137089800208438) (lf 10537312389) (lf 10537312389)) (node (lf 34088820228122) (lf 999900282413105174) (lf 34088820228122) (lf 34088820228122)) (lf 61029942616135) (lf 1035933474257109003)) (node (node (lf 12819095703) (lf 8855473088855513284672) (lf 12819095703) (lf 12819095703)) (node (lf 55530505150469) (lf 8781505956480817807402) (lf 55530505150469) (lf 55530505150469)) (lf 991336) (lf 136347495776267)) (node (node (lf 101166882275492) (lf 1080990361923174502) (lf 101166882275492) (lf 101166882275492)) (lf 1695949) (lf 3228009) (lf 9150666010240467468316)))) (node (node (node (node (lf 1335429) (lf 8412580083304722071596) (lf 1335429) (lf 1335429)) (node (lf 837765199679471754) (lf 909809593067159560) (lf 837765199679471754) (lf 837765199679471754)) (lf 14295916691) (lf 837755301926486044)) (node (node (lf 1433739) (lf 8412697181293080428596) (lf 1433739) (lf 1433739)) (node (lf 29140413874196) (lf 7010510422517748121612) (lf 29140413874196) (lf 29140413874196)) (lf 778319) (lf 1008906378532012039)) (node (node (lf 118759605141654) (lf 1116992771199942710) (lf 118759605141654) (lf 118759605141654)) (node (lf 4362592287) (lf 855785094605422618) (lf 4362592287) (lf 4362592287)) (lf 58830516477995) (lf 1008922874092453972)) (node (node (lf 11208532131) (lf 9150621000632472748108) (lf 11208532131) (lf 11208532131)) (node (lf 15503777987) (lf 8781560015069509140550) (lf 15503777987) (lf 15503777987)) (lf 3227913) (lf 810733701947621404))) (node (node (node (lf 4630814725) (lf 8855419034664868462636) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 792723697592205320) (lf 3154468903) (lf 3154468903)) (lf 6376071191) (lf 819749699509993516)) (node (node (lf 11879456909) (lf 1080962874132480052) (lf 11879456909) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 7453340366678639755276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 123710025179297) (lf 864793392365174842)) (node (node (lf 1286173) (lf 9150593969139103825978) (lf 1286173) (lf 1286173)) (node (lf 860289795624386718) (lf 7305676355290286866468) (lf 860289795624386718) (lf 860289795624386718)) (lf 131957436235982) (lf 1035947770391609434)) (node (node (lf 11611185315) (lf 9150621005030519259220) (lf 11611185315) (lf 11611185315)) (lf 120410416439491) (lf 3244315) (lf 9150422815860589019164))) (node (node (node (lf 1188959098322862084) (lf 8264961099116549947444) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 35737416622125) (lf 855780690384781320) (lf 35737416622125) (lf 35737416622125)) (lf 1777877) (lf 837768490630152203)) (node (node (lf 1220629) (lf 864791191127326774) (lf 1220629) (lf 1220629)) (node (lf 1515701) (lf 972878684514615316) (lf 1515701) (lf 1515701)) (lf 57731139018789) (lf 918839886428602432)) (node (node (lf 4228112411) (lf 9150539929242110165056) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 8781623047872106397734) (lf 14161584323) (lf 14161584323)) (lf 2023635) (lf 125353654567012)) (node (node (lf 12282290339) (lf 8855464099248444571744) (lf 12282290339) (lf 12282290339)) (lf 6375989323) (lf 3350935) (lf 8412724189696705167388))) (node (node (node (lf 42333143932933) (lf 864790091615698996) (lf 42333143932933) (lf 42333143932933)) (node (lf 3959857203) (lf 6272559594774731063308) (lf 3959857203) (lf 3959857203)) (lf 122610245001371) (lf 1080962875676033076)) (node (node (lf 14295408773) (lf 8412697182392592056374) (lf 14295408773) (lf 14295408773)) (node (lf 1532085) (lf 8191210135125922136086) (lf 1532085) (lf 1532085)) (lf 495452590436827174) (lf 1080969472745799744)) (node (node (lf 35736342749213) (lf 9150666030031676768320) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907840311491) (lf 8781560002974881234992) (lf 125907840311491) (lf 125907840311491)) (lf 136905708208312) (lf 1117024658312331376)) (node (node (lf 12349472932) (lf 675616911396012040) (lf 12349472932) (lf 12349472932)) (lf 1843405) (lf 3309935) (lf 8264952087519248678956)))) (node (node (node (node (lf 1597575) (lf 8265060173910305767468) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 738675003700232200) (lf 24741897609229) (lf 24741897609229)) (lf 48384216547396) (lf 981870490002604060)) (node (node (lf 1695879) (lf 8412724202890844700724) (lf 1695879) (lf 1695879)) (node (lf 828761849185206420) (lf 7010528436916257636364) (lf 828761849185206420) (lf 828761849185206420)) (lf 1008928926708908190) (lf 1026920777309929479)) (node (node (lf 85231410240267290920763402) (lf 8265006138411358617658) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405495) (lf 1071957876719599642) (lf 106115691405495) (lf 106115691405495)) (lf 58830449360938) (lf 1035944469373550603)) (node (node (lf 11476983971) (lf 8855419056655101018196) (lf 11476983971) (lf 11476983971)) (lf 1777863) (lf 3244301) (lf 7084369465202851627036))) (node (node (node (lf 11074183301) (lf 1008900881645305900) (lf 11074183301) (lf 11074183301)) (node (lf 7449600047) (lf 891803990382395400) (lf 7449600047) (lf 7449600047)) (lf 51682952757318) (lf 981879286095626284)) (node (node (lf 1450129) (lf 7822257256844736544822) (lf 1450129) (lf 1450129)) (node (lf 9076653869361651826838) (lf 6272586620770541846548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6913040483) (lf 1008908580441292858)) (node (node (lf 18143888187405) (lf 8855473085556978401338) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362584096) (lf 7305676356389798494246) (lf 4362584096) (lf 4362584096)) (lf 1080995317645164718) (lf 1117012562409111563)) (node (node (lf 12148121765) (lf 8412724223781565628506) (lf 12148121765) (lf 12148121765)) (lf 981897982089117834) (lf 3293473) (lf 864776897476165660))) (node (node (node (lf 1138699) (lf 8855256909476329340980) (lf 1138699) (lf 1138699)) (node (lf 11215908654132681342992) (lf 111063023042568) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 16711950553) (lf 918833289358835764)) (node (node (lf 29139004465157) (lf 8412634131997808754742) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711688377) (lf 7010456384819777716246) (lf 16711688377) (lf 16711688377)) (lf 57181383196708) (lf 981890277923356679)) (node (node (lf 6375858207) (lf 8412724209487914467392) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 8781442906086034505770) (lf 15235342531) (lf 15235342531)) (lf 1728691) (lf 1117018061242564708)) (node (node (lf 15503646887) (lf 9150621011627589025888) (lf 15503646887) (lf 15503646887)) (lf 1695947) (lf 3293511) (lf 9150593952646429409308))) (node (node (node (lf 6346382602072256233604) (lf 8412634130898297126964) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3959840803) (lf 5682272791614206427148) (lf 3959840803) (lf 3959840803)) (lf 122060489179290) (lf 1116991672963498036)) (node (node (lf 1237015) (lf 8486511180285328752694) (lf 1237015) (lf 1237015)) (node (lf 1581229) (lf 7453205266386399789082) (lf 1581229) (lf 1581229)) (lf 1108016365720846534) (lf 1116998270033264704)) (node (node (lf 10625612834976808796176) (lf 8855392030659290234956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15369674949) (lf 999903583229689918) (lf 15369674949) (lf 15369674949)) (lf 901214) (lf 7527046286976412385308)) (node (node (lf 58826892337187) (lf 747674506507681800) (lf 58826892337187) (lf 58826892337187)) (lf 1974497) (lf 85771235328007) (lf 8855247897879028072492)))) (node (node (node (node (lf 1335443) (lf 8855355984270085161004) (lf 1335443) (lf 1335443)) (node (lf 24741830492172) (lf 855768595756695560) (lf 24741830492172) (lf 24741830492172)) (lf 117112149942421) (lf 1035913685531148316)) (node (node (lf 7600842271574581133446) (lf 9150593965840568942644) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34088551858214) (lf 7453277316283856453644) (lf 34088551858214) (lf 34088551858214)) (lf 122610177917086) (lf 1035927976698888199)) (node (node (lf 120407060603027) (lf 9150503897146556252218) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691372703) (lf 8191246166121964421146) (lf 106115691372703) (lf 106115691372703)) (lf 62129856929839) (lf 1080980468130512980)) (node (node (lf 8338730055520019054755) (lf 1008922871877861460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 58829174317131) (lf 3260687) (lf 8264961085922410414108))) (node (node (node (lf 1105927) (lf 8855464070661142249516) (lf 1105927) (lf 1105927)) (node (lf 16040468655) (lf 792726996127137800) (lf 16040468655) (lf 16040468655)) (lf 1777753) (lf 1026915282369413164)) (node (node (lf 1812127763) (lf 837769593363054646) (lf 1812127763) (lf 1812127763)) (node (lf 136901614297269) (lf 8781343814799604269076) (lf 136901614297269) (lf 136901614297269)) (lf 15504023779) (lf 102261695397899)) (node (node (lf 17594132365324) (lf 8265060184905422045248) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953460897) (lf 891813892429758502) (lf 12953460897) (lf 12953460897)) (lf 62129789796400) (lf 1035951068658057312)) (node (node (lf 15369412773) (lf 8855464095949909688410) (lf 15369412773) (lf 15369412773)) (lf 5167988748) (lf 3309863) (lf 918820093004709916))) (node (node (node (lf 614411) (lf 8264979113515059462196) (lf 614411) (lf 614411)) (node (lf 12953460909) (lf 909831583300042760) (lf 12953460909) (lf 12953460909)) (lf 52232909840411) (lf 1008905281637974068)) (node (node (lf 10537312403) (lf 9150503894947532996662) (lf 10537312403) (lf 10537312403)) (node (lf 34638576115739) (lf 855785094336987158) (lf 34638576115739) (lf 34638576115739)) (lf 125909249589412) (lf 1026926277217255488)) (node (node (lf 14966595743) (lf 1026926275271098432) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 1071957877793341482) (lf 1613893) (lf 1613893)) (lf 16577781943) (lf 1080990363735162982)) (node (node (lf 12416508069) (lf 9150621013826612281444) (lf 12416508069) (lf 12416508069)) (lf 13893198023) (lf 3293515) (lf 9150611967044938924060))) (node (node (node (lf 7527046286980775231620) (lf 9150503893848021368884) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 7453178237092054122508) (lf 12148170899) (lf 12148170899)) (lf 6510338139) (lf 864791193341919286)) (node (node (lf 819742003734659206) (lf 8486529194683838267446) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1417373) (lf 828753601236353050) (lf 1417373) (lf 1417373)) (lf 1108016365720617126) (lf 112159515033676)) (node (node (lf 12953329821) (lf 8486511192379956658252) (lf 12953329821) (lf 12953329821)) (node (lf 117111747289221) (lf 1071967774337515594) (lf 117111747289221) (lf 117111747289221)) (lf 3195139) (lf 774704904928591900)) (node (node (lf 90067113590792198824411146) (lf 855760899175186440) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1728595) (lf 774704900767711243) (lf 8264961094718503436332))))))
set_option maxRecDepth 524288 in
private def p20616 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c5e200844108311b9e25b84d28d770b5c2b946678aba15b230ec0c5024d11a628e857888cf1d643ae846908ce0fdc3a04469887e11a4622874088cf016c02c86bb0c3a04f4067805f0cce119c38b8c3b0e59199e35d861d00b601645f2813d0dce036c17a866698970d7c20b47618aa6136a234c46908ae1d82624c40b1791311e2058420988b12142524c438352087a620c54709a930fe058807a984b153426e4469984a303438b8569087e11a42114c3d8902129a61dc40b084511ae245846a9873102c21342e7860e0b9a61bc2650a8530d62238568986706fc0f74c3186ee10a2617c47d0aed30b6136830b054130ae13d8296984b033c02d8059027a187435dcc250d751d6602f805d0eb130a622184188eb31d64613c51d0a29309602d805d05d209bc17e866698470d7c2104c2186ee136a60fc26b0519119e240846688d3016c02f83ff081611a260ec4c30982009260dc40b08e5306616a8340982f017c02e851488d311a43964c15887e15a2609c0eb08453046129821c981f036c09e4c0d888615a2605c303066d1aee17986ba841309bc174419183220822603c05f00b20efa5fcc05f00ba2c725f2c05b00b22f560ba813a963b12e428b4aef880611a256cc03500f12b5e56b814d15dd2b5e56c8ad702aa2c7256cc153029e055c56c45f5816a17d2577c151029e2bba2e8c347071a17440274bcd82c203240934141818a05640a081268253049c09480cd08e516fe2df81c886af0f6c24e435586ae0d542ac4ae395c62dca5dac04902ce027a5d9c2f3065517ce05085f28beb12c40c240c3818603fa2f9c027009d17c60ca85828bdf09bc17145b984ea0b920e3c1c717a90f661ec8224856f09b414541ad835a16e42e242af855e154415b41cb83962f941c64055808a0152101c231040507fe02e81fe8b33017c2cc405180b201422f5c149181517a60268c0680a70104029411780b6045a100c05d0401046602d8118823b016c08e438d808e0e3208dc05b0235073602281cc839701140e540f9808603e21d4c05f075101d602c80748757017c1d545818be216022f3c5f10bcd16e62f885b8838f17cc0e345cf8b9e17aa2f1c5e30bdd16162f185e88aff17d42bf40078b0a001a2c1c583000d16062c080068aff15fc0034b9b808a2f325a0c06517692b0e0328bb280ff018403f407b80c201ea1d9c0670765076e02581da841f0194107420980ca0822105c0650415081e0328206841b019410640ff809203fa03cc06100f101de030807680fb018403e412780c6049a095c06302552a1e2ad856a8b63012c5cd4393872604cc0988a7087272a1c09a8ac2840701740a782e10406045a112c04d0725080e1128202895f12bc0af849c844b08942d84ae396820a7457145e18b9e17822d5c5f30b5516fe0038bf90b7d302e05d80f8981300841c24ba7818a00922cfc065174d1186230854a839301140e440818b3e0202603c0b707b2027a602c40517511e563ca830b0f55300e12d809e9803097404f45d18ba2162a5ecc3dd0a69013e020804e8b330d1c2cc4bcf84ca14d25e6c22f17990ed603383b4876f019c1db45a9809608ec04f45a587b6127a2d1c5a30101166628683aa85370a6c2a541c78b32020202acbcf0391000614e80008007010402a4001846a010400085e30b7e071c00280030b49000602085910b5200022e4c00701022f642bf459b8bc617222cbc167056101ce2cd808080a30104050807300a2163c2cb41ff85c207fa5ffc40508ff11fc2324bfd847a0caa5fdc9bd074a26125f1c05d03fd17b618383348b8f10fc08442258bda171a057c061015e08945f14bf98bc616122d0c5a101012fde137828c97eb0b1c1584bf386160cd25f8c4850af52fbe281856697db09d418882e497d709bc1724be987ba027a4b5c24d03d92596137828a8b8317cc2e0458f8be2163a2e5c9650a4225aa2cac5f50b2909662e5825897c700cc03b45c38bea170a2ecc04517c516262ec80810b12168a2cec59d01012f9e040838d0b3a17562f885d497cb16fc2f185d697c706340e44be1817e1732000c04f000203e25efc06707ae027a2e6c5cd010125ae4b5852712cd17362cf819501f1161e2c385cc97bb013c194c0810652162a5edc5ed0b6116ee2f985ba8b5b17d42d645d18be617425ecc5f50b352f5e19e832a97ab16cc0bc412980c604a22d2c0f9009e16942f9858a97a7161c2df4bd1897214425e7c5bf0102161c2d04bcd831a071a2e5c0810b960ca62f98598825b018c0964327865202641934bcb87ba14e25e4c37308412f1e226856a978b093419a4bc3888a15a25e0c0b503092efe2008418977b1574162856e85970b2c2b84193832600925ddc40508c92ee607b8108976f05d419b4bb5833a09141044bb3848208225d8c30b053d2ebe2008416931b019c1ef8353076d169e2d3898d0a02141c4c7498d9326140c4c645a7931626242828984832b17b42d34193832606542ac4bad890212a25d5c08501260612059c0b304d112660df84e28763019c1a683b0892b126404d849487630f141eb83b097530e942314ba7848a082a103c197040d2e961d2851497470fac1fc809e9743115c2b74b9f888a110c4d04b9d881a103c0124b8b84ea0c141714b4597162e242768b449737065c12081da973311fc5cbc40508c5) (ReplayFast.packedGroup 6 0x15241464b41848a14d2545cac115152ae61ed8c4e8dcf15545a04599808a32220a8c151157111ae202846a83ff08c40ff446f879a166216cc16508dd055616c81548beb14043734241816231420afc15f0be903360b280cc840f09041034cb9802232de1eb83b2996b016c02e8208996712ec28b4cb181d6109a657c183096504860908c94995b017c02e8c2699570a041584ca985b615ca653c55b05b615b20fac55b03e92d0617582f1168132962af82b51947155427e4ca18186044264fc0b100f907360c681cc993b00dc07a49318a0e14144984c9b86ca2b3257cc8471322278c544c3650e5910ee221840108752a065408a8915f132662458c0488db26bc1b2898e80a3009c02840cd819a11b23bec7770efa0d943bc4c9790660d944114c95881611d2561c4c7004914c619782ed0659065e0cb8ac288df0f84237418f831e076a297c52f013a14c2649c05b017e05342e4470d8886111438645bd84da152a0e4c5bd0391324604a808505aa09a2540c13702622a02647c2c70d513236129833a9917078c26e4c8980ba06342bf4a67893a12145334c8786fa1d842134c85860e14a2640c1f9171531ee2908c6f861615e2630c1750955317e0d482908bb308bc2ec4c09809607a250ac04b15d113fe25f84dc89f7189c0ba86f2893713fc2a684fa88df11bc24d4055830e01524f9c403082d27c64f889f3026a28524f8c137026227c22c6c58d009d2e86164866696ff0c0c5f842c58aba0b142b64a6d809a01245368a110862299a584c2db08b22c2458a4b178a4215da58ac049009a2e045be843115cd2c2604b809309392bee0268b7c95df0c2c2bd4ae9849a07a2115c4bf09f90156115805495ab154c2ab819e95a71434360446d88da04b255cc45f02392a561ad855894ef0214041834d007200920e6c22f03991d0e06580fe8d2b045423243d987b20e6a305c44d179117e625f84da86f70dac1bd80248be30b3c08645eb801a30222b7c30b066d147e2258c3a8a1f0ffc2a5445d85ee01b214dc06d00c2019412f81b7044d0556228856e81b30ddc1cd406d80da036416a867b16261b14048808f00ce019403186c10a6a14745748b5f16fe2c5c2bc85770a1e0a6c23e845d07fe11ec35a40d985aa01b4132867b01b20bd432840d984da0a2c0d081ee81a7115c35d406d85aa03640aa806d01a6115c2b786430122023c046855b0c8214e4197852706222de2069c2d505f2023c046806501a6188c0fc832f06222d62069c2d50122023403180d308b6045424f848b1629034e16a85eb0a3e07e4033806301a61cc22f5cc5f00ce018c069451f811e0234032832f16b101b60aa82f901b201b416a8091011e0234032864b0c56147c1fa876f065e14d464087688a3f1c14038851f0acb07e43b4451f80c2019454a415580da055432580d9092f31743b443a78976152a1d0c21915290b96033806308ed09e62ad856c82ab036416a8091011e02340aa8497065e09dc1888b7684ef122c242872883eb0b542b6415585aa15b4048808d00ce018c2a7849d08f5036616a806700c6036434a81550d1a2bcc34481f508fa11da0fac06100c6110420084a702da106406781470c1604c455c415598f604545ff869481b301b435582d501b20be430581150e8618ba06cc2d500ce018c34680d388f2153c5d0406d85aa2c4c033806318de2f0c17c82e50c161a5456a868900da1a3423b847908fa0ffc2a78553088610dc2bb8565070e139c28c84f70d4101b634485f900c2015c0328063022a100c577846500da1a0403883a114f629dc09e813b03ea036406985f10bd501b61e781150bf2018402b806500c60fd435386a303f20e9c53d8ad305d201ac03681550a8e09e413b85130afe147c0394ad595e61a3408a874380ca018c58281f90d45042e0c1810a85cb31bc58982d505f21d0c630827500c2018c642811505d229f456a8215042e0b945848afb053a077457f4c8597861d0c579872903060b54589844b021d318617a860504ea25941468b310ad20684067861b087e108c2a984dc8e8731bc3a18c5d84ea0c44629474397861d0c63782d505f2320c033806100c60fbc37f807114fa317423b8c6118f1320e606861499030c442944c7f86ca105a63ec3a5173131ee17c860a98f311f42bd4c7780e2093410e4c758a3215e2639c3110af131c60df84dc98df0b545898569087e111431e8c6d8306043a635c449084131a60dd822698cf09b41464b3183522592560c21704262a72545ca8b042a2cc255bc4b909a529be0328ab714de04cc09a8ac094df2adc030806514de04c45414c5d98ba188a579c06700c62bca632c0cf0519318e25c81f9074a145a579c40b08f12ade030806500c629ec5798137156d318618886a298bf0c4434645d1879a174262ec1150e612ae6030806315ea29f409b8ab898b71c24223872898b311f462bc3070af52c4e00c808d01fd2a2609a8a88959f2b3c5898135154d3156293857898a707e4171419b833606742ac4c51987e0bfc03c4c4f893a021c1fe4c4d816e0ff226bc50709ad2b3625c84d49597094c19a4ac995962b342868ac88ebb084c5f14117829a02fc08b458d8afe16323acc189042e2f8a3a0c4c50abe15620b0c3d309ce0e32064c161019203fa396c071078514a60fc851d16cd123624685290aed)) (q (ReplayFast.packedGroup 6 0x33c6334139827234440d68d0702720df42fc8121073a35ac6b3877c9ad70df42fc8d698b5225a26b3c37d0816109c1fa80cf08ea044c1ce8cbb0bf235526afc4c303661372683c139035a341c1be840b182a1082683cd110271207626181b509b904e60d6840b1a32341c0d6812105e2102c23a8d5f027220743c181a91ace2b3240ec1ad08160bc46af839d103a250c6b48812903b06b4205847500460bc46af839d103a20e44c18d6980e20f046b3c35f089e108240ec40b08ea044c40e4d07835a0484178840b08ea357c4208d0707ea258c09087df081611d4089881d13a1341e4b187df0226008c4c58d6513a104e6089839d0ff2359c1fa8793114e21cc44f8d0702ea04e409d80cf042e109c1af8acc9acf1e4c4398113004621fc44f8d6580e22f526b0c2c71a75357e0d68d611abd358e21f8d309ac3102c690c569087e34826afc1ad182a102c2108d5d869a32da011c3d70766008c00b801108962e9a6adc071078204f41af80cf084d356643b80710fe135562d489d69a9b113c2114d4798ce15a4067843f084500ee01d8037084d20760ba8cbb019e20742114d438aa213f269fc28105d53106620828a9a7b149c2bb4d3b83ae35621dac3d707ea0ed267dccfb1a4906b60d683f1192d33be2a8855509ed325e1eb83b49917122c5d44c019aaa211a58ec549051d2a5622c86ba930f12142bb4973888e226243ac33b10ea088246dc303178921d609b8290903b10fc25547f5888a266a3f0c17506751f16645856c8f7f157c15a47bd897e157c6a647bb835233120d6c3f103591e26089830305d51dc61338c00882f075c5fa41ad85e606b420b87890ee234443e14771873a1f1c2d487c51a6a2f4428c849b038a30dc0eb87b10ee21e6a20bc2f1035a105c414897500e20e741df44179a2206b417884168eef00cc03f4417873a34d420b85a90eee355c4b8897303522f44145851904da126c0eb88d28eef16a4412882717a2146424d8777186e202a3bbc1c503ae1ff43b8c26d1761105e3f68d5710e906b617982f1035a1dc43bb87bf0efe105c68887da882f06a41b287bb0fca13542a284b7082e1f8421f8a868f7713542a28443082d1dde68887768efb16a43f1477785e20bcc0d68c0d0eee0bb469a839d0efa1fd43da87df0b520f5c3ec83b30ab60d641ad8d3709ee1e8428c8c6e8efb34d41ce87c10f760f5c5e885a9076614643de835b19dd1dde1ce87770efa0ef23c3c1a9056d1dc63b88d11073a1e3c3c3878d0feb0d9458e83c1042e326a0d6cd1105e206b43fa839d192e036c1ce881d1aae261c4c888db050215741eb83b3107b0d6454a481d903a20f41b28d3c992f158c06d812f192e34fc03883c106ca34ea69fcc5f130d325e06d881d107a0d94221841c8feb0e7468887f4835b34440d649858b52210a41dc1a109fd06b60d682f1192e20ec06d839d1aae0e742d48c5f1316350c4c2483b81b60e746a38d3f108216a46a1883a9a8f34d41ce881910422f442d48519103633bc1ad8cb6992f325c1ce8d5707ee036c61a8291035225f264bc3f7192d35162b38291051a133c6a34c97992e30d440b4c9781b630d41468c971a8d06b60d68d1199f632da2d4c4bb0a4e14420d6c2f1035908ce28c8c36835b0e746ad82dd1a2216a41b28bd104660f0464d807100de06240d687588b5334441ce8d3500ce35145e885190936150c1eb80b7076616a41ac812308e934461ce8d109ab72c74688c8771aae1fc246dc81d11b606a46884d598abe32aa6abc071077d21ee038821e8feb1fd4451887b1aab0d946a9c071078135463fa887b00e204ea6a7c26d158d23f663388fc9a9b075c27e4d4b86ca352606d8c4e9a8f152420d4d4590ee21e42938bd09a872a1c21f8c5089930d6c2644ac783420a2a53acabf158e04cc53a4d418826049423a4d3f86ca0ef2627cc4f083534f6200841a9a77278c23f87da9a73100463f4d3785021d0269ac35307be0eca470c30b11c134ce28c8bd09a630f141eb8421081a102c1db4d2f85aa079a1f4c40d07d134b624584629a5705d461e4d29891615ea693c4810af534961eb83b687d30fa41db4d23891615da5d3c0670842108c1a68ba69a430f142104d1b869a346a68fc40b078a346a68ec44b0965346e22884209a33113c5e4401f803e0084107809d076d340604c809b1a01345e121816382c60caa68ac0cf17ed344e4e38b9913b1341e68388b085c70c1c1714d1184da0a3a687c5070acd34360b683369a17093419d4d098a920a2a683cb1d114d34160eb849a9a07036c5fb4cfb86b633ea680c20f00460eda67fc5050acd33f61ba85f899f70d3426d4cf9860615e267bc375197d33d625f8cee99e705d409f44d1896e14042684ced99da26c2678c323056533be2ad84f699db14844d54ceb8a3a149c4d64ce98a3a149c4554ce793b212044e34cdb81b604fa5bbc48b16ed11fe2008cda8807100c23f4c29880230a2650cca1021d339628e857699c712142534ce1860e24d266fc30717e13376220841699b7036c6144cd981b6319a66bc0db083133562a3828c99a71f9c06d89b499a314842bc4ccf98ce1a42666c1a10521332e06d828c999314642a14cc7896a145a662c0db0521330e0ba8cc1860e0cda65fc1bb09c532f616a81ec997705d409c4c8981b61072628c419189f) (q (ReplayFast.packedGroup 6 0x2c240a486a916fe0aba0a4c105087e05245f88439053a1c3219ec0170e8e0cf424282d50de62bbc6474439880210e23a3c001087e005c024810702da338a0a4c44f0e41000600b800100921214084816d0951000604b8093093a005c02580490e8e12145368b091bd22d345788b8102062ca4053814900022fc23a3c65f15da1b6c04b8093093a2c5458480cf01d62b6c58480970126127400b8103058613ec3a38b2895db2c2400b8bc30ce52b6e63386a88e8f005c04b8093009a0124242849d15b610c4593473f81d6353239dc44f18751b6e5e180168d232c2432fc485002d0cf62428b08848f0b540874017802e1cfc123865f0d21091e00b873f067a025c049804d0096126c28c849d048e0a7436d4247802e1cfc0268299067a2bb43a38097012612742b4842f08622bec5c482d5048d1b6e19e870d05aa31bc36d470d809a012c59f84351685005e57687470ace2bb43a385030e7613942b48017087e1c341bb83d8867b0cf421f8b7a8cbf01340258049058e329219ecaed0e8e0cf416382cf0d22197c1368b7b0e1a31945768747009a012c2118c310a9e154c39d8bef09fa1cfa5bdcaed0ad21d1a19ecaed0e8e012419e870d15c90cf6024810d019e043c07880eb0cbe2eac667804b00920abc19e81ec95db2bb4584804d086a10bc16d845916f52bb65848095012601245d086911bda116454a86db065a10b41858aec9bdb0b6c026804915c10a7e13a8305053d37ae1bb85f89bd31c3439084410e8d173602185cc86b30d6419d4de7866a2a8e10a8aa29bcb06ec27f4de389b6357c1bd4de1816a2fa26efc44b084537761298338995f112c6574c71897e31c26edc099013614d26ecc3070af1375e030806707953756031806708f1374e5c0843516f53746046849d05c9373e07d82b487030e046894dcd89820dc426d4dcb86560ac26e4c2af03ba13746e3c5550a9a0aca6e2c08d0939370e16381ee82d705ac1954dc18abe13f26dfc0eb0302112c2598147019a108a6dec1f905cd2d46075851e965b084c19a4b2b842617ba1d0cb5107422caa545ca8b16a62a5c10c8b2c9b6f019c6db407b823e01ea11cc239041536ee0fc821a9b7307e41044db7869a00926d5cdab0ff136d6245848513750ae64b2892882030ac408082b89b67092c29c4db183f2087a6cec55f132a1562468cd9d11a136be242892e9b5b253c183892681970ad406585589b5721940fc88b09b5309f413f8024932b0a0c4ca4da782d2043a4cac2850049234648e831111a1059e15a81670561090e242899482cf090c0b3832a9b4b233c29388cc9b4724ec29389389b43155c1584d9f888e22da4cac48b1329245648a8311118d367618583071185366e0ae832a99a30c1c668407b882611d2019c03300f522ae28185071155366642181a91159215657788549b2f029c0274d958a3a348a6c9c55b08a615aa6c8c30b159514fe280851b0a7d363e0e280f70545363625d85129b170d7c1de4d33874a34ca6c4cd890ad12b0e2628ac29a37131c68d4d89887e06a41488acd019e36026c3c2c703d536160d48d8385220a2c06785471aee109a6c0c35f085135fe0d881bd004935f62af81d7098a0e3c27e4d7b873a118a123c32d0496091c24d4ae9981a266a55bc29f066a0714574453f956e14fc1098d729af314642894d39888234e26bbc35f09a935d618589009a1334242324d738972144a6b8c373130135be202854a9adb0d541124d6b86be136a67dccfb08f135a604d83fc9acf2e7c2b44d63837e137a6adc37b09b5355628e8c6e9aa3121469e4d2d84a614fa692c251049e0202690c2530a3a150268fc3e10765346e0e884fc9a330b540884d138382138a688c26d053d341e4d98c55135d33ee1f0849c992f13f427b81d50a69308e69283ca97c3077c2b6498580862f824c0c0eb089e10a23f0c55f03ae12fc27c454987fe15243f04875874a16a220bc55f082d20de1d283bc9023033c66647e198ca109a3edc30308d11e3e12988748eff154c27c46bb84a61f821f4c44118890ede1298540876b12fc26f435984320a420d6c521130d04e62028d2c824300c403b402380460ed40118c97027206b40118359073a344c1f48d20804706b4090840b08ea0fd40114121835a0edc09084510d7504860d683b705e2102c4c084750226048409c839d1a221dfc437878f113605d46a8477f881611d4089883710221f6c3bf81a9056e2e843d24981876e06b42288d3090232614205895f130220440d4828f0a8e13542288c22930b32ec4c0c0cf08a230ea1dbc2ed05e206b409c8121081611d408983b7073a20dc4c089910fca25b46b2884693030e740d681390816048423a8113076e2f0c41bc9810fa6356c41b43b7835a0ec62058d18827304e40d683b106b30f5c1db83591a350ec60d6840b02720ec468d8cb6876306b468f813982720ed409c8c971a0e0ec444f8139112a0e745cc43b1930a06b409c83b0931b157c2638558930b06b4683813919f60bc41f48985078a108421380cf131a23f421f84810949263663388f2930b0e745e88519131a35541af8acd035234144c24d5585020bb4210843f073a0f5c1db87411ad235546308b990f9933ee6838139073a33ec4e08b9913a10ec61eb83b1076e0d646584d078272325c0d68d630ad104e617681388efb) (ReplayFast.packedGroup 6 0x15ac25681030dd1174e03280630d6e0bbc1758c1f0cc115ae0158091011e12b429c81030a8614c2081c08f012214e400d81db020628da298c08f012214e43af86a10eb614741858a6280d701ac081875a89fb01940318a4514ba2882081c4eb020512b625f855b09fa2f8427f446f80c2019454543e580c2019463443a9967613ac5b64399811e02340368324871b023c046853085cb154465142e18936019403182eb0dce350a152c06700c6153c23c429d8a4e2d9a0c6c2f50ded00ae14e802b054a063414e8a650016006c27382e10a022e843b782e504ca0b0417b81ef065f0bd40e142e58d9a376437b418d853a023c046806500c634fc17782ed17660bc40c642e197421d5a0c6c00b0036070c14e808d010601840318ba10c56063456d8a1713ea0fdc0998185144d0a965d08762853b00ac532810309d61d34350875b053a0bbc33482f10f0e190214ec08f011a0cbc03541ff862215ea0f0c08f012214e2081c08f012214e408141cd85c21abc08dc30b0cf5040e047801b03b6019c51c8065022e28f4273875a80d72c4c047801b03b60244032853900d6040c08b84eb0d420c4435e41179466143451e410394861434531406b811e006c0ed806714be283c51c8abd053a1a82015c06b00560c0c53284350af501ae0158091011a019c031806b14ce127423c854f0aa613dc1fb83e480d700ac033806500c601ac50d8a47140e292422f811680d701ac015808d0032040c07f8067054a295a081c02b022e023400c8103074a03fc2af82a50ada1da208bc08d003203fc03380630abe0a941558dc10aa611ec2b68738820729941a383cd00561394046801900c6040c1c685d717a603fc14c82ab039a286422f8a3a82070d1c1e6810280d71394532806700c628145088a0f08be0f441a3806b02070ea42ed85d5071901ae5088067141e018c502845f00d60b9439c406b8ab6019c507806113de007400583b9077628345e3838480572994023806700c2015c032806300560784589856b095a2b5c0818a0513de281c5088a0f08be0f441a3806b08de0ea450983bb150e0e64506406b8462117c17085df0bba17842cd8bdb0b46054408d806b000a07fa081c1e104f22c4c2b5815309ca011c033806100ae0194031843514d628045128a49079a0b841188a310ba617542d6859d022e028c09a8a2b0206280a518c06714d60d1c1e6838c8ad712b4505843514c112b62ad8a31095a15aa518c0911b89288e0328a4083c3156c16481ca8057288c1638a2309ca299435582d50dee0c2c167867704da2b1c1678065148601845188adb05e2089c3668b1303c200aa511ca230abe072a511c6ab08ba08bc37b445d8616294a117c2ed08b9072e0eb84fd0aaa0ac20c6c6f70ede023c041800b003609a432581c315b6094c517402b80ce018403181cb13fe297c50f8a0b146a28c41a380bf045e063401581c88397019c03182e11432288c50283cd068e0a740e54a3f8c8a1d940fc86c4945b27e45168219147d29965c68ca714ca1da2533c091011a127a52ec2e114b929960328a4500ce29942868a690122023c53383f70a692e365c68b9305b62e3a5c9c7570a021dbc1fb8a6781220234533874a971f15b4048808f0036157429c81db146f29a42748a36971b1d8c16d8a54950f02440478a870a712e260328a4500ce2994534850d0ed233d43ad4b818042104440bc479102e11ca5bfc27301a20a325b8cb7111152dee45588a10a0a22925b8c36510fd2d362a3828a95b302c41e48ad896971f5c06d89a2956f09b418582b703422ada5a4c17f1a312d1e0d089649687141428383de967f1f5422387c884bb09740e981ec8a5b14b46f04b3d806201fa599c1bb09b92ca61be8420915309c414648618fe621840fc88a8964f12042bb4afb889610a2576c51d0a250f961f28a6c950b2bec5768a84962b0314063847495f704dc542491b96e213ac59e42358a9e36820e5c4eb046a072a122c91b06222332027c0a1009d083e122820e95eb0b04578c1d703cd2b1655e8b49171a13b45c94abd957a2d1c2738b4a957b13ac2748b8e94e729cc55e813315892a16542813114f92bb609a8af495b71d5c32581a90ced29b6125853490370f146ae4257842a08a412b481988960444259810908460b0c0b48742902f0594093481580ba016c53d47d1967e0a745b84223815e088c0cf43df9396269422389de86a70f7c1a982248b330d3468f40458086011415141c98b3207223c5c2c105620ad40f6831d04c62ed23a3c70d104215a4386882108862054222881707ee207c2838505103237ac40d470d85b616522e1c2d10b2b11642b943518aa215b201cc2cf00710afe15f8666807306fc6af849909ba0a5c1a8803901c200921adc55308ea11e41ad8d1e87bb05ec18f834082b31ecc17b877b0b2a05643ea83dd0fae159c67f85070fa213fc3e743dd83ea0b5c2b687d10a9a0bd426e878b0f9e06a42808b3282b316541ee87cf05ee1dec0ac81a905ea1e2a1eec26509fe150c1ee8539049234ba2cac1a102b30bb417a87ad12ca1e2a03ac159024d01ce1a383cd008e017c0a685a300e617842e1859507522f8c08a80748cbf0d140178582887305745eb433d809607aa0a4c1c303d104165e186f28003000460a8001012e024c24e80170096012419e81050cbe)))) (q (q (ReplayFast.packedGroup 6 0xc9401580730d5609d41828351059e1aac047808d009e0bbc198832500d6006c0ed8b1300ce018c0f58ae3037e1d5c25b84610e72152c1ff847880e7023c04682ef064a006c0ed809100ce019403182d103d605240db83510ada0a9424f8539158a01cc5a2845f020618da015c08f011a013c1778331064a01ac00d81db00561d8c35082d1060a07ac05081b70c8207e43ad406b809e01ac0e6c2d104f1052608d83110cfd02860308065152e009c050806700ca2d8c2e88b6080d7013c03582ef05f61aac36684970c9501ae17786cd0576075c17d81ed03d6192c12681a11b761da2027c091011e01ac0e6804f0dee078c15581d702922f3c24d42ab80d6078c325804f0dee0bb43668763055630dc3b4851905c312ec0f942ab80d61d8c0f1864b009e1bdc17686cd0ede1da40fec4bb0a3607ce0fc851283c701ac02782f70ded013e035867700c201940f1804f05e209841cc86cc809f0734005801b009e157c0eb822b0386361a027c06b0ec6013c035800b00361d5c56d81c30ed201ac32581cd00ca07cc36681f9165e139c6b941f380ca018c1c6404f80d61d8c3258331039a132c3b481f3049a013c0fc83010d99013e0f1853b00560874013850b009e173c2c941f380d61d8c3b484bb03c60cc40e6845d0d9a07e46bc84ac83c70cc40e6802b00d60104048808f0106019c030806500c61dbc0f1864b04d2094c0a487630ed214cc28d8b6f16da2d5c5868aa107520f341a381f903e607dc050802719261b3456e82ab1a7d0526005801b0abe075c115814883c701ac3b781cd066207f43ab85010ec6075c2af82e503c60c0c5fa41e380d60bc40f186cc83fb06ec1f284ff05c1078e33b806100ca0cd44b2824d0342089a0e6c1e300d608bc37b81cd0ede19dc355806100ca07f4185833504a6192c6a7822683fb023c04182f104d1078e035822f0dee07343b786ab011e02343668325060a078c5e283050cee018c23781fd161511be030806504a60e6432541e3805601ac11786f70d561b34182808f011a0c940e6876f0cee18ac0f1846f04a60bfc325446f80c201945a982b7153a2b0402841e38dee0c145e241cd80d608bc37b81e3039a1b3435582610c9615945c541fd8cee045439c8af319b21c920e6c06b03c6098411786f7011e0234179862b03fa0cb4325806700c2019403182eb0aae375439c8769039a0fd43828071074a2aba0fec30b0d55078e035822f0dee1aac185806b045e07f417886ab011e023419681e283fb19dc35586f7011e023403080650d9a0c940fe8399968e089a0fec30503c719dc3258d4f08dd07363a582f3176e18aa035c2db17420734035808f011a018c0f1832d03fa1abc33f8311161d07f613c806b011e02345d0832d03c6073400d806303b607ac0d081fd06a2046e183811a86a32c642758b0083fb07f433441cd80d60b6c0e68ba103c61abc047808d0656024433f856d06220a9424f8b770db10736047808d00d60b6c0f1832b0122073432883070ada0a9424f8b770cb907365d0808f011a01ac16d81e3065602440338065003615b42ad82a503b614e424f81eb034207f40398abd039a0adc5a2845f0d1907f615b86a083c7023c046806500c6199c196835105d501ae162822e805701ac5d0802a822f0dd46eb41038d6a07e43984073822e13a42738b36805700ac08183e500e601ac03287690ec6192c1cc86f703fa13f436681f9058e078a27ec0730ec61da4081806b012201940318d3f1b66149c22e83a904a61dba0fec3990dee00ac08183e50c9601cc3b187690122023c0fe85330ede146c1298a5083fb00ac08183e50c961da4039806b08ba1b340fc81fd03be288a256c6cd0dee023c04680650656149c1838b6688bb024403280631a7e36cc2a143998056040c1f2864b0ed201ac03282ed05821b340fc8a40822f045c5b4410380e601ac048808f00ca040c16282ed04ca097c3b487630d9a14cc3b7864b03f2146c525411789d62ce2081c399005601ac5d0807305c2098432587630ed20244033806500c6077408181f90d9a34fc6d98abd0a4e045c2758a68873300ac0358ba100e60b84130864b0ed21d8c26e84e30aa6375439c83750e0a0e941cc81f90d9a0bbc180c2f306010e660338065148d0c06032806306020e3669f830318a90b865d087630ed2024404780830032002c031853304d21dbc17d8b3305e206ec28d86770d9a138c17f837506ee0d6c31580f50e4a1ce406d8115157d078e59a84eb16b501ce03587bd005501ae015807300d60b84176838d03c50b8625f82e1166601b2170c08f011a0c940f1c4ff03c612b4355845d0ded040e52284eb146501ae17084fd073200ac048808f0a72040c0358b8889fb00ac039822f00ca018c1c685d505d615442aa87c485c301cc047808d05ee09841788325020614c43744073871a01ca0fec06100ca07ee51681fb13ea084c4fd41fb842a085c51740738056019c030805700ca018c117856b0bf61aac3b486f70baa0b8458986cd09fa0c1450f8a4313fe297c5278a0b03f607e40fe80a5079a0d1c0a680bf00e602042e483a517b601bc08c42e180c2019417882e10c9613fc0ef8a4113fa085452645d580561bdc355808f00ca006c031876303b6175436682ef05d619dc2aa8d4f09b9175627e830509d628d22b5c02b045e) (ReplayFast.packedGroup 6 0x2a1418281750ba512c635181f90cf50cce02b811705de0bf413c824d0df6185c0388103043909e61d4805705de00ac0338063073e0e84199861704f2183a1d0c06700c618dc13c8630873f303436a43338752045c02b82ef011e02340338063073e0cac23b847d096201c4199857b0aee0c1c56983be866701840328a9715260ccc1d044b198ae1ac21d0c06100ca057c541439f822e1bec038805705de1ad4030806502062e2c10f868d03420af41d0438d80e236c209bc05700560e7c1c687330a0a04da1cfc08f01060e7c17d82f504d2117e1678c32873f0bd417782d10602019c031827998b211da08bc06700c60e7c1f882a508f20ffc08b827909590a9602b838d037e0a921d4c2f500ad0e7e01583ef029d04de638872e80af00640058057019e04dc07a82f300560ea41cf8bf708861aca1cfc4430cb5035606a802a87270fdc0a742a580560e3439984ff0a0a1cba09bc057019e00ac579865d026e1cac281872f051a09b4148868d034209de16381d703d504de5798057019e197466680a386ee138a02bc057026e028a0bbcbc30e8904de0158af3026e15a40a7c443088a1c3a09bc06700c612c423b40a380ae05b40518729026e1ca413b84a6826f111401540a380ae19741fb816d00560244041838d0e6614143978cfd097e1bec599863701461c2408c861703021ca462d84aa823301c466d40a386a20ff202bc02b012201840328063028e015c32e861714de028c1c687330a0a1cbc25f8b330c6e040c08c868d1a7e29b43f0411998ce036c61087088147015c32e802b01461cac281872f02ee1b642b48ab7087e1a3416381108147015c32e802b0146046422283510e5104660308063028e185c1c9844b17861ca2051c06100c6051c30b8731054a1c2202bc06100c6051c02b81190c0a19b453781370a1a053c32a82f70c5a07e43288cf901450a9606d845e82330184031814700560204015806100c62bcc046801902321c6c22f8569150a10fc11bc2c701fe042208ccc0d0055015e0308063028e2bcc0158c8300c2018c5798057005629bc09b8119046e036c06b87130a061c640bb89f10daa014c2c58a850b8216ec16385d90d120adc3c38d1106120a7c0d28be2846f00ac33285030cda19a42868177029e19520bbc00b00360bdc13281c315ea08ba0a7c57906060c1c0518650823300ac08c8af31852196a08cc05715e600ac614871318ce140c3448719058e075c0f682a503d5015e579806100c6051c0158091011e015c256814f0a0e199430d81190e9d053e0308063028e024404786710eca0464312405795e6018403181470122023c02b86710eca189438f811994de04dc06d850d046d015e579806100c6051c0158091011e141402b85330c3e1d6c38c866914de04dc28680db14e9015e25f805702321b040518b3302ee0c0c3218acb0dd90466579802b00c2018c0a38057010204dc537850d0232053c0bb8091011e018403186d501b608de29a8a7482ef0b54048808319fa044422a83fc829f19441768654823300ac0308063028e12fc0408a6f026e1434599802b15e60edc06acc0d0c69028e033806500c60bac2ab847881032bcc6414057897e2bcc0308063028e019c02b806509fa188c30285f70c2a09bc5998cfd0c02184c0fc8c530412053c14680dd01aa04642d78bdb0b56163c2d980531452291c4fc839f014602040bb8237076d13f625f8a6f09fa09bc5378af31666146c0fc8ccb0e35146e5798ccb0c6913f63368b3303f218b222ec645147e117438044ad80561c7c2838712853700ac14d87510a0a1d3214dc29b0055125e0fc845c88df1ac40fc86fe88bb019c030806500c601c454c8a7b074a04543604393950229ca09bc06700c2018c1c9845d15ee04dc53f445f88ba29bc048808f00c2018c2868a750522068427f853888bb019c030806307262aea21bc3770ec231aa1f2c37d1bad0f3606782f3051a09bc14886bd10760b421d4c56900550e6601586710a0e14143328cfd0cd10e3601587330a0e1caa1a8c44918610a96005801b05490d1e146826f052206a435c430180561b8c28386f085a300ac35c85070d890a6e28185070ebd078e015861f0a06186a027c02b0c8a141c31f402b809e078c3a5829b15e61ce4015870518fa1da2155c17515ed0a9613081c2805700ac0338061072a0f2a14dc1e3009e1d2c24281e30056013c392840105350a760488dd085371d2c3928387088210da13ccc4b1bad078e0158091003a329c112418d836e09a2027c02b012200740278d930449013e1fb804e8237036c538407384c2150a027c0730c960bdc0274073809e0bb4366876905f218ac3b78091011e0184032806303f2147429a8b07153604cc0c18b22809f1dbc048808f011a020c03080630dee1da402783030a6a0cac5d9851d05e218ac325826904a62a8458681330671013e02786f700ca018c69f86cd0ed21dbc035c30708d1013e11787690ede14743558c6f0ded00ae0158ba100d60634027406b809e0bbc047808d06620cac027802b05f601ac5d0864b0ec60bbc3668091011e019418387690a7207e414e402b80d6013c177808f011a006c0ed80a1064a00ac36686af0d7a0b4408d891a8057013c050806b00561bdc03986e881430bbc14d402b80d6023c00d81db009e0bbc04680630662)) (q (ReplayFast.packedGroup 6 0x2e013802b0016006c036850301aa006403086330c820b5413281ed03de075c05081c280c3002c00d80d500c20a1c0e1806d035200640158503022e1ba408d82c70f0e19fa08dc1eb03ae0adc33f41178016006c06a8061050e070c081802680c3006406a80270016006c03081c30caa040e16a826503dd018600c802b00da140c047808d05de0b3c17a86e90dda045c357867f04ea05246294019803200ac0138057872615a200cc00b0036035408181c300ae009c1f8814f003218b430087470c860e9408d806700c2018c1488a8d026a2bf208dc05701aa01b432183a5099e0ef200cc057004e01b406a8103029e019c1f8800b0036070c046808300c2006408d86570cda181403883a50782133c546411b889e0cc40d48291019e0fdc08d414f805601b406a806100c603ac0a382f303022f0c330863d16621ada081c2cf05de00ac198806d0a06023c04681030d7a053c08bc27b022d053e33d8b130ad210fc087816d0add040e16782ef06620354036802700ae023c046806702060c940a784b9031a18bc13a83050b7211845b9418d98c607e45c583f10d01053e03086430d460c146f38b8a82070bbc0158331059e01b4281808f011a09ec081875b022f075c2af8dca82070bf413d802b00ae0b3c06a806d0a06040c32081e3022a36f2081c1d70abe0ac446d81ec81ab040c06a802705ee015c046808300ce018c17d82ff05e21814328866d07e204541fb86570cc206141d282aa8207009c17b806d00ae1bb413083f10d9e34cc2a140d5804e015c030806504c2089c1fb82f10342150c28c8965164e1ada036c02700c20194036866501aa098411382f10342259435c40d58c7e002c00d806d0386199406a86e30056040c55b869c82070b1c0f7824d00ca018c19d83350ad205b4181843f1a7e0444067834681ab01b4013800b00360bdc16a8265038607ba036c2f500ae0bbc37186b9009f0c1c6944027805601b414d80270a0e013c17782cf05a203541808103038a075c14f869c8207023c04181eb031a07b206ac2f5009f01b414d804f06020b54117800b00360352027c06d0056009c28386650536023c041800b00360cc4081804f038609a412981e9038a075c34e826d0ad20cec146843f02da033c5dc82a2820701b401580270a0e0a6c030806502060684113824d066a0bc4168830504ee1a72081c06d12ca0bc41684027820619c401382fd0c49009e081867105de1b1403682cf00560a6c272805700c20194031811514fa2c1450e802700a6162c2dd85d915fe30342b481d70e3e10fc58980f10be1040e03687510536040c312814f0e3e045c0678c670d4e0b1c0eb8177999a07aa0a7c02b01b6351208bc06d089e040c312802b00c2018c08b830105aa2b3c0888183088a1d1208bc06d089e1d44046801900ca018c21183ff0aae045c0b6833706060bac362826f12ca04de266854a8237061408bc2370221040e0368751005601840318103028e06040bb410380da00ac06780eb1a8a12b206ac1ed03d6097c0e1406d80ae023c041806700c2019408b813704f20ee403687650c8a0e9406a845d147e189454c82fd0ce2040c10c8b5505f209a2081c13700da045c13c80570eca0e9406a89650d890356322871f00ce018400c800b05de0bcc33880f50c4a01c408d406d84f204dc08b808f01060194031814f00da0bb413480d50fb634fa06ac05707720bbc17981030056141406a87190d42336430f41038c5a1954129810281ab023c046806500c60cb4175826b158e13fa036c057005604dc13c814f074a141408b833301aa01b4161839f049a0a940fc8dbb0a2e068425a8d8b09bd0a961528640873f00ac282839f03f219041d0c1d703d903560158117026e09e40a78333011e020c134839f03f203521cfc057074a019c0328ba50a7a2d52199cc0d0d650a96048808f00da14d43f0414f829e015c08b871b005617e41af844313e509e613c86ff19fa053a13cc05708b6018400e82790e020dd46114279826e00ac2828279054a0ccc1cf82ed19fa1af21cfc399034207e46dd853d0a2612d41ba84da86670a94015813704f2141437e82d506660684176806d0d62075c4b58dba866700ac16a85050dfa07ac117c1d7045d0a96015813704f21414047808304d20ccc129845f05490e661ba84e284f300ac28282790c810cce3678cfd0dd10a960158117054a303437c42a580560a9419d816d0a0a045c030806306660f340a343338122023c03380190016019407a8cfd0a661c6430f80db15910a961cc865684f333f43a34137805606ec27f84e306be0dd40a781370e02141437e414f80561d94282875a826f20dc02b411787ca0244041843707f9040e03380610cda195c30283a500e22a7a040c44f1861015e0408af3054a015c177808115e603c401583f10df6045c31b82cf026e1cac281872f089e17c40818b1305fa075c30b8c7703d904de0408057037e028a08bc2fb00ad020602b82fb00ae0bbc1d48081074218ca040c3a90056015c08b813705fa09e41268333073e0b3c015846f010201c40a7446f85de1be437f86b108de36ec5c581a10d0230ac258c0cf1851053e01582cf07ee08840d0821d05de0234041806700c606142588c2b019e11e409f814f07fe05d420c870e8963023c046806100c60c9425883350676) (q (ReplayFast.packedGroup 6 0x2540548093059e07a46488cbf06ee037407a85c70ad1025e22780d8812702a404a8051002e009c16d80930e3a1c443908507012d024e01382cf05b601242278109019e03a42b3809281d3033c026839b083e03a43378d470ed503a663386730a0e198a06ec04900260024390845905a603d408440a982da04140258d0b03d1025e2b38720810b02540428a1500a2009c04b82db0e41025e024844f01d604240b6833b020902160288097010a012406e80a90e3a159c28385050e22379438a40dd804e324460440a9889e03ac6b8810903020ff204ac3f7004e0b3c0004051804e0b3c00b80510002009c16d804908aa060408480cf181a024e633867280a3303400b80930c4e009c1678cd90ce5005e00b8455004e0134028860701261aa41fb86a50736159c2838699059e0ddc326847f0d09024e16d802680a3009c028801708aa01240c0810901d612c43424017802e009c16d8bc30d51014616d86a8807f06fc0f54027804e1b6c0248455021e0604026815f00a200fc6e94051809a01245708ae5085a2b9a01fc04d086210bc0af8b7c804f009c2ca80490e42113c087816d0b2a041404981b70d51009e2ca8105009200fc028802708aa34340874027820a165401f80270ce60144024809501d2343408340958b2a005c082803f00a213ec19b40518096012418182af06161aa201fcc35002e115425885b8804f012401380cf021a10fc2b48105004e0124067810702da012c04a81050b2a009c19e8049019e005c083810d087e05b42538051090e120c06e86a90bfa00fc19b833b061202a219ec0cf065b11542dc4051809a0124504843514a9009e0828595065a0a1c20a80490026043c08684d302da009c09781811bd22964553835900a10cb622a8717002d06de0258049012b302c1574093820a0254049829906160cb402481b715be10c45ba41b7809a012c02487d115d504162e086ef036e1b940828095010a012c19e81ed034209a40dd85f50dbd06de2e086ef020a0254042804b067a07b41348de5036e1b7c2298d0f0de5114e6c98000867b0cf4082c1050ba6174422985690de5114e29d8097012a01340258d9308a61b9429b852117222d3c2758b948ba7174c16d86f28ba7174421f804d08861b442b3850707360ddc36f45d18dde17061fb8105802e121458481048b73012408642cb8aba0b2a2d9c4450886208a2d7c485091622322d5c9c1090227422d0c05b1309023604682ef065516765ce842686870d0c2b54589871e33ba2b5c04707a62f9a2b2c3ad0849104e2ac841188261044012449d82ba0612045c08b010e12722a8c0231835145e2a8855509f10cce227833289e30bfc27887cb08020bec3c982f10f5e09bc28b87e30a9612ec3f2451785fe159428b87de8acb0bc417f87af05f61e4c299cb4709fd145e17f84f10f96100417d879305e21ebc137854b05fe12e43f244f185fe13c417d879305e21ebc13787e50a2e35bc3e685318816146e2258d150845145e25c84bb0fbe37943f144fd839e07aa27ac44f046113c617f82f70f721f5c1788cdf0f5d0f2e130854305fe06ec2788cbe80d301a41e54115822a2fb2278c81d15b2083a008c021002203d2269c0090026134a24fc49f0f29134e07a810c895b06bc0dc8024893f0c1c188879688df2494282892288db15541428d5a88c32524293894a88bf275c69e89d888bb04c46604439860e2faa1d6c0e301de009212bc3ad170102960528256886f060c40c43dd847a10e21e6c2c307b90d5602c881481970a1406542838ab613e20c9c283131900de01b819282f705ec1a042ad855a0d520a9c04302a616821e3c0f301ca2b0a1e0c443175d06ce0d983cd11610b2e22882ca836706cc44d8485078221bc5d08854878306cc44d83c10366226c24283c6879b06cc5e1889a83ff12140ff43c78366129444d43c1888a2a5445843a988161cfa1cfc0ef06f210920d9c1b3054222c2061c7430186108a1c9c36908410d1e2258c1283670fdc2b388af0a0e06cc4514333988e206c60d40a981522f72150c457195106ce2b4866b0cda110c443837706a231ac07780e3173a06cc150421596be2aac10a8b6a864b0c944f5852713d90c9628e852113d10c160388220841f089c178820e851f09bc147430183ba150a168c57b0ad20af6251833685572d3426942a98a4e363202bc04700ad0a9610c84f882cb155414282831ab504ae093812b02ca11ca056c0ad00f9006e16780f10846155c206840f0035015e02b83d30b110a8660e84de853f378c6af8c1d06f6344a14dc0fd050233c213cc37f084d091613d82bd01da0a5a11bc485137108c61b98428845f0a84217857a80ef0f2c0588076844b36d42bb42198aaa153415841e3878e32e461f419983320aa40ed414f816e053a0cbc45b093d063627884f50ab10586178819705d5053e11f8be882930174118859c828b099c0f7411b99c2258a08bc11711960c4448c411786160c1c45d40d5848a0c2c18388bc8177234400ec0bb060e00741858d9e8177245422388c90622245a050c44701b61eca036c94f0f72036c439406190162034223881280af0d0c0b0403188da277a015c0bb0b99009e0a2803101e90076183830b1171006e6bf829680330e5426d400b804e002c00e80910032015c015401986ee113c2fc82250735) (ReplayFast.packedGroup 6 0x26da21dc17508631214254442987922f0c57444159786272a1e4c0b7015e0f24163825d0a0615a42228443133a0fc44bf841505de226421489b9180a274a214c40b1b0a0bc441a4415801611f424589b902473254091823e87930dec05b82c704ba140c0578569087e0f342228443133a0f244968c5708fa122c03a89b8879303ac4c083c90e7d0f3622289588793043408883790a9e155c20781991b360ac203acc3b192a2c545e68075021d0dee05b800b062e0dec05b80dd84ca0f34161825d001603741a043ad8af62fc424589b686ff32541f0836c86f730dc05b436d88160c7640b80c508f10c5e18f831d047d0ab6227800b09f2126c2a984c7098a0e5416b429b889e0de41cd4247870e10ea11fc3ed07f6014211ec32106460142049c39f0125072e0e5842308420db416641cb881a0124166837f0851039e26380e682ef154c147842281cf154c26282cd084500de01b8426815f02dc07383f7015d039e160823e815f08f405b81cb058e05dc0eb8d7d04ba0e840f5824d04c2068407380af0ad211143d98945101a0c1449f83b106e6308a11ec0b703960c0c163823c82ef02dc1638177047f09941d041cb858e075c2af800b17ea072c157851707c603f412383a082ef05dc05b423d978a0e820bbc4151afa075c2af800b058e0a1412e83a103d6099c04a817701ce32742b4843f093a0442073c55f00160bcc1ee832b01fa0ad408380e7012d05de16381d70abe002c0e582af07220f2205bc0b7090e05dc283823d0a06259c2b180b70016115411f89ad003622ac1568937062e270c14d854f075a122c60289e6862f0b1c22a800b0a3e102c6238369059a073c0f581a11b050ab628185070a62013c4e1423f82ee08f42008443016e158c63f83ef0b4d08f611e8457016d08f611f80b782ee140c28380b7178627520ccc00b03a6073c0cc802506d20ab41cd40b78abe002c0eb8d7d058e0a141d081eb047a0b4c18b80b704d10c5e005855f058e075c1d0837b0aaa08643c5831f0722053c68242a5978622720bbc177062e002c15288a50036134a152c3170ac60a94256817708621f742438961137e122c62b8933080a115423f89a70536153c5e485a717522782256c177095a134e60689a6895b05dc18b82a50ac60b1c22a84310fba002c624851f188e169c1b482cd039e07b40f5824d034206bc182883e82ef141415284310fb20c5c0bb84878582002c0c18455021e03f4025831d04b60cf20bbc50512ba0c5c0058455058e121c4de848b18ae24c425688a108fe269414d854f084605dc635429b858e002c14d84b103a6012a258c1ed11b632aa256c01b181a2692243c2c7062e1154282800b0ad2110c4d2801b0a3e311c4508177819e0da416681cf02ed120e259849300950a961528457062d11b6202848b0d29115e2af81d705820a140c1800b1afa0dec22a855303d600dc088445386d20b32152c317047f35f40eb855f00160b1c14283a103d60b4c11e83f904d108f62af823d047e0a92142c2851b9d10c6218831708a60c5c0c082c708aa044406780eb1852269a229c50503020b1c22a8111019e03ac61489a488630c5c163818103ae157c0058d7d08aa044408783a101ce037c07e809703862fd46e084f9049617a2209c0eb089e2d221bdc2c30742096c0eb8412862f0dec5e189cf0a0a272c2188317058234ea218c50513960b1c4ab81d70abe35f41408d3b056a0c0c00580fb03d60b4c565883286f70dec5e189cf0a0a272a1e3cbc3139d0dee0eb855f1afa2f0c495837b112e09ec15d83c70569107e28e8986878f002c12283c68827157c27c8dc1072214d21e3c3c7082303ec01243c981fa01421e3c1cf036207aa122c1bd04890eb65e485a686f725940d08d86868f30d44d3422f861608bc2b4433f8622349a19ec18318310cbe19b816d18f212ca0cdc19b0419006e225801a84c709e401240cd83a22b5201acdbf068e03ac2258181085212cc01a83c9019a009a07ac26301e90006000859c865b000420943098002104216bc0010ac900de000803685a7000425642cd80020eb214fc00108d90a3e00083c6848f00043b8401b8002006a0b2c00102c9070e0008ac2836f00045ef414f8002053a094c0011b3904160008c1c81eb000460140e9800214b206ec0011bc100e6000803881b3000414f40a9800236da04fc0011b51025e0008994812b00046bf409380022e9a042c00106f50146000809e809700045d1402580020092024c001173900fe06d8bbe802f04a423b401583520aaa009c36509a100261b684208003005c00082d70002014434840018026005c16a804b03d600240df867303420004067828f05da1b22000c01705aa012c0f58009037e0cb40004009810a005c12f82d5009607ac0048015065d004e04280170092305400982cd021e0cfc00b40138026021400b804b0012005412f82d5038607aa009cc15007e005c024801300120b5412385b902fe025c07a403f802e012c166803e810b005c0258cbc80a3115c00b804918d901362938d72804f09040a34017804e0b1c04281a100a2005c01382cf0126025400b8051010a02a401382db059e0684026844f07360d7c06c82b70ce5036615b866f09ae198a054c027059e06840498097809a025a049c2b70cb102160288027009601240098009010a))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc27280750ac602ec2bd8579066e0cd41ea84a3029608b405581790b6a16dc2f385e30a1214ac5fc81c708861c2a0acc2f900a504ee239854f0efd014e1fb81870276056402980750ad20bbc0e4c49f066e15ec251879f0ef61f4c62e87ac830f04ec0ac805300ea1edc3ba879718ba0bbc3d5415987ee014c17781590276061c0294159847e04ec0298075039215a41938bf30a762bbc18582bd0af215bc1ea822d015605bc1f88c9f02b218ec31c825882b30b3c126815915462d620e4c0750ad2007460681c8847f04ec0298221030f0b3c0c34185859e0612110c4ad0ad107ee4648c35118d061e1fd818581e2113c088810d02b606120bdc0f10e7505662cf854282770bd402940e9986a2352029c07500a633f42fc835f01d204ec0ac83f70bf20d7c6f5856907820f720acc05301d20bb46f5807519fa17e41af813b186e14641e0825c8277212c3c2872d0fd103a602984ff034237ac03a80e9056e0476606879a81d3014c27f81a10bf20d7c67e8deb056e068403a8cc50ffa1cb4469405380a60474074813b07ee15a40ac87eb057a1fba0acc1b3178621a462e8aef10be11f40118c1b0b5d03a60ac811d03660fc407483f717861fba074c13b07ee03a462e822110bd03a60748071093a21ec11f898681d3317407481fb10b504ee1fb80751786213a08ec11d0276061c0bd87b50ad20fdc15e87ce82f71e1c3ba8569057a10fc0bd877a830f04740acc3f706622f0c0ac413b823a014c1f880750f321e843d28773035215a421f8acd05220d7c0678c4715f61e7463e879e823b047402983f1027609b4272853b049e14242f28569051a10fc06780d101ae0a2c61d83f70636061c0d18d110616203a18dc26d008a2adc4af86e1128225444ab857f074a12042048462849f09b42b4828d087e033c14584cd0792152a09dc265023a09b426b828a823b0c6c1f884e50a7601d422b850911ae2004480869b0d2e232c2f285cf16fe01c42d684eb0676330419b813b049e0944187811d091a168a275c17507ee23d222bc07508ae2f0c1fb87fe88af014c0d4856905220a2c21f80cf0a8e360426a431b80a60fdc03a831b06cf2f0c47a431b80ea0c6c24e896504421fea18dc075035236244b282ed117d0c662278c46847f14341df422183f603a2029cc0d00a61fb40d98075109a317442e82ed0ad20fdc1ee41fb80160c6c18c823e80a7303403a80530f361f0c3c387788393231c5db88e280a730341f884e50a7601d40e4850912e2209447285cf00e209b42c9828d01ae327c0298ab713fa0b544a341c9981a0fc4272807509d6072415b8ab708ad07265bf87fd11a6231c47486870d0606a40388c430442093c1288acd03e207dc126836706c6327c2c681c913ee27f40ef81fa89d730341f8826509ae0adc03a87fd11a623a443d81f905da22da26bc1a1090d12760d08102890f0b540f74457901606a44a343dd90ce0af4440403984fe00e21e4c3ff08450e9e13683a707fe351a1c1c1a106be138a1a5c9ad186a2752197c36d18750af6577830b05790c8646587a1176e23d218bc8010f421cb446b429f86be0ed2133c0db163a335a12ecc7310b905ee185832e81d30b5400582650a860d040bd80e8846b06cc10a850510f20e94448422b86ee112424e40dd8342138a03ac0dd00e907160898db88247204427140fb86ee113c1ec84c109b501fe606888880eb3034091850500ea002c11589ab058e01fc40e8b3301b20a7c2a680fb0fb60aca03fcc0d0246141411582c71356147403f852f00ea209c5e1899d090e11544a4825316d60b1c00580d901f6043c6e483dd064202ca091c07f045614bc12e8c0d135a26c467582c708aa0fbc4bb8b83097621d44cb85791a7a048c2d4830308fa13bc1ce81c5046a11ca12ec07f1acd090e0e0834b09b5085643e81b3074a224a0e0cd5f038200920c8c089013a0ff203fc3f700fd05961668dde806f00341c184571b9a002c26d85530a9a00da0aec0e5084d01fe03f80dd80ea031e00580d9004237ac1bb8c1507b101fe03f80750016036416380fb01be3054086407f80ea0b1c03f8261037607ba03fc0750016059406c822b01ba0c5c163825d032200341f8807f01f600841f6823f196e14e460a83d9021a043c1af80cf018a031c0b6826702ba057c175847b048612b42d98443066e0854258857518ad090e255841d133a090c69e899e862f01d406e82c70016036407d84dd1b8e30541e440dd801630dc18b80dc845701d400cc55f097e075c00c822a89a70ddc4c044c786ee113c24e432381fa0c8c157431f85860c7c07e82ae8963111449044ad888a110c4a2449d9b9a002c26d855309860b5a22bc00b09c61374216c383020910a61be876116510dbe012810506de136a133c2671b910f260f7810f04cf099c24e437b9b9a0df464384db0333130c166412389ce10b42bb403585e600d205bcd590f1901d605b83f700e902be5fd89dc80eb0dec1e48bc312ae10a403a80af016e0b1c22780eb13021cfc12e8111021a0de42a7840f033208d42588d9a80eb0dec1e48bc312ae1f3c21480b700160b1c227825d07e225f403a812308ae073c22989b7080a2ea44e64453889e30ec2298c4688af07b40f5824d04c2068418288328247002c23e848b024626da03ac92b060e15ec23e848b00ea) (ReplayFast.packedGroup 6 0x2bc03f8569056e068405b84430f9102de21f856319b220ac4bb872d06be0ed426f839b0ac215546b640af90ae23ac23f87a680c3327c0c88bd900c202bc4448c35113902be2b48b3f056e06842b48cd9105626c44bb89a10e5a01c415e835f129a0ed416a8ceb1555018647d8c3511d500fe03a81370a0e00fc03083ef015e05e42b4843f035d02be47a841f1201018601f80b1026e141c03081b310ee02dc67283bf08fa0e94199888e80c300fc030844907d604dc0588507001e01d40d18d4718ce102c0678afb06be0e5421b815d015d068e18b890106be14746238d2311dd018601f81370a0e003c55c83330ad211144e68d95136d00fe05881370a0e035401f87f10366147423483b70a820c0c435824d067900fe06a81370a0e01d401f856918ce033c22a800f00c2060c68c403f91ca1e84074803e826f069c0d1800f07de0dcc03a818f054a0f1c13682b70a9204da0c7c8fb031e31120d3c1a3001e02c40d387f7036621f445287910e5a01c426783bf10f608542868c2f0665069e00780b1034601d40d3856918ce0adc21f80cf187606e41af84cf15f604620dcc1b90f0e211440f8837105d06e64c481b90fb9069e40289030f4e237448681a900e221ec1df850d074a15dc478847d0665068e00780b103460fbc06a41a38392068c3fb887d114a069c44441a384da0adc0d181a9099e1e046a4882a839301d44818075100a00e43d38a8911b906e6396883e835f1df411841a795121e420d1c9a719961f72058c2f70161063e22288fa82f306cc20f8896823311144e740e98886239206ac00f003b00742b440b1816203541f780e906e6113c5e4840d07b103a667b8563001e15a45a1834b0a0603a206ac0d50232055e1bb8cbe823302c406a8157089202ec08c835f02f202be00785630b4e02bc1de41798892102c61d82f10639046622483d9081a31aa057c00f023201d411a80af0a0e259c55b890882af15a4007811902ae141c20a4157888a275208cc0750a06141408c88a481ab02c403a80d5037632fc1af8ad905e2063c126800f02f2055a0c7c2270b6207a20bcc075078211bc183891482af003c19a81570a0a30344a64157981a2522074c347139d02c6074800f02ae02c20aec54f0aa6325a0abc3e70016113c27a8bc901c610340ab414f8016153c68d8048816302c41f5800f01d2002c0a7838f072a31ac57d840f02af0b4c0ab4159851a2fdc13688c082af153c00582cd03a22b545a082ac819b0814066414f816215a421f80e9001e002c1cd837906d2055c24d8ddb029e07a40d782d30092038c6ef415781d215a421f839b00160de40ac40b1801e06445ec8569087e03a403a800b02ba0e441c78395189a0ff404380b5016232840ab82ad03d2153c0d782d682bb002c24d829b02b3074405c415783a2077c16b82cd007a012208cc961156e240a074cde501ab003c2b48061888600dc01cc07511d6141c4724037806e141c4a68ab7111100de4418ab7128d00765cf85070071003e1f8803704c2018400e8075001603a406a81e90b62092411381db001e0902074c073006d01861f8803705fe00dc1fd801d0016018406ac1b9035e02e602480799a9a113c1c982cc80c309840f4807303a213cc107829b00f1007601b82f1006e0bdc01b83f700ea01cc28c8569003a15e2029c4450886267201cc4430fe900de01c806100a6002c6108377006e154c0ae810480a70fdc01c82fd00a50286245823680a700e4179807500a605642b4801d0af2035429384e9036634446d282d111f101861fb80390172014c2b4815905e602841d48061075a140c1e682fd02310186222807500c102e601c82fd00720fdc179805305f202842b480750af20354281852709d202e448040d5830e04640bc40bb9a6a206c1cd40a180ea045c28180d480730fdc01c84c707f600e40ac818502b200e41f88569014202ec03a850301d2063c1d3886a8177014c01c83f10ad2056405081190176257208cc2bd156e226205dc053049e21b2050c05300ea0284281818f0f42200447a88d706421a6c34b8851119616a469e8cc302ea35941878b7f079e054419d8bdb1a49028623388ff10a6233446c8907100623dc34f87a305a22dfc03881a9060a05d4187830d043e04fc5668251095207dc06b836309121722030c8f70a0623d201cc0bb05de014c0ac856907e2018401c80bb0016036403a80a1095a03a61858c6f0a4e13a405ccd110365028605c81fb0142238c47488d305a234f443a847d1a822382050c44701d21a4c47c884f0f3e1a3c3ff8d3d0b52331462a81a7034604640ab83cf07460c340b885c88073002c06c8075030e00e40e4826d156e0a34050894880c315a40ac80bb00ea014c0308503031e34f417782210f9e266c47a8cd9112d088622384a311ca15bc4a3418f831e35d44af40618ac60f7c0c3806105de0722030c5630f0e2adc03041c992e622120c3c8f7088e239a05dc5690ac6056403a8053001602ec2bc81870a06149c274818f01b207246888039036507260fd87a5176e23e20c7c321139a0af44af41878ac602ec2bc817903922edc606899c82f32564223846082b3014c03a82d504ca07bc0f6818f0492150a029c1590016014c4c0873f06f2153c02483951a3504ee24d8d35027505661fb80530ad2056429d822105e6)) (q (ReplayFast.packedGroup 6 0x45c19c896c802f0bd40e6808300c20d7c17d82fd05de005c0d0801d01ce234408b89d912da1f9442381751bb9005e17a81cd05fa01fc03082fb024607bc0f58089010e02cc0e88ca1087e005c14b80cd020d005e045808706be0bf417780cf01c229dc00b801d01e501862ca808f02ca0a4c0d0849905ea0bbc17d80650316061c00e88d1020a0bf422a8061021a0e6c0b6815b02be0fbc5e68743031a11d40f680d501ae093419c815d1936253a0b2c2f505de0bec0b2810483170bd417782fb020a0a540b2c06503d607bc0ea81090095045600e8164820b0bd417d82ef020902466d38ca0811f0bd417783270229019600e808f012201920c3c037084d06160c283110616244a0c2c8b5060e23120c0c7e50f5e1ee46de878282f324d40fc8840822f2b3408b415d82ba247a0b2c8d10af1019629a8065064e1da432586cd0ede2344294415d9286237c4108c811321056649c884313d2317448540b5936602d4493414f99d633b2068c4c501a213da09bc51d1369047649a89e512c633444ef4117822e007408e412383de04640f5404983de01240f54105803a234408280e6823b24d448289e304ea24d46298840823308ec13441158a5e0074468832516f1042604c808704d10416234857b090a276207bcdb50af503ce20e87cb133211b449340eb97e220e2074ccfb08e9039e42489ed127a317448840df83f21eba06bc7df138224d408a890481ab243c3f2893b022a271a068c54f06b9033613f80fe8193157c5fa40c787b612ca05bc48b138102d60fc882c812b1d040e18128811b10e422e8bf6810706fc167808503de0bec041808f04d1014e07980e5020901360fc804c809308ec0ed404595e6114a01fc05f0cbd00e61b683b3013618741bf40378aae103c2068095052d009e047808c803b003c2b3401b8376097c0f7400f80ea0114282800f003a006c60688e68037009c00d801d01920352013c075003a003c05b8568803b031c00dc00f008a141c03a801b01d215a200dc01d001e011403a85071202002c00d803f1ae22d4439f88d711de0ffc645401d80ea01142838367001f15a40078027007e26041bc800b0e7e01242a9854f00a635c41d4801d008a141428384451396074427c8519112e27344be89b7056e2e940d081f115a9009e00780f105ea113c00e85f100c20bf40ad8bc0803b003c03a800b0892006c01f8d7101d626040c08026801f007401f8053001e303417c8036803b014c00780390039018616781108073014c01c804480a7031c05a80531bca039c01f82f30ad216cc60684b118ba0182029c0c7008a141405a80530ad102d6073803f016a032667e80750016047406f80d8816b01d407380450a0a00fc1f7822b001604740678c6701a101160078075008a063c06b80cd016a011400780c90e7e0ffc152826d0ad204642a584cd0515035e17e80b4819b02d426980c9808a035a05ac045007e035c03fc44f01e20bd41678185016a0442022c00f00ea01fc0848075001e03dc01f807f0192011442b800b01d62bec6ef835f06f20da4066814e819303dc01f800f00fe01d40648109981a23aa064c0eb06a101fe22a807501ee00fc0c0807f130235c4075802786f20424064802680ff003c07b803f05f201fc1368c0d045e253208ec18108aa042406480d9001a009a07bc2fd01ce002c00d80f681cf002c042c1bf010a0b3c14b80e101b102162aa827d04fe02146b140d5807e31c401f80d501ee00e622a8507001e0bd40738039128e0bec6c8882481cf0b3c22180e681ef00fc17a800f0ad2110c01c89b1129a0bec4158c8105de2492073cc29175e033c1af810d073603dc12340d5807e31c406a40d7801e359a068cc0d1109033622480e7121a240c25c8acd034206a440280d1051a056413580cd02ca0634102819e819b033402440d1819e0a242878dde816f111422188e28163033c61c40af88aa0442050c44508862202030c445133d011603a89030a06242201fc03f008a018460a842880c300fc022837509b612d41cc81a1001e0fbc67e80b100ea018428280a103661fcc6748aed076e2184176886c81430adc3d188e7030e099a030c1a100c206cc42b88890f2233a444e8c73088e318443182ed10e1018603087c9186a1f52030c2b711f623ac2238266808b003c01f8045016e02bc1bb80a100c206cc672822b0b5d0286115807501422f0c47c40a18a0a33946f580a0815f003c01f8045016e02c405787f710fa1e4410a8d56816f0ddc205833318d62ae2057c00f06ee01d4057837702460d42057c18f00c309b406e828a808b018402280af00ea02dc0d9851d08d215046378303049a303419e8866816f3034426404580c21414058803f016e01142b482b701a2110c3e340d1834214742a08c6f049a110c24387b0808b09b42b48c671996035c06882b7034201144d5897510520a7c396404599ca14742348c17062a09b4022842b085e16f4151818b097a16fa05bc075015e0184058811d00ea02dc23f88e8816f01d428e84690a820c0c126856908861ff41db833d118d02be0578061016e06cc606841f110102de1368569056e319c21f81a1019e2adc25682d503d6363c08640af80c201d405781b3083e213a057c06100ea02bc23f879f083e1e92057c8e3083e23a2030c075001e02c401f806107d6) (q (ReplayFast.packedGroup 6 0x2e84065c01d134501ce17b855d11c625141858c7b134231d403940a180820ca46cb40298082029c1948028801f003c28540298052365a04fc0a1013d032616080ca812b040449c82f11086041c3f18095135e000445680c90f76277c62783831989025607d8001115a041c3f18d9905160a442a380cf09aa0d7c61c89c515f602544eb410782020bcc49c4101820225940838969060e17bc086821310860bfc084410d820e17b44b441098fc6041c0468968820f0be41768939000222b417b884304de0a344b280c9035203ee07d89de820b33542894101800222b207ec7a901b623b207bc001036502ce05988a681eb007448840f388b61252078c0c30ff103b6179820a81d70a3c21340e9803a36d204ac0951759014e1bb805309b5039e26181b509c1004600883d881a302b40684081984202046e6819881c3357c1c0836e819712fc3f081d71b820f8c065825b0a69032e0eb84bf0abe032c6e0824315e1035e216805281a32cf408840cd8fca036c4d940c9935e036c3f140c3905a036c3c140b39166140445640a983ae0e8418f826504b603d41c88bd91a09027e44f84411115027607e817d021d026e2288bbc812b04c45ff408f8816023c04a8d3703260b3204ac40b011e09e414080948123157c04b810105660764208408f8816095c0c982cd04c5009e22280268113113c0e540458816064c022408783520a4414580cf0a8e35dc57d408584ca2bd2028c18305aa1154028408385aa060c2258091195d019616d806480131034004407f829a1682029c55300a6109a03ec52705c100e61978c3b188e0d3401c4079889632bc19785a480a30244259404b810e35a2024c09b076500f61a4856a806f20b42208838806310fc1ec40278886267a00bc9d9088226ca009c9d10fbe05d44b1400185de000417a82cf009209ec2af81d70f7e0324122828501fa009c19581c3049613e2000c5c305de0bf400083f101060bd417d8013002e14bc024827b05760bec000808305ea00c412b80e101da0224012820d004e192c36686f70ede32143b4403181060c9400083ef0449005e17a804905f60aec0418c2b002706840df8325007a376449c89350bea24f2000c2fd05de0b3c00082bf002d000603c80cf0106000417a82cf002e09ec01880cd002606840d881bf037a035c1fb807c8027020c00082cf002e09ec03c8031019a0bd404781cf006e012c2a9824500fe01f41fb801280970c742648558806f126426e836b0aa60212018c08305f601e4067800105ea153c2a6831d073a02141a680311ac60684025809d07ee035a018c00100f2153c18e8085075e00841ce8dd505ea0bec041804b184a02741fb8051064a02640188bd1006e02ca04ec03101d616a44d987e518022642028c45507f20142042c31d0766347c04d861d08e901e600082f5059e005c13d8083185606840d881bf037a05ec03c83f70152027414e82b5010a0cb204ec2cf002e30ac17a8083034206fc000817b00f202a41fb854f013a0abc5e6847502d203a204ec54f059e005c6158001037a06c417a8303013e026404e80b300420ecc63c84728167153c0938c7908e901f614e830900fa0cb2042cbcd06b5012e0bd80008063278c4ef80d11965000616780171742000406782f5010602cc02581a1037e00c406b404b810602cc17a80850096030c1fb8db501d634f401b857a81870bd404182cf002e0bec1928dc303d608941fc8118810b020c17d80c3010902ce0788000806f25b4183893a80030b3c00b8ba1059e005c61581bf03420bd40418037000200c61fb8db5016600c422f85771a7a368c66f896c80030b3c00b8c2b01060bec06181bf037a06c40d0800106be02ce059804a806f0b3c00b8c2b037e068417a8083006e01e6073811c806f020c167801705f630ac06181b1006e01e206bc0d7023903ae4d7898f1a72275a06bc0d709aa151425b841b135d039e05980d7806217d44f68993193626d2068c17913c5004e39287630e0a1d5c009876e819b00e441e836c81871da431586cd0c961c1424b87388167135456684b713d100f64b78963007a25a2054c1d317960c0204fc0270612027a047c27b056a165c047409f82c605ac23a408f84f60ac417a82ef17fa0792044c1cf03ce042411c8bfd0432067a028c05102fa120a041c04900eb01d42b3407f865a073c0b3819e80fb132418e40618a4234b2025c9e31316277c43a89c080930b3c00b403d92da14fc4094017802e06fc27f8048802f005c1fb801707e201f402582f505fa0bec2ca82ef007a0074683811502b2149c57c87e4807b005c03e8595003a00f42bc80f70a3215ec2a1847d03ba04ea01ec2ef05fa1654025807d003a07ac0e8803d0bd6018414b85570af203dc28c88170b1232da030c5eb05fa0bbc076838501520d3c18e80f6807b005c0f581d105f60bbc17a82fd0b2a018400e815d0af203dc28c829d0af611f403f8297007a162404f407f853a007407080ed004a0c241c780d108ea0e7408983bf030201c4075407d85ea1654177807c8093357c024407d803a2342032c4510ae501863bb814500f9005e17a82ef002e165400e83250229012e078844f022204340ad80c2802f0bd4041806106be0bbc17d81cd002e11541fc812303420a54088810d02da05f4589804b03aa07b4126801d11a2) (ReplayFast.packedGroup 6 0x6844b282fd112902860008895014220c408482b905e601d2050c2ff00eb028400e89c70142007403a87cd01fe030404689291392147417883b71061028615080a081ff0004050801d05422252060c3f7014101d603a80a1003a0a844aa40a18e1a028202ac0c100a9028603a80a1003a2552050c0a1003a26ea050c01d0f9a36d40504075825a046403a80fe825b0b1407f411985ee0bb408c809500fb20c4494807d138d046641882ed1252000444a81191662270208cc533125103fe54a801d05ee20c447989c718ba0bb449440298a0200a2076c01d1369036649e851d1275030625b85bd185a10cc577401f98f6007a058c481014305d4254409b926a06a4432405598de2bbc1ea830b04da0cd419b82b7176202ac0a58054808b007404a40318062253400e894f12961474150898700e500c60228031129234f44a5404587ee12140394031994e00744a74021806200843e540318342000444582f3008900860dd882d034200841f8897910f60bb405a402187ee253c0008073111606ec41681a10e4a03641f883ed07f600844bc8965056e249c4768281047a0bcc3e5872d18c2105c1af8030803f007c08c4099803e071a02bc01f00ad024600f85c880ab007c02a4065803e160a003c01f000d017e00f858080bb007c12c405b8fce14743f2405990fe1e4c03887f8803f0074000801f00b2019404c401f80b6028400f805d17ca18ea00fc05d0002007c02f8091022d017e04c82db00ba016c04d805f00ca32a42b6878700e610fc2a68c891ad61cf204dcbe500b5017e5d0869280bb0a8404c405b803e016c3048ba10131016e00f80010c0602842ff82b700be01740d081a90c321374663862080b3007c04d805b00b218443298c0f0da50286178809b0142016c02e80b105ce0bec32940b185f6193a050c2f1014232d4361809b0d5a02c41fb8be5021d028602f805d184e0282058c01f0136016c02e860d05ce1842050c09b05e2016c02e86bf05ce1baa04cc0c101361bd400f862900b6016409e8be5019e1d2428f8723181e02c200fc01f0162007c02d805d05e6028200fc09b05420bcc04c82c9003e016c02f8059154a050c5884099803e016c02f8059064e0264076867906162c6c0a18aae81db04cc04cc05b0131007e02d8ba1003e02663568bed0cf9007e000801f08fa026462b864e8133007c5d0832705b2016c65a867906160b6c587401f80ba007c09880990d5a03b4193867906162d9204cc13100ba007c62b809901db0b245ae409980ba0c9c33e831116c9007e09d82ff00b2081c2cf8d1701da007c04c811f08e2066c2ae855b01fe0d4c2338143025a05142ba8a8f09da2ab20a2cab3086a29e209dc2ff0276167c17f813b040e016c106819d0506119c1a9814502631214098414596422c0c2768b1e82770bfc0f1835482631b7402d805d026104ce02d805d05cd04c6173810e825b2a4455a84ed1561007e680801f0259026e04d80d30ece026c1fb8cad0ed9030639b805b00be11aa04dc0c101362a5439b805f1731030604d805b00be11ac393409b952a026c17c86288137026c058c0010ce9026e02d805905ee19246078723027a026c05840a184121b2a04dc35f00be016402e8c430eaa354c1be870281232f94301408f91fa045a03fc7c1128605d44c14079920a27444e0833f126901164b28926807b102c2d2403985f232bc2d280791a6200e2015c001023900a62838094801b25940874005890a128429d8bc3001a33944c385210a461494252846d0af607fc254844106260c1c0b98c07008a001408982df026601fc01e83bf07fe101c1ce83ab08f617842d187070dae1cd404d868a800b121400684a119ca261c2918525094a15ec0ff84a9062605cc603853b0a420114220843f08da04bc16e8005077e0f0c09e839d06be00a41a18345019e00ac21e8a1107560ffc5e685e1084a11ec38385a2800b121400684a119ca261c29185250af607fc254831302e6301c29d8045025e0b740378071014200145088bcd144900f621e803d0a9500160a985cd0b360014060820105d101161dc8ab8801b107c0068045027500360068bc3083e11b44e34045883e0034098855b02aa337c2368952801b04c40228bc3025e0b7424284a104ae0a742bd857703fe0c0c183851d028a00340fa82cb119d0036205890f12da023c1618193001a02440e54145890a15dc28e813b978604ec1f489b2827712142bb851d0af60c1c09883e903ea252a098ccdf026206b45e180950a7612142bb81ff0a3a241c04d85ca826314ec242857707d2053a054c2c3015101160228a95008a0b74242857b17420612022cbc3035a07fc236809511be25ec1f4804512f1049e11481890eb904661858bf3066e095408c412387ca0dea08ec01d116501e617c8078823309b46378aef056e2ec41ea814b00a9045e00e870d113d045628e81b2822306a43c7410f803a1c34497410d860e25ba084c1a103520e644e0410786b233ca042c1a1010904064b2893a81fb149c0d940fb81fa2162065c809060e204a059c55309b2109a013cb7b0165005e013801680e704044ce80cb05b603ec41180730ad9040665380ca81f704044a282ed1242267c07d88e306220004440826d18a5040608089a101f6238c1858bf30af20934664410184a603ec5f988e281f7)))) (q (q (ReplayFast.packedGroup 6 0x12aa0bcc11701fe04ec35d81008163044c0ad816b01fe045c0ba813b020202c404a816702c601d41ff855702ca008c20c811d026a3774608830303e20baa058c117016203fa04fc117013e338a0b2c0b5013d01d623a807482c711dc03a416188f201d20afc49300e90496092807480431c34010413b85e2057c08e82f702e605ac183813b0a320cd4126854282bf005c23482f102d60c1c17b817282bb0fa408b415b822e330c07f413b85ee05cc2bc830705e205aa074c01702d631740b481cd002e03a409d41459ae6086c6c68013034213fc02240e982d6005c6ec8173039a06e406480e8827702dc6c68044811f023c0e88116820f063c0c38185031601fc083411f829e03de0bd8175029901960ca806481d335cc00940e784de09b409640df831e06a40cc40d580e600c45db80ea81a311f42a880e8819b01fc218818680f3047c03a4017802e00040d9807905fe05e203cc0d502ca005c0468078802f03540b28145019a057c0e98179002e004c08880f6802f074c0bc80d1031a051406a8165019a057c1298017060a068405140d18012005a066c017001203dc06a816503a605e40a280cd087e06341fb815b02ea01c400b810701ce2edc2b780cf02760c0c0ae8c3b17aa0a040de8113058e058419180d106ae2aa2066c1d302f203540b28145002e03341fb815b02ea00040d98107094e033c61d81bc819b074c0bc80d502ca0334630815a819b112c00bc00101be05140b181d902f206cc6a4835f002e0fbc65f818d1a96004a00bc16303b2033400b8c5081bf058c0ec8179000206cc06f8d490f7606841af81db89c6004a0ecc2ff03a705140e980e781aa059418383350002039c0d941d599fa004a0e9c2f3027501e6178813a803b007403c41d1803a2d2a009c01d0025036600e80d880430074010409b803a026a01bc01d006d016600e8058839f00746d740fb803a03ea02dc01d00b501fe00e807e811f0074047410d803a0432065c01d019503c600e80f0839b00746d540c3803a030a066c01d0199072e00e8cd2839300745b84137803a04da0e3c01d09e1070e00e832480db007403641bf803a36b20dec01d19cd06ee00e8da28373007433b41b5803a18aa0d8c01d0c8d06be00e8724835b007437b41a7803a24720d1c01d12b5067e00e896e833b00744bc419b803a237a0ccc01d1041063e00e887e831b00744c8418b803a250a0c4c01d1325061e00e8982830b00743e04181803a1f5a0bec01d0fcd05ee00e878282f300743f24173803a21ca0b5c01d10c905a600e885882cf00744454165803a25b20b1c01d1365057e00e89ec82bb0074487415b803a27620acc01d11d9055600e882c82a70074424414f803a20e20a6c01d1025051600e884682870074325413f803a276a09dc01d127504ce00e891e82630074404412f803a24f2096c01d1185048600e8926823700743664119803a1b1a08ac01d100d042e00e87b8821300743d74101803a1fe207fc01d0f2503be00e87a881d700743e540df803a26cc66287e481ab0bdc00e80010366211c06a801303520bb408040d585f200741768001036603540668bf71275035600e8769010102e600e88490a3a211a05bc115023901ee03d8074816b102c03a40af813a00e2055c0cf1bbd02660758558812f11cc03a4095992a01d2044c05f0b890216116805c80f303c405a8dab01b6037c0664013802603bc3ef8079010a26a406d80ab012d02163ef80ab126a02142368074810b1f7c0448841010a112c0558c47065e0d7c1e2810a810b02ac49a89d101321f7c00289e5090a01e40098963015e24144f18d3d12ca021404a40af815607fc49a40ab802602ba044c01305ee258a009c079011202e419880ab13a216ac00984a881570fdc04480d5108202ac4f2801f159624141818281082e02dc58b809481ab0bc405540b981aa022405b857a815f0bb44b1408981321f7c07f810902da00044538089017226a46a48cc518ce31441af81a1120a10fc1638277002202ba085c72d131502e600088a701fe02243ab840b08960e7c6338905058e0a440d084fd0171042603c80ab01fe02643ef8089027e0d6417888408113026404440ff866202644e88013086102ae49a80990fbe000404688a6813303fc04c82f31269026617c8963060e15ec248848f05f2258c18384a1025e1d4c19b83350af202ac116809881ff0be44b189d101aa2fc2077c2f912c5039e595896481ab0cc4179811a812f2fdc49a40898fbe033c06d851f135101e600088a680ef0d7c627400980121134305854f0ae20b6c004c3ef06e635c427a80ef001201dc1ce844f08420ffc1d8807501d2118a004c3731bae0224073844f08420ffc1f78d71012e0ec400480e907e2007403a80d500f212e42a58465044a15ec16f80d8812f35c41f783b1003a36d404b40e39b0a045a04bc373076201d422784f501de108417883ff1af601da004c3731bae0b1c2278981063213d407780e30396108400483f31846025c0e785530242088c16981e4814317b410982e280fb32bc0b4844b05aa042a03ac70d003a01d417f8001112a02844bd807d138201d441881a90516151c26a835f06ca26044cc40c18352310203ec07d05e201f406083cb1391030603e8de5012a24a417b8cd112a901f603a82f300ea24a403e809509fe) (ReplayFast.packedGroup 6 0x144003401b84de006c1468019000e00740e8401b80320fa4008800501d50046015801b003200440d081bc80570bb4003401985f2001a008c00705da00440228001000e0bdc00b81cd01fa3632008c00102d6004400382f70202006c0d080170032004c1f881c90269006600c8c5d02d1006e0088103000d0046076801107d204fa008c0070002034a006c2f7000f0034003802b00220284006800703962fdc178812e80230034050800701da05f401581cb050e35246338c51003633141af80f5087e004c0d082c7076a070c297801115a1006e00680070142054c0be87bb01d9001e00b80a100be00c4003818b000205cc036801b17ee069a00dc0a102e601b428e82f1029a01dc38b83ef011d001e00680a10062006c003803f000202da01fc07301420c1c2be847d005f00040114007802e00dc28e80db052215e4183830d0232332c6a48b7f115204142a3802f0a220d1401f800717b6166c3ac8c0f02a215da02dc25502e20cea01bc01700d6042200dc00d01420bc400d817b00b60eda00dc001014200c400b800d05e2017c01b81b90332006c0c780db00ed00de00080a1001a00c400b8037002601bc6a4835f0a3a348c5e88577073a11f40b1811300d2303a01bc001014200c41cc81a107de00da037c02308fa02c201bccc5006d00c602f8017033a003409b806f05e200c40aa8253014203ac0d7800102ce052c2bc8577028a0444181848b03e2004c07081251a7d017e006801700be00c409b806f05e20edc0aa406f8242000401880a101d602340b3405f802e028428e80b900de0464084800102d6332c0788cc51a922dfc1388105005e0d8402f85410b8a049a037c01708d202ec00b851d18de02e41868001014201bc01180fb006d01be17880d5022610041db80a1036205ec0618c0f0522106c5bf88a9020a01bc3ac83610111035618180a105e20edc0618115025634fa05dc0b9002e028428e83b9034e042c178814d00e232644c38577034611f422a800102e6303c08980bb02c502e605080b90216340c05340b980d6005a050c0170142035405c806b05e60bfc09840d582ba02e617980d50172062c05081a7002e14740fc8ba50a2614542bb8547073a11f407382e881ab005c69080a081730bfc00b80d5014202e406e810d09720752086c0d5014214740f940dd802e07f402240b985e6003406580b90af1035617981a7001a028417f813104a603642a040a1801a00ac006819f05e604bc086812f04de0bfc1718965165a054a04fc5790a3a005a039c00102d5003600080dd07ee003408b803705e6337c0b54037822e03fc0ba809e801b03741fb807301aa00341378965006e02840aa403792ca09bc5d780a1006d01ce1fb807305e60764090407381ba0fdc006818100e610ec07541819a920fa40c040d587ee0bc406a81bf03b30fa408741bf83b2035617883f7037e0bfc06a40dd8062003420083f719ba068a006c001001a05cc06e814d05e2069c0ed806d17ed076e00680dd02bb0bfc0a640dd801a00040b9835f01ba0bcc0d381db12c90376000800d006201b438b802187ee068a006c35f00020374179800d02ce0bfc0aa8121023a0084271400d801a00041fb815c801b037417f80dd07d20bcc0ee83f7001907761f4835f0342138c0098365035206641fa814e83b706840d481da81bb07740f183f706be0fa400081170302053c3dd8cc501ba004a0f1c0eb08760fdc03941dd80020bc409d81dd0242023407541dd85e2000409d81dd03b2077e078871683b300040ec813a83bb0bc4000813b03a607665fb80db038d074e1fb810e82b3056408741bd92ca03c414841b5816a113c0ad842106d201260248074832f033c227815a82ff00045fb810082b305d4084407582c2347c03a414b806235540ac407798be004c14881a1020a085c0f887db1a7e044c09e84e300ee03aa0a4c0ef003e042a095c1f102090126062812b0092187209acacd002d031e00080c6823b2cc400940fb88fa15dc1fb80b681e3042406d8120818f361408e40ad80ce0582030c169061605ca020c0410965009e08e8045004e0182053c00102e5029664c80168083031c0cb401b8372062c637819a801f000409d4003858214bc5c383310996011425d801b14b6000c0bf80ad1556144c2f985910b0e16140528541001d000e1608a5b0082011425d8299164a029c001858b0b1e144c2dd8b9b09de15dc1e8857902960522069c01d023a0bb406940e78226058a069cbf7025d02c605b857680fb039c146403d8162040200ec0d3007a0be400082f701e20bb400e83f70161007603e82ed05f2036c084826f036a00f400082f701e2005c00e8c5d18a60aa407d8303008a0cf459882650192004a03ec2ed007a0be400082f702ce03ac03e824d0242074c09a81bc83a70be4000803d05ee03c46dc8016837b03c400e821c80fb000401e816705f20bb4090826f067a0c0c17b80f118a6005a01eccaf019e377c03e803c837314740c441b389ee01120cac0e718c90636602801682f3365400b41659992261a0adc0b5084503a60c78015033102c605b80e88047008c058816d08aa12ca058c15b016204720adc3f7004502c609d8c8d0201008e07f811702ea056c0b580b11976033c0bc802b0046120461e840308ca10fc1e481668047045c011809702ca)) (q (ReplayFast.packedGroup 6 0x308405184c3098202cc01d80110019003e003800f0006001405a8013002a01e406b84dc802b001c0128003016a02540b085991961003e0018007016a001400783711961003e0018007016a0094007815b002a01e403d816107c212bc0a380331bbe022a00ac003000a001c05a80130381003e0018007016a003c009c0630159003e00180e503820012005c3f7001202940664007801e001c24581c30aed001e003800507ee0bcc012800b001e00240018013030e041c0c28d2b019e10fc6184013808a21d400b400f800a37ac001400b814a0662003c0050006013c24585771bd606ea002c007091610140008009002a003c179800b000a004c694804f08c61194185830f019605ac04d8291087a02f400d400f80020054003848b004a003c0c68198801f001c009848b001610142328005087a02fc5cb8019061e0c2c007801b00460fdc079401b808606a462f8c41051600b41a2827100ca03e200ccd29000d00560038d2905e2001c0528018800f007400382f1000600940da4007800602d439f801b07ee00240038013000602d46c28001000602d40058025002603fc00a8059032e33ca00dc01b003a007c0078009000d007e010800b003600740098003016a00942248c6b073e0d7c1b4800f0286054c09884d1008a0004080801f022a064c00840218036007400180b50042377c067800f02fd008600d801d00160024007811f1981007600180b50e7d006e1788003016a006c010810f01560072010c01b00160c1c010809f027d008617f8003016a31ac1b48ddf05e20094006401d8036004c1788003016a009408d810f025e377c635835f06d21344022800d000602d4635836908920e7c17882fd02ee04ec094807c80370bc400d80d9130d006e66f800a8033002c01283070265005600a8116801f00940058013003a006a005c009001e0bc40d3800102e60064005810a80330bfc007c0130012053400782f3034e00045988172801f0004004814d02e6004c0d480030012042c012818b10f607c46c280030aae02d4694848b001e1e245dd4015800636140a7400f8012042c23681a6800b001417f8013000a0bcc00780150032000c0d483870042043c6c289870556153c2a9851909ce06ca010c0870005006600a811d001d0056004800505e6000c0a6813119be00d40a7400f801e000409d8100801f00040028003006a0014179816b001205cc18380030032004a002c001002a0024178813b000a042c0d3800b84de0024001828d08da033c05a8423004210fc62281a2800b00540e380150276023400a800505e20844005898703a5002e29d800b061e0c342ba83d3001e05c425481d2801f14ec023805d06760fdc0ac400b808e0cd419b857902de05c41e98084800b00541788013000a000409d800f011a04bc02a812d001603642bc400b80260c0c186830f0016075c1c382e5082d003e178803702f9001600482f10006042c0cf81a708da001405a81a3001e008628d8002802b00940098009000600840178039003a042c0cf818b000205cc00a81a900560c1429e8d22803b00040048303002600740be80ff060e00540a481091ac200a200ec013004e044400e8016804f0c1c004830300c205ac6b080268073002401780210606004c0a680cb02a605ec186830f0616045400081011ac2002e023804500520e2c1c4800a805f00bc00483f7000f001c0a780f7095100be01080250026000c0178185000203fc0d4802b0516030409c848b193209cc13883bb1a12080c621402f804a004c01780390002012201cc025004200240c5830f061a00e41fb807e8073004c004800303160cec128800101d2063c06f80571a4600aa017c72d06be0e1c001844f0735008601c803d001200bc5f88020805f004c0018d290af602d423e8d85005d00f60048003029a05ec19b8bb702da15ec0a7847d1a3900e601280388037000c01e8d29003500f60048003159634a405a8d85014d00e60098017007211a40a9403988d2007600181891932006e05a80c6803334a45f880b501c5002e15581a50356016c5bf809080130bb4001800b0012112c657815f0071002e001800905aa112c0c18083013a0102004c00300120064176800b002e122c602804c8033000c176800b0002006c227819502b5002e17682c1004a007401e8003001602d40c9855f157206440258d4d00320254062806707ae06dc30e8141012629dc626828f06820e5c04c82a71b81002e160801d091603cc054800b170900f60018009003a099401e82c1074100f6176801705f2000401f8013007a013400d81a900a204b41c680ee80a300f400b826518ba0594087404d830e066c0ff81328093063c06f8c40807f000c6f5801c807b0bdc0a78233130d00ae05a8d82803b011400b801d05ee00f401f802b000630dc0f08080807f000400e802b008a005c00980030a4e15dc02680d1039d00f66a8814e80570bb401540318246000a015c0250386000c2098d23036900960048002803b000c16a844b01060bb4057401b822e05a40ff816a803302d404b4011804a049403a400d816a0122003c485029d000e00382ed00060004008853b001a00f2001c02b0036000c08781210032077a001c00705ee001c1768287000e007401882910342006c008853b023604c404d83990192005c0e180028063) (q (ReplayFast.packedGroup 2 0x40028009000e002c018818a801700240038003035a00141dc800f00a6002c006400f802e001c004814d001e042c0cf800302e6339464c847d05e602540e281a6801f00240cf807100061cb41df835f073a003c0bc80b4801f000c21380cf027a044c0bc8160800f001c012800f001b000c05a8013000a) (ReplayFast.packedGroup 0 0x6001422c8000800b15cc000400385b60006002800302ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20616 : (runProg 6 (evenMask 217) (s20616,get4 s20616 0) p20616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h76 h84 h94 h100 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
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
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s20616 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5216,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1046,(R Z6728 u68 68),Z1046,Z1046⟩,(R u57 (R u43 Z2086 43) 57),Z4056⟩,⟨⟨(R u7 Z317 7),Z5375,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1274 121),Z6928,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u63 Z2404 63),Z4328⟩,⟨⟨(R u76 Z582 76),(R Z5495 u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u94 Z1547 94),Z7323,(R u94 Z1547 94),(R u94 Z1547 94)⟩,Z2667,Z4544⟩,⟨⟨(R u76 Z797 76),(R Z5734 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1757,(R Z7763 u28 28),Z1757,Z1757⟩,Z3321,Z4934⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5266,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6772 u68 68),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R (R Z2183 u110 110) u122 122),(R Z4107 u117 117)⟩,⟨⟨(R u7 Z335 7),Z5403,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z6991,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,Z2454,Z4352⟩,⟨⟨Z635,Z5544,Z635,Z635⟩,⟨Z1590,Z7396,Z1590,Z1590⟩,(R u63 Z2830 63),Z4582⟩,⟨⟨Z864,Z5771,Z864,Z864⟩,Z1876,Z3388,Z4960⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5301,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z6819 u28 28) u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u43 Z2243 43),Z4236⟩,⟨⟨(R u1 Z401 1),Z5428,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1425 84),Z7070,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u121 Z2541 121),(R Z4408 u117 117)⟩,⟨⟨Z679,Z5602,Z679,Z679⟩,⟨(R Z1657 u128 128),(R Z7591 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z4655⟩,⟨⟨(R u84 Z906 84),Z5826,(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3517,Z5010⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5335,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1221 84),(R Z6853 u68 68),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2313,Z4288⟩,⟨⟨(R u76 Z469 76),Z5465,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1461,(R Z7250 u28 28),Z1461,Z1461⟩,(R (R Z2611 u118 118) u122 122),Z4447⟩,⟨⟨(R u71 Z742 71),Z5640,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1717,Z7653,Z1717,Z1717⟩,(R (R Z3069 u107 107) u127 127),Z4703⟩,⟨⟨(R u84 Z1001 84),(R Z5857 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u71 Z2018 71),Z3670,(R Z5047 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5233,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1072 u117 117),(R (R Z6754 u28 28) u68 68),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u57 Z2100 57),Z4063⟩,⟨⟨(R u71 Z321 71),Z5379,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1296,Z6942,Z1296,Z1296⟩,(R u63 Z2409 63),Z4332⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z5500,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1558,(R Z7343 u28 28),Z1558,Z1558⟩,(R (R Z2689 u20 20) u36 36),Z4560⟩,⟨⟨(R u1 Z817 1),Z5740,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u43 Z1779 43),Z7779,(R u43 Z1779 43),(R u43 Z1779 43)⟩,Z3328,Z4942⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5273 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),(R Z6781 u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2188 u110 110) u122 122),Z4115⟩,⟨⟨(R u7 Z340 7),(R Z5408 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1381,(R Z6998 u28 28),Z1381,Z1381⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z4362⟩,⟨⟨Z649,Z5564,Z649,Z649⟩,⟨(R Z1602 u127 127),Z7483,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u63 Z2839 63),Z4624⟩,⟨⟨Z882,Z5777,Z882,Z882⟩,Z1893,Z3428,Z4964⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5310,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1174 71),(R Z6826 u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u100 Z2279 100),Z4247⟩,⟨⟨(R u65 Z424 65),Z5436,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1429 84),Z7107,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2556 u117 117),Z4414⟩,⟨⟨(R u7 Z710 7),Z5612,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1675 1),(R Z7621 u116 116),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 Z2947 57),Z4667⟩,⟨⟨(R Z940 u20 20),Z5835,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u104 Z1963 104),Z3524,Z5018⟩⟩,⟨⟨⟨Z247,Z5345,Z247,Z247⟩,⟨Z1232,(R Z6868 u68 68),Z1232,Z1232⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4296⟩,⟨⟨(R u76 Z478 76),(R Z5469 u117 117),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7256 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2620,Z4452⟩,⟨⟨(R u71 Z749 71),Z5645,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1740 100),Z7672,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z4716 u117 117)⟩,⟨⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R Z5864 u117 117),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,(R u104 Z2059 104),Z3799,Z5193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5243 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R Z6761 u68 68),Z1076,Z1076⟩,(R u121 Z2126 121),Z4071⟩,⟨⟨(R u71 Z326 71),Z5392,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6968,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u63 (R u43 Z2420 43) 63),Z4342⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z5506,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u63 Z1566 63),(R Z7356 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4566⟩,⟨⟨(R u65 Z843 65),(R Z5748 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1797 100),Z7829,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z3357,Z4949⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5290,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),(R Z6797 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u43 Z2198 43),Z4200⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5413 u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1389,Z7019,Z1389,Z1389⟩,(R u104 Z2489 104),Z4380⟩,⟨⟨Z653,Z5572,Z653,Z653⟩,⟨Z1606,Z7513,Z1606,Z1606⟩,(R (R Z2873 u117 117) u127 127),(R Z4636 u117 117)⟩,⟨⟨(R u84 Z892 84),(R Z5783 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,Z1919,Z3446,Z4981⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5321,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1196,(R Z6838 u68 68),Z1196,Z1196⟩,(R u76 Z2284 76),Z4260⟩,⟨⟨Z446,Z5441,Z446,Z446⟩,⟨(R u84 Z1435 84),(R Z7136 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4430⟩,⟨⟨(R u7 Z720 7),Z5626,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R Z7633 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2957 121),Z4684⟩,⟨⟨(R u84 Z947 84),Z5841,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u7 Z1995 7),Z3642,Z5037⟩⟩,⟨⟨⟨Z267,Z5349,Z267,Z267⟩,⟨(R u57 Z1244 57),Z6895,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2339,Z4304⟩,⟨⟨(R u76 Z482 76),Z5485,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7287,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2655,Z4460⟩,⟨⟨Z772,Z5711,Z772,Z772⟩,⟨Z1746,(R Z7734 u28 28),Z1746,Z1746⟩,(R (R Z3121 u116 116) u122 122),Z4921⟩,⟨⟨Z1023,(R Z6715 u68 68),Z1023,Z1023⟩,(R u104 (R u100 Z2068 100) 104),Z3854,Z5202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5262,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R Z6766 u68 68),Z1088,Z1088⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z4099⟩,⟨⟨(R u71 Z330 71),Z5398,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1341,Z6976,Z1341,Z1341⟩,(R (R Z2450 u107 107) u127 127),Z4346⟩,⟨⟨Z621,Z5515,Z621,Z621⟩,⟨Z1581,Z7363,Z1581,Z1581⟩,Z2825,Z4572⟩,⟨⟨(R u65 Z851 65),Z5766,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u104 (R u100 Z1855 100) 104),Z3382,Z4955⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5296,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1158 71),(R Z6812 u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R u43 Z2212 43) u59 59) u171 171),Z4225⟩,⟨⟨Z387,Z5424,Z387,Z387⟩,⟨Z1393,(R Z7058 u28 28),Z1393,Z1393⟩,(R u57 Z2512 57),Z4400⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5579,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z7577,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R (R Z2877 u117 117) u127 127),Z4644⟩,⟨⟨(R u84 Z902 84),Z5818,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1924,Z3491,Z4989⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5325,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1205 u20 20),(R (R Z6844 u28 28) u68 68),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u100 (R u76 Z2288 76) 100),Z4274⟩,⟨⟨Z458,Z5459,Z458,Z458⟩,⟨(R u76 Z1439 76),Z7185,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2596,Z4440⟩,⟨⟨(R u71 Z733 71),Z5633,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),(R Z7643 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4695 u117 117)⟩,⟨⟨Z958,(R Z5848 u117 117),Z958,Z958⟩,(R u104 (R u71 Z2010 71) 104),Z3651,Z5042⟩⟩,⟨⟨⟨Z295,Z5368,Z295,Z295⟩,⟨(R u57 Z1254 57),Z6916,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R Z2346 u110 110) u125 125),Z4315⟩,⟨⟨(R Z514 u12 12),(R Z5490 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z7303,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,(R Z2661 u116 116),Z4516⟩,⟨⟨(R Z780 u12 12),Z5715,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1753 100),(R Z7740 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z4927⟩,⟨⟨Z1032,(R Z6719 u68 68),Z1032,Z1032⟩,(R u104 (R u100 Z2074 100) 104),Z3914,Z5206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5217,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1049,(R Z6745 u68 68),Z1049,Z1049⟩,(R u57 Z2089 57),Z4059⟩,⟨⟨(R u71 Z318 71),Z5376,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),Z6934,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u43 Z2406 43),Z4329⟩,⟨⟨(R u76 Z584 76),Z5496,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1553,Z7329,Z1553,Z1553⟩,Z2668,Z4547⟩,⟨⟨(R u76 Z803 76),Z5736,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1758,(R Z7765 u28 28),Z1758,Z1758⟩,Z3323,Z4935⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5270,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,(R Z6773 u68 68),Z1105,Z1105⟩,(R (R Z2185 u110 110) u122 122),(R Z4108 u117 117)⟩,⟨⟨(R u7 Z336 7),(R Z5404 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z6992 u28 28),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,Z2461,(R Z4356 u117 117)⟩,⟨⟨Z641,Z5546,Z641,Z641⟩,⟨Z1591,Z7433,Z1591,Z1591⟩,(R u63 Z2833 63),Z4583⟩,⟨⟨Z869,Z5772,Z869,Z869⟩,Z1877,Z3390,Z4961⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5305,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),(R Z6820 u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u43 Z2245 43),(R Z4240 u117 117)⟩,⟨⟨(R u65 Z415 65),Z5429,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u76 Z1426 76),Z7076,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u121 Z2542 121),Z4411⟩,⟨⟨(R u94 Z686 94),Z5606,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u1 Z1663 1),(R Z7594 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z4660 u117 117)⟩,⟨⟨Z915,Z5829,Z915,Z915⟩,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z3519,Z5015⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5337,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1225 84),(R Z6855 u68 68),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4290⟩,⟨⟨(R u76 Z470 76),Z5466,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z7251 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z4448⟩,⟨⟨(R u71 Z745 71),Z5641,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1718,Z7654,Z1718,Z1718⟩,Z3071,Z4704⟩,⟨⟨(R u84 Z1007 84),(R Z5858 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u71 Z2022 71),Z3756,Z5049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5237,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1073 u117 117),(R Z6755 u68 68),(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R u121 Z2115 121),Z4064⟩,⟨⟨(R u71 Z322 71),Z5380,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6950,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u63 (R u43 Z2413 43) 63),Z4337⟩,⟨⟨(R u76 Z595 76),Z5501,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u63 Z1560 63),Z7344,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R (R Z2692 u20 20) u36 36),Z4561⟩,⟨⟨(R u1 Z821 1),Z5741,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u43 Z1782 43),Z7795,(R u43 Z1782 43),(R u43 Z1782 43)⟩,Z3351,Z4945⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5274,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),(R Z6790 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u43 Z2190 43),Z4116⟩,⟨⟨(R u7 Z342 7),Z5409,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1384,(R Z7000 u28 28),Z1384,Z1384⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z4364⟩,⟨⟨Z650,Z5566,Z650,Z650⟩,⟨(R Z1603 u127 127),(R Z7502 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2848,Z4628⟩,⟨⟨Z884,(R Z5779 u117 117),Z884,Z884⟩,Z1897,Z3441,Z4966⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5316,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1175 71),(R Z6828 u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u76 Z2281 76),Z4248⟩,⟨⟨(R u65 Z428 65),Z5437,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u76 Z1430 76),Z7122,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2560,Z4415⟩,⟨⟨(R u7 Z714 7),(R Z5613 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z7622,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z4668⟩,⟨⟨(R Z942 u20 20),Z5838,(R Z942 u20 20),(R Z942 u20 20)⟩,(R (R Z1975 u110 110) u118 118),Z3545,Z5019⟩⟩,⟨⟨⟨Z261,Z5346,Z261,Z261⟩,⟨Z1235,(R Z6871 u68 68),Z1235,Z1235⟩,(R (R Z2321 u61 61) u173 173),(R Z4298 u117 117)⟩,⟨⟨(R u76 Z479 76),Z5470,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1499 u125 125),Z7258,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2623,(R Z4455 u117 117)⟩,⟨⟨(R u71 Z751 71),(R Z5647 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1741 100),(R Z7696 u28 28),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),Z4722⟩,⟨⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5866,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,(R u104 (R u100 Z2061 100) 104),Z3800,Z5195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5245,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1077,(R Z6763 u68 68),Z1077,Z1077⟩,(R u121 Z2128 121),Z4080⟩,⟨⟨(R u71 Z327 71),Z5394,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u94 Z1319 94),Z6971,(R u94 Z1319 94),(R u94 Z1319 94)⟩,Z2431,Z4343⟩,⟨⟨Z599,Z5510,Z599,Z599⟩,⟨(R u63 Z1569 63),(R Z7358 u28 28),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4568⟩,⟨⟨(R u65 Z845 65),Z5750,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u107 107),(R Z7842 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3359,Z4950⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5292,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),(R Z6806 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u43 Z2202 43),Z4204⟩,⟨⟨(R u71 Z368 71),Z5415,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1390,Z7021,Z1390,Z1390⟩,(R (R Z2503 u110 110) u128 128),Z4384⟩,⟨⟨Z654,Z5574,Z654,Z654⟩,⟨Z1614,(R (R Z7529 u28 28) u116 116),Z1614,Z1614⟩,(R Z2874 u117 117),Z4640⟩,⟨⟨(R u84 Z894 84),(R Z5784 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,(R Z1920 u117 117),Z3469,Z4984⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z5322,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1197,(R (R Z6839 u28 28) u68 68),Z1197,Z1197⟩,(R u100 Z2285 100),Z4263⟩,⟨⟨Z447,Z5454,Z447,Z447⟩,⟨(R u76 Z1436 76),Z7176,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4431⟩,⟨⟨(R u7 Z722 7),(R Z5628 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),Z7634,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2961 121),Z4685⟩,⟨⟨(R u84 Z948 84),(R Z5843 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u7 Z1996 7),Z3644,(R Z5038 u117 117)⟩⟩,⟨⟨⟨Z268,Z5350,Z268,Z268⟩,⟨(R u57 Z1245 57),Z6897,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2342 u110 110) u125 125),Z4306⟩,⟨⟨Z484,Z5486,Z484,Z484⟩,⟨(R u126 (R u94 Z1536 94) 126),Z7295,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2658,Z4462⟩,⟨⟨Z773,Z5712,Z773,Z773⟩,⟨(R u100 Z1749 100),(R Z7735 u28 28),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),Z4922⟩,⟨⟨Z1027,(R Z6716 u68 68),Z1027,Z1027⟩,(R u104 (R u100 Z2069 100) 104),Z3866,Z5203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5263,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6767 u68 68),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z4100⟩,⟨⟨(R u71 Z331 71),(R Z5399 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1353,Z6981,Z1353,Z1353⟩,(R Z2451 u127 127),Z4347⟩,⟨⟨Z623,Z5516,Z623,Z623⟩,⟨Z1582,Z7364,Z1582,Z1582⟩,Z2826,(R Z4576 u117 117)⟩,⟨⟨(R u65 Z854 65),Z5768,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R u100 (R Z1868 u68 68) 100) u116 116),Z3384,Z4956⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5298,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),(R Z6815 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R u43 Z2213 43) u59 59) u171 171),Z4227⟩,⟨⟨(R u1 Z389 1),Z5425,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1422 84),Z7062,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u57 Z2518 57),Z4403⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5582 u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7587,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2878,Z4650⟩,⟨⟨(R u84 Z903 84),Z5821,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1931,Z3498,Z5006⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5329,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1213 84),(R (R Z6847 u28 28) u68 68),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2295,Z4276⟩,⟨⟨Z459,(R Z5460 u117 117),Z459,Z459⟩,⟨(R u84 (R u76 Z1440 76) 84),Z7199,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z4442⟩,⟨⟨(R u71 Z736 71),Z5636,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),(R Z7645 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z3046 121),(R Z4696 u117 117)⟩,⟨⟨Z969,Z5850,Z969,Z969⟩,(R u104 (R u71 Z2012 71) 104),Z3665,(R Z5043 u117 117)⟩⟩,⟨⟨⟨Z296,(R Z5369 u117 117),Z296,Z296⟩,⟨(R u121 Z1265 121),Z6920,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2347 u125 125),Z4316⟩,⟨⟨(R u76 Z522 76),Z5491,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z7310 u28 28),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R Z2662 u116 116),Z4524⟩,⟨⟨(R u76 Z790 76),Z5730,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u100 Z1754 100),(R Z7750 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z4930⟩,⟨⟨Z1038,(R Z6720 u68 68),Z1038,Z1038⟩,(R u104 (R u100 Z2075 100) 104),Z3966,Z5208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5219,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1054,(R Z6748 u68 68),Z1054,Z1054⟩,(R u57 (R u43 Z2095 43) 57),Z4060⟩,⟨⟨(R u71 Z319 71),Z5377,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),(R Z6936 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u63 (R u43 Z2407 43) 63),Z4330⟩,⟨⟨(R u76 Z588 76),Z5497,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1554,(R Z7333 u28 28),Z1554,Z1554⟩,Z2671,Z4548⟩,⟨⟨Z808,Z5738,Z808,Z808⟩,⟨Z1763,(R (R Z7766 u28 28) u116 116),Z1763,Z1763⟩,Z3325,Z4937⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5271,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R Z6776 u68 68),Z1114,Z1114⟩,(R Z2186 u122 122),Z4112⟩,⟨⟨(R u7 Z337 7),Z5405,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1373,(R Z6995 u28 28),Z1373,Z1373⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z4358⟩,⟨⟨Z644,Z5548,Z644,Z644⟩,⟨Z1600,(R Z7452 u28 28),Z1600,Z1600⟩,(R u63 Z2834 63),Z4584⟩,⟨⟨Z873,Z5774,Z873,Z873⟩,Z1879,Z3422,(R Z4962 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5307 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),(R Z6822 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u43 Z2248 43),Z4244⟩,⟨⟨(R u65 Z418 65),Z5432,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1427,Z7078,Z1427,Z1427⟩,(R u121 Z2547 121),Z4412⟩,⟨⟨Z689,Z5610,Z689,Z689⟩,⟨(R u1 Z1666 1),Z7602,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2945 57),Z4664⟩,⟨⟨Z917,Z5830,Z917,Z917⟩,(R u104 Z1951 104),Z3521,Z5016⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5338,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1226 84),(R Z6863 u68 68),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z4292⟩,⟨⟨Z473,Z5467,Z473,Z473⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7253 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2613,Z4450⟩,⟨⟨(R u71 Z746 71),(R Z5643 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,Z7657,Z1729,Z1729⟩,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R Z4712 u117 117)⟩,⟨⟨(R u84 (R Z1017 u68 68) 84),Z5860,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,(R u71 Z2023 71),Z3794,(R Z5052 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5240,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1074 u117 117),(R Z6756 u68 68),(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R u121 Z2117 121),Z4067⟩,⟨⟨(R u71 Z324 71),Z5390,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6953,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u63 Z2415 63),Z4340⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z5503 u117 117),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u63 Z1562 63),Z7352,(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z2735,Z4562⟩,⟨⟨(R u1 Z823 1),Z5744,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1788 u36 36),(R Z7821 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3352,Z4946⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5275,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),(R Z6794 u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u43 Z2194 43),Z4192⟩,⟨⟨(R u71 Z362 71),Z5410,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1387,Z7002,Z1387,Z1387⟩,(R u104 Z2485 104),Z4371⟩,⟨⟨Z651,Z5567,Z651,Z651⟩,⟨(R Z1604 u127 127),Z7503,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2858,Z4631⟩,⟨⟨(R Z885 u20 20),Z5780,(R Z885 u20 20),(R Z885 u20 20)⟩,Z1902,Z3443,Z4972⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5317,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1182,(R (R Z6829 u28 28) u68 68),Z1182,Z1182⟩,(R u100 Z2282 100),Z4254⟩,⟨⟨(R u65 Z431 65),Z5438,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u76 Z1432 76),Z7127,(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2564,Z4416⟩,⟨⟨(R u7 Z716 7),Z5614,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z7627,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2955 121),Z4676⟩,⟨⟨Z943,(R Z5839 u117 117),Z943,Z943⟩,(R u7 Z1990 7),Z3550,Z5034⟩⟩,⟨⟨⟨Z264,Z5347,Z264,Z264⟩,⟨(R u57 Z1239 57),(R Z6878 u68 68),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2334,(R Z4300 u117 117)⟩,⟨⟨(R u76 Z480 76),Z5471,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z7261,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,Z2632,(R Z4456 u117 117)⟩,⟨⟨Z758,(R Z5648 u117 117),Z758,Z758⟩,⟨Z1743,Z7717,Z1743,Z1743⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),Z4723⟩,⟨⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R Z5869 u117 117),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,(R u104 (R u100 Z2062 100) 104),Z3823,Z5198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5258,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1079,(R Z6764 u68 68),Z1079,Z1079⟩,Z2136,Z4084⟩,⟨⟨(R u71 Z328 71),Z5395,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u94 Z1331 94),(R Z6972 u28 28),(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R (R Z2448 u107 107) u127 127),Z4344⟩,⟨⟨Z609,Z5511,Z609,Z609⟩,⟨(R u63 Z1571 63),(R Z7359 u28 28),(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4570⟩,⟨⟨(R u65 Z847 65),Z5761,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z7851 u116 116),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,Z3373,Z4952⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5293,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R Z6809 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u43 Z2207 43),Z4216⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5420,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1391,Z7035,Z1391,Z1391⟩,Z2507,Z4392⟩,⟨⟨Z657,Z5575,Z657,Z657⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z7568 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2875 u117 117) u127 127),Z4641⟩,⟨⟨Z897,Z5786,Z897,Z897⟩,(R Z1921 u117 117),Z3471,Z4985⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z5323 u117 117),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1202,(R (R Z6841 u28 28) u68 68),Z1202,Z1202⟩,(R u100 (R u76 Z2286 76) 100),Z4264⟩,⟨⟨Z450,Z5457,Z450,Z450⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z7178 u28 28),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4432⟩,⟨⟨(R u7 Z723 7),Z5630,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z7637,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2962 121),Z4687⟩,⟨⟨(R u84 Z950 84),Z5844,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u7 Z1997 7),Z3645,Z5039⟩⟩,⟨⟨⟨Z271,Z5363,Z271,Z271⟩,⟨(R u57 Z1248 57),Z6900,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2344 u110 110) u125 125),Z4307⟩,⟨⟨Z491,Z5488,Z491,Z491⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z7297 u28 28),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,Z2659,Z4463⟩,⟨⟨Z774,(R Z5713 u117 117),Z774,Z774⟩,⟨(R u100 Z1750 100),(R Z7737 u28 28),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u63 Z3231 63),Z4924⟩,⟨⟨Z1028,(R Z6717 u68 68),Z1028,Z1028⟩,(R u104 Z2070 104),Z3868,(R Z5204 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5264 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z6769 u28 28) u68 68),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z4103⟩,⟨⟨(R u71 Z332 71),Z5400,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,Z6983,Z1358,Z1358⟩,(R (R Z2452 u107 107) u127 127),Z4348⟩,⟨⟨Z625,Z5519,Z625,Z625⟩,⟨Z1584,Z7367,Z1584,Z1584⟩,(R u63 Z2827 63),Z4578⟩,⟨⟨(R u65 Z856 65),Z5769,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1871,Z3385,Z4958⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z5299 u117 117),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u71 Z1163 71),(R Z6817 u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R u43 Z2215 43) u59 59) u171 171),Z4228⟩,⟨⟨(R u1 Z392 1),Z5426,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1423 76),Z7064,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u57 Z2524 57),Z4404⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5584,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1640,(R Z7588 u28 28),Z1640,Z1640⟩,Z2885,Z4651⟩,⟨⟨(R u84 Z904 84),Z5823,(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z3500,Z5007⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5330,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1215 84),(R Z6849 u68 68),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2308,Z4284⟩,⟨⟨Z460,Z5461,Z460,Z460⟩,⟨Z1447,Z7247,Z1447,Z1447⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z4443⟩,⟨⟨(R u71 Z739 71),Z5638,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1706,(R Z7649 u28 28),Z1706,Z1706⟩,(R u121 Z3048 121),Z4699⟩,⟨⟨(R u84 Z997 84),(R Z5853 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u104 (R u71 Z2013 71) 104),Z3666,Z5044⟩⟩,⟨⟨⟨Z297,Z5370,Z297,Z297⟩,⟨(R u121 Z1270 121),(R Z6922 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2401,Z4319⟩,⟨⟨(R u76 Z525 76),Z5492,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z7314,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R Z2663 u116 116),Z4536⟩,⟨⟨(R u76 Z791 76),Z5732,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1755,(R Z7751 u28 28),Z1755,Z1755⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z4931⟩,⟨⟨Z1041,(R (R Z6721 u28 28) u68 68),Z1041,Z1041⟩,(R u104 Z2080 104),Z3967,Z5212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5220,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1070,(R Z6752 u68 68),Z1070,Z1070⟩,(R u57 (R u43 Z2097 43) 57),Z4062⟩,⟨⟨(R u71 Z320 71),(R Z5378 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1288,Z6940,Z1288,Z1288⟩,(R u43 Z2408 43),Z4331⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z5499 u117 117),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u63 Z1557 63),Z7342,(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2677,Z4557⟩,⟨⟨(R u1 Z814 1),(R Z5739 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R (R Z7768 u28 28) u116 116),Z1765,Z1765⟩,Z3326,Z4941⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5272,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1125 u118 118),(R Z6779 u68 68),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R Z2187 u110 110) u122 122),Z4114⟩,⟨⟨(R u7 Z339 7),Z5406,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1378,(R Z6997 u28 28),Z1378,Z1378⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4360⟩,⟨⟨Z646,Z5549,Z646,Z646⟩,⟨(R Z1601 u127 127),Z7471,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u63 Z2836 63),Z4623⟩,⟨⟨Z881,Z5776,Z881,Z881⟩,Z1888,Z3427,Z4963⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5308 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),(R Z6823 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2254,Z4245⟩,⟨⟨(R u65 Z422 65),Z5433,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z7081,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R u121 Z2548 121),Z4413⟩,⟨⟨(R Z700 u110 110),Z5611,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1672 1),Z7612,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2946 57),Z4666⟩,⟨⟨(R Z938 u20 20),(R Z5833 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u104 Z1954 104),Z3522,(R Z5017 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5342,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1227 84),(R Z6866 u68 68),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z4295⟩,⟨⟨(R u76 Z477 76),Z5468,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z7254 u28 28),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2619,Z4451⟩,⟨⟨(R u71 Z748 71),Z5644,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1731,Z7659,Z1731,Z1731⟩,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z4715 u117 117)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5863 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u104 (R u100 Z2057 100) 104),Z3795,Z5054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5241,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1075 u117 117),(R Z6758 u68 68),(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R u121 Z2119 121),Z4068⟩,⟨⟨(R u71 Z325 71),Z5391,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6962,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u63 (R u43 Z2418 43) 63),Z4341⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z5504 u117 117),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u63 Z1563 63),(R Z7353 u28 28),(R u63 Z1563 63),(R u63 Z1563 63)⟩,Z2738,Z4564⟩,⟨⟨(R u65 Z840 65),Z5745,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1794 100),Z7822,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z3353,(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5289,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),(R Z6795 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u43 Z2196 43),Z4196⟩,⟨⟨(R u71 Z363 71),(R Z5412 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1388,Z7003,Z1388,Z1388⟩,Z2487,Z4372⟩,⟨⟨Z652,Z5570,Z652,Z652⟩,⟨(R Z1605 u127 127),Z7505,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R Z2872 u117 117) u127 127),Z4632⟩,⟨⟨(R u84 Z891 84),Z5781,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1908,Z3445,Z4977⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5320,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1184,(R Z6830 u68 68),Z1184,Z1184⟩,(R u100 (R u76 Z2283 76) 100),Z4259⟩,⟨⟨Z440,(R Z5439 u117 117),Z440,Z440⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z7133 u28 28),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,Z2576,Z4428⟩,⟨⟨(R u7 Z719 7),Z5615,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z7629,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2956 121),(R Z4680 u117 117)⟩,⟨⟨(R u84 Z945 84),Z5840,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u7 Z1992 7),Z3613,Z5036⟩⟩,⟨⟨⟨Z265,(R Z5348 u117 117),Z265,Z265⟩,⟨(R u57 Z1242 57),Z6889,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2336,Z4302⟩,⟨⟨(R u76 Z481 76),Z5482,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z7262,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R (R Z2639 u59 59) u179 179),Z4458⟩,⟨⟨Z761,Z5650,Z761,Z761⟩,⟨Z1744,Z7722,Z1744,Z1744⟩,(R (R Z3120 u122 122) u128 128),Z4724⟩,⟨⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R Z6714 u68 68),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,(R u104 (R u100 Z2067 100) 104),Z3824,Z5201⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5261,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,(R Z6765 u68 68),Z1082,Z1082⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z4092⟩,⟨⟨(R u71 Z329 71),Z5397,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1338 u122 122),Z6973,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R Z2449 u107 107),Z4345⟩,⟨⟨Z620,Z5514,Z620,Z620⟩,⟨Z1580,(R Z7361 u28 28),Z1580,Z1580⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4571⟩,⟨⟨(R u65 Z849 65),Z5765,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u104 (R u100 Z1849 100) 104),Z3375,Z4953⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5294 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1149 7),(R Z6811 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R (R u43 Z2210 43) u59 59) u171 171),Z4224⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5421,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1392,Z7056,Z1392,Z1392⟩,(R u57 Z2509 57),Z4396⟩,⟨⟨Z663,Z5578,Z663,Z663⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z7571,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2876 u127 127),Z4643⟩,⟨⟨(R u84 Z901 84),Z5817,(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1923 u117 117),Z3473,(R Z4987 u117 117)⟩⟩,⟨⟨⟨Z194,Z5324,Z194,Z194⟩,⟨(R Z1203 u20 20),(R (R Z6842 u28 28) u68 68),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u76 Z2287 76),Z4272⟩,⟨⟨Z457,Z5458,Z457,Z457⟩,⟨(R u84 Z1438 84),Z7179,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4437⟩,⟨⟨(R u7 Z725 7),Z5632,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z7642,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2963 121),Z4688⟩,⟨⟨(R u84 Z952 84),Z5845,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u104 (R u71 Z2007 71) 104),Z3649,Z5040⟩⟩,⟨⟨⟨Z294,Z5367,Z294,Z294⟩,⟨(R u57 Z1253 57),Z6901,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R Z2345 u110 110) u125 125),Z4308⟩,⟨⟨Z493,Z5489,Z493,Z493⟩,⟨(R u126 (R u94 Z1541 94) 126),Z7301,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,(R Z2660 u116 116),Z4464⟩,⟨⟨(R Z779 u12 12),Z5714,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u100 Z1752 100),(R Z7738 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z4926⟩,⟨⟨Z1030,(R Z6718 u68 68),Z1030,Z1030⟩,(R u104 (R u100 Z2073 100) 104),Z3898,Z5205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5265,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6770 u68 68),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,Z2171,Z4104⟩,⟨⟨(R u71 Z333 71),Z5401,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z6986,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,(R (R Z2453 u107 107) u127 127),Z4349⟩,⟨⟨Z632,Z5540,Z632,Z632⟩,⟨Z1585,Z7380,Z1585,Z1585⟩,Z2829,Z4580⟩,⟨⟨Z859,(R Z5770 u117 117),Z859,Z859⟩,Z1874,Z3386,Z4959⟩⟩,⟨⟨⟨Z88,Z5300,Z88,Z88⟩,⟨(R u71 Z1165 71),(R Z6818 u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2242,Z4232⟩,⟨⟨(R u1 Z398 1),(R Z5427 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1424,Z7067,Z1424,Z1424⟩,(R u121 Z2535 121),(R Z4407 u117 117)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5601,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1646 94),(R Z7590 u28 28),(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z4654⟩,⟨⟨(R u84 Z905 84),Z5825,(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z3505,(R Z5008 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5333,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1219 84),(R Z6850 u68 68),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2310,Z4286⟩,⟨⟨(R u76 Z467 76),Z5462,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1459,(R Z7248 u28 28),Z1459,Z1459⟩,(R (R Z2610 u116 116) u122 122),Z4446⟩,⟨⟨(R u71 Z740 71),(R Z5639 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,(R Z7651 u28 28),Z1712,Z1712⟩,(R u121 Z3059 121),Z4700⟩,⟨⟨(R u84 Z998 84),Z5855,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u71 Z2016 71),Z3668,Z5045⟩⟩,⟨⟨⟨Z298,Z5371,Z298,Z298⟩,⟨(R u121 Z1271 121),Z6926,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u43 Z2402 43),Z4320⟩,⟨⟨(R Z545 u107 107),Z5494,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z7322 u28 28),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R Z2664 u116 116),(R Z4540 u117 117)⟩,⟨⟨(R u76 Z796 76),Z5733,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1756,(R Z7758 u28 28),Z1756,Z1756⟩,Z3319,(R Z4933 u117 117)⟩,⟨⟨Z1044,(R Z6722 u68 68),Z1044,Z1044⟩,Z2083,Z4055,Z5215⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20616 ok20616)
