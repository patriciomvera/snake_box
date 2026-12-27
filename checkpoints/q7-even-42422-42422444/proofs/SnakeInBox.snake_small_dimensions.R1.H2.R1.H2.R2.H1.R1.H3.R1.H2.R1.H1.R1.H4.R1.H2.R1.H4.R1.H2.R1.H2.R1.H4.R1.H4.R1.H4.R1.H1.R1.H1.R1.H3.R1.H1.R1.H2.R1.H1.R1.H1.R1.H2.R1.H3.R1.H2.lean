import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s24327 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008900880974020652) (lf 155653) (lf 155653)) (node (lf 11216124826914795126800) (lf 15301640264) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232909840411) (lf 1103512763743715396) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195205) (lf 8781587038866296668234) (lf 3195205) (lf 3195205))) (node (node (lf 385041) (lf 1080962874132201524) (lf 385041) (lf 385041)) (node (lf 9150449853405433594008) (lf 8855491114249139077204) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 2040039) (lf 666609712409772044) (lf 2040039) (lf 2040039)) (lf 1116994970222805003)) (node (node (lf 10404369013426299748362) (lf 1116992771199664182) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12027628456416746422278) (lf 138001058430984) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 141303419117745) (lf 101166075904022) (lf 141303419117745) (lf 141303419117745)) (lf 7084387477402337886232)) (node (node (lf 11879637157) (lf 131953878499386) (lf 11879637157) (lf 11879637157)) (node (lf 1712209) (lf 137999715647524) (lf 1712209) (lf 1712209)) (node (lf 17249018097) (lf 936842186350641194) (lf 17249018097) (lf 17249018097)) (lf 7822239228152575868956))) (node (node (node (lf 1409359877) (lf 125355869110316) (lf 1409359877) (lf 1409359877)) (node (lf 12148170915) (lf 1117024657037197384) (lf 12148170915) (lf 12148170915)) (node (lf 6510280784) (lf 6051162634893771505672) (lf 6510280784) (lf 6510280784)) (lf 3277145)) (node (node (lf 1220629) (lf 123157382692916) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 131956697071716) (lf 1581121) (lf 1581121)) (node (lf 9224444023324234498250) (lf 76969974874124) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 1008922871206674439)) (node (node (lf 12953297049) (lf 123157516910646) (lf 12953297049) (lf 12953297049)) (node (lf 48933166948361) (lf 137998104707084) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023603) (lf 107764488110106) (lf 2023603) (lf 2023603)) (lf 1035911484024619032)) (node (node (lf 828759099600830600) (lf 954868679756546112) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6107586579) (lf 1130512369261789222) (lf 6107586579) (lf 6107586579)) (node (lf 3211529) (lf 114361557975102) (lf 3211529) (lf 3211529)) (lf 8855392004271011168284))) (node (node (node (lf 11074183301) (lf 8634112148975479734316) (lf 11074183301) (lf 11074183301)) (node (lf 101716973625493) (lf 8486511192379956658252) (lf 101716973625493) (lf 101716973625493)) (node (lf 15504007363) (lf 828753600028393480) (lf 15504007363) (lf 15504007363)) (lf 918820090991050763)) (node (node (lf 99516071190661) (lf 8486529193584326639668) (lf 99516071190661) (lf 99516071190661)) (node (lf 13624713411) (lf 8855491117547673960538) (lf 13624713411) (lf 13624713411)) (node (lf 62129856929895) (lf 909828289194442764) (lf 62129856929895) (lf 62129856929895)) (lf 1080989262411497483)) (node (node (lf 8338730055520019054755) (lf 8855464076158700388406) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 1103472078591655956) (lf 1679437) (lf 1679437)) (node (lf 974903) (lf 1071957877390688292) (lf 974903) (lf 974903)) (lf 119856968712216)) (node (node (lf 1417261) (lf 126456722931776) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 138000520953904) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227925) (lf 111063023206474) (lf 3227925) (lf 3227925)) (lf 8486529180390187106332))) (node (node (node (lf 352267) (lf 8412553066105004310580) (lf 352267) (lf 352267)) (node (lf 12953526455) (lf 8412697198885266473044) (lf 12953526455) (lf 12953526455)) (node (lf 61029808136231) (lf 972852292208803848) (lf 61029808136231) (lf 61029808136231)) (lf 954862082686615563)) (node (node (lf 1252030384766599174) (lf 8633913996089433210934) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 97926681079912863791333380) (lf 9150639028225121796196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584202832) (lf 828753600833699860) (lf 7584202832) (lf 7584202832)) (lf 9150359763266782461976)) (node (node (lf 15369412773) (lf 1116994970222919738) (lf 15369412773) (lf 15369412773)) (node (lf 130305886822541) (lf 16845094934) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056427) (lf 972878685722574886) (lf 2056427) (lf 2056427)) (lf 9150666008041444212760)) (node (node (lf 1062944631225090188) (lf 8855491103254022799424) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426767385) (lf 16443179102) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162407) (lf 972888576092618814) (lf 3162407) (lf 3162407)) (lf 9150404810258172526636)))) (node (node (node (node (lf 286739) (lf 112161729380396) (lf 286739) (lf 286739)) (node (lf 16174686381) (lf 16643981384) (lf 16174686381) (lf 16174686381)) (node (lf 51683154018330) (lf 138001997611078) (lf 51683154018330) (lf 51683154018330)) (lf 3162439)) (node (node (lf 5435957261) (lf 8412634130898297126964) (lf 5435957261) (lf 5435957261)) (node (lf 34088820293674) (lf 125358956118106) (lf 34088820293674) (lf 34088820293674)) (node (lf 2040049) (lf 828743704692031500) (lf 2040049) (lf 2040049)) (lf 1008911876090232843)) (node (node (lf 1946370068) (lf 8412634131997808754742) (lf 1946370068) (lf 1946370068)) (node (lf 15436669122) (lf 1130511267736879112) (lf 15436669122) (lf 15436669122)) (node (lf 974899) (lf 12348538902) (lf 974899) (lf 974899)) (lf 7822284261949826400280)) (node (node (lf 12416589991) (lf 8634058113476532584506) (lf 12416589991) (lf 12416589991)) (node (lf 62128917192777) (lf 1103500666968145956) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248952513) (lf 936849889374634032) (lf 17248952513) (lf 17248952513)) (lf 7084387479601361141788))) (node (node (node (lf 2483134469) (lf 136350985551916) (lf 2483134469) (lf 2483134469)) (node (lf 12282388627) (lf 8412670172889455689804) (lf 12282388627) (lf 12282388627)) (node (lf 17248821457) (lf 7969624018563054534664) (lf 17248821457) (lf 17248821457)) (lf 3285391)) (node (node (lf 46732801155093) (lf 131953475846196) (lf 46732801155093) (lf 46732801155093)) (node (lf 532528) (lf 136354877866086) (lf 532528) (lf 532528)) (node (lf 16175177963) (lf 76972122390540) (lf 16175177963) (lf 16175177963)) (lf 15033171979)) (node (node (lf 123158188490904) (lf 136351656640566) (lf 123158188490904) (lf 123158188490904)) (node (lf 99739700883462732043010058) (lf 1130494775330652172) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 114354578505754) (lf 1859763) (lf 1859763)) (lf 112160387203096)) (node (node (lf 90068884478223274941366282) (lf 7822338327135587500096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569923) (lf 137999850127398) (lf 14698569923) (lf 14698569923)) (node (lf 3326217) (lf 909834889216999492) (lf 3326217) (lf 3326217)) (lf 125354795368476))) (node (node (node (lf 73735) (lf 9150666019036560490540) (lf 73735) (lf 73735)) (node (lf 1098979476296204436) (lf 8855464088253328293964) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8634112179769926238370) (lf 7969786148149640167432) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1026906483658555403)) (node (node (lf 117108525670533) (lf 8855473082258443518004) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161600707) (lf 8855464099248444571744) (lf 14161600707) (lf 14161600707)) (node (lf 62129856897071) (lf 1071957875780075532) (lf 62129856897071) (lf 62129856897071)) (lf 6346382606463792283672)) (node (node (lf 55528894275589) (lf 9150666024534118629430) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388872717) (lf 1103496267847827476) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781943) (lf 90166262218788) (lf 16577781943) (lf 16577781943)) (lf 128653061865496)) (node (node (lf 26941055082509) (lf 8265123235300205346880) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098995421161226388) (lf 1130514568956166192) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211543) (lf 118759604600920) (lf 3211543) (lf 3211543)) (lf 7822230229749414133804))) (node (node (node (lf 80999653353768227677749252) (lf 7822284277342989189172) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16711622839) (lf 9150566961834990714964) (lf 16711622839) (lf 16711622839)) (node (lf 15504007367) (lf 7674728314962298044424) (lf 15504007367) (lf 15504007367)) (lf 1116991671687872523)) (node (node (lf 48929945346057) (lf 105565330604086) (lf 48929945346057) (lf 48929945346057)) (node (lf 125908377182403) (lf 9150666053121420951658) (lf 125908377182403) (lf 125908377182403)) (node (lf 132507192107185) (lf 891813891221798932) (lf 132507192107185) (lf 132507192107185)) (lf 8486313005409049673752)) (node (node (lf 125905692565637) (lf 116560715481146) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062962225558880396) (lf 138000118136858) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056429) (lf 972868784883220518) (lf 2056429) (lf 2056429)) (lf 9150359765465805717532)) (node (node (lf 4228259887) (lf 13690830920) (lf 4228259887) (lf 4228259887)) (node (lf 12691900407449987383320) (lf 138001863180350) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3309863) (lf 118753564753982) (lf 3309863) (lf 3309863)) (lf 8633913990591875072044)))) (node (node (node (node (lf 1204357) (lf 116559775957036) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 1035953265466703944) (lf 1466419) (lf 1466419)) (node (lf 137453652033738) (lf 1130534361910591562) (lf 137453652033738) (lf 137453652033738)) (lf 3293511)) (node (node (lf 1204243) (lf 116560312827956) (lf 1204243) (lf 1204243)) (node (lf 16778748082) (lf 136354072559706) (lf 16778748082) (lf 16778748082)) (node (lf 60480320979018) (lf 7674512144379207122956) (lf 60480320979018) (lf 60480320979018)) (lf 13690830859)) (node (node (lf 10537312397) (lf 8043735279319965663286) (lf 10537312397) (lf 10537312397)) (node (lf 44535120453701) (lf 1130514566271811592) (lf 44535120453701) (lf 44535120453701)) (node (lf 64877763379250) (lf 12348801046) (lf 64877763379250) (lf 64877763379250)) (lf 8486367048604578218008)) (node (node (lf 1515687) (lf 9150593969139103825978) (lf 1515687) (lf 1515687)) (node (lf 132506252353741) (lf 1130496976098770982) (lf 132506252353741) (lf 132506252353741)) (node (lf 3187075) (lf 972874282441359408) (lf 3187075) (lf 3187075)) (lf 9150449837458353291292))) (node (node (node (lf 4630814725) (lf 9150566939844758159404) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 9150539935839179931724) (lf 1482805) (lf 1482805)) (node (lf 7181475939) (lf 74770951618568) (lf 7181475939) (lf 7181475939)) (lf 702645106632753163)) (node (node (lf 83418980840614172431630340) (lf 8486484157588052852788) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1597507) (lf 8412724223781565628506) (lf 1597507) (lf 1597507)) (node (lf 16175177957) (lf 828753600296828940) (lf 16175177957) (lf 16175177957)) (lf 1008926169741606923)) (node (node (lf 2886000675) (lf 8855419040162426601526) (lf 2886000675) (lf 2886000675)) (node (lf 129206375243971) (lf 134702523580428) (lf 129206375243971) (lf 129206375243971)) (node (lf 2007269) (lf 828753601907441700) (lf 2007269) (lf 2007269)) (lf 8855355973274968883224)) (node (node (lf 129204227498147) (lf 116561118134336) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933972369429) (lf 138000118300714) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293453) (lf 1071964475802632260) (lf 3293453) (lf 3293453)) (lf 136349911810076))) (node (node (node (lf 1122313) (lf 100067638165556) (lf 1122313) (lf 1122313)) (node (lf 101167352135846) (lf 9150666036628746534988) (lf 101167352135846) (lf 101167352135846)) (node (lf 55531914428452) (lf 909828288926007304) (lf 55531914428452) (lf 55531914428452)) (lf 918828887084204043)) (node (node (lf 7822122132367603810436) (lf 9150666023434607001652) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8338874188302428700867) (lf 9150621011627589025888) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132507192090855) (lf 76972122685452) (lf 132507192090855) (lf 132507192090855)) (lf 8043483061248158040088)) (node (node (lf 12148056227) (lf 8043645209526441345082) (lf 12148056227) (lf 12148056227)) (node (lf 43985633050636) (lf 137999849668630) (lf 43985633050636) (lf 43985633050636)) (node (lf 991350) (lf 7969930278730879074340) (lf 991350) (lf 991350)) (lf 8634058094784834912280)) (node (node (lf 97318390292621) (lf 8634085138372831739968) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769429) (lf 1103512762401538096) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326231) (lf 936856480001851454) (lf 3326231) (lf 3326231)) (lf 9150395803058917769260))) (node (node (node (lf 112710479093893) (lf 8855301945472603127860) (lf 112710479093893) (lf 112710479093893)) (node (lf 136902151184565) (lf 8855446078252865290324) (lf 136902151184565) (lf 136902151184565)) (node (lf 16577781959) (lf 891787499318853640) (lf 16577781959) (lf 16577781959)) (lf 864793387331960843)) (node (node (lf 14563877013) (lf 8633941017687197483062) (lf 14563877013) (lf 14563877013)) (node (lf 125908377182341) (lf 134699301388296) (lf 125908377182341) (lf 125908377182341)) (node (lf 141303419363505) (lf 1071957876316946452) (lf 141303419363505) (lf 141303419363505)) (lf 7084369463003828371480)) (node (node (lf 10846928735012479320070) (lf 8634031091878768312378) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6376005711) (lf 138002265882650) (lf 6376005711) (lf 6376005711)) (node (lf 140754267570412) (lf 7969930279830390702118) (lf 140754267570412) (lf 140754267570412)) (lf 98966515908636)) (node (node (lf 7449468971) (lf 1117004865827602504) (lf 7449468971) (lf 7449468971)) (node (lf 136904298930329) (lf 134704670638142) (lf 136904298930329) (lf 136904298930329)) (node (lf 3244331) (lf 7969885260326791331908) (lf 3244331) (lf 3244331)) (lf 105564659515436)))) (node (node (node (node (lf 1597587) (lf 8486457131592242069548) (lf 1597587) (lf 1597587)) (node (lf 3557187603) (lf 1053968763756265544) (lf 3557187603) (lf 3557187603)) (node (lf 53332690018385) (lf 134704670687320) (lf 53332690018385) (lf 53332690018385)) (lf 3244363)) (node (node (lf 1812127763) (lf 8634031088580233429044) (lf 1812127763) (lf 1812127763)) (node (lf 4362592315) (lf 131956428636256) (lf 4362592315) (lf 4362592315)) (node (lf 131407546245323) (lf 738667307118805004) (lf 131407546245323) (lf 131407546245323)) (lf 1053954470104891403)) (node (node (lf 1843357) (lf 8634031089679745056822) (lf 1843357) (lf 1843357)) (node (lf 44535120453641) (lf 1130522262853320712) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007219) (lf 118753161887766) (lf 2007219) (lf 2007219)) (lf 954846689523990552)) (node (node (lf 1351817) (lf 8855491099955487916090) (lf 1351817) (lf 1351817)) (node (lf 131956429430988) (lf 138001058676774) (lf 131956429430988) (lf 131956429430988)) (node (lf 3260675) (lf 8781623053369664536624) (lf 3260675) (lf 3260675)) (lf 8043735265026314502172))) (node (node (node (lf 13221568645) (lf 8855446056262632734764) (lf 13221568645) (lf 13221568645)) (node (lf 29140413874196) (lf 126457528238156) (lf 29140413874196) (lf 29140413874196)) (node (lf 15772459235) (lf 936823494652674056) (lf 15772459235) (lf 15772459235)) (lf 810733698323546123)) (node (node (lf 117108525670547) (lf 8412724202890844700724) (lf 117108525670547) (lf 117108525670547)) (node (lf 5033746499) (lf 8855464095949909688410) (lf 5033746499) (lf 5033746499)) (node (lf 15906676909) (lf 7969786150348663422988) (lf 15906676909) (lf 15906676909)) (lf 1053965465221333003)) (node (node (lf 12013838499) (lf 8855446061760190873654) (lf 12013838499) (lf 12013838499)) (node (lf 128656552321218) (lf 1103496267310956556) (lf 128656552321218) (lf 128656552321218)) (node (lf 991351) (lf 7969786163542802956324) (lf 991351) (lf 991351)) (lf 8486457120597125791768)) (node (node (lf 128654404575394) (lf 9150539929242110165056) (lf 128654404575394) (lf 128654404575394)) (node (lf 396363501956268052) (lf 138000118562858) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3244303) (lf 108863999950918) (lf 3244303) (lf 3244303)) (lf 8855419025868775440412))) (node (node (node (lf 9740205143287027277830) (lf 9150404814656219037748) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 135252279746726) (lf 126458065109076) (lf 135252279746726) (lf 135252279746726)) (node (lf 15906676901) (lf 1071957875511640072) (lf 15906676901) (lf 15906676901)) (lf 837768490630152203)) (node (node (lf 7822230220957885309060) (lf 102266795671606) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 55530505183301) (lf 8634112179761805312100) (lf 55530505183301) (lf 55530505183301)) (node (lf 16108085478) (lf 7969930265536739541004) (lf 16108085478) (lf 16108085478)) (lf 6641602569237720039448)) (node (node (lf 12148121765) (lf 918836583665827898) (lf 12148121765) (lf 12148121765)) (node (lf 112713566560397) (lf 138001997414422) (lf 112713566560397) (lf 112713566560397)) (node (lf 17249018073) (lf 882806693175001126) (lf 17249018073) (lf 17249018073)) (lf 8634103130781108699160)) (node (node (lf 130303739076749) (lf 9150611986836148224064) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426865689) (lf 138002266783818) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178789) (lf 936857579513495614) (lf 3178789) (lf 3178789)) (lf 8043600165833586163756))) (node (node (node (lf 112160656171140) (lf 12080185396) (lf 112160656171140) (lf 112160656171140)) (node (lf 12953526425) (lf 9150611997831264501844) (lf 12953526425) (lf 12953526425)) (node (lf 16175128805) (lf 936823495592640520) (lf 16175128805) (lf 16175128805)) (lf 981886979388424203)) (node (node (lf 14563877001) (lf 1008906378532159542) (lf 14563877001) (lf 14563877001)) (node (lf 1026937276495052932) (lf 1103473177297993736) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507057660081) (lf 8781587009179482718228) (lf 132507057660081) (lf 132507057660081)) (lf 8412535036313332006936)) (node (node (lf 15503515811) (lf 123157785346106) (lf 15503515811) (lf 15503515811)) (node (lf 7449731147) (lf 1103473179177041956) (lf 7449731147) (lf 7449731147)) (node (lf 7919747166) (lf 972878685991010346) (lf 7919747166) (lf 7919747166)) (lf 8855247889082935050268)) (node (node (lf 1450033) (lf 1080980466318344264) (lf 1450033) (lf 1450033)) (node (lf 136354006204568) (lf 1103490773510832196) (lf 136354006204568) (lf 136354006204568)) (node (lf 3244337) (lf 936857580453101638) (lf 3244337) (lf 3244337)) (lf 9150449846254446313516))))) (node (node (node (node (node (lf 286725) (lf 1035922479140896812) (lf 286725) (lf 286725)) (node (lf 91882494649641645491191824) (lf 15435874376) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 50033349713947) (lf 1130534361507938372) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227973) (lf 972891875030270032) (lf 3227973) (lf 3227973))) (node (node (lf 9961593105863934033926) (lf 1116991671688036404) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1531963) (lf 9150639019429028773972) (lf 1531963) (lf 1531963)) (node (lf 16712081637) (lf 6051198665889813790732) (lf 16712081637) (lf 16712081637)) (lf 918839882200645643)) (node (node (lf 1286173) (lf 7822338321638029361206) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 134699301715976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9445818464107209818288) (lf 101166210138134) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 102264782405656)) (node (node (lf 12416508069) (lf 136351925076026) (lf 12416508069) (lf 12416508069)) (node (lf 53331750395977) (lf 1103489671851704356) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018081) (lf 972870983906476074) (lf 17249018081) (lf 17249018081)) (lf 100066027552796))) (node (node (node (lf 2483101701) (lf 126455380754476) (lf 2483101701) (lf 2483101701)) (node (lf 12148170899) (lf 116561923440716) (lf 12148170899) (lf 12148170899)) (node (lf 141302345441489) (lf 6272523563778688778248) (lf 141302345441489) (lf 141302345441489)) (lf 3342681)) (node (node (lf 29139004465171) (lf 125356405981236) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362584112) (lf 136354743648356) (lf 4362584112) (lf 4362584112)) (node (lf 9224444023324234498218) (lf 765688905285713932) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 1008922871206674443)) (node (node (lf 15100780697) (lf 125356540198966) (lf 15100780697) (lf 15100780697)) (node (lf 48933703852041) (lf 137998104739852) (lf 48933703852041) (lf 48933703852041)) (node (lf 2056403) (lf 108863999754266) (lf 2056403) (lf 2056403)) (lf 1053925882802536472)) (node (node (lf 1400875) (lf 12885491776) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 1130514568285077542) (lf 14698586323) (lf 14698586323)) (node (lf 3227913) (lf 118759604551742) (lf 3227913) (lf 3227913)) (lf 9150539909450900865052))) (node (node (node (lf 13221666949) (lf 8855473077860397006892) (lf 13221666949) (lf 13221666949)) (node (lf 1098979476296319140) (lf 9150593979034708475980) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15504007331) (lf 7969741112153366380552) (lf 15504007331) (lf 15504007331)) (lf 954848888546885643)) (node (node (lf 117108257235077) (lf 8855464075059188760628) (lf 117108257235077) (lf 117108257235077)) (node (lf 14161584323) (lf 9150639022727563657306) (lf 14161584323) (lf 14161584323)) (node (lf 7584211051) (lf 936849886958714892) (lf 7584211051) (lf 7584211051)) (lf 1080992560946429963)) (node (node (lf 1351717) (lf 9150611981338590085174) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 1103478675661520916) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798647) (lf 882795691482005540) (lf 7986798647) (lf 7986798647)) (lf 123155503644696)) (node (node (lf 26941055131685) (lf 128655746220096) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307415701) (lf 1103489672657010736) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277077) (lf 972891881070067792) (lf 3277077) (lf 3277077)) (lf 8855464061865049227292))) (node (node (node (lf 614411) (lf 8633913994989921583156) (lf 614411) (lf 614411)) (node (lf 106115288719513) (lf 8486484175180238897236) (lf 106115288719513) (lf 106115288719513)) (node (lf 531485236082262086) (lf 74773099429896) (lf 531485236082262086) (lf 531485236082262086)) (lf 1026919677798285323)) (node (node (lf 1253401) (lf 9150422830154240180278) (lf 1253401) (lf 1253401)) (node (lf 97926681115943859833552900) (lf 9150666049822886068324) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584202800) (lf 828759098391920660) (lf 7584202800) (lf 7584202800)) (lf 6715425574329711493144)) (node (node (lf 15369281669) (lf 7822338323837052616762) (lf 15369281669) (lf 15369281669)) (node (lf 1062963875027697860) (lf 138004682096662) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056411) (lf 101166210596902) (lf 2056411) (lf 2056411)) (lf 6641602571436743295004)) (node (node (lf 1062946280693858444) (lf 9150639008433912496192) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12691792317210304249880) (lf 16845832286) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3211559) (lf 972891874627551294) (lf 3211559) (lf 3211559)) (lf 7084387488397454164012)))) (node (node (node (node (lf 548883) (lf 8043699245025388494892) (lf 548883) (lf 548883)) (node (lf 132504104607917) (lf 1080983764853276744) (lf 132504104607917) (lf 132504104607917)) (node (lf 50033282596890) (lf 1130534361642156102) (lf 50033282596890) (lf 50033282596890)) (lf 3211591)) (node (node (lf 3288473609) (lf 8486421107193269551156) (lf 3288473609) (lf 3288473609)) (node (lf 34088820293658) (lf 126458467762266) (lf 34088820293658) (lf 34088820293658)) (node (lf 136355549855972) (lf 666609714825691148) (lf 136355549855972) (lf 136355549855972)) (lf 1053947873035026443)) (node (node (lf 1946370060) (lf 8855355989767643299894) (lf 1946370060) (lf 1946370060)) (node (lf 15436669122) (lf 1103490769484300296) (lf 15436669122) (lf 15436669122)) (node (lf 811091) (lf 108863999754262) (lf 811091) (lf 811091)) (lf 105563317338136)) (node (node (lf 11879637129) (lf 8855419042361449857082) (lf 11879637129) (lf 11879637129)) (node (lf 101553310987325458780586000) (lf 137999715909668) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248821441) (lf 972878686393663536) (lf 17248821441) (lf 17248821441)) (lf 9150422815860589019164))) (node (node (node (lf 4630618117) (lf 8486484153190006341676) (lf 4630618117) (lf 4630618117)) (node (lf 12550824099) (lf 8486457149184428113996) (lf 12550824099) (lf 12550824099)) (node (lf 140752589619408) (lf 828743704423596040) (lf 140752589619408) (lf 140752589619408)) (lf 3252619)) (node (node (lf 46732801187861) (lf 136351522422836) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526449) (lf 131957099724906) (lf 12953526449) (lf 12953526449)) (node (lf 15906726117) (lf 1071933684510310412) (lf 15906726117) (lf 15906726117)) (lf 15301640203)) (node (node (lf 1335331) (lf 8412697182392592056374) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 1130496974353940492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 118753161887770) (lf 1728691) (lf 1728691)) (lf 8265060162915189489688)) (node (node (lf 90068884532267570048622602) (lf 112163071557696) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698569875) (lf 1103512761730449446) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 936856486981271620) (lf 3178765) (lf 3178765)) (lf 126454307012636))) (node (node (node (lf 188423) (lf 6863008549512073887796) (lf 188423) (lf 188423)) (node (lf 1499191) (lf 9150611993433217990732) (lf 1499191) (lf 1499191)) (node (lf 1876069) (lf 101164197068808) (lf 1876069) (lf 1876069)) (lf 1053928081825431563)) (node (node (lf 117110136348821) (lf 9150620987438333214772) (lf 117110136348821) (lf 117110136348821)) (node (lf 15235342531) (lf 9150612004428334268512) (lf 15235342531) (lf 15235342531)) (node (lf 7449960551) (lf 882782497342472204) (lf 7449960551) (lf 7449960551)) (lf 6715317487938654404632)) (node (node (lf 10773132750418740527108) (lf 864793387868880954) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 43985633099844) (lf 1130522263658627092) (lf 43985633099844) (lf 43985633099844)) (node (lf 136356019617974) (lf 1071946878650138660) (lf 136356019617974) (lf 136356019617974)) (lf 131951596797976)) (node (node (lf 26391299309604) (lf 8855419045659984740416) (lf 26391299309604) (lf 26391299309604)) (node (lf 1098997070629994644) (lf 1103496269726875696) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3227927) (lf 1071975470918910040) (lf 3227927) (lf 3227927)) (lf 8043591158634331406380))) (node (node (node (lf 81000833945388945089052676) (lf 105565196386356) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 136901614297241) (lf 8412724220483030745172) (lf 136901614297241) (lf 136901614297241)) (node (lf 16577847527) (lf 7969876220142187741192) (lf 16577847527) (lf 16577847527)) (lf 981884780365135883)) (node (node (lf 48929945329673) (lf 8043645207327418089526) (lf 48929945329673) (lf 48929945329673)) (node (lf 125908377247941) (lf 1103458883646619656) (lf 125908377247941) (lf 125908377247941)) (node (lf 17248952559) (lf 936849887495585812) (lf 17248952559) (lf 17248952559)) (lf 8855247886883911794712)) (node (node (lf 125906229436549) (lf 8265096210403906191418) (lf 125906229436549) (lf 125906229436549)) (node (lf 1062963875027648652) (lf 138000520839194) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2105589) (lf 91265773846566) (lf 2105589) (lf 2105589)) (lf 6715425576528734748700)) (node (node (lf 7449485359) (lf 1035940071326974024) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930389) (lf 138001997414462) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326247) (lf 1071975465952673854) (lf 3326247) (lf 3326247)) (lf 8855274919476792344620)))) (node (node (node (node (lf 1335429) (lf 8043735273822407524396) (lf 1335429) (lf 1335429)) (node (lf 3691421747) (lf 1053967664244621384) (lf 3691421747) (lf 3691421747)) (node (lf 6510338139) (lf 1103500669920936016) (lf 6510338139) (lf 6510338139)) (lf 3342663)) (node (node (lf 1543675923) (lf 8265096207105371308084) (lf 1543675923) (lf 1543675923)) (node (lf 16778748074) (lf 125359358771296) (lf 16778748074) (lf 16778748074)) (node (lf 60480320978986) (lf 7969660049559096819724) (lf 60480320978986) (lf 60480320978986)) (lf 981896874993221643)) (node (node (lf 10537304204) (lf 8265096208204882935862) (lf 10537304204) (lf 10537304204)) (node (lf 48933166964805) (lf 1103496267042521096) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023669) (lf 130854232637462) (lf 2023669) (lf 2023669)) (lf 8855301930079440338968)) (node (node (lf 1368201) (lf 8855464078357723643962) (lf 1368201) (lf 1368201)) (node (lf 131956429430988) (lf 1103478676869480486) (lf 131956429430988) (lf 131956429430988)) (node (lf 3195139) (lf 7969876242132420296752) (lf 3195139) (lf 3195139)) (lf 1008892084880998428))) (node (node (node (lf 9463472261) (lf 8412724198492798189612) (lf 9463472261) (lf 9463472261)) (node (lf 29140480991253) (lf 119860458373196) (lf 29140480991253) (lf 29140480991253)) (node (lf 6778806339) (lf 891787497707847688) (lf 6778806339) (lf 6778806339)) (lf 954846689523597323)) (node (node (lf 99516071190675) (lf 8634058110177997701172) (lf 99516071190675) (lf 99516071190675)) (node (lf 4765294659) (lf 8486511200076538052698) (lf 4765294659) (lf 4765294659)) (node (lf 16175177933) (lf 828755799320117260) (lf 16175177933) (lf 16175177933)) (lf 1026940568519524363)) (node (node (lf 3422904355) (lf 9150566945342316298294) (lf 3422904355) (lf 3422904355)) (node (lf 129207314784459) (lf 137998105034764) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007253) (lf 828755800930730020) (lf 2007253) (lf 2007253)) (lf 116558433779736)) (node (node (lf 129205167038635) (lf 8265096213702441074752) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933972254741) (lf 1130512369530224682) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326221) (lf 909835988728627270) (lf 3326221) (lf 3326221)) (lf 8265123215508996046876))) (node (node (node (lf 9739988966106397196292) (lf 8043600170231632674868) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1107986675685277862) (lf 119860995244116) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6778552356) (lf 936849886690279432) (lf 6778552356) (lf 6778552356)) (lf 1008900880973791243)) (node (node (lf 7822230220957885309074) (lf 7084387493895012302902) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1613893) (lf 8855491120846208843872) (lf 1613893) (lf 1613893)) (node (lf 131957436268774) (lf 1071933684510605324) (lf 131957436268774) (lf 131957436268774)) (lf 8486204919017992585240)) (node (node (lf 15369281699) (lf 8412580091001303466042) (lf 15369281699) (lf 15369281699)) (node (lf 114912724082885) (lf 138000118136854) (lf 114912724082885) (lf 114912724082885)) (node (lf 991320) (lf 828755801064947750) (lf 991320) (lf 991320)) (lf 9150566928849641881624)) (node (node (lf 95119232770189) (lf 9150593972437638709312) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287332377) (lf 16845832254) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162395) (lf 972885277557686334) (lf 3162395) (lf 3162395)) (lf 6863008545114027376684))) (node (node (node (lf 112711552835717) (lf 9150449850652492824628) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416622745) (lf 9150593983432754987092) (lf 12416622745) (lf 12416622745)) (node (lf 15503777959) (lf 8781541966586139164680) (lf 15503777959) (lf 15503777959)) (lf 918836583665713163)) (node (node (lf 119307280490633) (lf 9150449851752004452406) (lf 119307280490633) (lf 119307280490633)) (node (lf 1026937276964839618) (lf 137997836304392) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 132507191877809) (lf 891794094777942036) (lf 132507191877809) (lf 132507191877809)) (lf 7822239225953552613400)) (node (node (lf 10847144907794593103878) (lf 8855392020763685584954) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449747535) (lf 138002668584986) (lf 7449747535) (lf 7449747535)) (node (lf 7986864223) (lf 828759099868315690) (lf 7986864223) (lf 7986864223)) (lf 8412526031313100505116)) (node (node (lf 4228243495) (lf 14227767368) (lf 4228243495) (lf 4228243495)) (node (lf 136354476007636) (lf 138003205521470) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309867) (lf 7969930296323065118788) (lf 3309867) (lf 3309867)) (lf 8412580083304722071596)))) (node (node (node (node (lf 1597603) (lf 8855392013067104190508) (lf 1597603) (lf 1597603)) (node (lf 3959873587) (lf 1080990361923141704) (lf 3959873587) (lf 3959873587)) (node (lf 53332622901328) (lf 1103512765085892696) (lf 53332622901328) (lf 53332622901328)) (lf 3244369)) (node (node (lf 12013707411) (lf 8855392017465150701620) (lf 12013707411) (lf 12013707411)) (node (lf 4362592311) (lf 136354475212896) (lf 4362592311) (lf 4362592311)) (node (lf 130307900334283) (lf 765688905285681164) (lf 130307900334283) (lf 130307900334283)) (lf 1080976068271767563)) (node (node (lf 1581209) (lf 8855392018564662329398) (lf 1581209) (lf 1581209)) (node (lf 48933166964745) (lf 137997836861448) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056439) (lf 130849266188310) (lf 2056439) (lf 2056439)) (lf 10201137176)) (node (node (lf 1515697) (lf 9150639005135377612858) (lf 1515697) (lf 1515697)) (node (lf 16107962577) (lf 137999849865254) (lf 16107962577) (lf 16107962577)) (node (lf 3293443) (lf 107764488110142) (lf 3293443) (lf 3293443)) (lf 8412670146501176623132))) (node (node (node (lf 10000375941) (lf 9150593961442522431532) (lf 10000375941) (lf 10000375941)) (node (lf 3557064724) (lf 136353133035596) (lf 3557064724) (lf 3557064724)) (node (lf 15369789635) (lf 6272631650169745866760) (lf 15369789635) (lf 15369789635)) (lf 837755296490422283)) (node (node (lf 117110136283283) (lf 8486511179185817124916) (lf 117110136283283) (lf 117110136283283)) (node (lf 5570650179) (lf 9150612001129799385178) (lf 5570650179) (lf 5570650179)) (node (lf 15906480301) (lf 101164465504268) (lf 15906480301) (lf 15906480301)) (lf 1080987063388209163)) (node (node (lf 11476983971) (lf 9150593966940080570422) (lf 11476983971) (lf 11476983971)) (node (lf 128657491853515) (lf 1103500665357533196) (lf 128657491853515) (lf 128657491853515)) (node (lf 8121147495) (lf 891813892295540772) (lf 8121147495) (lf 8121147495)) (lf 8634031073187070640152)) (node (node (lf 128655344107691) (lf 119859653066816) (lf 128655344107691) (lf 128655344107691)) (node (lf 46734747664404) (lf 1130534359763107882) (lf 46734747664404) (lf 46734747664404)) (node (lf 3293455) (lf 1071965575314260038) (lf 3293455) (lf 3293455)) (lf 8486511165991677591580))) (node (node (node (lf 10201669764) (lf 7084387492795500675124) (lf 10201669764) (lf 10201669764)) (node (lf 135252212596902) (lf 128657088397396) (lf 135252212596902) (lf 135252212596902)) (node (lf 15369543845) (lf 882780298319216648) (lf 15369543845) (lf 15369543845)) (lf 864790088797028363)) (node (node (lf 10256632912558071889926) (lf 8043618185729653817398) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 55531042054213) (lf 8855473108646722584676) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040935654) (lf 101165002047508) (lf 16040935654) (lf 16040935654)) (lf 7822194189957278826520)) (node (node (lf 11611185285) (lf 12482838586) (lf 11611185285) (lf 11611185285)) (node (lf 130306155323589) (lf 138002265882646) (lf 130306155323589) (lf 130306155323589)) (node (lf 17249018041) (lf 891813892429758502) (lf 17249018041) (lf 17249018041)) (lf 8855464059666025971736)) (node (node (lf 792728653582860428) (lf 8634112159970596012096) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526963769417) (lf 134704134553680) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195173) (lf 972886377069330494) (lf 3195173) (lf 3195173)) (lf 8412535047308448284716))) (node (node (node (lf 112161729912964) (lf 981883680853655604) (lf 112161729912964) (lf 112161729912964)) (node (lf 16711688377) (lf 8634112170965712289876) (lf 16711688377) (lf 16711688377)) (node (lf 1892581) (lf 8781587002582412951560) (lf 1892581) (lf 1892581)) (lf 1053944574500093963)) (node (node (lf 14564139161) (lf 1026920777310076982) (lf 14564139161) (lf 14564139161)) (node (lf 8412670172895966150788) (lf 1103478674856214536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17248952529) (lf 1071938082557378580) (lf 17248952529) (lf 17248952529)) (lf 8486322012608304431128)) (node (node (lf 15503646887) (lf 125356808634426) (lf 15503646887) (lf 15503646887)) (node (lf 6375989319) (lf 1130494776941264932) (lf 6375989319) (lf 6375989319)) (node (lf 7919747134) (lf 101166479032362) (lf 7919747134) (lf 7919747134)) (lf 9150395794262824747036)) (node (node (lf 62126769446959) (lf 1117009263874179144) (lf 62126769446959) (lf 62126769446959)) (node (lf 136354476007576) (lf 1103500669115629636) (lf 136354476007576) (lf 136354476007576)) (node (lf 3309873) (lf 8781587036667273412678) (lf 3309873) (lf 3309873)) (lf 918828887084433452))))) (node (node (node (node (node (lf 548869) (lf 1116987273641525292) (lf 548869) (lf 548869)) (node (lf 11216124835161333678096) (lf 15704342600) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 51683154083914) (lf 1130517868967493702) (lf 51683154083914) (lf 51683154083914)) (node (lf 3260741) (lf 8781623070961850581072) (lf 3260741) (lf 3260741))) (node (node (lf 1140957193) (lf 7822338320538517733428) (lf 1140957193) (lf 1140957193)) (node (lf 34638576050203) (lf 9150666041026793046100) (lf 34638576050203) (lf 34638576050203)) (node (lf 1974501) (lf 6124985642184786214924) (lf 1974501) (lf 1974501)) (lf 12885426187)) (node (node (lf 15944730714125) (lf 112162400469046) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736546106338197510) (lf 137997836599304) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 974947) (lf 792726996127137814) (lf 974947) (lf 974947)) (lf 8486340027006813945880)) (node (node (lf 11208532105) (lf 8412697184591615311930) (lf 11208532105) (lf 11208532105)) (node (lf 62127843418185) (lf 1103490771363348516) (lf 62127843418185) (lf 62127843418185)) (node (lf 17249018049) (lf 1071950177185021994) (lf 17249018049) (lf 17249018049)) (lf 8855256896282189807644))) (node (node (node (lf 4630585349) (lf 128654404042796) (lf 4630585349) (lf 4630585349)) (node (lf 12550856883) (lf 8043735291414593568844) (lf 12550856883) (lf 12550856883)) (node (lf 15101272273) (lf 6493884492663606050824) (lf 15101272273) (lf 15101272273)) (lf 3211615)) (node (node (lf 29139004497941) (lf 126455917625396) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362584112) (lf 128658296356966) (lf 4362584112) (lf 4362584112)) (node (lf 9224435015574619766954) (lf 76969974906892) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 1026937269984591883)) (node (node (lf 15101075613) (lf 126456051843126) (lf 15101075613) (lf 15101075613)) (node (lf 1663051) (lf 1103472078054785036) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 111063023042586) (lf 2056371) (lf 2056371)) (lf 1080947480969412632)) (node (node (lf 58827831877675) (lf 1026926274868215872) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 1103496269055787046) (lf 14295916739) (lf 14295916739)) (node (lf 3260681) (lf 130854232637502) (lf 3260681) (lf 3260681)) (lf 119857237147676))) (node (node (node (lf 13221798021) (lf 9150620983040286703660) (lf 13221798021) (lf 13221798021)) (node (lf 1098979476296319124) (lf 8486529206778466173004) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15772442819) (lf 6494019600652427411464) (lf 15772442819) (lf 15772442819)) (lf 981870486713761803)) (node (node (lf 117110136316053) (lf 9150611980239078457396) (lf 117110136316053) (lf 117110136316053)) (node (lf 15235326147) (lf 8486529217773582450784) (lf 15235326147) (lf 15235326147)) (node (lf 62129856929871) (lf 972878683977744396) (lf 62129856929871) (lf 62129856929871)) (lf 1117021358502264843)) (node (node (lf 55528894275619) (lf 9150620988537844842550) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388921869) (lf 134702523645972) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130791) (lf 936838887815757860) (lf 16712130791) (lf 16712130791)) (lf 125354526933016)) (node (node (lf 26941055131661) (lf 131954281152576) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098997070630109380) (lf 1103490772168654896) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3326229) (lf 114361558089808) (lf 3326229) (lf 3326229)) (lf 9150611967044938924060))) (node (node (node (lf 1155085) (lf 9150422829054728552500) (lf 1155085) (lf 1155085)) (node (lf 136902151184567) (lf 8634058127770183745620) (lf 136902151184567) (lf 136902151184567)) (node (lf 531485236082262054) (lf 1071931485487349768) (lf 531485236082262054) (lf 531485236082262054)) (lf 1053941275965161483)) (node (node (lf 13745439023113) (lf 864791188845625398) (lf 13745439023113) (lf 13745439023113)) (node (lf 117111747289283) (lf 9150639029324633423974) (lf 117111747289283) (lf 117111747289283)) (node (lf 7583957040) (lf 101165002375188) (lf 7583957040) (lf 7583957040)) (lf 7822230218754297856024)) (node (node (lf 99517413499013) (lf 8412634134196832010298) (lf 99517413499013) (lf 99517413499013)) (node (lf 936861435992506508) (lf 137999715434522) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056379) (lf 1071957877524906022) (lf 2056379) (lf 2056379)) (lf 7822194192156302082076)) (node (node (lf 3288719403) (lf 9150666030031676768320) (lf 3288719403) (lf 3288719403)) (node (lf 12691900407449987481624) (lf 134706147819630) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3227943) (lf 114355518177342) (lf 3227943) (lf 3227943)) (lf 7822257251347178405932)))) (node (node (node (node (lf 548899) (lf 8412634126500250615852) (lf 548899) (lf 548899)) (node (lf 16174817457) (lf 1080987063388209224) (lf 16174817457) (lf 16174817457)) (node (lf 16779010258) (lf 1103500669518282826) (lf 16779010258) (lf 16779010258)) (lf 3227975)) (node (node (lf 5435957257) (lf 8855355988668131672116) (lf 5435957257) (lf 5435957257)) (node (lf 34088820228122) (lf 128657491050586) (lf 34088820228122) (lf 34088820228122)) (node (lf 1925227) (lf 7231790286609372577804) (lf 1925227) (lf 1925227)) (lf 1080969471201902603)) (node (node (lf 15944663597068) (lf 9150503894947532996662) (lf 15944663597068) (lf 15944663597068)) (node (lf 1884359) (lf 1130512367248523272) (lf 1884359) (lf 1884359)) (node (lf 811059) (lf 114361557975062) (lf 811059) (lf 811059)) (lf 8043645190834743672856)) (node (node (lf 1450151) (lf 8412724206189379584058) (lf 1450151) (lf 1450151)) (node (lf 101553901283135817486237712) (lf 1103512761596231716) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1157561459784024256) (lf 101166881685552) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 7822284264148849655836))) (node (node (node (lf 2483200005) (lf 8634058105779951190060) (lf 2483200005) (lf 2483200005)) (node (lf 12550824083) (lf 8634031101774372962380) (lf 12550824083) (lf 12550824083)) (node (lf 1859683) (lf 666607515802435592) (lf 1859683) (lf 1859683)) (lf 3187075)) (node (node (lf 83417800140907063963435012) (lf 8265123228703135580212) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 17248559281) (lf 136355146301546) (lf 17248559281) (lf 17248559281)) (node (lf 15906726093) (lf 828752500785184780) (lf 15906726093) (lf 15906726093)) (lf 15435874315)) (node (node (lf 2617548835) (lf 8486484158687564480566) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 1103478675124649996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224480056518695862450) (lf 6308741146) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 8412634115505134338072)) (node (node (lf 90068884532267569981440010) (lf 8855355995265201438784) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981901281160872082) (lf 1130534359494672422) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3195149) (lf 972885284000301124) (lf 3195149) (lf 3195149)) (lf 128653330300956))) (node (node (node (lf 319495) (lf 7084369478396991160372) (lf 319495) (lf 319495)) (node (lf 34638307581975) (lf 8634112166567665778764) (lf 34638307581975) (lf 34638307581975)) (node (lf 6778798148) (lf 882806691161735176) (lf 6778798148) (lf 6778798148)) (lf 1080949679992307723)) (node (node (lf 117110136283269) (lf 8855491096656953032756) (lf 117110136283269) (lf 117110136283269)) (node (lf 14161633475) (lf 8634112177562782056544) (lf 14161633475) (lf 14161633475)) (node (lf 7449960527) (lf 936825693676224524) (lf 7449960527) (lf 7449960527)) (lf 7084252369413516525592)) (node (node (lf 10773348923200854310916) (lf 7822284280641524072506) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 43985633099788) (lf 16844537878) (lf 43985633099788) (lf 43985633099788)) (node (lf 2039929) (lf 7969876235535350530084) (lf 2039929) (lf 2039929)) (lf 136349643374616)) (node (node (lf 26391299309580) (lf 9150566950839874437184) (lf 26391299309580) (lf 26391299309580)) (node (lf 1777753) (lf 1103500667773452336) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 130854232637534) (lf 3277079) (lf 3277079)) (lf 8486313016404165951532))) (node (node (node (lf 81000834017446539126980612) (lf 8412580087702768582708) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953526453) (lf 8486511196778003169364) (lf 12953526453) (lf 12953526453)) (node (lf 16040911047) (lf 7674737322161552801800) (lf 16040911047) (lf 16040911047)) (lf 1008906378532012043)) (node (node (lf 10268876937) (lf 8412580088802280210486) (lf 10268876937) (lf 10268876937)) (node (lf 117111747289221) (lf 1103463281693196296) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175194321) (lf 972878684514615316) (lf 16175194321) (lf 16175194321)) (lf 9150395792063801491480)) (node (node (lf 8412526040113556504708) (lf 8412670162993851039802) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465227) (lf 16845832218) (lf 5436465227) (lf 5436465227)) (node (lf 2105581) (lf 7969876236634862157862) (lf 2105581) (lf 2105581)) (lf 7084360458003596869660)) (node (node (lf 3154468903) (lf 1053954470104891464) (lf 3154468903) (lf 3154468903)) (node (lf 123709622493337) (lf 138002265882686) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162411) (lf 130849266450494) (lf 3162411) (lf 3162411)) (lf 9150422824656682041388)))) (node (node (node (node (lf 1597573) (lf 8265096202707324796972) (lf 1597573) (lf 1597573)) (node (lf 3959857203) (lf 1080989262411497544) (lf 3959857203) (lf 3959857203)) (node (lf 1576312652513886286) (lf 138002668699728) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3162443)) (node (node (lf 1812111379) (lf 8412670159695316156468) (lf 1812111379) (lf 1812111379)) (node (lf 137451504287914) (lf 126458870415456) (lf 137451504287914) (lf 137451504287914)) (node (lf 60480320782378) (lf 666609716973174796) (lf 60480320782378) (lf 60480320782378)) (lf 1008918473160097803)) (node (node (lf 1286297) (lf 8412670160794827784246) (lf 1286297) (lf 1286297)) (node (lf 40136939708425) (lf 1130517864806744072) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007267) (lf 107756703432726) (lf 2007267) (lf 2007267)) (lf 9150449835259330035736)) (node (node (lf 1450149) (lf 9150611983537613340730) (lf 1450149) (lf 1450149)) (node (lf 15034097868) (lf 1130500274633703462) (lf 15034097868) (lf 15034097868)) (node (lf 3227907) (lf 7969885249331675054128) (lf 3227907) (lf 3227907)) (lf 1026906483658915868))) (node (node (node (lf 10000343173) (lf 8486511174787770613804) (lf 10000343173) (lf 10000343173)) (node (lf 3557179428) (lf 123158993305676) (lf 3557179428) (lf 3557179428)) (node (lf 7181492323) (lf 101164196773896) (lf 7181492323) (lf 7181492323)) (lf 981868287690473483)) (node (node (lf 117108257235091) (lf 8855419039062914973748) (lf 117108257235091) (lf 117108257235091)) (node (lf 5033730115) (lf 8486529214475047567450) (lf 5033730115) (lf 5033730115)) (node (lf 16175177901) (lf 7969759128750899150860) (lf 16175177901) (lf 16175177901)) (lf 1080983764853276683)) (node (node (lf 6644129827) (lf 8412724203990356328502) (lf 6644129827) (lf 6644129827)) (node (lf 129207314768067) (lf 1103490769752735756) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007221) (lf 7969759141945038684196) (lf 2007221) (lf 2007221)) (lf 8043735262827291246616)) (node (node (lf 129205167022243) (lf 8412670166292385923136) (lf 129205167022243) (lf 129205167022243)) (node (lf 48384216547396) (lf 1130514568553513002) (lf 48384216547396) (lf 48384216547396)) (node (lf 3162383) (lf 936857586492899398) (lf 3162383) (lf 3162383)) (lf 8412697168098940895260))) (node (node (node (lf 79791760533807327459983364) (lf 8412535051706494795828) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 135252279746738) (lf 123159530176596) (lf 135252279746738) (lf 135252279746738)) (node (lf 15369789637) (lf 972878683709308936) (lf 15369789637) (lf 15369789637)) (lf 1053936877918584843)) (node (node (lf 7822230218758660702340) (lf 837769591081353270) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 55530505150531) (lf 9150639026026098540640) (lf 55530505150531) (lf 55530505150531)) (node (lf 131957436268774) (lf 7969876222341210996748) (lf 131957436268774) (lf 131957436268774)) (lf 8855139800492854706200)) (node (node (lf 125905692565667) (lf 8486367067296275890234) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082829) (lf 138000520839190) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130777) (lf 828759099599880230) (lf 16712130777) (lf 16712130777)) (lf 8855446045267516456984)) (node (node (lf 130303739125901) (lf 8634103152771341254720) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526426865737) (lf 134703329247300) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195163) (lf 107758448312382) (lf 3195163) (lf 3195163)) (lf 7084369473998944649260))) (node (node (node (lf 112711552966797) (lf 918833285130944564) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622837) (lf 8634103163766457532500) (lf 16711622837) (lf 16711622837)) (node (lf 131407143297191) (lf 7674755336560062316552) (lf 131407143297191) (lf 131407143297191)) (lf 954865381221548043)) (node (node (lf 119309428007061) (lf 954863182198407222) (lf 119309428007061) (lf 119309428007061)) (node (lf 954875284410613892) (lf 1103472077786349576) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175177937) (lf 972858889278570516) (lf 16175177937) (lf 16175177937)) (lf 100065759117336)) (node (node (lf 10847144912193109417990) (lf 9150539925943575281722) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5302214727) (lf 16845094938) (lf 5302214727) (lf 5302214727)) (node (lf 7986864191) (lf 7969786166841337839658) (lf 7986864191) (lf 7986864191)) (lf 8486313007608072929308)) (node (node (lf 7449468967) (lf 1035944469373550664) (lf 7449468967) (lf 7449468967)) (node (lf 123159866671256) (lf 16845094974) (lf 123159866671256) (lf 123159866671256)) (node (lf 3178801) (lf 7674755370644922777670) (lf 3178801) (lf 3178801)) (lf 8633941012189639344172)))) (node (node (node (node (lf 106663500726404) (lf 9150539918246993887276) (lf 106663500726404) (lf 106663500726404)) (node (lf 12282405043) (lf 1080992560946430024) (lf 12282405043) (lf 12282405043)) (node (lf 6510329944) (lf 138004682096734) (lf 6510329944) (lf 6510329944)) (lf 3342673)) (node (node (lf 14161191059) (lf 9150539922645040398388) (lf 14161191059) (lf 14161191059)) (node (lf 4362592303) (lf 126459138850916) (lf 4362592303) (lf 4362592303)) (node (lf 131407411765419) (lf 792710503452557324) (lf 131407411765419) (lf 131407411765419)) (lf 1117004865827602443)) (node (node (lf 1843353) (lf 9150539923744552026166) (lf 1843353) (lf 1843353)) (node (lf 48933703852101) (lf 1103512759717183496) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023651) (lf 101166210138138) (lf 2023651) (lf 2023651)) (lf 1008889885857742872)) (node (node (lf 1450121) (lf 9150666026733141884986) (lf 1450121) (lf 1450121)) (node (lf 1728595) (lf 1103489671985922086) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 108863999754302) (lf 3318163) (lf 3318163)) (lf 8486457122796149047324))) (node (node (node (lf 11074117765) (lf 8855464070661142249516) (lf 11074117765) (lf 11074117765)) (node (lf 101716973740181) (lf 8634058123372137234508) (lf 101716973740181) (lf 101716973740181)) (node (lf 15369789603) (lf 6493992579054663139336) (lf 15369789603) (lf 15369789603)) (lf 864776894657298443)) (node (node (lf 99516339658901) (lf 8634085131775761973300) (lf 99516339658901) (lf 99516339658901)) (node (lf 6644392003) (lf 8634112174264247173210) (lf 6644392003) (lf 6644392003)) (node (lf 8855504637150434525356) (lf 882806691430170636) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1117015860944044043)) (node (node (lf 12013887651) (lf 8486529194683838267446) (lf 12013887651) (lf 12013887651)) (node (lf 1053962173263995074) (lf 137998105296908) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8121147447) (lf 972878685588357156) (lf 8121147447) (lf 8121147447)) (lf 8855392002071987912728)) (node (node (lf 1053944578930204834) (lf 123158187999296) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 48384216432660) (lf 134702523875376) (lf 48384216432660) (lf 48384216432660)) (node (lf 3178773) (lf 936859785516154954) (lf 3178773) (lf 3178773)) (lf 8855446047466539712540))) (node (node (node (lf 106507) (lf 7822257255745224917044) (lf 106507) (lf 106507)) (node (lf 106115288719541) (lf 131955623329876) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003074083391570215076) (lf 891787497708175368) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 98960878764043)) (node (node (lf 1252013892092182534) (lf 8412553067204515938358) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 55531042086981) (lf 9150621013826612281444) (lf 55531042086981) (lf 55531042086981)) (node (lf 1974385) (lf 81368021385236) (lf 1974385) (lf 1974385)) (lf 94568200896536)) (node (node (lf 15369347237) (lf 981886979388538938) (lf 15369347237) (lf 15369347237)) (node (lf 114912724033677) (lf 134704133701654) (lf 114912724033677) (lf 114912724033677)) (node (lf 16711884985) (lf 909828290939273254) (lf 16711884985) (lf 16711884985)) (lf 9150611964845915668504)) (node (node (lf 1062946280693907620) (lf 8855473088855513284672) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53332287234073) (lf 134704671424600) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227941) (lf 108857959956542) (lf 3227941) (lf 3227941)) (lf 8633895976193365557292))) (node (node (node (lf 112161730035853) (lf 1035926877187407924) (lf 112161730035853) (lf 112161730035853)) (node (lf 136902151184537) (lf 8855473099850629562452) (lf 136902151184537) (lf 136902151184537)) (node (lf 16712081639) (lf 972852292611670024) (lf 16712081639) (lf 16712081639)) (lf 1080966172666970123)) (node (node (lf 50031738724379) (lf 1035927976699035702) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026937276964839556) (lf 1130500272620437512) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 17248952497) (lf 765702099425329174) (lf 17248952497) (lf 17248952497)) (lf 8855256894083166552088)) (node (node (lf 127005875298467) (lf 126456320278586) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 1103478676735262756) (lf 7449731143) (lf 7449731143)) (node (lf 7919616062) (lf 1071957877793341482) (lf 7919616062) (lf 7919616062)) (lf 6863008536317934354460)) (node (node (lf 62126769446957) (lf 14630469704) (lf 62126769446957) (lf 62126769446957)) (node (lf 1117015867454554264) (lf 134703328510020) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3350935) (lf 972886377472131142) (lf 3350935) (lf 3350935)) (lf 954857684640268332))))) (node (node (node (node (node (lf 286727) (lf 7822338316140471222316) (lf 286727) (lf 286727)) (node (lf 12953460909) (lf 16107044936) (lf 12953460909) (lf 12953460909)) (node (lf 51683154083866) (lf 1103500669249847366) (lf 51683154083866) (lf 51683154083866)) (node (lf 3342661) (lf 1071971067906211920) (lf 3342661) (lf 3342661))) (node (node (lf 3288473613) (lf 112162266251316) (lf 3288473613) (lf 3288473613)) (node (lf 32439015923739) (lf 123159932829786) (lf 32439015923739) (lf 32439015923739)) (node (lf 2040037) (lf 6493920523659648335884) (lf 2040037) (lf 2040037)) (lf 981890277923356683)) (node (node (lf 15944663597068) (lf 8043699250522946633782) (lf 15944663597068) (lf 15944663597068)) (node (lf 1630402) (lf 1103489669972656136) (lf 1630402) (lf 1630402)) (node (lf 974931) (lf 101166478606358) (lf 974931) (lf 974931)) (lf 9150422813661565763608)) (node (node (lf 1368229) (lf 8486484160886587736122) (lf 1368229) (lf 1368229)) (node (lf 62128917192781) (lf 1103496268921569316) (lf 62128917192781) (lf 62128917192781)) (node (lf 17248952545) (lf 891813893100847152) (lf 17248952545) (lf 17248952545)) (lf 9150404801462079504412))) (node (node (node (lf 1409392645) (lf 131952938975276) (lf 1409392645) (lf 1409392645)) (node (lf 12282388643) (lf 8265096220299510841420) (lf 12282388643) (lf 12282388643)) (node (lf 17248821465) (lf 828739306377019400) (lf 17248821465) (lf 17248821465)) (lf 3318163)) (node (node (lf 46731190542357) (lf 128654940913716) (lf 46731190542357) (lf 46731190542357)) (node (lf 532542) (lf 131956831289446) (lf 532542) (lf 532542)) (node (lf 9224444022773874507946) (lf 909804095509053452) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 14630469643)) (node (node (lf 15101075609) (lf 131953610063926) (lf 15101075609) (lf 15101075609)) (node (lf 58829979623499) (lf 1103473177566429196) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859795) (lf 114361557975066) (lf 1859795) (lf 1859795)) (lf 7822338305145354944536)) (node (node (lf 90067113590792198824411146) (lf 1116998268757803072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 1103500667102363686) (lf 14295916691) (lf 14295916691)) (node (lf 3293449) (lf 891820490707484740) (lf 3293449) (lf 3293449)) (lf 123155772080156))) (node (node (node (lf 7231862348606289805445) (lf 9150638997438796218412) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1098977826827436180) (lf 8634103159368411021388) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15772442787) (lf 828759097586614280) (lf 15772442787) (lf 15772442787)) (lf 1008892084880637963)) (node (node (lf 99516339626117) (lf 8634112153373526245428) (lf 99516339626117) (lf 99516339626117)) (node (lf 13624729795) (lf 8634103170363527299168) (lf 13624729795) (lf 13624729795)) (node (lf 7584211047) (lf 101164465766412) (lf 7584211047) (lf 7584211047)) (lf 1117024657037197323)) (node (node (lf 55528894341157) (lf 9150639002936354357302) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 138001058529300) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 972867685371592740) (lf 16712130743) (lf 16712130743)) (lf 126454038577176)) (node (node (lf 24741897609229) (lf 136352327729216) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098997070630109332) (lf 1130512369932877872) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3162391) (lf 1071971072872398928) (lf 3162391) (lf 3162391)) (lf 9150638988642703196188))) (node (node (node (lf 42334217805837) (lf 864790089333997620) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639129) (lf 8855419056655101018196) (lf 12416639129) (lf 12416639129)) (node (lf 16040911075) (lf 7305793433487435923464) (lf 16040911075) (lf 16040911075)) (lf 1080962874132037643)) (node (node (lf 48929945346069) (lf 7822284278442500816950) (lf 48929945346069) (lf 48929945346069)) (node (lf 125907840311491) (lf 9150666050922397696102) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175194349) (lf 882806691967041556) (lf 16175194349) (lf 16175194349)) (lf 98966247473176)) (node (node (lf 125906229502117) (lf 9150503897146556252218) (lf 125906229502117) (lf 125906229502117)) (node (lf 1062963875027697804) (lf 137999849668634) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2105595) (lf 882796790993633318) (lf 2105595) (lf 2105595)) (lf 94568469331996)) (node (node (lf 3288719399) (lf 954875276826345544) (lf 3288719399) (lf 3288719399)) (node (lf 12691900403601361141784) (lf 138004682702958) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3260711) (lf 1071971067906097214) (lf 3260711) (lf 3260711)) (lf 8043618180232095678508)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150503889449974857772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131954281685164) (lf 1117015860944044104) (lf 131954281685164) (lf 131954281685164)) (node (lf 16779010250) (lf 138002266046538) (lf 16779010250) (lf 16779010250)) (lf 3260743)) (node (node (lf 5436219409) (lf 9150503893848021368884) (lf 5436219409) (lf 5436219409)) (node (lf 32438948806682) (lf 131956025983066) (lf 32438948806682) (lf 32438948806682)) (node (lf 61030076604459) (lf 7305577262904345001996) (lf 61030076604459) (lf 61030076604459)) (lf 589835)) (node (node (lf 1946320908) (lf 116560447045686) (lf 1946320908) (lf 1946320908)) (node (lf 15436669122) (lf 1103492968507588616) (lf 15436669122) (lf 15436669122)) (node (lf 679987) (lf 118759604551702) (lf 679987) (lf 679987)) (lf 8412580072309605793816)) (node (node (lf 12416508041) (lf 8855446063959214129210) (lf 12416508041) (lf 12416508041)) (node (lf 101553901350691461298487312) (lf 1130534359360454692) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3162371) (lf 1071957878195994672) (lf 3162371) (lf 3162371)) (lf 8265006121918684200988))) (node (node (node (lf 4630683653) (lf 8855419034664868462636) (lf 4630683653) (lf 4630683653)) (node (lf 6863008549520194945170) (lf 8855392030659290234956) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6913040483) (lf 101164196741128) (lf 6913040483) (lf 6913040483)) (lf 3219847)) (node (node (lf 83418980732527781374738436) (lf 8412697181293080428596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 140750441873584) (lf 136355548954736) (lf 140750441873584) (lf 140750441873584)) (node (lf 15906726061) (lf 7969732107153134878732) (lf 15906726061) (lf 15906726061)) (lf 16643981323)) (node (node (lf 2885984291) (lf 8634058111277509328950) (lf 2885984291) (lf 2885984291)) (node (lf 120410282221763) (lf 1130500272888872972) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040053) (lf 936857579513495578) (lf 2040053) (lf 2040053)) (lf 8486421091800106762264)) (node (node (lf 102815948431523) (lf 9150503900445091135552) (lf 102815948431523) (lf 102815948431523)) (node (lf 1744981) (lf 138001058709546) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 107764488323140) (lf 3244301) (lf 3244301)) (lf 131951865233436))) (node (node (node (lf 581639) (lf 7822239241346715402292) (lf 581639) (lf 581639)) (node (lf 531458844581576742) (lf 9150639015030982262860) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 6778798116) (lf 891813890416492552) (lf 6778798116) (lf 6778798116)) (lf 1116978477548142603)) (node (node (lf 6641530511650192507012) (lf 9150639001836842729524) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15235375299) (lf 8855473106447699329120) (lf 15235375299) (lf 15235375299)) (node (lf 7449960495) (lf 972854491232059404) (lf 7449960495) (lf 7449960495)) (lf 85772107743256)) (node (node (lf 11611185315) (lf 105565599039546) (lf 11611185315) (lf 11611185315)) (node (lf 42336164282380) (lf 134701180551190) (lf 42336164282380) (lf 42336164282380)) (node (lf 8121139288) (lf 7969885242734605287460) (lf 8121139288) (lf 8121139288)) (lf 8412697165899917639704)) (node (node (lf 24741830492172) (lf 8412724209487914467392) (lf 24741830492172) (lf 24741830492172)) (node (lf 53332287332425) (lf 138000521216048) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293463) (lf 891820483057057854) (lf 3293463) (lf 3293463)) (lf 8855247897879028072492))) (node (node (node (lf 95118293049477) (lf 8633941016587685855284) (lf 95118293049477) (lf 95118293049477)) (node (lf 106115288703129) (lf 8634085149367948017748) (lf 106115288703129) (lf 106115288703129)) (node (lf 16040911015) (lf 7969885227341442498568) (lf 16040911015) (lf 16040911015)) (lf 1080963973643681803)) (node (node (lf 12416393365) (lf 8486367065097252634678) (lf 12416393365) (lf 12416393365)) (node (lf 125907840311429) (lf 1130484879457419272) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175194289) (lf 101165002637332) (lf 16175194289) (lf 16175194289)) (lf 6863008534118911098904)) (node (node (lf 1368103) (lf 8486457139288823463994) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 16844832794) (lf 5436465223) (lf 5436465223)) (node (lf 2007277) (lf 7969885243834116915238) (lf 2007277) (lf 2007277)) (lf 810733699665920028)) (node (node (lf 4228243499) (lf 1080976068271767624) (lf 4228243499) (lf 4228243499)) (node (lf 136903762026649) (lf 138002668585022) (lf 136903762026649) (lf 136903762026649)) (node (lf 3195179) (lf 7674737355146901635140) (lf 3195179) (lf 3195179)) (lf 7822284272944942678060)))) (node (node (node (node (lf 1335443) (lf 8412670155297269645356) (lf 1335443) (lf 1335443)) (node (lf 3557187619) (lf 1117018059967332424) (lf 3557187619) (lf 3557187619)) (node (lf 1843297) (lf 1130534362313244752) (lf 1843297) (lf 1843297)) (lf 3195211)) (node (node (lf 5570207763) (lf 8486457135990288580660) (lf 5570207763) (lf 5570207763)) (node (lf 35738356244535) (lf 128657893703776) (lf 35738356244535) (lf 35738356244535)) (node (lf 58830449360938) (lf 8781316788803793485836) (lf 58830449360938) (lf 58830449360938)) (lf 1026932871938015243)) (node (node (lf 1581213) (lf 8486457137089800208438) (lf 1581213) (lf 1581213)) (node (lf 48933703852103) (lf 1103500665089097736) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007251) (lf 108856349278230) (lf 2007251) (lf 2007251)) (lf 918817891968155672)) (node (node (lf 1515685) (lf 9150620990736868098106) (lf 1515685) (lf 1515685)) (node (lf 16107839692) (lf 134702523793446) (lf 16107839692) (lf 16107839692)) (node (lf 3252619) (lf 7969930285327948841008) (lf 3252619) (lf 3252619)) (lf 9150503880653881835548))) (node (node (node (lf 11074084997) (lf 8634085127377715462188) (lf 11074084997) (lf 11074084997)) (node (lf 3557179412) (lf 125358016593996) (lf 3557179412) (lf 3557179412)) (node (lf 15504023779) (lf 891787497707880456) (lf 15504023779) (lf 15504023779)) (lf 774704900767711243)) (node (node (lf 99516339626131) (lf 9150566944242804670516) (lf 99516339626131) (lf 99516339626131)) (node (lf 5570601027) (lf 8634103167064992415834) (lf 5570601027) (lf 5570601027)) (node (lf 15906676941) (lf 828759097855049740) (lf 15906676941) (lf 15906676941)) (lf 1026943867054456843)) (node (node (lf 11476967587) (lf 8634085132875273601078) (lf 11476967587) (lf 11476967587)) (node (lf 119860459299010) (lf 1130512367516958732) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023543) (lf 828759099465662500) (lf 2023543) (lf 2023543)) (lf 8412670144302153367576)) (node (node (lf 102266125508770) (lf 8634031095177303195712) (lf 102266125508770) (lf 102266125508770)) (node (lf 48384216547348) (lf 1130517867088445482) (lf 48384216547348) (lf 48384216547348)) (node (lf 3211535) (lf 972886383511928902) (lf 3211535) (lf 3211535)) (lf 8634058096983858167836))) (node (node (node (lf 9740205138888510980100) (lf 8855256909476329340980) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1107986675685277862) (lf 125358553464916) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15906676933) (lf 101164197330952) (lf 15906676933) (lf 15906676933)) (lf 1080958476085461003)) (node (node (lf 7822230220957683957892) (lf 7822257256844736544822) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 46734412161093) (lf 9150666047623862812768) (lf 46734412161093) (lf 46734412161093)) (node (lf 16108085482) (lf 7969885229540465754124) (lf 16108085482) (lf 16108085482)) (lf 9150287705672744402968)) (node (node (lf 125906229436579) (lf 9150449853951027707962) (lf 125906229436579) (lf 125906229436579)) (node (lf 130305886871749) (lf 16844832790) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712130745) (lf 101166210334758) (lf 16712130745) (lf 16712130745)) (lf 8486529178191163850776)) (node (node (lf 130304007577741) (lf 8855464081656258527296) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972287513) (lf 134703463465030) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277083) (lf 1071964470836232254) (lf 3277083) (lf 3277083)) (lf 100067101294636))) (node (node (node (lf 94568470126724) (lf 954862082686779444) (lf 94568470126724) (lf 94568470126724)) (node (lf 136901614280857) (lf 8855464092651374805076) (lf 136901614280857) (lf 136901614280857)) (node (lf 9076870067985174806694) (lf 7969930263337716285448) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 12482723851)) (node (node (lf 12416393353) (lf 12214403126) (lf 12416393353) (lf 12416393353)) (node (lf 1026932878448541828) (lf 1130493675550572552) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175177905) (lf 81370169196564) (lf 16175177905) (lf 16175177905)) (lf 8043600154838469885976)) (node (node (lf 12282290339) (lf 119859250413626) (lf 12282290339) (lf 12282290339)) (node (lf 6375989323) (lf 138004682096666) (lf 6375989323) (lf 6375989323)) (node (lf 7449862207) (lf 936849888971980842) (lf 7449862207) (lf 7449862207)) (lf 8633886960198017777692)) (node (node (lf 7449600047) (lf 1053958868151468104) (lf 7449600047) (lf 7449600047)) (node (lf 1117015867454554264) (lf 138004682096702) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3211569) (lf 7969930297422576746566) (lf 3211569) (lf 3211569)) (lf 8855301941074556616748)))) (node (node (node (node (lf 872488965) (lf 119858310889516) (lf 872488965) (lf 872488965)) (node (lf 12550840499) (lf 1117021358502264904) (lf 12550840499) (lf 12550840499)) (node (lf 6510329936) (lf 5460866824533992112136) (lf 6510329936) (lf 6510329936)) (lf 3178841)) (node (node (lf 115460667506835) (lf 119858847760436) (lf 115460667506835) (lf 115460667506835)) (node (lf 4228341815) (lf 128658162139236) (lf 4228341815) (lf 4228341815)) (node (lf 129207851638955) (lf 101164465176588) (lf 129207851638955) (lf 129207851638955)) (lf 981901273039798283)) (node (node (lf 1843393) (lf 119858981978166) (lf 1843393) (lf 1843393)) (node (lf 44535120437257) (lf 1130534357481406472) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023635) (lf 936842186350477338) (lf 2023635) (lf 2023635)) (lf 1026904284635660312)) (node (node (lf 1515657) (lf 918839882200711232) (lf 1515657) (lf 1515657)) (node (lf 6107603027) (lf 1103490771497566246) (lf 6107603027) (lf 6107603027)) (node (lf 3178761) (lf 111063023042622) (lf 3178761) (lf 3178761)) (lf 8634031075386093895708))) (node (node (node (lf 13221601413) (lf 9150611975841031946284) (lf 13221601413) (lf 13221601413)) (node (lf 99517816152213) (lf 9150566957436944203852) (lf 99517816152213) (lf 99517816152213)) (node (lf 15772475619) (lf 7969732104954111623176) (lf 15772475619) (lf 15772475619)) (lf 85766739034123)) (node (node (lf 117108525703317) (lf 9150593965840568942644) (lf 117108525703317) (lf 117108525703317)) (node (lf 13356277955) (lf 8855473103149164445786) (lf 13356277955) (lf 13356277955)) (node (lf 1957999) (lf 891813890684928012) (lf 1957999) (lf 1957999)) (lf 1053967664244621323)) (node (node (lf 15235113123) (lf 8634103147273783115830) (lf 15235113123) (lf 15235113123)) (node (lf 128657491845314) (lf 1130534357749841932) (lf 128657491845314) (lf 128657491845314)) (node (lf 974951) (lf 101166076379172) (lf 974951) (lf 974951)) (lf 9150539907251877609496)) (node (node (lf 128655344099490) (lf 125357211287616) (lf 128655344099490) (lf 128655344099490)) (node (lf 119311307530389) (lf 138001058758704) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195157) (lf 972888582535184458) (lf 3195157) (lf 3195157)) (lf 9150593952646429409308))) (node (node (node (lf 221195) (lf 8043618184630142189620) (lf 221195) (lf 221195)) (node (lf 12416639157) (lf 136353669906516) (lf 12416639157) (lf 12416639157)) (node (lf 1892455) (lf 936823494652968968) (lf 1892455) (lf 1892455)) (lf 918833285130780683)) (node (node (lf 1252030384833748998) (lf 8486340043499488362550) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 97926090784102505085681668) (lf 8855491123045232099428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129856716849) (lf 828752501322055700) (lf 62129856716849) (lf 62129856716849)) (lf 8855211858086892765208)) (node (node (lf 12148056197) (lf 1080966172667084858) (lf 12148056197) (lf 12148056197)) (node (lf 130306155323533) (lf 138002668584982) (lf 130306155323533) (lf 130306155323533)) (node (lf 9445854497302812229816) (lf 936849888703545382) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 9150638986443679940632)) (node (node (lf 1062946280693907596) (lf 9150620994035402981440) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526963769369) (lf 138003206307928) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309861) (lf 1071965570347876414) (lf 3309861) (lf 3309861)) (lf 8855256905078282829868))) (node (node (node (lf 918828892453707908) (lf 1053941275965325364) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16711622809) (lf 9150621005030519259220) (lf 16711622809) (lf 16711622809)) (node (lf 1974503) (lf 666609712141336588) (lf 1974503) (lf 1974503)) (lf 1116994970222804999)) (node (node (lf 10404368996933625331722) (lf 1080963973643829302) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1630279) (lf 134702523547656) (lf 1630279) (lf 1630279)) (node (lf 16174948529) (lf 792723697592205334) (lf 16174948529) (lf 16174948529)) (lf 9150404799263056248856)) (node (node (lf 126456052375714) (lf 128655343566906) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449862223) (lf 134702523777060) (lf 7449862223) (lf 7449862223)) (node (lf 7382745150) (lf 882798990016888874) (lf 7382745150) (lf 7382745150)) (lf 7084369465202851627036)) (node (node (lf 11215908654132681342992) (lf 15033172040) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794139) (lf 138001863393348) (lf 1794139) (lf 1794139)) (node (lf 3178821) (lf 8781623065464292442182) (lf 3178821) (lf 3178821)) (lf 11543314476))))))
set_option maxRecDepth 524288 in
private def p24327 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fd4151804916f62f4c00385e517ee276c75e808b16cd276e2b08eb88bcb2f4c5b7805f0fea0dfc2f2819b1d7917960fa80490116020c2da85b90c5a18ac2fa85e5040a05cc26e84c108be276a003cb6f00be1fd402485610aca045c1558ebd0116079c5b38bf706fe397c0e081bb1762001c0e18b331d362e025b3c1e70ac2136c26b845f09ba05cc594ce3b04090a8e5948b6f16522fd40f785610aca2dec15181e703da07d45b38ebc85471fd40248b9102e617a43138611172a2fb41bb82a2972b158c2b08e3d067e2fac158837b06092e462b0845f09b62fdc230830d17d50a8e02f80490b76020c04582a296f71fd404c804916f605c4070c5e90c4e173c0704b7b8ac215940f381ed03ea2f045b3cbb117ee06ec10484d6965307bc292851b04b62ca2266cb6702ea17a431385bb010613347518c1c96cf158422f84cb09b630720e8c05f03e601242b08565050a03f45dc81bf0376074409581c1167a05c4042801f00d23abc2f44b29849a0a6446cc56511b107be2b185250a3615842b28b6704b62e6c5d481ef040610045d1833f003606fc5c882850b970a6c46c420385363b0a0f7cba90b962e6c292851b04b62d9c02f80490ac615842b28ecd175a135c26e81ef172206fc0dd801b03820cfc5d1840112a2082c5ca808b03d2080a4a8c5630aca23ac14f895083df2e6c5b38565050a253c5cd81ef0ac23b345d684d709ba2ea42e5811716522e541558b9896532d9c02f80490116080c0e081c503862ca474d8b7a9d9b2ea42bb8b9a9d97012476547f58ac2159409581310fe9016602480589d97008c0294ec980923972763c1ef03ca2f0223ac47509b5172e2b185610b9539de2b1856117da38f419f8beb00360ac473b817e971f2e3c0c18be69d8b0c541814e6f8ac211bc26d40018092000431385e902e200240018e6e800301242d385cf00013b0e2b185650532236a760c1d116413afe2b1856106ee0dec5ad8e3d16b13af65e0824d16a917ce31385f29d772ddc1428bba8c0718ac30146138bfa184a0e8c5610aca07440dd4eb989de135a74bce9701053ade2d185ae834f01840d34eb585320a92759c61d0bfa16ca758c5f31d5f189c2d84ead8be6003c313859a9d1703bc1574e3989e6135a5b2c5bb010524de10a823691e32f4c0cf8b048feb06fc5d845ed8bda38e40ff47e9842a0a3a3eecb6f1d5a2d942b387dd16ce23c41578261126d1f765b785670ac2159473c87dd1d161fa414c87f504c20aba745c5691d151f765b785690fba3a2e0ee818316d91f762b085650fba1fa249bc5630ac2047c5a68b75049a24bc20989369cc301342b085651cc205c47458b6891e32d9c5b785250a3615842b28b4d04b6093447888e08fbb0a7c3ee48f1853e158414c88f096cb2d940e085610aca06ec5b44b6596ca065c5b64b6596ca070c5b58ead83362db2755c195055d3aa610d829f051516fe2df862f0b413a9e10a828a9d4b2da42478b709c5338a45794ea38ac23a8a2e5c37b06ee172a751c4db08fe135a750c21504693a7e31685ec9767158c2b08bb51c7a2eca74ec62b0bc9168e31585a29743158c2b08b111c7a2c322e5cba31c7a2e822cbc04b010616e42cb85cb01c12cde160836a93bb158c2b08e3d06762cdc1aa8c0493b715844ed84c713b938de01a8e368b5b18bc2d64e9b807a01da744c061009a04c474481a90bc618bc2f74e99809a3a2274bc5b50c5a16aa74ac0870392080273fc03300ed16760198035022516462f085e90b2216742cf86111cfd3a4e2dc80829cff39fc02b4e9181060c0c2dc8e8f8c561832746c5e90c4e1842745c12b037d3a2609881729d0f158c2b08e68800f01840e28087000d3a1671e8c088003014c00080da8407080c0414e8380d207fc2fbc5ad0c5e17da4f0c62b0b9527762b089e109962772740c5cb0c5616e2101c5bb040617ee2ce85fa9cff0014181400783d6158c2b081ff1cbe17d4003804b009e16445a98b590bda38f40d4848f16b539f602f806116d139ee0888e5a8b8f18b42e34e5d80a6020c72e859e975f06445d745d78c52175a73cc5650ac204ee09d81be9cef117c1824e759cbe396460e4e738c5a1782738c62f0ba918260f18137037d179e31686088b9b173431485e69cdf036c0298e6d8b8e18b42cf4e6b8c5e16fa734c3550675399e2ce85e89ccb10c42484e638bd2020c2ce85ba9cc304c40b84e5f83fe020c2fa8e5d8c5a16d272dc03b00ed39662b1856106f60ddc72bcc0b1c7a304272ac3cd0a9d394e4228e518a7e15ea29dc53b0aa1393e29c857a9c9b14ec2a74e4b81fa0422724c535043a0912723c5470a5e1614132855e9c8b15042be4e438aca0a44149822b03713906720852c89cf139c2b84e41802e00642244cd599aa07246c94139827204dc14a4e3f858e0cda71ec2c7067d38ee2f08e398c5a17d214ac565052938de076805a8c1f183c71ac6290b990c26184846908e214b2719c21f048538c607d83fc9c5f0db41c74e2d81f2016a715c4290ae138a658884011635389e2b0856512fd38962c585709c430b047104e23857e0c22710c353066d387e0b581570039387619384049c3704ec0db4e198a46145c70bc4bb0ae1385629c85509c270e941d3801c9c2307f42724e0f84360a5c1444e0d827605fa705c1fd039538261c283891485) (q (ReplayFast.packedGroup 6 0x16562ca800e8b27164c007458f8b1e003a478c09901b7012c06d42478a6a091a251c56109450a462b28290878f14cc1e3440d8ac61032252c5610949103e2b1840e88bb14c422e43cb8a660f2a1e2c53307890f2629983c8894f158425344a18ac21282122c5350489092629a8248848714d4121455f8a5e157a149c565052510462b18410800f001c5d048e18a6a38ca46cc2c7060d234e01c8e2c8feb001c58f4789800e2c6a3bec0071631185e0038b148c1b001c5864609800e2c222f7c00715dd17b60038b048bd317b40d445e58a8614422eac43b05a1174e222801c8b8716342b845bb86be38aa2dcc4bb03b916de2c58e168b2f12ec1b144cd884a04a223ac4ed084a0e6a142c1c90295096e31685d2831f017404381c9005201a20c4c0071601060e003825b03062bcc0c78b6c8307096c003847504b6064c2cb82850312096c73c80070b6a13340c18b00899b001c57e85630ad2159457b81dd099916d60038e288b2f096c73c8bae8313096c0c5800703122c0223acb05031e2f4a12dc25b16da001c0cf8af2880700e402d425b84b60aee00388f084b7001c23a82bb1d46001c12d85771636067c5f1425b8a4a146c60e840104b6080a15dc56705760abc751819f080513360e187e682e701340b941bb8ad215842b28609037511d6588819f17b10aee15d89db033a100a15dc0070575100e0038b1f0aee2c6a196ce9700d90af63be829b0f110aee0ce8b04855718a42e142a389be0e32143c5e70b3d080e101895083ff10d424941ef8c5e185a041c049010616d4316859f00ae000c0e841ad81063a0406e41ab8ac6158419f4181863e0e2a09ac05f026900061268000826b026412685968263007c03640e186da012415c80e082570124070c319060502062b28561037e006c2b1833e800f1584095808b010a02340038b6b16462dcc7438e390269001e07085650ac625dc0c080070256022c04680810262038404289dd0ac6158414281ab17ed0606003812b0116023404081311cf206b2098c56109ae04c45e384f3180903860958085011a02044ee808b000e07fc070828703020204003812b0116021404680e1050e39e40f781ff050a123c71340e18ac2135c09880e118090206095808d010a001c73c85630aca0a8c04081ad05560a144bb42ab8ac615845fb8bef16663a1c0d5c1ab151906b65d882ab17710206151812b011a0214045832d057606b42008081179d0aee15d8577167a3a1c60a42bb967e3a1c60b41ad982206062bb8c0e8103001c73c812b010a023415e832d050a0aec04c82a3010239f415c8401183a123c0d6818117150cb65fa8bef166610042dd42bb85762c847438b5e857b2ee45958bb708023a1c5da40e189e62cbc5e78e8701c106b60248023025e3ab40d642bb96c210045ad4287983a10042b185611cad07fe2b1856117d62fd471e840117d907be5d98401177106ae2478bec8257001c0c6812a826b001c73c87dd1d4a2dda099c5a30c3504c62b08474825704ac0038191177d04ae0038e6f000e39e473e8049099a07bc09580071cf2133409a813306f204c2099c0071cf2133409581351cfa012404185b50c5a17d42bb8bb917c6060c0998b8a826b001c73c8e7d00922eec60e8e59010616d431685f5171e04ce0e181fe8257001c73c84cd1cfa01242b18561050e04ac5bb8ebb16c6307404c8e59010616dc2dc862f0c56175430681010802304471e833f18160ac41608301062a300a095c049000e39e426682871cfa04cc09a848f0262020c2dc862b0c1a04c42bb84cb0092158c2b08c0f1c7a0cfc60482b1058204aa098c5630ac20dfc09841339cfa1f7409981358aee2ee2099c5630ac20a142ba8577026604d42f7862f0b6e020c098c37d026104d62b08565035607f44cc84890aa2266a099c5630ac215944c483790806020c2db862f0bde06b409a81330a210a1e73c8e7d03df2dbc5fb8bb117ea07bc5ab8083013216dc31785d50c2e17942478401065a0aec08082bd0ae60a1c28845e583de020c2dc862b0c1a39dc12585968bc316d404145bb9d0e2fb2266cec703d22ec2151ce6f000d07be2b1856106ee0dec5f68e3d17d504c67428c0e82573b145ff40e188022f22003c007009215842b28b4d16a22d8402f80e11d7e04ac5a981bf003604c45b181f503de074404580851d822d520f7c45f08c20c3c5ac4131800e2d345b085610aca04ac5a98b5103763afc070805f0092136c26b845f026207440f3820916a9074673181728257001c5b08ebf16a203845a6805f009215840f6812b16c6136c26b845f02e617a431385bb010604c6045808d16aa13cc5af412b800e2d842bb8b5681c315842b2812b026206fc5a940078a4a146c0f782a3000e093412d85e1099a09340e88099049a07cc02485610aca236414280e102ea05c422f812b09b606fc155c577177507462b28be3179e0aac4a881d111a513360f782a3000e0934292851b04b617840f98049011617943fa8c1d00be07cc2b0856516522ee414284cd11c12ca62b185610aca06fc0dd801b03820cfc72f8379181d1fd602481f3049a022c2f285e100be23642bb85610aca39d475d81c1037517962b084db09ae117c26e8b2902e917860f9856116ea39842f0862d0bea15dc5bb84d709ba276c5b5808b0409001e5b781ef0fea) (ReplayFast.packedGroup 6 0x186c16f83d307153d7e00a83069ebb084c2884f1788c23c5a7adc5830ae117762d785dd029937066e68dc1091e35ea311c3531c420a065e782f480d3072409681e70c4601a415085af0bba3a7475181710462092c1404069839201a27acc1fd05513d5e2598bb29eab149c1e4406d839201b27a9c12d02e13d460d28e0e88c7131c2314f4f898e0a6c7284f4d884615c27a5cc2b19d20c646754f49862a36b27a3c3231b693d160a3823a9d3307b474c4f438a1208da000c1f300013d062c48f0c9cbb007c72e4f3f862a36aa79ec33309413cee25d807506d5074609681d081eb03d41e183fc9e730ae41944f37873e0ed279ac14708a50a1e7978c4e8007003400182869e670b6c1de4f319d560922797c319063e369a181c30300d53cb625c85709e5702a41de4f298bb60b7a793c53f1e4b131c2bc4d1189ea0e6a677cc571a2203946774f2385363912790c4b902ce2f665ec824283a3079c0e845918b2205ca78fc1bf1e3b08941484f1b85660c4c1804f19825a3c5e0fa817295ef0e2c57b861a9e2b0d64789c2c1066d3c460f580871d25040620081009e1f0b3c2964f0d8aca15c2785c54704d2157a1dcc2db0772142c2284f0985b63c1e218844c9e0b0b642264f038a0a1542780cef90a16124277fc42f08993bf62b6836b08460f1277dc2230176091a77cc41308093bde25d807503bd3bd614d82a69de70abc778c1f909c53bbe6d88c59062a36ea776cc411ab20c546ad4eeb82b2076a774c15904913b9e2c283ef0abd3b9610d82889dc7086c770c29f027d32ce0e48cb29dbf0e142704edd8712138271dc29f1c753b6e16e844c9db302a411b4ed78a7a1542769c2131da53b5610982369da7029411b4ed1828e3a82767c32709213b361e98eb09d8f02ac11b4ec58226028411b4ec381520eda760c1431d41119e233852c9d77086c75d4ebf8862113a70ec39f0826387275ec5350ae13aee07e828a880f104c2034eb9852e0a9a758c39f076d39b673680da9d5f00fc03d4ead8996394209fc1a5051104f609e813f0a592d9603081e516c93a9603183770bc13a8e096814a9d3703041244e979b5a0c7c6e14e8d99d60c7c6734e8989fe0e5a743c03700b53a1616d84529d0710c42284e8183fa0a92649cc9301d231fa73ec01f068a01aa73cc04101a925464a885ae960300bc5804e778116014a2dfc321076601542df80ae835b012c0d64e75825e071c0d34e6f8882398e2a4852c9cc3117425b84b900fd06a60f2812f038606a272fc06706a139662498e5783460a520ebc1d700f538ee0d284c31b0938e611282949c6710bc227427784ee38a605e82449c4f05641214c1d818a09bc12240d98b0a15c2069c0d90022034a60bc4c30af5305602f8063081130461d183c4981f0fac5e74c0b895215c2604c58504fa157a602c2c7061d300e2b1857097ff16042b84bf580ba018417ec147039d0bce179801505f92fbe1ac82fc97db00fc1ac8beb85820bd25ecc52908b92f4e209841c979f0e8c1e34bc987460f225e3c29905192f0602e806103992efe0b382469777087c1234bb984de09225dbc07502252ed629c8e549767161c2b84bb185d611725d7c3cd085512562618494975b10e42504ba9866610425d1c211046d102620984089743017c031840a973714e42a74b958b1215c2283c3b70a0e153a5c8c0c907912e3e21e843b00392e2e1d184109703032c12341cd83fa07325bdc0ab02192dde0b0824296eb06cc2514b738a6615c25b7c1b305292db609b81b896d7018c02e8b6096cf018c0308b5e96c7081c1574b61870e0d32085c05f00ba042a5afc431092d102e1cf840a96b700fc03c4b3786762cdc19f43038b5a182a143c303050e015a5acc43f09412d5e019807896ab12ec1b444ef89de083a5a9c02300ad174e22385d296a30b2c164852c969b0ab42b849dd83ae277259fc21d04852cf6236830e9667007c18f834900aa2cbe75b806a8a0312b425244f98a0213e42b84b2b885e1142594c085003e014a591c395072e13e47154b21896615c258fc0d101b2026c1214b1b85660c0258cc34900d513ee17a82f9096e0d9a12cc25909eb13ec27a8570962b08541444b11857e0c1a586c01b05ed2c2610d828a960b005c0b64b01876602ba57eceb100d12bde2d1805695e700cc02d4aef85660c0a4eec35f00f5276e25781dc8133026406e4999895a15c24bbc5a300b125462d180528c5f0afc17c45e980c2070c09785e88c5b0b14161852c83b300f40ec836100f518ae10982348c47021c01481c90c4518a616c85bb870a0d2a12cc39b0b760e5a128c2510a420962313ce8d060517a60f285e88c470174741432d80ba0cb20e8c04d03a116460278590830302340c0413583e604d2095c36f025504c602e81308c4307b474440578092015a029c04900a50156024805482e301340b8406d80ba01b20d4c061035103fe02f80fe8203017c0804303809e0c0a034c05d00d10cae031832a8603013c1804305809e0c120bac04d02e9037602580dc81bf012c06f432980c60ca2035c05d00d5165631585948bbb18ac2ee45c18c5617022f0c62d0bc1163e316858e8c2b18b430a45fd8bfa188a30ec5fd0c39181e2fe86068bbf189c2ef46018c5218822c9c62f0b25176e31786008b3718bc2ed400f8b36003a2ccc599001d))) (q (q (ReplayFast.packedGroup 6 0xed23cac5650f2a14c403a89d08f2b0b9c19f466383460c947bf8fc1064a068c3318f11023222f2331c8b316be22ba147c4fd0f86068c192828f0cc61e543cf87c1092a1eba3e0c49510de26023cfc1a3064a12543dc898b0eee299a3cac7c3051e1e543d681a310de25fa3cac4fd0f861f74147466383460c94242879f16be218c331896d10de1e6a331c4850f3e0c940d18b5f10c6262433187c108fa1e543e283d51735262619281a316be02ac7ce839f064a3c444c689718b0e0e4421583cd076d218e53087b50eee26123cfc1a30fba218c4b8879f10df03f43f448638fba12244318e150f8d218e1928f9d1c2a266a3eec9890f6e29943bbc0ab126d0a3e27e87c3051e12140d183250eee11ec7ca47779f2214c443188b319f203f443787dd1c490a3e0d183251efe1ddc5af828f10c222bc07e87728eef218c45987771f3b03f4205485d837e006c19f47c390ba1f0c70a81a3064a2abc24a8aac9f370a6c78f89469f231de424a87769f132e8c1484f819f363e4c7a1cf11158539867a1855099f7081c7c44cf9917a226478888b28bcb10bc10985e4918f3e0454047c389fa217467d87c30b060e6a3e1c33f0032005406b82c1059e135c192836b03a639842c181a3118e12043e18fc0918f12044638cf914b533ee2978f0c8f873e745af8f91092a2ae456d87c30826132c0558cfa9f03131c53d4a1b8986132c50d4acf8986132c5674a7d8986132c53e4e078826294a466c3d31f01231e46688c7116622f443f84c708260e247034fa787b627ca7c6c41315111b3605580a90d99217610484fd067e0b04167856510ba14c474bc45d03a6274627a836a90bb13f442e81d3067e0b042b2836b0522146427a485d835e122443481a3064a078c032885d1e3e3ee44e88f8d1f4d27464e88fab1d2e1eb27dccfc1114d3c461cf8ef893a326dc4f189d107a23c4242ec5650b0e21742b84fab92320a6c7d54f8d96be1ea474bc0ab021d39162098e449c9f3a5c62a4bff8a5e2ffa203c39f080d21a62b28b9510bb146414844fd89fa01d47db8113081a0eac0df8013022a035206cc52f01b113f60d18325081a145c28f85271f6e13f442e8f8d1c9e21a426b813b065e068c192830708ee12543318a7c9c9f068c1928fc71f22296a42ec56303460c945ca885d1c9e300c7d38fc9037d3e9e5af8a569c9f158c5ca81a310d325c47de89b690bb068c192885d113221a414c8f7f08f2120c44b889d0996393a27ecfb7027610341d585270a3e145c1ce832f03460c947dc8fcb09fa135c7d38fc7092a3efc4e2829913013e9e0d18b5f1f8612543318ada89fb158c7d381bf026e11741ac84fd0ae13e9e0d183251806161c2c08b5f1f4d3f2e0d183251f963f3624a88a89f970cbc60181a3064a3f04177801d1f9304dc22e835909f93f065af88a29f7f2c544c04fb9881a145c7db88a71f7e3f040d18fb89f83158c7e08e2513853f064e185851f813f1e0df813708ba0d647e2c20703c53f0e18384769f832a5c7c98aac9f7f145c6014fbd85322c527ddcf73143933e63d68aab152e2a9450280ab098e0e2467c4fb992fe0a6458a897e9f6f10347dac52b05213ece70a8a829f6338545564faf96be12545504fad879e28127d5c2a7136d3ea60558ed49f4f2a4c55187a907a202ac1db42ef85de3e960b4845c9f47143411b4fa1898e39427cfc14304753e765af849515913e6e70a8ad49f3302ac11d4f9782ba11727cac4950cc623227c9c3d117353e465af849514ed3e3e16d8e829f1b226c24a88989f1706740f144fd89fa116c0f14f8982ba078a7c3c38908413e161e788789f070f3c1e88a089f030f3c38d4f0181560ef2437cf0110dd3a9e14c8ea69eff22545af88989efb0edc7b3c50f046d3c465cd89e2851f125c2868431051e2182780cbc710c53b9e1e783d111053a8e4688495119d2fd61e883d30dd92bde0468af688c714fc2314bad80ba3c425b8c2d91dfd2da62578f6680db00a40364b3389863c0258cc0231d451b060448b188d7f0224599432986da0ca213ec27d1dcd04c604281308103017c0318b7100c202045b44655843e0a521a6c4ab1759073e32a84a9069a12ac360865d095e195c0a3805d00c2073c32b433986760ce41d182c10791000e23080028d2f103429582948cbf017c03087e88cab0d3432e805d00c2197c361865509620bf435f465f8cba0d3432f806300c211fc3568663886a125a32fc65f0d2e0d0425e806300c2125c21a86628d2f12e425a8b670d81195636184b50ca90d361a6865c8d1f0b741a7434d8cbe018c02e834d0d1d197e03180610cbe12ac25884b70d32125434d465f8cbe1a5c25984ad0d821afc333c06300c2125232fcbf50cce12bc25d865e8ccf194425686669ef70894129466796ce195232fcb670d31197632e865e8ccb0fac2af465d80c6017432e8665069a199a331c47b0d590d361c2834c8cbf197c25b84ad0cc5199625484b10cc719945b386629ef314ac12b4591843e0a42001c0030b213dde16e8e829eeb38cc227843114993dce26384c3143117362e680de9ee304b40f981709edf0e8c2064f6d8a5a18b47b5c44300390ca615a834306513da625684450662128273bc0211ced3d9e0d981dc9ecb131c2bd4f63807e01da7b0c31d069200ac044836f05663c6c3058e8f0bb6) (ReplayFast.packedGroup 6 0x3e06168801c9eff0c9c5994e59886a132c72c4f77870e13827b6c4c109c13d0e26184e09e3f131c2704ee7844a395a521ce1514853b0e70a8a729cc3070c2714e1d9c2a2a425e9c1a3052522e61f788b8975f130c2488afd8a0a15ea562c4bf09c52ac60fe84e294f3051c71949718aca00741158f6c919714a414848c5882615f20e9c1d309123ec245cc0bf079520de1c18e5e8467051c41541d3891220dc19d8e15115608cc2598e15117223140e98292918b0c947cb847f1f2122fe2098a9a917338542428aa2916f0bb41b5450f8a1e1d42456c2930346125a44cc529052920de7b782328ea308e43a8845090630b4c1e4482d814a0432412c3a3078a2f3c3eec2c10f6f010c17b475f81423b52084c0a502111d4616980a1079114460228041079108ce24482331f66122428845738a5e159411285470a5914462428511046638541928e65099611fc53f45118466385453c4507873e2a42119cfb7046612cc19d44cf97363dda119c489046511e616e82db13d908ce7db84790466133c288839f1f6e141c2c38573119e1f1c2158123079a1d7a2b9cfb70a0e3eba288cac30f6e048c3a844cf9f6e08cc1928f8087630f3c2b94233891212147db82330a0e11e47bf83b10b0e10ac1e68b9b099e0e7c28881230fba3e5c7bb80a90eb91f7641f88050ae70b6c1da45118ed23e5c3e244cf90623e5c55d43b18466161c19284cf072210ac1e68b9b118a11fc7de8e648697132c147c53f0af108ce242828f1f6e0c941a583b1073e08cc46584311cca2d7c0d184050ae62bf2119c39f0a7214442188e6104662e6a288c7dd17350ec619283b110623e5c46543b18a7220942188e6117360ec4119c511076608cc74148259f262ac21a5c34b11320e7c29c8f11117210c424b851103463b0a1a5c8ad1f2622da147c4791f6e209414781c105060c9470a882d15960d2c521482d838220b4788834b147d20b655d8e1d149520967db828f104a231444788b7117e0e7c7738bd2904b3e4c4504479890a11e2283c391067511e623c8fb71efe229c24480ab064a141c4238ae115863c7c1cf8f43149e25c456a450781560c944128507072220b45624507975e141c416cf45105a3c4441b4baf958a141e2838587175d3dfe7db828f06752b1655b8f11158d21ee1cf83cf076d11e6242887b099e0a3c23c80ab1f6e2b142c3839108560f342448f771f2e3f027bbceb115752b160558325158a39942658f45064a3f0423e88351e2220aa562c32511963d9c23e8ab51e222b12465cacb1e222aea43dcfbf08f1133e7db833a88f3133c19284791f72228a23cc325091211e47b388ca899f3edc192887b08622d7c0d18f090a72133c14a4afd9d86144243dc325114611e45cd8f671efd133e1088511073e21ea1dcc3d707710d2e16e8e6516be133c7bb834f0696052473a808915f9094e2a3826504a53f2e10682ae9f93152412b4fc787aa27fa7d7c5871f5d3f0e0a38f989f833c244024fbf815639827dec4cb11953ee67328fb91e1211f44414fb989963c2443e4faf976a10aa7d5c14704692cae0a38b2a9f3b051c3eb4f9b807a01fa7cbc1471d7d3e560a3862a904b0c944124f0f859a3c3a412c0ab104a3e54033834f05ba2a7a7cacf45148d3e467b388449eff0f5443e4f67886a132c2484f5b8b123c3428b840c9e3f0b74033834e9dfb3b5449d4ef983ba077c01e80789d8b02ac6544ec384220a52224c2cf08913a8e0a182349cdf0eac2064cf98286114a654cf6707752f4e16e83b4972315941128e6e951b05740ee4a6585823e5a147c28f052527466528cab0aee32a22e1c4770915074e7b781d3151a06bc03a88690b863cec70983c9017e14cc2b285711dfa0e6c5ff83fa90d3384c1e283c7058202e400e45c38786044a0e9c1af1ede2a3470985330aca15c40d1832510d20bac1e283cd1722170c77e81d3176210b424b8cf88b873dbc4348b9113a229942e14b91835e2a3470982eb1d460f12532c56501b23dbc43481af151a384c17583c517a60fea4e8c1af151a384c17583c9078a14cc2b28bff07f602d44e848698a6615942b881a3064a299443485871f5d21a653281af1ede2a3470981a310d22e422e1c5330aca170a5c8c3251f5d29960d78f6f0aca29944378b91079a33e62a98aac94cb3b0c67c8f6f14c92f4e7098bd294cb0f345324ec399f23a8e29985651d2f15642b84cf9835e3dbc5c8ca8d1c260f14160833e94cb2e6c53248699ede2a3443481af172204a45e9c0f107920b0400e822d013d2e461e283c7058204a405a801c951b005419f4a6595862f4c56a49d1803a0b3c74b498985da2e424bfc26104a124662998c02917b005c0df44fd8032005406a428f89fa0a3c42e48b389962ad244ccf11117d198e14c8288851f0a3c27e86628fbb0f4454946638fba198c03a81a3064a125c2868ec48ea31d4429c83d90a9d1f7670a87dc90ff0e04272475f9d861d7a3eec1af0aca2a343ee8a8301b221bc4db8a6f08263c8c78f89188fbb06bc2b283250fba3c4454b886f13c63e6c153486f8a5e3d6a3eec39f0aca0c9406c81250fb9218e0fc82a88fbb3be456a47c38412078a3e0c5410f3f0a6c2bd479585a63c1a331c1a3064a198c3ca8fcd0aca14c42b88325116622641cf8cf90b063a8c3cf8e2b1e751e7e169887f07aa)) (q (ReplayFast.packedGroup 6 0xd745ad4303811242241a28302a1b305fc0d050d79c2a2a6a83ac08d20e9434e868852f0a6a385486950d5a1aa2fe45ea831b033e2c1a86ac31306422f5c0cf8b0aa1a7048c455852f0a66297c05587b0a1a314bc2998f82a19f14c4299862ea19b1e8c054877aa19722ac054874c8e671b9c36780ab0e65421e0179086a193150414f857aa18f10fc25150c584da405a861c27b16c541ee0fc907aa18306bc14a4b0d80262c3285fc08b1d9542f617583c4a1770ccc2074c33809230ca10bc217046d30ce025804f186542e62ae80f49ef30fb41e54ee5806601ea0d5c1ab0582060a59fc043078910ce14f8ee485ab130c249400d8392003400285e30b5a166c036814d08660b54226495d84be2cfa0bac1f302e9255628f8f7891df255414f88ee80070df40014959834a2564193895ca16f021402b45dd805207242ee806ca16b04f40db50b38ae20d6c59150b183e61782857c01f00a942ae29e88f68fd7004485547cf8f9e24dc3f550ad80c2017c65150ab80320bda117c01b003208bc31650a988be04b40b946078c0e16ca853c4af10dd42962b681dca1472bcc0d050a1896a077284fc0c504914276022816ca137415c00e80b30489426605383bc8c4b158c5ff4415882a03fc7388624a12f158425680d8a12b384c1e247bb83462c523c7c7bb0f1d1efe2638ef28f7b0cd420847bba12e1ef470a87bf09021eec2638ef12129425e2449090a12b38543df827b2127161415750919c2a1efa847c25d1c91423612e8b3ea0f710c483d844e9e8301148304e01896a3d021bbc37706e20dfc70042a3811e0a8a2ccc2b50062166278dc37b1e35422e1b78f1aa1130dd415c83008b7f00842df508785660c4c1d982dea10b127426b50839ac209346d15081887e2dd2133c26704a1189e1be812d0c4d41fe19284a0a0fb31042308c4e849f086c14b824ea0f73fd40a181a303b941e6299852d077e091a83bcb7520db06cc44c4b75895e2dd25aac07516a90bbe25d82ee90bb127442e4bb1896e2ec2036c08700d909ae2a3858304d641b2034c08500d1189e23086271e2d41d618f802500a909de82b8276a0e714cc838c3f917b941be01a805aa0db0fc42af506b80860bd21cfc39f014e0eda834cced18aa0394687504f8946386c23b502d853215ea12ac5290a3a09527e3c73307c227ca6bac53920591bbe14c86ee813f3ebc04f48f991f23f1a6b9c2f1209d027e709809f003934e602180d49a6b06fc0f040b782d602da699c9b107aa268a65cc2e9074a0f22659cd73196634ca65acd9b1b5e15dc6d84caf995e35d465c81c71a7132be65781c3039232d2657ccaf038a34d23e9c29b05321f4a145c2990515419e69e8cc50392362a360c02b0d81419609b81bca0c7087c1225029952240a4556506185820072829c09301b9233e46787d0835706ac0c14fa7917e2a4247ccfa707b623e268cc299054d027e05c809e91f323d447c83d1120133d668c8cf4816f387c82b80b6a08f411c82940b7816e091246ac29911a93ef615f90569f673ef47d9505f9b1634f40e18d78919f21940d288cea0bb06dc252505b816e007282cc80107a21ff282bc22104460072827c2e9209d4156402883b079e2072827c0cb209d414e4ab829f11e5381e7038a54a0a30a642be504f9df6091c826c2210039265e4cd84cb132d36866e385771b41412e06582489f0b3e1444850499c26007405c83c69fff01d41b340bd817a09222e5c2990b953f1e7e3891c9a3334640728c609fcf3ffc3a148cd919a3f9a2a5c54b0a59411e14d829911c5411604d809d0a59409629c9024a0870a647d05041870a139242dc38320852136426829f10b529960d9869720822992440c88d07062202821c2d7079e37ca820c4af036601d40ae81e094cb06cc21c84af094a299419b503f9362268c1eb870aa06740cc52d503d94be1d341eb8a08a0770f541f08732a07320441ec86dca06f050c1698452a06b14ac1e250338e920f5c502503185b23cd2817c5831e1540b629f8aa8a0573afc5564e8382863a0a814c3271475409e8098242a03b0b7480e4cd599aa35327f9cff310dd40962a08928a0471204531502185363a0280fc4811259407616d89f0a0370e7c52f4f6b88823daa80cc2e50791405e2c48fcaa02b0fec1e3501382a2057c00e5011854e278a4f7c2dd05b627ba1dcc0a90771403e1168290960b0104582427d84fa147c801500d830e095a805c38708410f4e1e9900981523df2803c413151d40162618ff4a00702fc800c3ef078d3ffe20987409ffb12cc5ff4ffb84d6157a7fcc1471fef08d4286844e9feb10c42494ff3891212f27f8c0a91da93fbe25e85709fdb2d441874feb807603527f3cfe713e53fa67f489fe8c1739ac3054fe987ae1d0a7f3c3dd0e653f967eb8fe3807e044a7f0c4c30f813a8e1088ea29fbf14fc5014fdd898e138a708c3851c213f6e1c38f429fb304bc2ca85f1034d3f5e03d81129fab004c00d82f49cc714c421b8e629fa70b9c22e4fc792760f3c4804fa792260f5447c4f839f8e3e0c7d38a5e9fa33f447e3ca551f8e2a6a7e8cf831f7a297a7e7c0711f713f3621e815308b93f061c3838910e9130621a84c109253efe209889e9f7b0f7c1ed871a9f733ebc1484fb38e860f844ff4faf845608b400e4f93867e0da27c8c53d1241) (ReplayFast.packedGroup 6 0x12d469a40e187b240f2016c2bf193900160168005198900b60968f171ce6167c01488ef18aa00340ce8d8a800b04b478b85eb0c2611842e68dad1d3a17e40fa814302de00b46df8359000a362c0d0808f09be307c772402d825a3c5c2f5861308c22db42f1804f057203840168c5496db04b478b85eb0c26118402e80630d5a33146df847b08fe43ac6e185cd1b5a04ae01f82c106b20bda016ce3719da343c01680930b2500162308f191ce6167c095800511de2db2095c4611e3217ac309812b16db067462a449d893a2db246fcc6711be0c6c18b831318d1319e6378c6706420c746364c679bde0c8c6334c6f98de37c2143c2871b6944961f591158b0610aa264c585222907ee0fd84c909c521fe0fc887ea24712d45b95121a236390a7fdc3ef1ff505f60be8140a23f23642cb511d886e2ec24bfc17b12fd446e25d8f0c9e5b14c4796462189762dca127c24f0c42383a5d9c533176531be6378df6951b12e41038a8c841716241055119872e10aa573d11915ce132c57451198986131c5724e5d80ba01240428e5c801b04b402681c9005201742f1800d0b5a166c2c9818f0146052a7f4c4d9094129562c58ebc87b340ec38d83d913e523364668fe914a933f61e18d04993710941ca4c3b808630ea3b1ccfd0ec6326a88bc1b5028144561389113848614842af4f81885e3b6a517c4ad1e19135625584d48ffb1ff41e88a2f1f0220a23f0cf4f0fc13e062408803098e138420c8f268ffb1ff4517c3cf1021181e01582df0c0e01aa4f7c9ef13f20b6451744f181920f0c7c044e989e213a42b8478d814a02a43c64d05808613f417c4cfd80ca1d8c67e81c91a0939e603281c5196521de5a8830690eb004c00b80d08e7321d416e88768dd3090473c46d38da61ce405380ab0dd11ce639c80a5112d44462e589b08b7f02542df510f834a1302886c4af01b1246625a8918a2172e3c0b38c88a20b00ec03c50f18b0e302a834c5cb11d13ffe87888a09e2b129478a81e09ee312a4257820e9e7b12b479e4e9f803606da741c0f320dd343613980bc956f12bc0d981e0916722cc55b47c3896a056c3e14c0b8ac2302a268c4d1210133fe82b8246992f0bb41e44c958976078a3d0c019002a033a3bcc7a1014e02a43bc47a18f42029444d4c938ada0aba648cd0d19d603946294c8fa0d2323c66d80eb185d323e07480e71855082e10582ae98df237c18f8c6e991b405c2454c8b887e10e424542538b0a43941294c8989721172643c5891d7932160f182d31d05320e25781b309493206199850082cb0594066824698ff0074709901898ef15b403b836895df15945b9470189763ffa377c6ef05360a7c38044f389e6083a2f0c025063e3222273c46d0619131627584e683530184024802300ae167c2d38e9f0bf606a457784c50bc1307e0e0820095df079463b45b7872e16dc1cd48f186a60e5a477c3191911177e0968023191205342ef85a68b9b0dbc1888aee89ab10e422e42cb88da388c59e84d509160b2c255845c82eb0afc59e4171849a05c209ac37303ee3a4a041c24d0b9a05d2000d105010600046488135191e0c7c6464083800232440418371192923b630e838a810700046488c7f11e223bc64288ed183e3204645805f03e6020a63fc08d220923c622f8135061a323a09acc7f000232441b788ef190a23b460f8c811916023409a4001a20a322c63f800119fe324c23a8c96800323bc642824d11e2173c73388ef190a09340008f710116320c0ca8c86a21313cc1cd5107827a06fa478cc7f11e23202882c8ed183d33fe64a85771915327616483c8991b2c446464c9986da0ad4195461189be0802235c46b08c218447338f189913023402b44db893a136a63bc1c30401000e04781f50632000a477c191191123b60cf8c8888d71184159837d0609119e235846691bf237c63583191be5237e188831518ed1f8e1218e49008203423eac21b027d086625a820904311f4e3e988ed053e254a3e9c29b053223723e4c8ef05360a6446f47658fa61f5414f87e28ec71d8c0e381c319391d8e64c81c519fd1b664dc8791015621ca364c6c90db21d9405487628db3029405387c88d931b6c36480ab0db143be396888981522222609d0ef1825433e01d80d697df00fc298853317dd3ace02180d68f3b3acc1c64775807e433a378c00b06011b4e369879d01521dd2377c6ef0de1440e16c8e5e9d9f050c5b448d58536235267dc01300360be2622c4351d9d30f625c8cfa984b06947fa4c2381ca3392610cc23187a30840e18c24987b07140e38c3c98770f0c17c4c23984630ec0e48c44a203056405e4bff896a2ffa7aac2eb1eaa2ec287fc3a9082143f60d9822d05293e9625c82f11f4943ee0d990f980f2078287bc43d02aa2ec287ac15d176108660ac81dc814708640518236a1e714c428a85130a5e122c0c684769d6f3adc09850eda1da2272371c31917091b2e37186f301561b2a878c8a9071221e2877c319180d43b616e888ea1d302340458bca81b7024c06d50d38a1a08d27e3c5e70c3d3c0e8698fc7076643a405490ed0a621d14781844ca1db14bc3a650eb86aa0e5a874c52f0a6a22ac29a83d90dcd3f1e869852f0a663f1c52f50e7836638e2872c18d055d438e0fa81e717a1438609690df83ce05ca86ec19715fd436e20b8398a113)))) (q (q (ReplayFast.packedGroup 6 0x1c0243fc87f19292a060d2912a945b244c48b8f6d122127de56f8f4f15b11de65408f4f14f51cf653d8a2d16e227da36ac6d50ef21cf282ac4d31b95322610484b51911406670681a09ea320847a8897a82d705840b54c8983ba078c70690a2887b2ec421e8f5482cb3bec8858c890a5205927a4c30b05920f1264bc52b192d30862b28c209ae7032c5db416b9ae605aa653c56122691f8e2c290c289e3017c65343bf874a4062129c3bf09e101a61328252803f007c03441e5843a1f8a0d4c1e5035139e60fc8e788b7f03ac2df4953895e43ea2ccc0630b310f461e89054816f02dc06343db9e9231521e8d05907a20f6c40a47d784da254c3eb498f80862c7a09dc26d1dd203348ae82070276263a5d9c4b51765416e16d82d9144540f616c8a2ca06f00ec01a903d0341263e10390ab04da056482580cd131e01e481e41e1837e078209dc1590b7204ec4c74ad38a5608f482d498f82b2016c0d042fb80860bea393c2db05b21c9a4b1ced711f101c616d82d912c5011e038804692e740dc60e493992e6246a41cc83915a624e4771898e9a0305440af82411a0145e605d9026a2ef057c0218248a2eb14ac82dd019192d404e8af90130491325e110915f192e415a7c6c27320ae3e321d3c26d0a560e9c7c8c3a5204d14f62a985510a7a3e441ef86f48e1f05e43874f8da136005c81349739502206c771897282d7032c89483c902d645d2387c1af02811be637c829b0e1d2e5668480e918952a2e7c68a928f8701bc3e14a7583a6103a4dac96d122a29d440b8f51136926de5458413152912c6258853117292536063815f02a22532063c2430492031c82b494da0b6415c12247ef8fde253477189b6a2b308848ac517582ae384a70fc0cb19722e041e383a71c3d34360b08d0ca2e70ba4110915e92a7058484f47f38fe627547718952a2e3034c000516f834a0ed4285849293273b8c4c9516d87c20f5439b516ba08a03428b4c3a702a5459e1128e5882a7058c0a9801ca26f12e489b443d887610f48af5165875610428b1c0350791457e066915ea2c3149c2208b3f05ee0f1259fcb3f078d457e05d801c9cbf0e1c72f515d843e09b4713515b853e3912402ca1f1dc620124d3cd0712c2269c75c8900a25f269c77a890093ff27f420989fea19b032c86683c6a15709b4774507b9a0e28224a5ce1514112396261907a91ab23544a588e49b5723dc6d1894b91aa0a7c4a5413d827a06f2610d1230a6644ba3b1c76301d230823ebc0c50fad341e85585509a03384c1e34c9f993e34040e38d06998336ac65eccc1068a0d0c65e4cc19b520d246604dab998636f41a38daa904b20945c5487f90fe3cea441d15b110542b6293852b2159456e0a38804a2b321d4123515789663af28aac2dd0e2d218e0a188631929453651089f113f645345074f979f2e1ffa8a9c0bd07e945460d28492a29f12ec06c514d870e37ca827c43f209d452e0788ee8a29314d470b41e1897601d40f0507ba0f6138a8a3c3271cc921f67c1854e90073bfc4018f3510f94516297848aa28706cc44c8c8293f727ec80e8a16a283174c296513f85ba268289ec4af0ae144ee17283c4a0b7031c82d513985660b7a313c2b30c4d44de0b381e2a26b12b452a51339b6e35842308dcaa24f449c12251318b122dca881d103048d44a606591289703032c8938b80a25f302c721512da24e091a895c4cb1fe944a65c091038a560f22841c4b916e53f8e06583ca992b01d464a4e49a106343a60ec0cb17730f242958244959710bc16d844c920b15142af4837836a0a52418c0431fc51f5e60e8bb90446404c13c8ee9183a14ac80c812122520fbc1f687d7120a2b2c525883f142e1f144188836920b3074295901904f23ba4090912907da0fbc3d88829141228ec8818a9a8faf09e47748c1d0a564064090912907da3924895853d1f22248c47b89050fae1e0c881c383220544ae72a9129818a3074893c52b078d170e0c385c2a16b42d42524ffb8a8e3fea890cb57221b165c73f4fbf9f7e22826c4cd891986023c65b4d89810e02246c44cad838632b2699cd33138d329e02e8063194d3a4670983c886fb0acc027837d1d210eae1d583a9003939764ce8d1913c9308e1fd8824948b308c6254a2b81ca39724f5c9eb14560b6c522510186861242400c1d317150f461ea83d110011bae7d088448dab1de436a80ab0dd543fe2c582ae800b372c69e8dc31b6e00146b050f5902a1ff440d50cd8a560e941d39013170142de7d9874d14120f7454d50af86ce3d8c1b150ad90ee11da853d0bd0a4e2ec27b6c53f11891d4e72587529d5310e487a4cdd87123db22fbc06d0bee3a523bfc0fd1d511cfe61680e919b90af6022845b0c5d056e39f82bc829f053c0ad801c8e7f0a6414f877e821303f408446ed8dda433405380a511391bb639f86d701561bb2425c29b0532212a584c297161141761c183cf08413b6610a8ed895a30b6c780434b95a20d2c56a503d831a04ec0ed4171825a00340b845198a421464292852b220d3ce623d8aca964314cc5904f17816a030c00e4a2f945e44820b8c1f302e137c619790fe85470dcc1514def86ea3ce248cc589123136d62b0910c993b09cc8804c6f8ac2429a636c085215d31a600f90b698cf039c8294c1f822244125b6c05d215923be254905c87b3) (q (ReplayFast.packedGroup 6 0x122a4f9c1ed04da424c0f288fd82c2122a390c7211c661c7a1beccc113d103a66b080e91a05034617982f9058212b400c844501a212920f2c1ed023609b413781e50486238412481a10a422c7c239846f007607cc649904e83e712bc7e241e582361204137843f0ac2079423d826d02be05440ac837d03e641ea1bec43f05e60be41608501003203460db80d120c507ce0f9811b09020fe413781ed04da237c46c846d049b324c5ac41f39e5e09ba0f6c26d023609bc1068207032a42348ac89110486238412484d50a5206dc58f801500763bdc79c817f091613241fa8ca7084a353c5b682870ffe27a46608499193e27cc1be81ed03e6093447d8f8111f93ce6106848107f241ec46f8f2f8736329c1cb4ef791b22cf42534eef91b20a1a75dc2f320c21402663ccc71d1734fc0e38d7a9d0b06548494d7793fe3f7c2be4a519c122944542885b15ad35be6ad83191abd35462579085066243e26a7c4d9094532ee2e984a2987f30fc6a883191a9d325e02182f884df09b41378c970b120aba64bc20d04dd310e7c18e4e86fb34c465881c71aa507d66218d6f063235c20f9cda5197636746258d9b010a11841be41ed83da07d40f98d84949f0c34168472395060b5c527426f854208c41378c9684bb1c8c39d8e850eb1079612e81e499731f1c4cd8ebb1585325e70a8e8a86d70dac19d4c3b803200540684c25896e0b9c5ec426f9c2a09ba10ec21d1f91283640e8f09107d21de23888768dff1c1c3708ee30dfd079629a81e491ff23fc50643dd84de000c13683dc8c1b185c30483110c191526743805b019a09221eec3dd0332116671b824887bb0f741c08f43155d0f761ee858b03123af4612845918aa370c24583190a9236da612c3dd0b16062475e87d70276309414388d918760d9425e847b061930ee1d38e7b0791309622b8a9b09790a1e1438ef71e7e314a54dc3c30cab0b9486143dd8fae195454d83dd0e992e3e6e38dbd091e35da567c3a7078a0f1c17280bb1533325c813495f92be314c18b8c4e92bf0c6c7a3465584da1f5c1fd8c0908be1f5c2a48db70caa31545798199032606746628d3d1ac2362c3d6c12d001a437a32ac319062a370c6d6839305ca0e9c64b9179078d15263eb813b17be236423684711b7e372c2478d790a6a15241d3852d043e04f2001c7d704e2161400183cd171e157a001c65500061eb246bcf73140d1eb624088d70b22281c7b988f72192256a32ac2710fae0fac5ef87ac8007161413886550992157c5ef854509a606646e58187032a315465c895f1ac2362c0018a1b9c4636da32ac6550902134c13884810b0a0abc186848104e206540ce824907863bbc7c38ace9303401c54c46558fae1204243813b154e2a8441384cb1fea068c0d286551301282e29482d08a9314a4220844307b7457c122426f84de0f6c2c58549079a038426482710abe151426981991416286c6898c5901d21c6a505c8e714163162473c4c309962a9a2a4c8e7141209b447383f9184a30220f2d08f03ca15248224c2588f63cbc52f497b987636b2473c48112f63ce47b98271090e239c2c88a0112b630943ff497b9e72120424388d70b223d54784892312f62a7414f8eac9eab16444b482710902239c52c910f1021205e4b681a5102d3ce65038a5d090e3c2455043db84da3ce41ed8a091e720f6c1fa88cd0736370c1c48a9a87b723341fa85850abe444c2908545048a134c1ed8f731b953ce655788cd07ea16142af91130a42151412284d307b6286c6e54f2f9e122a8a137c12704dd2ec60d2881c84df09bc5d88f2f14123d545398f091e713d5655783f31f060e241cd8dc29e830e0c5284f2f84de0fcc7c18c0894170c8418d8db11c4636ea4afccb91b860e4c1ad80d891ff257c47f915b14153bde797831118993a2e54b88a698132b9c82a4a97938630243a44a5b94b63eb454b4c09955a2ec65d88c08997336b40cc830d1877315418a8db6981309bc6048521048a13242c281951d152ec62c2826f01e23cc23a4c9c30e922ab41e682710b0a157c8198b8f8a361eb23a4c9c30e922ab254fc04318760064068445988b2115c4c7d03504851d265558a050e923e1c54b41679e42059c488c98f0491239e10390ab22ba056481b8b1e917b0b6c1dac3b50a1611323a4c58504e21d242648bdf0abe14842a2824509a6372c3d683db1f751eb613885850abe1484122851f09920f1405d8ebd08b604ec0a8901305ca12f21edc04101a200641858db7090e066417c83da8e930fac52d84870f5a28143a488bd153d235e138908d043a151c80648bd85b64262380cf5505d612dc65c8f93007a3a4487b807687b3325477b8f3b0e0204dc02282c11e823ee445e428b80f20f62061c8e70f02235c48880fd051502d67aa8bb1016a030c5c742ef85de059c7908243018243ea7ecc3f31ac13f4e226850b077533fe7aa82eb21ee05a474842ef82ce12ec12382ef0a523f4a177c167048e33fc29482ee87430b6489f41f1874207c25b3c2732216149471341f196ce39945af81f11fb1442e29a84b51dd205641048f57018201e40f14bbf85d62f220b2c16702ca2efc65c82f120ad43ee1739056a187325c12250a3834610ca4b9c97320951e36085864c8e130ba482b46cd8d9a1e343845059819202e45c75015814240527b6cf3b20c2) (ReplayFast.packedGroup 6 0x411c6d1473b917a3afc39d4459838e11624b2c4530fa524d624483fa9213259c7258a3e91fb38cc3e4425d84ba3182470c19911bd0e864d2899f0742114241ecc61062a376a406cdf10039201e75f84531eea38cc16e8a7a8faf3afc1ed47c78ffa20d23e2c1b71a9d0e7e660879714620e7c51f475d877a297a3a9ccc114751d2670a872a8e630cc428044a7888a129a395cfa71b911c9653b8eb115711c1e5168a6d1c8a298a37fc84915d2267477189488daf1b5c3a987068dc3076c0f184af220d195650c8fa11439177e4b28909148e3b8c4064549948a34221b5c36b1079132649a898d158e38ec419436b86d6250222cc2d905b6201a1eec2d905b6289a1b5c99315bd06ae2b185690ac2060c0d5836a87b71f1455d89950efe250a161ccb9128d09c63e3894684db0f7466c40f581ea0ff4569824684bb378c18f8dd2843b087409dc13b062a0c7c6ec421d9ba2316c18c8dce83b340e440e83d70dc1031e74384588007076413680c7000609240908e8683b338dc063c003024a000c10e8585024209c406383f50196307482582450a4a3af40ec8112843b031c001812507e61f5c1fd40c7818e09c42c28eab0991075e0658654818f075c001826d0a92087422d82e7018d08762a48003024209b409290b70efa075c8bb82d307b6122c10e8acf129a18bc16182c50582177c0a181590e4a097416282c30032006c29a8f691d76119c10f8e9e84bb385472186ff04b91c961ed800303ae0b4c1368121024a42dc2a4848b043a45dc567862f129a0b0c16282c10bbe061c64780a1082238540928e4912662474766893a8bbf1df412185210492238483d894d00362b3c24581110e4a12ec25681b91c2a177c657818d08ee392425f88e3128e45bc48e47258a6a2d347e290b51d3e385465785df941a211a2a4c00304da075c27b845708b611ec0eb80031c3e04848468fd5024a42dc3be8535169a436227bd0cd05e50abe6248d97063236520ebc4f7000609b405b843b03ae15b40b0845c83af000c7f181251f061df427b872509ee000c1368f21016e005400d8fe30a9204947c1844b0e56058426a8bd9055e06e40eb818d18aa370c69e8d79198a35840e385de8e57000c13685491fc604946214725896e3af22a4c003024a13dc13683db072612dc0b08bd888df341c23744f7800604940018fe3024203841ed848b04da087483d839b1c9d11be1c9914c887b28844f88387141d0f6e001812107b6122423743db887a000c1ed858904e2157c241851b0a423ff412280cb05e50f6e21e85890006121427b80cb17020f6c1e344f78006121421e858902420384179877d22ad10f621e8003024211bc1388c1d024a0fd2237c003024a0fea21ec58904da000c60e8121024a23343be898f1d79000e136800287b7148c1d2804516420bda1d3cf1902e6079c6cc424d8e4a1c5c1c3871c83cb14ac1d2915f048d04ee62e831118bd000e0f287d70a9214d400181ed027508fe229875c8277000c2b081e50fae14d409d9177087a322c27b823f1df6423412188e1049214ac290822122e64184245824d216a15b4649907b0ac20634859842b216e39245cd893b1f0e2522126c4af040e2d6423781a0847f079409d843d09ee0e9c1e3813b22ee0794001843d02c205441ed82c1074e122c0ca85610a6a08fc233824c89ef1f5c1fd83c30b163cc221ec13b03ca3a1412483c309910f76191831919ad055e3988755070a1caa09dc1e50276055c121852b078a1f5c08f83fa82af04ec0f2816111fa122c1d383c503ca1f5c29a83fb084a2ee411f8a968277000c2b081e50902425c742824311c20924264852b0a52088406683eb07260f6c8498db501b2075c0db830d05a20a1c19a87ff13fe331a001c1e50276000c2c58157048609242928221019a29541ed83dd05ca45cc7e584bc87bb000c0ab82430a4a295464f81a109ee135c001813b02ae07941248243193e068456183dd11b2149452a84f71cf614ac1e283eb0a52148423b848b087a0a1c46b89e91b6233241a48dc687bb2b0c64f81570342000c0f282430a4a295427b813b0492033473d852b078a0fac1e6822107b623840de85290fae0a8416882cb07ba154c3a443dd86ca2e3c65e83dd13d12b0e0ab800303ca090c295842507891f1e3e3899b0efe2b0a64fc0030b164392643cd6f18812a6e70a874c946b03946854157a18a079451a804502ae04ec0f28003146a011454d8151159e0f6c25e82c10306295210ec17b04392a6e1e182450a4a415c54d8a5505d212f251ac1e5146a0e9c1e24a3583ca000c0b083eb084a28d45dc823f0a6a122c54bca97050e41ea51ac16111fb122c0c3821c8007000c121852511fa321c2c4898f89ee0aba47ec1e50006090c1108249019a04ec47083db037a14943eb853511fa0f0c8b982e5099212f403f90b71c2a20a45a68cae91fb000c51a898f03c9000e8628c9f000623f264fce15146a241450481e50fae28d448290b707bb38541ee4a9791b2060c43b415782ae0ba41ed413b83ca1f5c09d4a3583ca1f5c1fd80038a9a07941508003152d0f6e82b83da8e630e0c1c48730920b161448249f393020e2451a43dd85420f7454b41e584da079422c819903c909be1988f8c83cb09bc29a81e503db162460541e583da046c136826f03ca27cc488909309aa))) (q (q (ReplayFast.packedGroup 6 0xf7446b86551bce375c218910113d1116646a87d307bb113c2188453117a40f209fc223090e0ce41798071000602ec29a82490486030429585250422148403f813d09120e4c383848109a60a5c392813f06d613241c48d451bc633346c081c70ff904fe1c9845907ba1c8c87a873d127204fc66e896e8e4b134c46b87ff1a9636140e38cd28e4711641e783dd90720f743918ccb1dfe37447838345149911666a38ccf1b0611646e947078446090c2448525090e01c429a85591fdd1b5e46c8410852f0a5c46a45058902088a038c0bb00e20ede47c83a98ac2092412180c10a56148429486d680e302ec3838223076e1204038848706720bcc222830d0e4a0ea40a1822309120e4c240848706720bcc001848f11c21412392c4450036088c1db84890902444c2b687c48e4718a41ee8eff14810ede05d83b70e0f1cec0a8815f21350ede1118071090e0ce417980030a6a111439183b709020c3438383a9866a0ea4168470782860e4c24787d70a0b27fc47d8f231349123e2278505091d0ede03880150446121c29a83390e4602ec1e682490486028429587bd076e120454e8fa10e490ede2438481076e11344f78fa10e0e3b6c4f540718672088c243800311aa1f4c24080708e77092412180b301824132391c581181514e670a8ae713be1f044a243d1932a250c570821b0e750b0e19a916484470f440af816102a2050c00183390176269c29c904704461c8c16187979be2426a161c2c307b63e3c539891d14d2456c4ba472387a2054411181bd0a72000c823833902c2269c17987971f06374c3918d828447088c1e8815f02a202ec40b826f100a23ba40bc5390006411c19c822307a2057c0a880bb100a205a29cc539067221f240bc16105e611fc2b08003134e054429a88ef180a13d43ebc1990439088e00183d102c2269c19c815f02a2050c05d8e15208e244437f81bd102e088c12280b3101a1f5c1614223a08e0844111898d02cd205e17983931c1237446c087238e4624244b188169223000c70a904707a205844d38339017623e417983930f2e29446e8890192122a8a47cc15f02a209bc2808805888a426a280c1b70a010f463cb8243044214a429082110a4a14ac05d8249018202cc05080030672201424289a71202411c4b081bd02ce244440682c30e763ccc1e888f9079e3b8c4c8491185e601fc4b18d431996374c4888d7e92c70b5c16d8a4a92c3000c82389a7018202cc47786d70f7a41841ed89091f06374a484c2d905b628c2480c53912c6153a402c7970486088429485210422149429580bb049203040598339000614d470a904712121c6c37f81bd100a2594612909a900b240440289609213000c82389a712121bfc0de816712ca263640682c31e120f6a4b2c39300fe38246a28de3199a3604488c1c707a1242600189a7208e1b5c3de82f3072601fc1ed8a511a8a378c6668dd107a2072427289ee90eb3b8c57047bd88220cd47c6479786720fca39dc995027e20fa0b3c16710391c86704843c8e371354255906121691b5e29a826f095a42d219cc0030176031484f824502a214ac11186d72002411c80983bf06723e6c7d38d2d19ee334408287b086730efc3de833908211b5e05d80c5176a449a2bece4d0f9114f6812857a89372e546d1448f8afa113c21789b6876f142c21783b70e0d112629e90468177031c05d437d91ae3692068c6fd1f421bea05dc59101a2263c05d82450a420df41cfc5830abd02ee06880bb00060e7c24381611222121423d84d51c2a134c8238ae701c237aa1cfc0bb1876000c0688c9706fa1204185839f1b460a9c81f439f8dde23544bd83d722210df600180bb01a2038470a898c841f37846c1848f1bd5059e541813f12e9034605d8003131e14d41e680d11c4e056477481670a5614942908b1f1222028400a803b084a109c3708571229210347b8833f1c2a083c240830b06fa0a5c10e420f873e1b5a068c3cd0176000c4c78425084e083c124814302a205840af807707f21204244830d09b2112416980d1093625942a4873b0e89112624484810a6a09240b08143000611243a982870937235446b871b148a346a224c28711aa27a43908a45192232841a48d14847f3854823420f817608fc2438a9f10ea000c4c78427090205fc24384251cf606ac29a849b1eae1d4c1b2820f089206840af855522d5126e4c78427090214d42128e7b035615c42448003090e0c34143887502fe39ec0d58535041e12f40d0815f0aaa45ac24d837c8ea715844cc42978fa601c63e4842f089a2dc416d807112060a5c4d4423f87f202ee001898f0a6a02ec71381591dd214ac2928521044203348af823f078a44ec7de82f7134e2d6c3708b230ea61bbc5064753941a411c252c53907c2153a17bc583222508fe05d8ee90142389c292852b131e0fac1e18425084e10348a48ebd183e12bc70a833b198224243cb40bb847e449c11f898f000614d405d80cd13260f143a9899f05ee209458682c50582060c0db84a51fe6385482390291b3d129687884a5141f15b488c4a0d92be27c66f18c610632376a4cfd17316ed264e2958f908ea70b9454c423f931e000c1e683eb0ea609245dc814302c20b4c2a990470a9208fa3a9c98f07d6000c1e184251cf638548238e15134e087446c83650ea5263e0018128931b) (ReplayFast.packedGroup 6 0x6fa03fc0bb00e2056484f8e270442000c0af807f091204f407e879704de0a2c26982c301660df40018ee901660bdc07680b314b60e6c186813b04923c1c54542f781da0e6c18689f085970b6c0a542c380e2389c03f80fd0a4a15648a4428b890201fa137c0bb02be01c407e84bb1c4e01fc244852904de12047f4424998c6377418c8de482971f4c77f87c881fb02ec038815900fe04f4713822102be03f40a591130ada06fc87c414b8176452c038413d87e20bda07ec0bb02be01c40ac84af21f2389c294909f00fe3e342408e0d0912000c1798393016603f426c84a1066a0b1c09e8b571f1504f646f89ff1a9237746ea8ded0c4e35aa07ec4af1c4e14942ac8ebc81671f4c88888d515961f2203fc0bb00e2056484f85350166389c292807f1eae057c7c68df1027a000c70a83db208e3ba405089a7029609c46d280fd0447130c54240fd85b603f20a5ce15018b411c062413d800602ec0388159213e3ba4050807f02be3e344d380c11ed2031625f853c80ff02cc03880bb16ce01c477480a10176056484f800305e6269c060807f1c2a24042458e2704421484292852b1dd205640af80e30a6a08c422f813d018a350a09ed1050dc103160e08079037e332c6bf8029025e052c2ec859b1ce6168474c8b291ace062c62d407f800602ec0388159213e3ba4713815f095e3e3424580c5095e02844d380c105e614a4295807f16b20b1c0ce83970439031688281e280ff0bcc6a8807e816701c477480a10176056484f8e270442000c0af80b30f2e269c06280030181031670a80c387e63e0c7d38de881831f4c88883391e6502ce05d807102b2427c71382211dd2000c0af80b31c2a0a2c82382f3134e0e4c4808dd101e22942059c07102b212bc05982090432078c23f8b57203102ce03884af1c4e1494001858d1d7901fe16582d080e302cc2448485016601c400180bb0a6a01fc7ab8391076e12cc2b181831c2a2cdc8238e7f0bd901fe00180bb02be01c406180c5134e0bcc03f82491c2a030482389091996088c4848be90a6a090c6a1852b0422148409e81671afe071c7848846849301c405981518a6a43c2062c47f0165030670a904707a102ce05d815f016603040b08c251f19030605d807101660edc0618003018203141f882f70286054449187f31ea227da0a8c8fd027f3afc229844f0caa0b6c2178a7a818b000c06240c18902000c05d80b301823854038904707a2030c70a9047134e04fc0a1902a827f092412180a1042211640b340c182be09bc21f83a902a21402059c0bb0006057c29a807f0182121c0b08249048602cc29585250a4214a4110871b1c2a06f4823847b09a62b9c6698d851a96071c72940c1817601c406083f10b064462060c00301821f4c09f8e1507a104fe00189a70176057c0608071018604fc0a882c307ba0eec5cd83da827f02ec03880c302be03041248243014204fc1ea83dd92da1e6c530877f12290f5626783bb87aa2a8a111c143100d031670a8ae7208e394429c40c18182031405d815f00e2030c17982230b060bdc2af81430a3e14741868f8d05a20c94229844f13de10bc501862913d50ce682383d52221088e24580c1817601c406180030182120470a9047134e242467c8249048602841088fd302cd031605d80710186000c1f880c50182122a062c9a71c2a24247838aac81870fb406240c181760304062848102be000c4d3822302a2030c161c2c31f1904fe29587bc8187050c09f844f0a1a030c1ea901d08a5088e00180c10902269c05d80c502be092412180a10a5608443de822301860f5480e80fd8a0e0eea061c0030186000c69989691dae2c2453480fd0f45088e17989a71736411c4848dd2818b031489340c1800602ec03883f1134e0fb41e680c1028604fe5cd890908a5030600180bb00e20fc44d383ed079a09240508b9b12121d72038c2230912000c1118071090e12041ee87d30e0e0ce4111848700e20f741b580030fa602ec0af813f01821204269848f02a241943cb84c9071226d41e78deb0836104c459448f8a6a092412180a1016614ac29285210442203409e84c9071213844da887b11650f7603882230176057c001813f0902134c1ee88d511ae123c0a18504891f2fdc29a824904861ffc6a580b30a561484110880d027a23fc7308d8487bb02ec0af83390006088c09f807109020f740a18151091d0f761248243014202cc1088221101a0f7422cc2db1fa5057e0af8e9a8183088c03880030902121c22c87d301821c1e5088ead14250306111848700e211641b580bb027e120426983cd018205440af90650f2e1c1a060c223090e01c422c836b017604fc24084d3079a14d412482430166030429585250a420884406813d0e0f13241c48a8b0835116605d8223000604fc2408459028605440af848f8f2e123a2efc9ff11ae37b2247ce330f92123a22cc22300e2000c05d8339027e12041e682490486028405980c10422088440683dd117a3ac44fe43dd9272030c3f78fe10ef104fe111848700e20ce400182f3027e050c83283dd091212041c984d3052e11641b584c9136a177c42d838711ae379a22cc4590a0b3afc32a4459889e38cc2188acd0e7a417452643dd8446122411183cd00e204fc0a184870672000c22c850507ba0dac7d08a9c87bb134c22c839305e6)) (q (ReplayFast.packedGroup 6 0x27c2068c27107b63c240b340c786420c4c62e40c185e6031c4d340bd82b6444405e80c0818f031c1fc80e11ba5031e48080c722da2e6a063c72705b20f8476b80c68197292c571883f1c222762063c5531219030e2a78a3a817b029c37740bb8222078a038c0bb023201c205dc59100e2253405d80fd000601c429a848908fe12144d380c3018e032c70a80d105a60b0415f82c3030613d405e814b132e3bfc4228ae51dc6251205ec199017a100a068c0bb027a12cc038801b018e000c07e80cb037a385406184850912269c23f8535183a0b0c09f815905b62fa427a8363058e373c10e80d108c2064c6b341599506132c53f413f9bae361416d813e827b01c405d80c7000603f40658e150186121424489a708fe14d409e82c1057e0bcc0c1904b09ea06640a5897315ba132c570414b9bbe379c18c8c64827b385460e82c312123bfc068cf0715c9032e00a8019003612a40db8cba818f11fc13b40c38006122411f40bb817601c400d80fd1ed2031c74f80c300060344173813d01fa02ec7b4807101a2030c0eb82d30196369446b813b08a622f40a183ba827f2a0c5d8897481a301c405d801b01fa3da40638e9f0186000c0b5848701a204f61b584c9027a0e2427084c313aa27dc49f40d18196366c06882c900e2057c07e80c301763da460e80cb082204fc16d85de827f0b1409dca7d118d03460388c1d0196030c09d8297048638a40cc818707ea2334068413b81fa030c05d8f6901960cbc1cd80fd00e2177c60e821d033202f41fa82ee8197030c0018e15208e121c06582d30295032e00180711c2a411c46a84870fa6030c60e82cb2221031e0ac81e0818702ec23d8071000603f47b48e150902269c82380c302be0afc5aa8c1d1f060fcc74f82c3041e374c16d8a828187000c03880fd01763da470a8481208e269c2c685350186075c16081831d7a385c1ad8e9f0dfe3e0c1f9820f1bc60e2456a40c38902110400a801b183a031c16883ab0185031e240832f018502ee03880bb057e307418682bf000612041c98f8307e6269c70a904714a2378a05dc0c7030604ec07e80710a6a0bdc0b5848701760bcc27b80cb0ab23ba47f740bb827601c407e82f702d6121c1c980c70006307414b8e27048602ec0a1819911be235409f42978a56282a05dc07101fa04ec17b816b0ab2307424383930006006c29a81bd097a300c14b80bb0752087205dc39311ae0b3c6f38dd71b0a02ec09e8479068625643fd416b80063854823848b15ce05ac68683fd1fa237aa17bc48108820bdc23d82f30672061c82542cf91aa0f52063c39301fa0b3c24080710582307409d8003076e327406388cd07ea237c46a88d71bd50ede1c980fd059e1204243807105823074192813b0036000c0de83b707a20f5410e8199017a0bba1eac8d7017604f47328dd705ba27b21e8c071183a000c3b288d511be06740cc8ee5077632ba1dbc2cf090e04ec25e85350ab2300c19d413f827e04f2167c2c1059e01c407e813b00063854823839305ee2b9c6ef8de71bae0c4421e413b803603f4222813b06fb128425384af036d0ce617b847709ee148471483fa82770ce424082c102c20cd4038837d0276066405e80c682770e4c0388c1d0006237c46a83b70776050c09d43bb817a23321dbc8df13fe37a21bec2c100e230741be83a980e206648a9437d8582058419c8393090201c460e833500060a5c10e8d76867301c4160816101fa122c160844505ef0e4c60e800308f6269c17b85c308ee02f40c983fd11bd0bde290824307e60ce207ec07101fa253213bc159193a322207ec0fd04ee0a2e240830c84ef01c407e82bf183a0b240af80031c2a411c20880c282c3058426a415f858e253207ec0fd02be060c14584b304ed0b0e4ca894310ea20fa145c15f01fa01c414582c30902134a162ce070afd0b0e24382c322ee075c17c801b00320b1428081591eda442464a42c396aa25342228e9f0e610a2e00180fd0a6a16343a984d682bf03f40af848900e203f40af8535051638a429284c4851701c400180fd129a38541608c1d208e057c25983fd1fa22fcc13bc4eb1d79057e038894d0662135a07ec2f709120bdc24382c300e203f40af8e290a5614a480182f305a209da07ec2f7090e0b0c03880fd1c4e05641be904b05e503f617b848700e203f48bb82f301963f5a07ec2f7090e1204063839300060b0c25f8071183a0df4145824311be050c46a8afd01f90df6295852906f90ce6001839309ee0ce21bec2d112990bde038811500e20fec17b837c8743111447742f78006433424282f305ee269a068ce49093603421bec00300e20fec8668fd1072636ac0638003047e27c2161c2c30912120426c42c380e20b0c05e894d0582000c1be839506710df6038894d058230741f9433991c2269a161c071129a0b0c1608c1d000623346d582f785de13b41c942ef818e237a161c071129a0b04145cc1d07e909be834829f0b96253a124c8e7154a131c555422184420c5c1918c72844331ec18d8dfa80e31644038413b817604ec09eca11142a23ec7a789a48277114c71982dd13d503f61d0844f142228547a788fa817727d44fc89a11e9e23d2059c33505a101fe179846e80e302ec0af80711c4e14a403f848508f612e47908f8d05823fa40af815905de12e487c8e270442) (ReplayFast.packedGroup 6 0x596064811282c3089c0be415f9b9236dc6e18c55063227fa0adc1b31e29056675b8b2882a3254c01f8ab6829712fc1a64141936e131c4c0413f8ac2450209ec0f51b5903f61c98dc280e32efc380401f87d63c2a006c01f00e200340c3825081eb24044fd40c782ee1f12059c0b30039019e40e8a3100ce1e8a061c95300762ada060c157049902ce1d580b2801b257400640bd82de10bc232407f898e2ac200fc25f001b00342428003003e1644006807104ea411c13986ef08fe269c1f0857c803f0a9c2c8800d00e209d40018e1511e6255c10d801f018e086200fc07f001a0544001807104ea164400f407f80fe000c03882750b22385482382a680ff000c03882750b2201fc70a800d13c623cc4ab80bd0ff2428c10c40bda08e23cc3ea895680ff01c413a80030b2209cc2248003001a01fc10c81a3017a26f40608e0f124103062c88978817b01c413a8591017a003403f82190346000c15388f30866255a05ec55307be0a9c038827300061c2a03fc07104ea000c2c8800d00fe269c23f8e15208e030c05e8b71018101fe038827304ea42dc001859100e209d44d380f500fe411c006816b0ac203f4001859100e209d44d3800d04e614d40af83fd033e13d44f840f5800616440388275134e09cc07a8fb3001a164403f816b000615842be80fd801a01c429a8197033e13d407e9175048d03f64f890b9043903d67e88b9a81870a9c4d7407f88fe0036006807104ea000c0618e1500fe27944a48ae70f8101fe001807f00e209d40618e15208e03d2068c1a3098101fe06180031c2a01c413a800d15ce034410f80fd00fe0a6c14a8945034607fa07ec0710186000c13a80f5801a3e8429c40d18006030c70a807104ea278c00689df086a087c066c29503460b52006c47b0019030e001807104ea164406180cb9c2a3972063c1a30511030e001807104ea164470a9047001a11ec0b084390336032c066814b018e059406140cd8196411c21c84ab019a44dc5f68fe8819b3a0437540c39d02030a065d0471f42277a063c5610a6a04fa062ce1513ca3bd44a440c38fc22112060c9df1dea251205ec9431dea276200fce1513c623cc3fc8ee312ad00360388275091601c40cf800d0232007a03fc9e30536251a006c071032e064403f80bd001a135c88182470a4214a4060400d800601c40cb807f177609d400680bd0322440c06280c30a42091a061c43f01832c4423b400d976a003205ec07104ea09cc1fc800c80ff00340388197003e000c13a8273047a0fe41e1807f134e02f470a90470bda030410e8381155e3d0c80840c188d211c483c40bd934e0f0c1e685350ac210fc83c853708e202f40609047043a0e047a684af0196411c55784e5018620a416c83510392350a060c43f0ac241e429b8e54817b15841e18535095a3d34137821c80ff05e4038400d80e206440cb819b000609d4139807f225a00345dd89a7017a0302006cbbb08be091c2958211001a031c28c85b8818f38544d380bd019a031c36b8e1501a1003629485210a56269c05e845f0a6a12b400681e300e6415c07a8f6908da031a07ad0891f7a03f2006c4ad134e02f42f6800d21690336169813d1be20be401f80e11ad236446a387ad199d00364d380bd001a40ec07a400d9ad236446a381e7025a05cc0068ccf06aa04ac12e407f80e206440cb801f04e609d4001823d02b601fc4d381411c2a411c066801b161a06c2066c00300fe01c413a8273003e065c0c8823d0336056c0a081591c2a411c2f6882504e23bec4d380cd0a6a21dc06383c120c21d34233910503ae06fc77541d7837a083c3b1882882b345844d3815900362c3470a9047036105662b0853503ca457c0ac846705820df20a0c9a7019a3bec29a81411c2a411c2f68f6b03c2006c0eb8307047e031a0ebc5ed03620f04233852d08e207d44f841b1860e031a0a0c0cd014214d42b0843f0ea607840a081b103ae0f042338f3d1c2a260c3d88e4b1521075e60883c518ee147c46c885d08ed01fe001807104ea09cc00f819b032e06440ad80cd1df608f47b5822103ae2c3488b807e83af38540668efb1ed6159422f8535046207948af815910ee119c1608243225e0e5c5ad81f503ad090e50784a08443000c038827504e6007c0cd8197032208f40ad8e15019a3bec7b5856508be14d411881e100361c3c0a09117034601fc1e0897108ce11c41108a21142e401450f42218aca088411fc35b1c5508860fa8e7b03ad07d61108aaf09862ab20f0c1e52276457a0adc179134e02f40ad80c718760c1a07ac1d901ea1d84740871482f308f414840f587ae247477a89b8803f01c40cf801e80ff01c46808bbb0a6a05640bc81e0803f01c413a800304e6066c0cb819100fe03d42c88fd107fa1df42c689a70252040c75e8e15208e35a46c88d4718c2007c667835f06c2097207ac129225203d486641e18aca0f1428f84d7215901fe038827504e60e4c0f08fd107fa0bcc03f855314a224046f941e180e209d413981e100e2000c139812883c30fec86641d7987e0abc0fa812d074e178c2cd81d700520a120ebc26d185105ae602830f00360e820b3c71922aa1c7a0afd11105961f4a0adcc3b192d05660669094818f0564063883c82b3373c62d831b1ba5052e1788708827f0f042a5413d84e23c1c1ed40fd81c2))))) (q (q (q (ReplayFast.packedGroup 6 0x28140d48a0309963f7c0f0879f11ed07860d491671405072e2a88a0882db06a45018e1514121224719814702da1ffa0dbc00d10f106c672b81ca835312044a5418f82d2055400e417d83ce3d4a0bdcc5118ae100461a417789862ebc2bf84011d4d05b60d984af1132353a0afc36d06860602075c0eb165104f62e385e706f6031e37880dc8177159413785ec817333d439f80eb01ce30c2059c547073d00b6016830a808f0944023854d07f63ecc0c98c55030e34f4011818d1b16022c0bd848b17ba05dc1d5810302fa02cc68284fd061625ec02b85a10b5a063c6628feb09ea0274206815e8167032405c8273212a388c0d8839502bd011e02380fd0166064c24483fb216e08246c581c10e5613740bd8c5501160df409487c3052e368c0f482010bf2168c05d8d051b5a25ec0128056817705dc4348b8a8167064c023848901fa42dc1fd872b02f605dc05980bb05e604f205dc3a318461042059d0b707f60a5c094827314be432c676816d1a0a34f44bd8883142d011e02380b302f6122c2a380fd032606340c38129018e06a41fa855f0ada02ea0d4c0fd0166064c0c68129018e05dc0648e13081a03f40bd848b0166064c0c681870252031c2a3852f02ee02e4064801d1c260e4c0bd8c1f061a1b8411290e70c5a0a1c18740c7818e0fd4466817d86fa362a063cf6f0726031c6488cef05da27fa059c0fd031a061c64a8128808f02cc1c980fd02f6011c1fa817d059d02ce0bd80fd032606340c3804707ea23346c58129061a0df427e8d0512f61ffc82f90671f9e386a023c17b0916151c0c381930a6605dc059852b1c263fb41d580c9008e0e8c06383931fca0a1c4ff8cee808f032402340b382f6122c0bb80fd016615cc21683ab1c86111404f80c9167e0f241e682d30585031e1c980c11fce3712059c2771ede05ec299848b0a8e0eac059822909a60e4c0bb81b703260c3c06380a1019200740d48287180a2d445d183a68353388c67e895f02bd031e299848b097a3a5c1e340b382ee05ec2458547061a06a40598255018e15b42af8cfd1fc906a60bb81b702f60c341c9848b0a8e061c0c6819305ca032405c85d3018e15b42af8cfd03c20a1c24c89ff18ae36346bd8d3f03523732172cfe5079109de0bb81b702f6122c2a38187032614cc1d58989076e08a400e8c7f05ca09dc17284d302220e6c18682ee845308a472043b782f6122c0bb82730ab2083a161c44d0586273c5648f5910650eae07e8128874f229c7df8dc081fb38541308205074e255407e848707560fe4070812501a61bb467640fd890e09841fd90b708f6121407e872b175230221d3c3a7076e045c06943b79c2a0eae102811f090e09841fd90b7058a121407ec27101f90e9e102848704c20e9c1fc80e119da154c24381170dd90ea6103815d19290e9e0c68261040a43fc243826107f642dc5e7874887433854573437d9a1e31541258c8f19da39dc0498e6c86d738547d342899c2a1da2102c11f04090836130897f19190816144836b04c242dc1fd8af3198a25fc24584dd041a362c04382050096343a1b5c289216e0fec1308c55009225fc24584dd041a362c045820486bf385437642059b160a846d181e9040a0c346e485f50bf636dc752837b0aee36fc5b28dcb09b635e21a6cceb19ce0c446744289823e0a2219cc6d5098e1b4a187c4d311ae27fc6e642f980b6100c8b1428984c20a2417bc19304a10a2617c826105120942177c2870ffe235c4ff8e8b19910a260348261022e1f8c72383f5091212041508e1b030e063417b84d305120e6c03e830d1716362417789ff050e0b4c1368a8a85df370417742f984c209441308e4707ea0bdc1448f6f06750bde244848104c2063426c8c9300d21f8c70d825509450bbe6c68d7b0bd234fa0b0c1af02c10bb64c0838513e50b9e20987a485ab149c7d28e1285a3158c8a742cf85e62a4c52b8a0110b628da165c0bf05d63de214bcc0506160b2420842538a8e0a5a0b1c14309a902d623d843905d602d47e681631c263a441298f16858b07948539169217905ae22a816a82a70afc0a942c395423e1c50042af903a02ac3b442978b06199214ac4c31dbd00b63d0802c8513045c00682851ede045c3f1848907360cfc8578251031a324a034c22500d10a163d083be84ef2f241d189890172203213ac2db110902ce5e480c90172174c059427383ca412417680c90795088646c8b1106d105f6006817d13de0884217905b089e3f743ff814703fa219a0bec39308960bcc0068803061a238446f8ee5033a09cc77f817d1e6a3e1445d427399aa22f477f88188443112c4f582dd044109c63908ad71e822882136cf0708a63bfc45381471081011e176804684bf0e2478f416d808205b212ec4f906cd095e2b0913c82cb01bc0b2425385ca0cc45274227844e05dc12b424d9dde0d8a09fce13027d091e047808b18a5075e0eb8c06848708445b7423d8666450a10dc22b0435088616c89f4843f1cb439b82d70e3d059e3938166843b0f1c59f83c50fd6033a10dc447222d0866175909482c3110c0b0420f8a661d4a0fac4450e6107961d2913a83c302e412941a9811606a20ebc31517f5030e4a98151018600545e4906d066e320a0dfc1b3052506c6830916482fb1f1c42141799dbe16ec0b7c4bf20fd05ae29390590791) (q (ReplayFast.packedGroup 6 0xd941d7803501f2055a005cd5f1ab21b042d785c100561afc620802519c2009c01d8d6100160ebc09e80ad02a6356c01a80f907e9054e36085af0c063a3c2d5834900ba013c15985cd05c2163c0a28e32827b009467080b7812a3472005c6c10b5e17040448027074e002c057403b8d8216bc2e0808907662c0400583a6806f00dc6b084dd1abe02240128ce1004e02dc6ae834506da01ac2d9861d00760e3a05bc0b708fe301205bc0371abe02dc6ad4037827a357c03280371ab623646ae834511a62364015836501f21ca201bc4dd1abe0094670802706de054c6ac8349062200da0a9c8d3027b357c0128ce1004e00ac620815318da0c2c2cf83451aba23646ad8d63005604f468141539abe00ac62086bf1ab22c44643413386a6326a078c02519c2041404a859f04b603fa06bc02519c234740828c41010a00ac6ac86bf0b7e357c64d8d6081ab11fc18640bf858200e4311409d87fe388204dc02519c202541bd802b082a0ffc7108d5901333c6c3058b00806b2c4401a407b864605b201ac0351ab2105c6af83a9188203e414583f8808741d4099815e806b35646af8417006a010c0918d591abe358418e802519c20ecc46c8d5d068601ec4f340439ab2357c6b0831d004a33841d9802b0e3100d61d48c40804b340c012809d013600640a980d51ab500960a98d5b01e235640218d61071a00941908c41006a003406b83c5074a0c1a012cd1d008635841c68025082e00ac04c85d11c6a17f42d283e3075e02fc0788d59071a00940158b9920ea31b46af8cb10852396c8829149219d054e02182ce81e305b45888d5b0086054c6b040bf817e3102073c5a50c0238541f440bf81da0e7a05bc3011ac1010e07880bf016e356402183c3057e18bc83584b7044102de012830f01e23a0c62080b706da0a8a05fc025071a2e5c5cc8e5b220a12ec05f8f4d1abd02fe1c691051cb603c41c080bf0786447a05fc381071a441472d80f1223e0e3407880e7017d03c60128e831882105c6ad81811abe321c1b7808d016e35641e183ab06820e2c078861a875702dc6ac808d071a009420b802b16b641ac65882c118da35742d4834511d906062128024816f0e340128417005602dc83a813303010e3608c802486ef35940f58d54861f10946af430b98da021459740c78bce171c06340f1988200ac4bb40b786820d248828cb0804b009407880b686130c740b640b79ac202dc6ac8e371882041e190816c816f02dc6ad8107059f35840b6815386360c3a083c02501e303c41fa40b7808600945cb8b990c5e02dc05f8e23086e41142a28f831fb1039e04e809b057e03565cb8b99061102fe0068eb2816f02dc01280430c5e115415f8b9717324114238830a816f0094021862f057e02dc17a80d501e238dc0a981751a6235841a08c410046121423d839b180a358c6af837708320b3a012c0a100560ebc0738d5f004a3584681838d1c6e31041d5871d017e1e4c1f1861f0c02171c2d2809918da041a1d5c0e71abe009401d8d60875300ac83a85a90c3a057c151438d86460c3e71b8c4086030c5c0b6407ba21a0d9201dc4191ac500960128341007500960738d5f0786356403d83af00560c0407980248603039c6af83c31ab201ec1d7802b20de0096620802520ea16842ed913905be356c15a82a391b2357203dc31f1d06310201dc3c31ab2039c6af83af005600ec6ad8e8311b231046ae831f004a41d41a182b500f500ee1e18d5901ce357c18880f1007501ee79485a0807700ac5cc871707f603041a48cb100762ffc03d41c59f8e0f9a0dcc31302d903a618d82b906ea31b42cf85e70601039e5cb8b991a2100ae0738c4101d200ac6af8425172e2e6427a802b0736357a073c02b1abe038c0738137884a24d41cd40e79ac2038c8378ce101ce340a067c0d3019e02741e2413589ea0e4a015c02b01c62bcc09a802b01c62bcc6208b111ab201b618f816c805700ac6ac8b1100da04d61c0813080db00ac0368d588263321c0b6406d81c6100a01bc0890f3a01aa015ccb10112038c1a4802b06220c7c6ad8c410332016c0ce8d31002a35540e4806d167a16c46b285fb03d61842015ccb1005600dc0fc8c4100920d24044805d075217842d485a30c3a0e346ab813509c500de0158c411aaa32c418783490b5e186430d813100da0a8c0e081c51a6235946a98137093a06e46ae848d193100ae65883ab002a00dc698834900560224071819d1aaa01b42d785b30c0618741518d65167a356c1b78f6122720e2c6b083af082e0fd21d5c0e300b50ea61b88d62874f0d24303439f801a034a1bec3ff1e250c3e2d18c6885df120453642ed83661a5a172d0bb1c8505de14c8176859f0c8c57b41ab823212141d480750a62121c2c68e17073606aa161c577083d0abe7508143054a2c540fc81a3214105be2098f1102de15e214bcfa3092509de5ab812315e509563c380ab123907861e18d38839738544a441b7801a046c07e415b855e1f42064c0c91c25054625c843914ca06cc26a815b190205420d4c26904a505b60db81a9140605b429d8a0882db05b42438a0082db06a45018fdf02da256c0e5822903c2281a114c2991ec9078670a84891411072e0d48fdf1346072c0d48a030b0a38cc0a3827b16c61ffa0b6c16d140a3e5c0f089a31c2a1f8c50441e182da) (ReplayFast.packedGroup 6 0x31c3828d190e21031e29f870304521c2a05fc2a51d4207e40a187bb03b902de70a88d08047008c76440b18346382a057c26116c502b678282d9085a05e2015c02b02a1026e1e688bc81330a644f240978d9a1db204ac325092102467678234810b1f4440e815b195101e6372862b0de501ae795805585ae05b2029c25510b1010e21d845c807300e4172403b83c6429403981af003900e6207823d001a074a01bc00d10ad00d637691708067029c052884e805f05740a8402b8872320c0aa816921fa0cd400e4025a0fa3162005cec3001626cc244802a80170a840178ec3004a29b4006800b112500be2408ec2805729c42c282ef04f61efa013c43509964542012c48714d5002e0058a710a761224539400b93663fdc0a38815004a244c821896b044a2dbc00540259fee05240a2814702863bfc21786a10d46150c7ae8ed5056e025c2ca85f1004a3ae44b5402583f6205414181a7098229bc5b78b690a5207e45628b7480173964537400982da00246af800b060e0b2418680331ab200bc620802506423584212839b0792009a004c0091aba00cc6ac802f188200ac83a80430b3e185419484131ac500ce588800a805f002c0178d03004a338404980091aba00cc6af836d00c600ac0ba819d1aca35540f5808f035900be0128ce11ab200bc0048d5d056a00cc6af8343006a35841d9831d05be1814155802b006e279c1b28d030126014c5804037806a00941e540358066009467080f915e600ec65840338072002c5888d031ac235645cb8b99033234c40198259196100ce0128ce10126012c0048d5d056a00bc03180330b26172463340338012357415a8347004a33841d9802f006a0b8c049802b028a02c401985bc806b009467085ff0067171c633400b801600246ae8d5b006617240f78def1ac6100468e403380d6340a005c02519c2340c04980091aba356c1ba802b0682002c6ac8347196200cc7768034806700946708093001235741ba802b00662d5c71681031ac20c4c58080c70b79002e68180791abe0d046ad805519620214620800b010e00da005c02519c2024c0048d5d06ea018c01581ad00160e5a042c0091aba00ac04280e91ac10216042802519c2024c0048d5d06ea018c01584250726002c0d640559a0601e46af8341001235746ad8375004a33840158b97173202446aa80951882008404580551ac2109409a405586360154063859e812b09dc09a4091807e277427c8e2b072501e61a080091aba0d141a18cb11ab22d6c0818d1d004a338404980091aba01ac2e48e7101fe10046b1406b804a3384015905280a7040c890402788fa0fca005c4ff09da0dda004c027001632c40048355193500260048d5e808b0ffc19f40099a0604f401580091ab2011462090750b3e171c06e4045801632c401380331c59002e0048027004a338468e8105001600e402288d91dd9011601280270012338468e8105001600e46208d59005e00ac185834101ad00e607c8136806f06746aa403581ba17443098b1a801300946708009196200ec0998026801300fc1ac8eaf0582009c5cc82f50256420c0048d5f08460e52004c3591d5e00fc03c82c105ea04ac22583af004a338401a8c410042040c46c8d5b038200ac18c808d00aa1684735859b015e0244004818f029a34c201ac8d3004f00940228cb1004e00cc01b80351ab20d6401c403580a6040c01b82c71a3a358c0128ce1012a01146588d6100560ecc58085bd0b8a096c2fe80ff07fe0cdc1aa8d5f063a00d2029c0451962009c0198d631ac20094670802b00f20d541ac8d5f1ab20c7420c83b307c60094670861f0b8e319c6814037808a32c401380331ac200946708d5b006e01e41a0835506b2357c0358d58806f358c6b08d5b004e00946708d1d012a00ac08180991ab202fc01b8d5e804f358c68e8045196235841928b971732310401380530116357c6aa835511b2356c18d80ad0206026c27c90da815b0094670802b211238546ac83b3038a3c6a035d0870bfe179c8454011802208b45b7807680a731040468026808b35840128ce100560114620808511b2356c18d8c6d1a3a04142df80f1001602746ac404591b200940298d59017e0112029cd5b1ac2340c0128ce11ac6319c3078f1a808b0094670803b8076002a013cd5d1ac2009c6af841918820c8c015802519c200840738054804f35846208027072a0094670802100560d041aa835319623564190830b0077041468e40279ac200946708c41004200ac029859f0bce00ec6ac8f1b004d00ee4788c41007634c401584dd09fe0e442768d551aca022c0f590bf0b4e17ec74a820119620704757403b88b60114012803b05e62c347098425078d00ee5cb8b99047d002e0128ce1016e002a01cc2c1050238fa01ac41907c5002e6af80351ac2002c01bc16d062e009e46c8d5a801700d46b0800b1abe02240128ce1004e00ac6ae834500d616bc2d985c10c3a02bc01b8c4100720c5c1e78d5b1c5e06740ba8d5509be359201cc00b0056009467080271abe35846ae8345006e310401c83af00ca0c0c6ad82bf09f500de191830a806b357c044802519c2009c0158035188200dc6ae89511cf900de01a88d9026100d6469800b806e357c0128ce1004e01940158d590d7e1b0462085af0b82002c188831d1ab6358409e88d9015e))) (q (q (ReplayFast.packedGroup 6 0xb6413a413f87de03fa086c2331161042e243874e81b30f3c45e40d187d603fa066c481116103260688aa8817f32cc73c81c71a6d027e37482411609020676887028057443c0154063a1a61142030c2110a1a033202fce1102d9017614c80be807f090c763403d81422eda015c47b1551006670a810b0032032406c80190c7a00ac31b803d0056006431b805d00c2121417e8648807b2f04326402b80561aa401f8c6f007900ae015801900be018c08584090c8900ae0858081007e0064031805d013e08f4320802b16c21932015c019007e08f4320802b0c9213443568b710c7d03260068638810300fc257803d0a5e020406c80c90d12160c7868ebd0451032601f84af007a006404080c9047a00ac43786950d6e191c02f806300ba0d3c08682d305ba02845e4800a819300fc257803d0032020412a863b12f2160c75e865900be01745bd8675021a0284607409f8032036402f80610c762f1c31e403f807a0064040803f013e032433381fb0d7103265b5810b0c81027e01e8081013e2ffc361409f803200f4031810b0c9a3d9c23e86ac807f00f400c80811ffa00fc333810b0c9500fe00c878c807b0064085864e80331abc06c82010032073411f803d0cd6120424486ad1e9e1ad201ecc150d51006602f8063046a00f429781d5044a15942a38f0f003207340d78e43039e127c1d68572807b403c0ea4019835e075472181cf036a08942a3852f007a027c00c813e807b03240ea81af1c86159401f803d09aa22e406e40c982260324134805f00c63492064c1af03aa390c0e781b5044a151c0e685650a5e3c3c24f8573208a03241d641cf9c7207520e6c00d03aa3c740ea81af1c8642ec11f81cf0c4a073432986bb204219b20e6c1cf0c4a07343288b6b0cad07360e7862500ba01840e68ef50cdd08fe0d781d51c861a2411f868721761a0c00681cf0c4a2dac346423f982a1a2211ac2691a4908a6338865f0cb5075633b822900be018414641af83aa13c40d781d516d906be0d7823510ba075402f805d13a106be11a81d5047e15947fe84f100be01740308ca303660cfc16081ae847f075411a823f03aa13c211fc33b03662db211acfb70ac62ffc11f81d500be017403084f119460ccc8428cab194a15dc2ba8245098608d434642458cf64144345423f8ac62ffc0ea805f00ba097c12c8ca5046a2dac13b4235853219f2114c685053219da0eac08100ea017c03181d50b0212d48918625090608a434a84090d2508a6114805f00c608d4358840b001508d6031805d182a1a3c34f422980be08fc35b41d580be01840ea8229048a08d4344422983aa08a403a86a9037e018c5b5869316661a62114c05f00c61aec20486b483ab01d412d839903aa1a3434d816d070608a414d82990cde3c7433e422980ea0e6402f8d2883ab01d402f822904be0754694805f00c20e1c5e3867283ab01d40ea838704ef0a6433941d58a5e017c0308d1f03aa300c2ad8d2684bf017c03086710fd2003432d422985da018c0308b6b0451096e03180610d76096c17684950d71096e344825980be018411a425580be01845e3424580be018460a8687178e19e211fc6a5080e1aca11acbc712f108a624a8698840302040fdc00d046903660fd812503f61abc00182290102080432e80d88403020410080ff00060fc41e6858b04aa453c122823e84ab017c02e8b7b0c6d091629781cf180601ac5d08634847f017c02e8b7b0c8108a60fd86af01fe0fc41f5800300be017433082290c65080607f800307d60fc402f805d040219843198125045320b4321420181fe000c1f882010452049431c422981fe0fc4001820104520494318422980ba018417e8228846b073c437422981fe0f345d0852f0b1601ac35386ab0d2212dc601420180be01745bd810d014f029c37341fb8d5207ec60a86a683f707ec0068669040208a4362800d0cce29d43634229801a1af411490bb0d3a073c7ad8b6b0d8d08a600686690403197c34041fb801a073c2b180d881eb385407a415b81a60d7c0ad41dd9c2a1ec2078c0f11141071677e88a0835f0e6c79d41a791a632420c0c01d1f5e43020bcc5892245057e743818882b72d145a3857082af385441441539d421c0a07fc27b01fd013602690b080671b2c019878101521daa07fc48901fd04d624388a281ff04d407f413d96e205b207fc0ff001a22a207fc48901fe04d42438aa081ff04d407f8e47027a12240a98f450fbd054e1039092826b424c09a84c71de105366fb8e0508c235c20a2c487152504f607f8ed4826b241409a8e4701fe3b5449241379e8a2b6a09ac9050267003445240ff81fe16142af80a10a3e241409983c714b104ce2c2855f0a420284122890501fe229405580a90f5604843a340ff8b0a03fc2af85210142091428f83c70b0a22442438a5716c629e440840ff826603fc09285850abe14840508245090e04d405381270dcd04d63b78acb0ee504ce07f8125075e16142af85210142091405481270e6503fe2c2855f0a42028412280ff11421224454813184be05b207fc0ab015212240b680ff02421e9c12f87ae81ff1d0c12f874a81e324dc4bc40e9815232a2073c00d112d033e2a38269090e011c2b3855e80830bac03890a70082033a06ec26901af003402340cf819e0f2a063c6dd0fc614bc2c1911b0902) (ReplayFast.packedGroup 6 0x8670a80211521013e006889e80430084024c487151100a609f8a528043008409f8a5302da026c07f4021801a227c48f87a51da61d0200ac021002a14bc299811d1f05008602c8015802a067c11f8015033e03e45ee4015804214c42998517002a00a40b6804f0092020c04f82f306a60e442088254813f43540eb408381aa0082027c08300520054010816d0a6214bc299804f18320c847c1839105e62ff2041c015004214bc29980831f06008400a80830a5e14cc1f98bdc810714c4299839105e614bc07a8bd48053012458b80591e0600a457640498092005202cc52f0a66038200ac059004200542b5856f0a0614bc299816d09ce027c11e80831825027e02c852f0a662c5c57f808381f60fe202cc56b079a10ac86840579c2a2792014c0ef15fd00860b68021010600a4298852f00ae2c4c57c8059160e027c57a848b025a117c86f87ad0bd62bac309877517de2c2c587836f05720c1204fc05721b9016602b90dd0052015c5898311161614c4297848b08da2c741b9845f0042023c0418af903a22bd202bc021010600a400a85310a5e14cc29a90e900ae2e94245845f17b6065c5c38b5d21c21eb47398b390b3e3b2c07180e501d62d2202bc021010614c4299831f0632015c5ce8b9f05e61dd415e817506822c9c5bc8bab03d6137c2fb405786320c7c02b819717aa14cc15e8bd680af00840f3831f005214c429785330916015c0ac8b83057e1dd40ba8c97164a2e345a78b4106e628aa02bc45f06320c8c18f801521d214bc29990e11ce6167c76580e300ae0fe45fd405781c614bc299805707f2301a02bc5330a620bcc2b7815a8043020c01480150a6214bc2998bcb15f62e4c87480210b3e39cc0b6831f06322f0c5e282bd02ea122c5be90e32151008600a85310a6614d42f08bc303922d4c634805700b22df4596802101c62d0c5de809f09fa034c03a82fa839300542f08bc30a6214cc2b7831905e62f140adc775044103ae08880d28107096c041802908e6064407541598dc62e1a075c23d02d9021e70a883a80530124014408383222bfa027c52f0a66109471840498a5e14cc12240298092096c22f815b002a14c4299816d010600a458b8bcd180e0c545fd82f306ba2cec5ee87ad03222e9a014c16d02b60054298853301d62bec5818b0b03d2013c1898b0705e60d4c1ae8341161e2bac1ba8029010e072419640eb82da0054298852f0a6615bc190831b17f22f14179835d0682078c59a81c902b2038c0ec408395ea2e1418d8b888093056c0b6804915ea2e241908b111705012612d847308da01241cb816d04b6117c00a85310a66020c57d8bd117260c8478c8bc31ce60d7415f8c970b3e2cb40758b4281070d0412d856f044205b4875877501062e741908af8810715bc28a84a108be04b486f85e31ce607bc2cf825f160e2c0c58e8b0f056a0de41958e150a5e14cc11183d701062bc212fc52f0a660c8485f8c0107c20f5c045c2231505012600a825b08da11cc22f8b17179a2fc460d8ba70092022c0f48f190f5a3a7459d90eb181a0de40e7425b8a6245120adc19704b62f5457f8533057a056c0b68bd7063611d45ee425b95fe14bc299816d06422f74122c42507e5056e29885150a2614bc2e14077862a05b200ac25f033605b4122832100ee15bc0ad82210eea236400a836304120e6c08e823e802b01dc2b788d902b608843ba801506c5091603b856f02b608843ba819b17a9056e298853305e6066c5ea816d1d12066c18f8bda80ef066c5eb819b02da0c645ed816d062a066c03b84ff072e0d040ad815917aa0d74598423f8a5e41ca0adc0e302b501de0ca81c1047e00561228307002a14bc299856f033613fc744839b044201dc12d80e301c241c212dc52f04673854119424589fe43cc13a84f2847f08fc0cd8bda847f067412d80e302da14c4297819b031a091411f848a84b714bc29980e107f2096a13ac11f2211097e0cd819d15fd096e0cd8bdc82b7145c5f0840d02b6046412a4259933a130c4cd42558a5e0daa0adc56b0a5e14cc2b7853502b5091622f8aff00122dfc04683191d962f5c2cf846d1ce63c645f2424189960902121cad909862b6a120c4c715bd08fe0cd85310a6615bc57f84ff17b605b418f831917aa2f5c1798c050eea0d9a11ecbdb06322f5a07ec00d01f908d61348be6839b073445040c988f60324546423382461d32115c22b106d02fe65980bf195a32da114c2e70f4d08060fd8133845207ec119813314b208043a3826b152a036606c816c840308cc134813314b2003445283d3152a02cc04d816c826708cc0998ffb0b022a9c1358a95040227040afc16d07120a9c16184e0826708cc2a3800d089604cc1348253044e011c2b285610ad2057c0c48af31a6908ce10089c11dea2492099c133104608cc7fc8a9c8467121c0fd420183f60804114c4871539080600688a504023fe44114201840207ec2448aa7152a07ec07f83cd2016107451c82d1136d08060fd800d01fe0fc43a383eb14b222940548237001a22940fd8213042a2494034897c83f7385455441d584f6405a021c2e9008505861d285d482ab0b540aa8160809b3b74005401980320132011c0190045074600c81d0835b00640d641cf80323a4a007c019001d07367e08880838f2abc7ac8828836b431c55441af8e72)) (q (ReplayFast.packedGroup 6 0xd2a160ce150db10afe70a901a857b385445f42bb9c2a0f9215cce1514bd0ade70a8aae855f385449442ab9c2a260a154ce1511550a8e70a8956852b38544e9428d9c2a28c2145ce1512190a1e70a880e85033854447427d9c2a28ea13bce15135d09d670a887284d7385443242659c2a216212fce151139097670a88f284b7385448e42579c2a207212ace151091093e70a87f8848b385449d42439c2a259a120ce150fd908fe70a899c847b385447142359c2a25d2117ce150cfd08a670a8790844338543c542039c2a1f420fcce150ef507b670a878683d3385442484c3108d013602680b683c739bc01041df8482090a0ecc3a30041075e5e4802082f304ac0bc41d1833e17ba0a7c1f5029d0726208802083773dbc010412b8256081c64a85630ac20cec0c1412b8332158c2b0815d030638f40b681bb1cd204ac30641bb840e15a40dd81de838712cc2c480bc82ab08942b281551cc506d625d80e0835336bc6d484011a4105d646f816c82bf1ea43c18f950ecd031e06386de803f007c4e2848902bd007e0b6801f137a0e240af8165890202b678f8200803f057c2c1800d10d602b44d58165137e007c135848111d208047ca817500521fc200fc15f0b0605b4006886b015a26ac0b289bf0e1606a43f881471f2a0ee4474801f136106a60af84810402160c0b689bf03523c2c1f58acb136106a60af858300521204100817584de3e82056c165137e0034435816d05b23c1c4e19031015a12bc3f84165890e057a01ec03d126d057e70a89c6802b005412e415b802a095a0acc01503d9050600a8752827f00545174133802a13a2087c0150b6d043600a822e8217005470b4109802a380207dc0152089039600a8b9081c3005471240dd802a13e2066c0151c5502f600a8570815f3e74491406991561ec4084898280b722ac05287b080933ad40e1866280430084024402798420e4a010c021150e009c0b683831c3a12040ea81331e3e2a3a010c1250041009e0108125004d013e143816c804f008470e802701fe04841fa4027802a38742c28027145e28ca013ce1d004209f45199097090e1204244805b229e2a24027898b15822afc013882e809f000c0278069015e3c9c496882b157a261c1098ee0815f26dc7198147103d016e01085231312134c02d878902821fd2034c04f01ba214a027ce1d009201a40068481090e013c55a88b1130e02bc0868ea0815f012470e8481009e122455f8487156a03fc1e6816d02163e1c559404f809238742438585001a227c5448a79015e207a024c9bb0092003402780e1115d013e00680491c3a122445a804f098e0332027c0491c3a033429f80bd0092013c4298e1d091222d41348fa11c3a151c02482991ef6217a06ec7cb114e3b8c42f404f801a012402788b501ba40843e540dd801a012402788b50536150406e800d0092039442f804f116a07042a0848d1e9e093a072c0e516de14a45ba84bf0f8103960068049009e22d47f088a681bb305c453404d8986229a024cef51c3a122454780dd123e012407282a903fa3fdc0a18e1d04d605b402680fb089a142c08783b1150d043e8118e1c81f7008416982d905b6289443f8812809b131c77f82db0099039670e802111720b4c2408eff0266387206ec0491ff20394010881f01c2387407d810f07ea09a406e818902ca016a07dc0fb021f3bd448f40fb81ca08c40678e1c81cb03ec70e858301ca20ac027882f02da00542638fa11dbe0a644058a2f0fcd03ee70e8481002a03ec024810b1c3a160c12b848902da38742c18f0b15820fac7848a66821700540b68e1d0b06095c26e84d31e160fac0858abd1e12298a085c01502da38742638edf046a385c51e8f09144903ee00a8e1d0b060a8407d8e1704060aea07dc0151c3a160c12b848902da3bd44988907052a24ba078c299055d03ae76f816c8093012470e40e589023872070c4871c39026e16c816c812312fc26381b481070e140b640219c2a2a44072808300420244135804f013624c42c184811eb205b4496904101c21f62072c08300420244135804f013624c42c181fd0fb2121c495848102da24b45b880e1a086241c01488da809f38542448a908043013c70a874d02160084027870d01c23bd437b40e1809e3854048874d0352013c39a86d1001a1b9c762805985b605b2027c16d094a2a443d2809100b2013c8178ed3123d03562ee810e80b3013c04883eb00b2038c00680d30042157426680d51856234c7168f5f069903560288e8d16223d2a048ce1d0912024406a898b004234644e540d5804226ec0af8021012225e468c89c8816b12ac05a40918122026e0108ef51375024604d8f1d1262024449782930346130480f4091801a214c01088eb12623d643ec8b6f055208440fc809081373c74010809b139a3b5c475409b9dea38544994083804226ea014c0152235008670e800d113e026c09f816d01fe0f3404180210896122406a4021804201a404d80830052038449b80ab0f72120c3da40e1930a120c4c540838106026c0108069005203843d9877712f103860b6838901fe0f3421040d58f72299c5688ab8813f0fd407f409b891200840b6804f010603fc1e6806904ca121c3a0809f01aa08a404d40d5801a02947c380f0813f260404dcbe301b9020e010826b01f9016605280a90f31) (ReplayFast.packedGroup 6 0x218c15140438362010a02bc04900ae045411f8099054d018e05882d680930034154801f016e018c75082150092055a05bc0dd016e0aaa06ec14f05723b140ee406380c6053c06e80f1002a05444bc40f181e2007a0a8c485049a0ed416740dd802a054400f4063803e0034031825f01ba095c00a815181e208d206ec063001a097c24282cf029e3cd2031c00d0552007c68c8485059e053c03182f501ba054412040dd890a0b3c2c3815b01b90546242815080c7053c0068ec500c608840a380150109054679a82ce829f05440a789b082d7121411941559d420aaa0a8c14f02a2003412b82d504bd054600a814f1a3208d20a7c48502670164167412b9d4205ac11d411b84e2138208ac16f03fd03161648a3519d101860d4806d02f5014e46c839b06c500be08a817b059236e469184011b6500560068fb500c200fc00a81d3039100560308fb1007e00bc16785650b220a4c0d18053176600540c0405380ea164478e82a90522084411b80531dea0b02030c03f00ea06cc83b8b6f045a01840a784b504123be2030c1b30aca04cc4ed403f837e00fa008c331002100fe01f802f059e3ec408d82250986395c7fa403f9e3a0312017c2ef005e00fc0a8812b1f6100fe0a88fb10462121401f806082a308c424290e702a100be2428231005e3ec40a8822502aa05e20a8c2a902a2046e08d8fb080c329744d88fe104b500fe03a82a903da02ac76a82370396018401f8fb083c73ec40f181fa83db07b477a822884ab09541458086820b330c693810519d50afe63a840118f103860708d2f00f630da070c30101c109763e981df1bbe379c1808dea84673b4416741b5886643240d1809082df0bd4255804282d70884055823482a32dbc751815081c30b0c61c4043822e0bd40ff84391e3a008402180e102d609742a0816f052a003413a8ff1046505ae05b8f1d02d63bd40e5416b85ea063c066c47b00fd02de24282f480870bd405b81430086232c22e82f11f7102de0068117016e2bbc17a84850b1a0bac165816b08ba3a1c0668197036903362b280cc816f2bbc17a84850b1a063c17d80a1047609d405b8e811c163b9c15f42fb95de0bd403a8fd705e2109c1e542f59e3a0abc167818f1f2a0bba16cc12115350b4600182a8859b22845fa825e857f099414d8274855b071c00f41ff80ea390a0f1c4cb17a607fa0d8c075095a390a0c7c07502ad038603a856504ae003412f81e314ba0ab40fd818f01c226c40fe82bf059e051c315825b044a06c215fc2d1055b01d412b81e314ba159429f84c7055a038455889b083c7003412f848503c60b3a0c7c0751c8610fc010800b082601d4721818f064a128425f85790a823c7412d418f8042002c209818e855b002c01084131e49078e03a82571f560844148418f857e10120c0cb5f064e09f208dc2b7003e3f84157411383f60e847284075823201d4010c2910a56008203ac1bf00ea044c1678fb1030200ec78e818f064e046a0c7c431115906060c782b680eb04fc03a8180831f13740c7813f030306fc0c0858c831f044c16781bf1f62130c0c791471485063e7d88f7f04f9060603a813f055a0e6c1ec411388f6044c2428a651f6206ac0fd83a1188a09f208ac2d91b79044e11581e30042149c16684b90302063c418845c80eb16440df82f503a601d40d58b550226045468242f5805216040df8d7300290bbe00682a8843f007411b41679b6201dc6dd412782ce087a02dc05b024a0034093835f09120494006805b024e0d7c240827b0b160ce477986d485db0fc407f42e79e3e07ea172cf07059d016e068812715360494001805a85c7098413242e19f2a07b216ccdc50802349a143c1d9078d01ce00682d905023fe4143404d809a01ca16fc1d903910b76109822a82db0c440b642c9863205b2161c31b02d90a7e1eb816c85170e240b6424d879e05b211ec3ff0679008620680208457103c010421386660082105c335004107461978020838b158c01040c9890e03220a2c14521ad05861748160836b09340b641678896059a0bcce5903f504ae8b382d080e70b247d8812b1f620b2423d80728257123402681ff03f5046e1458ef504ed01fe03f81fa8163051c55884bf0162431a02ec05d0441042612d829f046903d66f58dd31a8e35a42358dda81cb3e5414540739fea0b3a00ec215042608f2008c22b00e6004400e40dd9e0e3ec2034cebf059d00ee01d8069036a049401c80030416049c1af80d303a101a601d8039090a12d407a82f3041603840cf86088077162425a803b025602f201dc003007600e47e883fd0b1212d41af80d3169602f201dc4b50b1200e413c8f8307e62f7c05e40398212046c54d8179123200840018068802f20041b54015890a3ec416780390052159425a836b03a6005403987950b2e0e0406e80e5002e006c09c803a81cb3a4470980a1078a0f341fd841b1e2e071407282c2802b159425a8369002a321216dc03d05510b66782816c85af11ec16742d5890a3fe416742d188f607ea045ce1501150b3e70a8aa28123385404842599c2a0962034ce1500d1016e70a805a8057385401540c99c2a03220e3ce15038d019e70a806680a7385402941c59c2a071204cce15013100d670a8034810b385404242c99c2a233a163ce1521d909c670a82708447385411142c39c2a)))) (q (q (ReplayFast.packedGroup 6 0x160c1f58011078a05d42918e1917fe0e5a008c00f07d6160c006815b0022010479682e9002b071411e81828023003c1f580d10b060034008855f002a09a405d4015801e160c1f58bff0c424462008c00f0b060fac28f851b0c420872007c00d004211ec0088021090a007400a80cb03f635d4263800f002e15ea007c01d098e003c008801501d6090a007c00f00420074754801d0552004400a8021090a112c0078fb100560d040d58cff056e0284261823b052e24dc271812f01aa0882015c011003e008400e8011002a1214015823f04860964075402b8042121414c847b0225007600e81c7090a00860158011002a007468c82aa803b004400f401780220a6400f4011823e00d400b801121ae456c157401180220aaa00bc011006a008400b800d001e00e401d80311f62013400e803d05a60bac172403d801e00c47d881d903ae028411c81430392447419282cf1cca051c0f4403b807a00e40108017056e11ec01d403d806a003c0ec8011001a0aa410f8121202900e600b82d7004200e413e827101360d4422980651e0e050c0f98fb0807307140078621006200341548011006a007400781d91f6210c43a88143040e42940d18497064a0722008c021002e003c08a8039007a004401f8fb10976003c021911d059e239415b40439f6204540a1813900d2003c25d82eb00e205a410c805307f6058478b403f801e005c0108115007200f4008800d05520704141832511b200fc15883a503ca0a141df81d1014203cc15e8c3300863e7c88e40439f620b3c0218405029207c201fc00f002e008408a8039007a004401f40439f62003c16784310a1e101201fc00f008a06ea008c4bb0aca10fc0d98c8316de07d47d78011021e22da01ec03d0072005c21f8c83210212fc0078115018600d4812800f0af20af40ec820b16de14447d7403d9f6200d401082b7001e40942618579057a06ea01cc00d00720b3c1548157028e114c01f82d3014200f201fc2cf1e8a0b4201ec00f1f6a0f2201dc00d059e00d401e815700760394140403d801a0b3c45082451f2a021a01dc00d059e00d40ab803b05c207e201dc2cf0136397a01cc47b002d00d600b847b041900ae1678157001a3fe4154402188fe005e007802b0072055c00b84850055005e0068021023e00ac0fd8fb1059e003c29f84cb0af22a0400b82aa805700841d0811f1f6207ec0158435001e0af404a82de805700841d0828f03f5008601584ab004100ae007802b0ac244c2015c00f0056047c01a83fb058a122a01ac02b001e02d4245403184260b7a015c03103f6047c01582b68063121416781fb085e003c01c8072804312a4245400f801a0aa401a8f1d007e003c010800b21223ea4122402180763ec478e8031204a130c010403b80763c7401881b3095e409404880218af2104c010403b82ae00d401d8143028e0b3c15c803d08f6078a01ec03f001e13541698f831e02077201dc2b9001e3e640ee40358556003c10a82b91d8e0772015c4c70235003e0158075055600ac01e8ec1001e049401a81210062137454d8ed90016022c7bb828c806b00ac007820700ea00d411889db03462c540908a9b1db208140844035801e049401884dd0356057461e80c900de3ec426a811b17d6052a015c00f023e00d402480431f6200ec01884dd006a00ac12a404988f60b9c0184043807600c401a800f095606dc021828b009209342104049806206d412d4043836a091201dc115055500d602f805c8063003c15b803b006a0454018804304ae05ac11a40438062010c01a800f01520b62018c031001e00341718035022a0034135800f056e00ec02b820280870adc0068035022a00c4007803b0086080c135804904c6099402bcee302b23ec2024c00d056e00fc02188a104be003c54d82cd1d9a0ef40e284b103860b1c16740438062003c1308035022a087a01ac031001e003401a827901a500d6006800f0062010c007803104f200d400782b7007e0fdc7e88b4b0385010e13c835e806b003c15b803b00fa003401882a904f2003400782b7007600fc1af80351fa23df4033403f823e003a018c2b7202e003e02482b7006200fc12782ef008608a44d8800f1d8a3f0c7cc82d302c60b3a01fc2ef0462010c01882c1009224dc01f82a28063010c17780570062005409540318086015c17780311f32026202ecff7059d015e177814300ae017402fc2cf028e055a02ec043001e0bbc0a180570462135416980cd0109015e177800f00860054257805d05de00c4055800f19520b4c26a81328063015c024805e801f007c021806300fe0bbc7d880b1098602ac11d80b705320a741178ec71d8a028c10b82970a1a00c424882b50b32003c2eb85f31cea14245bd81010af102de2bd85091d8d02c67d88221053205dc5d78325045502667ac828880ff012401f8f5902ad018e7d880490446015c01f89b11562095a02fc03f1eb2095a02bc2351a3226c2021c05f031e0aac68c805f031e012402180571362093c13b82a3001a09d476c8a9b00c63ec47ed81230529018e0ad81230b19017e00f805700be05bc0318fb080bf015c02181fd054a0a6402f824280c7130c558404380920ab400682db001a010c024805701320904031804304b22ac415140638086090402182a304d601fc25680628133010c13581550086) (q (ReplayFast.packedGroup 6 0xacc1a080df0b9227840f78bad0656309c8758c508017012c0f5837f0002092c17980df13c22eb40e78c2706ba091a004c00301f20012001c00507ea0024001844b01ae0002004c52305f20622001c03b00020034001804700d22f8a001c00503760fd2000c03b0042000400b8201003e000c5508923098e0a6c26c8da480070114100400180160084000800500e2000c00b82010dea007c0048f4f0ea90026098874a800700140388021000200341868003001233f471b804e8013014c0028071061a010408180c5002e13640048af311a600ac00c8cb4801333bc2a4857718b1000e01a800180420c3400280a500de0034012800300020024399800d000a01bc052802501a61522004c005014a01bc0068025000600cc000802f001200b46ce402f95e600347068185031602fc0ed86c8805b1b4c23087c1003d000e000800d000a01bc052802501a63392000c30d001a0014052806f004a000c0698cdb000200b4212805280032bcc0008199033a064c66f8ce302e20022001c0330536032c00180a701210096002806f0042018401d8cfb02fe003404f8005014a1094029803b005e00840308e230176016c0378cfb05e6042c84e807b034202ac04780c101860314012408f813e001401d806100de022609f82f280f736741648c4a80db0c340274061800a1094029802f009e2364030822a805f00142ce8e2c803305b465f8db901121b041b881930b560064004402b9b3605b46ce401b885e3c7c77f838105a6118c17f8174802702443af83c6800b004c00b8005023a0e6a002c02100a6006c0cc819300560c34010801709b20012015c0530602008400d81930012067400980ed01c60c346858ce91b0e36e4049808f03ce0dc40d6401b8036315403682c9143636b200dc30900f60c046268e23189d004e0108017001a0c340158013005e136446680cf003605fc8998200805f00ac06c40138056032400680cf002600ac010830d005e100c83783ca805f033407240138056008418680b30376004c13982910a560f141e3837d1c6e00ba059c02b00eb0324020402b802e0e6c1cb809f00ea147c28d802b078a0d6c05a402b8056005c1cd809f027e0e5a015c0170736046400b839b01660084186800d09b2034c015819303320382015cc8f018200aa070c021002e100c06680f501c2377c0dc8dd681c30034069833919c9037607082c3080237d200dc0dd0035039607880e500f60c0462e40f198be37641618de281cb31841648dda803705d40cc803b0326006c10d80e4803705d40cf80530326005c269801b000a0c046d3401b89a605b418480631bfd004e00d80131f71039606680e51bb6378c0b68dd281cb03946ec81b91ba1039618483011b9d037601d8cfa803b007406e8c71060231f206ec07b059237f2063c00d002e008401d80b1041e09b40634097802e008426c40038006025a063c00304b9003e063800e819f033c00740d9a22a003a06ac253001d034600186f88177000c05d40b38166003a066c00304dd032e00186cc8193449400740c380061f22060c0030ddd02de637800e816b21bc00740b19e16003a055c00309dd02961f8800e8147156c007409f8b06003a04cc557001d02562a3800e803f000c00f4091800626c2045c0031359021e00189d6810b000c389407f800621c203ec00310d901de2ae800e80eb157c007407380061fda038c3ef001d01be1f5800e80d3104c549406784fe003a032c00310962132031c1df00b204ea02fc36101790176085812680b7078467e800f0aaa115407d405783260022029c00f1b8a122424084d91b4101367118f488093003c244800f000601241f5858309023c2c00f88a904023d3c4284049801e12244548fff02ca003a020c003025100fe00189b11dea245c09e8902807b09a4007400b800626c477a890e8007003c001811f007a002c07f83cd007e000c00b8a5d007b003c243800f002e010401e8049009a015c55080591e0e36d455540498092008414580ac8093003c08f80030016012407f83cd00a5015e5508f45104d014e1de805915250136001803d0f5e02ac52e404980b6010401e80030542002c055878e808b016477f40438a7e0802020c00f024a0484001809e807b003c0068003007a0bb4450889101b204d201ec00f000603fc08f83f4805b30ac1648ce88007003c13d802d022e000c01e8f628007003c2c28b63000500f63f1800e8007003c00180d1006b005c1cd4003800600d400781d5104d00d600780030902121c00780ff07de1b7400780ff005a0f0c068882105a600f477f8834800700d4001403d8516069a001c00f090e003c01e81d50006045c02088a915423e547a280a50f09010600780ff007a000c01683c3022e03441e6804102be1dc2020c041014a33ac7a2828b02890106450803f8516108201ec03d001e03fc1f7802d05a6000c37382eb1e6a1d1201ec00f01fe0fbc08b802d0786034400b80c1020a1b3a01dc487001d00b600780ff005a06742ae9092805b003c06884890736003c24080ff0aba045c00183ef005a013a013c13f004d00e615f8c38806b003c07f83ef01f900c6018803518ba041c6ed4035837201dc63040319ba6316c1618dce8057312c6d182c3020e36747118d9a80431204007401d9bf2380c1618c78802f12240074011801e) (ReplayFast.packedGroup 5 0x200ac1970001003e03b8000800f001c17582e9001e158400a400f800e000405184570179001e0008e370046028c0078025064a0d5c5b9877d0c2e0c0400340258002008c00780ef004a12cc03a811106cd009600080210046028c0c1800f05a6042c02f8367095a134c09f80c6804700040078e3707820d4c1ad81c90b6a028c05e400f800200341e080ef043a003c08c8394803b066c000400f801e00660c88000801f005c71b83c10fba1edc0508097019207240078021003a00e410080dd0299003e00080990306003405180b1021a3e240e6400b80ce0002004c03d0001001601487da8007000403b81748003005c005800f0002000c0028809001a3d144434005800600ec0078a36800700140008009079a01541de40018002000c01d800f000a035400480a5001a008c00c80a9000a0f3400683b511450066004801900020014001803b01aa003c00680a5004600840128005014a0f341da875a804b020c0564019801a001400180a50002035401d8009001e008c01090ef00323bfc3974019801a001400180a50002035401d8009001e008c01080a91116223402180188047049c02c80551111003e00082f70006002404f800f00b20504169803b0042134c0ef8c59061a059a007c001001600240028003014a0254113809f007600841e6800f0046009479b802b005a131c78e803305ba00bc0de80a91afa1c0c0d287588067008416e84d2805f0014052800d1b6233f4678402d80420802015c13f1e8a051c0548152804b080477f88208047003c01080430076080400cc001001a131c77f807d205a3c74430400f8006008400580090076003400788c31dfe2322007c005014a027c0068019001e04fc05487ce80330014052809f004602a400c813680471d6c09f808080332cac550400b8012000c01d8021016e134c00580590492000406a809f17ce36c408582f28017000c04f8001004202dc2698009007603540ef8be702160bcc6d88055146d00260048003013e000401080d5007602dc269813b17ce042c1798db1001629dc0758a288017026c51140098006000406a8a5d000203540488f591a323c743f240038042005c004803500a60b240058e23000613646dd40038006002401a800b1c46014c1b9808d0592038c00082671b3a061c0fb80231a75002e028806c8013002400b84d8801300240cc800918ae316401d819500150026004818d04a20002004c001000a000c071824b001231646c78d4101e6344c67880db0b9e399c0be8056801300ec0048c570017311c00b8005000601c40718c2f00163134031848d061a0004626804b06fe092c0278c4f0726))) (q (q (ReplayFast.packedGroup 4 0xc2478f40078002000c073800b053e1b9a001c00f003e000c0048017004200740328d910022001c3e681fd1191001e001800900ca001a008c0030012019400c800f1ad200546a3812d003a36440f3802518c2008400b81c1163217647398173002613646f54003802e008401d8009003e000c42a80291e9e2302001c021001200b40158003002100b60008023027e06ba015c001002a006400e80250076007c011800f0112364c6358d6d1a9a07f40f3812d163217647398eff02e5009e77a808480232324003c0131ca1000e01b829b00fd0006000800f0022008c0138003000d004608c800f004a008402680070142002c008800d009208ec004803b1daa02ba003c00f078e14ac1488001801200040668021008623140dd4001819a0002001c021009a00940038002800300b401083af00de0134064802b050e0f2c04e8031000202e401740319bc237a42008d2a805f0aec30f85c7005e0b0c68b8c6719e500be6188c67185900ae010804d000e00aa016c01f1dea2482015ce370061000600084028027002400984c7002e249a009c013001a131c00b88a8805300ec00b88c280273bd401485e5001e0e740098029098e0164016829f005500b61de80a90057002c00b80848053131c00b803b1541000607b8000804b067c00040238146) (ReplayFast.packedGroup 3 0x1ac52440158002001400b842f0026024476d808a8027004c3e04007800a005c00a4005800e001400c400780020014007802500221df4011803b0012002c00180790e6e051c77f805d0db50016002801b0002024401d800908be00fc003401b802240240014005801e009400d80130076008c00f8ab10012410c3e0800511b9004600b800300220a7c00a8011053e006601d8009001601140688fa0802b002400580270df900460008017004600ec004845f0122004453b891b1f2a206c0ad813b0f8100460008091004a003c01d80090036001e7a789148007008400380010006002c01d80170dce0a7c44a889b1dfe)) (q (ReplayFast.packedGroup 2 0x3fc449e40078016000c0028059000e03a437d40079dea007a000c001122d0016000803b0012000c0078023002e0094008877d000a001c4a0891b085e016476d8b2b1216042c3ef4007800a003c01280110efa005c011803b0006001c00980871f2a042c03940078002000c00380050022005c01d801514ee) (ReplayFast.packedGroup 0 0x3401d80210006001400f80091dea0002001c0090016000c00280070eae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24327 : (runProg 6 (evenMask 217) (s24327,get4 s24327 0) p24327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h79 h80 h84 h94 h100 h107 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s24327 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5251 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1205 u20 20),(R (R (R Z5674 u43 43) u100 100) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2310,Z6626,Z2310,Z2310⟩,⟨Z3633,Z7836,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z305 7),(R Z5360 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1443,Z5783,Z1443,Z1443⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6885 u77 77),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4415⟩,⟨⟨(R Z625 u15 15),(R Z5452 u100 100),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R Z1787 u43 43),(R Z5992 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2924,(R (R Z7205 u28 28) u75 75),Z2924,Z2924⟩,Z4813⟩,⟨⟨(R u84 Z997 84),(R (R Z5556 u43 43) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2030,(R Z6368 u95 95),Z2030,Z2030⟩,⟨(R u126 Z3301 126),(R Z7655 u95 95),(R u126 Z3301 126),(R u126 Z3301 126)⟩,Z4956⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5279 u43 43) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1270 121),(R Z5705 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z6717,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,Z3729⟩,⟨⟨Z440,(R (R Z5383 u43 43) u107 107),Z440,Z440⟩,⟨Z1606,(R (R Z5804 u43 43) u107 107),Z1606,Z1606⟩,⟨Z2766,(R (R Z6908 u75 75) u95 95),Z2766,Z2766⟩,Z4561⟩,⟨⟨(R u80 Z796 80),(R (R Z5474 u43 43) u107 107),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1833,(R Z6036 u75 75),Z1833,Z1833⟩,⟨(R u121 Z2957 121),(R (R Z7354 u28 28) u77 77),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4844 u100 100)⟩,⟨⟨(R u84 Z1017 84),(R Z5588 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u57 Z2102 57),Z6424,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3352,(R (R Z7736 u28 28) u95 95),Z3352,Z3352⟩,Z5018⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5303,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1328,Z5733,Z1328,Z1328⟩,⟨(R u121 Z2547 121),(R Z6808 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4079⟩,⟨⟨Z480,Z5403,Z480,Z480⟩,⟨(R u65 Z1692 65),Z5832,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2826,(R Z6995 u28 28),Z2826,Z2826⟩,Z4683⟩,⟨⟨Z859,Z5496,Z859,Z859⟩,⟨Z1924,Z6114,Z1924,Z1924⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7530 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R Z4868 u43 43) u107 107)⟩,⟨⟨Z1076,(R (R Z5620 u43 43) u107 107),Z1076,Z1076⟩,⟨Z2171,(R Z6500 u95 95),Z2171,Z2171⟩,⟨Z3415,(R (R Z7756 u28 28) u111 111),Z3415,Z3415⟩,Z5042⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5334,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1425 84),Z5762,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2632,(R Z6852 u95 95),Z2632,Z2632⟩,Z4275⟩,⟨⟨(R (R Z519 u15 15) u43 43),Z5427,(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨Z1735,Z5858,Z1735,Z1735⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7097 u28 28),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,Z4782⟩,⟨⟨(R u84 Z905 84),(R Z5530 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1969,(R (R Z6224 u75 75) u111 111),Z1969,Z1969⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7593 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4901⟩,⟨⟨(R Z1127 u94 94),Z5647,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2262,(R (R Z6558 u28 28) u111 111),Z2262,Z2262⟩,⟨Z3498,(R Z7783 u95 95),Z3498,Z3498⟩,Z5220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5259 u43 43) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1221 84),(R (R (R Z5678 u43 43) u100 100) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6644 u111 111),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3642⟩,⟨⟨(R u7 Z338 7),Z5367,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5790 u43 43) u107 107),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6891 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z4443⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z5458,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6000,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u57 Z2941 57),(R (R (R Z7248 u28 28) u75 75) u95 95),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4828⟩,⟨⟨(R u84 Z1001 84),Z5562,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2047,Z6386,Z2047,Z2047⟩,⟨(R u126 Z3305 126),(R Z7692 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩,Z4966⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5283 u43 43) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1277 121),Z5711,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u80 Z2500 80),Z6727,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3823⟩,⟨⟨Z456,(R (R Z5387 u43 43) u107 107),Z456,Z456⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R Z5809 u43 43) u107 107),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2800 126),(R (R Z6929 u77 77) u111 111),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4595 u43 43) u107 107)⟩,⟨⟨(R u80 (R Z810 u72 72) 80),(R (R Z5479 u43 43) u107 107),(R u80 (R Z810 u72 72) 80),(R u80 (R Z810 u72 72) 80)⟩,⟨Z1893,Z6052,Z1893,Z1893⟩,⟨(R u121 Z2962 121),(R (R Z7365 u77 77) u95 95),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4850 u43 43) u107 107)⟩,⟨⟨Z1046,Z5598,Z1046,Z1046⟩,⟨(R u121 Z2126 121),(R Z6440 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3359,(R Z7742 u28 28),Z3359,Z3359⟩,(R (R Z5023 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5310,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1340 u94 94),Z5740,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2556,Z6835,Z2556,Z2556⟩,Z4099⟩,⟨⟨Z484,Z5409,Z484,Z484⟩,⟨(R u65 Z1700 65),Z5840,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2832,(R Z7000 u28 28),Z2832,Z2832⟩,Z4734⟩,⟨⟨Z884,Z5506,Z884,Z884⟩,⟨Z1937,Z6150,Z1937,Z1937⟩,⟨(R u121 Z3059 121),(R (R Z7536 u95 95) u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4872 u43 43) u107 107)⟩,⟨⟨Z1088,Z5625,Z1088,Z1088⟩,⟨(R Z2187 u110 110),Z6512,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3424,(R (R Z7763 u28 28) u111 111),Z3424,Z3424⟩,Z5198⟩⟩,⟨⟨⟨Z268,Z5342,Z268,Z268⟩,⟨(R u84 Z1429 84),Z5766,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u116 Z2642 116),Z6858,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4307⟩,⟨⟨Z555,(R (R Z5434 u43 43) u107 107),Z555,Z555⟩,⟨Z1746,Z5869,Z1746,Z1746⟩,⟨Z2908,(R Z7130 u28 28),Z2908,Z2908⟩,Z4794⟩,⟨⟨Z909,(R (R Z5542 u43 43) u107 107),Z909,Z909⟩,⟨(R Z1975 u110 110),(R Z6248 u77 77),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3197 126),(R Z7601 u95 95),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4935⟩,⟨⟨(R u7 Z1137 7),(R (R (R Z5654 u43 43) u100 100) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2267 u43 43),(R Z6572 u95 95),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3505,(R (R Z7791 u95 95) u111 111),Z3505,Z3505⟩,Z5231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5268 u43 43) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1235,(R Z5693 u100 100),Z1235,Z1235⟩,⟨(R (R Z2347 u77 77) u111 111),Z6672,(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,Z3649⟩,⟨⟨Z387,(R (R Z5373 u43 43) u107 107),Z387,Z387⟩,⟨(R (R (R Z1496 u77 77) u94 94) u95 95),(R (R Z5794 u43 43) u107 107),(R (R (R Z1496 u77 77) u94 94) u95 95),(R (R (R Z1496 u77 77) u94 94) u95 95)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6896,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R (R Z4519 u43 43) u107 107)⟩,⟨⟨(R u80 Z689 80),Z5465,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1819,Z6008,Z1819,Z1819⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R Z7254 u28 28) u75 75) u111 111),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z4833⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5570,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2070,Z6404,Z2070,Z2070⟩,⟨Z3318,(R Z7701 u95 95),Z3318,Z3318⟩,Z4989⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5290,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1288,Z5715,Z1288,Z1288⟩,⟨(R u57 Z2512 57),(R (R Z6755 u75 75) u95 95),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3975⟩,⟨⟨Z464,Z5392,Z464,Z464⟩,⟨Z1659,Z5817,Z1659,Z1659⟩,⟨(R u126 Z2809 126),(R Z6961 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4623⟩,⟨⟨(R u1 Z823 1),Z5485,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1903,(R Z6062 u28 28),Z1903,Z1903⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7491 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4856⟩,⟨⟨Z1056,(R (R Z5608 u43 43) u107 107),Z1056,Z1056⟩,⟨Z2140,(R Z6460 u95 95),Z2140,Z2140⟩,⟨Z3378,(R Z7747 u28 28),Z3378,Z3378⟩,(R (R Z5027 u43 43) u107 107)⟩⟩,⟨⟨⟨Z141,(R (R Z5318 u43 43) u107 107),Z141,Z141⟩,⟨(R (R Z1388 u75 75) u95 95),Z5750,(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6842 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4211⟩,⟨⟨Z488,Z5415,Z488,Z488⟩,⟨Z1706,Z5845,Z1706,Z1706⟩,⟨Z2852,(R (R Z7006 u95 95) u111 111),Z2852,Z2852⟩,Z4743⟩,⟨⟨(R u84 Z892 84),Z5513,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6184 u75 75),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7557,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,Z4879⟩,⟨⟨Z1105,Z5634,Z1105,Z1105⟩,⟨Z2254,Z6530,Z2254,Z2254⟩,⟨Z3430,(R Z7771 u95 95),Z3430,Z3430⟩,Z5206⟩⟩,⟨⟨⟨Z291,Z5349,Z291,Z291⟩,⟨Z1433,Z5771,Z1433,Z1433⟩,⟨(R u116 Z2647 116),(R Z6866 u111 111),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4371⟩,⟨⟨(R u80 Z585 80),Z5439,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1758,(R Z5962 u75 75),Z1758,Z1758⟩,⟨Z2913,(R Z7136 u28 28),Z2913,Z2913⟩,Z4800⟩,⟨⟨(R Z938 u20 20),Z5547,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1986 7),(R Z6272 u77 77),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7623,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,(R (R Z4943 u43 43) u107 107)⟩,⟨⟨(R u7 Z1145 7),(R Z5661 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2287,(R Z6586 u95 95),Z2287,Z2287⟩,⟨Z3521,Z7799,Z3521,Z3521⟩,(R (R Z5238 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5272,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1245 57),(R Z5698 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2459,(R Z6690 u111 111),Z2459,Z2459⟩,Z3665⟩,⟨⟨(R u1 Z398 1),Z5378,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u63 Z1557 63),(R (R Z5799 u43 43) u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2748,(R Z6903 u75 75),Z2748,Z2748⟩,Z4539⟩,⟨⟨(R u80 (R u79 Z788 79) 80),Z5469,(R u80 (R u79 Z788 79) 80),(R u80 (R u79 Z788 79) 80)⟩,⟨Z1825,Z6016,Z1825,Z1825⟩,⟨(R u121 Z2953 121),(R (R Z7261 u75 75) u95 95),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4839 u100 100)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z5581,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z6412 u28 28),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z3323,Z7729,Z3323,Z3323⟩,Z5013⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5295,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5720 u43 43) u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u121 Z2538 121),(R Z6774 u77 77),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4059⟩,⟨⟨Z473,Z5397,Z473,Z473⟩,⟨(R u1 Z1672 1),Z5825,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2816 126),Z6988,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4659⟩,⟨⟨(R u65 Z845 65),Z5491,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6082,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7518,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4863⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5615,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z6484 u111 111),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3385,(R (R Z7751 u28 28) u111 111),Z3385,Z3385⟩,Z5033⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5325,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1392 u75 75) u95 95),(R (R Z5756 u43 43) u107 107),(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨(R u116 Z2599 116),(R Z6847 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z4259⟩,⟨⟨Z492,(R (R Z5422 u43 43) u107 107),Z492,Z492⟩,⟨Z1724,Z5853,Z1724,Z1724⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z7027,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z4768⟩,⟨⟨(R u84 Z901 84),(R Z5521 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1957,(R Z6208 u75 75),Z1957,Z1957⟩,⟨(R u116 Z3114 116),(R Z7589 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩,Z4890⟩,⟨⟨Z1121,Z5641,Z1121,Z1121⟩,⟨Z2258,(R Z6548 u28 28),Z2258,Z2258⟩,⟨Z3488,(R Z7777 u95 95),Z3488,Z3488⟩,Z5214⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R Z5354 u43 43) u100 100) u107 107),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u84 Z1437 84),Z5777,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u116 Z2693 116),(R Z6875 u111 111),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z4391⟩,⟨⟨(R u80 Z590 80),(R Z5447 u100 100),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R Z1762 u100 100),Z5978,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2920,Z7166,Z2920,Z2920⟩,Z4807⟩,⟨⟨(R u84 Z947 84),(R (R Z5552 u43 43) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1993 7),Z6350,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7648 u28 28),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,Z4949⟩,⟨⟨Z1182,(R Z5669 u100 100),Z1182,Z1182⟩,⟨(R (R Z2292 u100 100) u107 107),Z6602,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3547,(R Z7824 u111 111),Z3547,Z3547⟩,Z5245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5253 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1206,(R (R (R Z5675 u43 43) u100 100) u107 107),Z1206,Z1206⟩,⟨Z2313,Z6628,Z2313,Z2313⟩,⟨Z3635,(R Z7843 u111 111),Z3635,Z3635⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5361 u100 100),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1447,Z5784,Z1447,Z1447⟩,⟨(R u116 Z2703 116),Z6887,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z4427⟩,⟨⟨Z652,Z5454,Z652,Z652⟩,⟨Z1788,(R Z5994 u95 95),Z1788,Z1788⟩,⟨Z2928,(R (R Z7217 u28 28) u75 75),Z2928,Z2928⟩,(R (R Z4817 u43 43) u107 107)⟩,⟨⟨(R u84 Z998 84),(R (R Z5557 u43 43) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2041,Z6370,Z2041,Z2041⟩,⟨(R u126 Z3302 126),(R Z7656 u95 95),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4957 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5280 u43 43) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1271 121),(R (R Z5708 u43 43) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2497,Z6719,Z2497,Z2497⟩,Z3732⟩,⟨⟨Z446,(R (R Z5384 u43 43) u107 107),Z446,Z446⟩,⟨(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R (R Z5805 u43 43) u107 107),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160)⟩,⟨Z2767,(R Z6920 u77 77),Z2767,Z2767⟩,Z4563⟩,⟨⟨(R u80 Z797 80),(R (R Z5475 u43 43) u107 107),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1836,(R Z6040 u77 77),Z1836,Z1836⟩,⟨(R u121 Z2959 121),(R (R Z7355 u28 28) u77 77),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4845 u100 100)⟩,⟨⟨Z1023,(R (R (R Z5589 u43 43) u100 100) u107 107),Z1023,Z1023⟩,⟨(R u121 Z2115 121),Z6428,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3353,(R (R Z7737 u28 28) u95 95),Z3353,Z3353⟩,Z5019⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5304,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1336 u94 94),Z5736,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u121 Z2548 121),Z6814,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4083⟩,⟨⟨Z481,Z5405,Z481,Z481⟩,⟨(R u65 Z1694 65),Z5833,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2827 63),(R Z6996 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4711⟩,⟨⟨Z864,Z5497,Z864,Z864⟩,⟨Z1925,Z6126,Z1925,Z1925⟩,⟨(R u57 Z3033 57),(R Z7531 u95 95),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4869 u43 43) u107 107)⟩,⟨⟨Z1077,(R (R Z5621 u43 43) u107 107),Z1077,Z1077⟩,⟨Z2177,Z6502,Z2177,Z2177⟩,⟨Z3417,(R Z7759 u28 28),Z3417,Z3417⟩,Z5044⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5336,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1426,Z5763,Z1426,Z1426⟩,⟨(R (R Z2634 u52 52) u179 179),(R (R Z6853 u95 95) u111 111),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,Z4291⟩,⟨⟨Z546,Z5429,Z546,Z546⟩,⟨Z1737,Z5860,Z1737,Z1737⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7118 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,Z4784⟩,⟨⟨(R u84 Z906 84),Z5532,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1971 u110 110),(R Z6232 u75 75),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7594 u28 28) u111 111),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4921⟩,⟨⟨(R Z1128 u94 94),Z5648,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2264 u43 43),(R (R Z6560 u28 28) u111 111),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3500,(R Z7787 u95 95),Z3500,Z3500⟩,Z5222⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5260,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1223,(R Z5684 u100 100),Z1223,Z1223⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6652,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3644⟩,⟨⟨(R u7 Z340 7),Z5368,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5791 u43 43) u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6892 u95 95),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z4455⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z5461,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),Z6002,(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨(R u57 Z2945 57),(R (R Z7250 u28 28) u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4829 u43 43) u107 107)⟩,⟨⟨(R u84 Z1002 84),Z5563,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2052,(R Z6392 u111 111),Z2052,Z2052⟩,⟨(R u126 Z3306 126),(R Z7693 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4977⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5287,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1279 121),Z5712,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z6738 u28 28),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3854⟩,⟨⟨Z459,(R (R Z5388 u43 43) u107 107),Z459,Z459⟩,⟨(R u80 Z1649 80),(R (R Z5811 u43 43) u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u126 Z2803 126),(R Z6931 u77 77),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4599 u43 43) u107 107)⟩,⟨⟨Z811,Z5482,Z811,Z811⟩,⟨Z1894,Z6056,Z1894,Z1894⟩,⟨(R u121 Z2963 121),(R (R Z7366 u77 77) u95 95),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4852⟩,⟨⟨Z1047,(R (R Z5599 u43 43) u107 107),Z1047,Z1047⟩,⟨(R u121 Z2128 121),Z6446,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,(R Z7743 u28 28),Z3372,Z3372⟩,(R (R Z5024 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5313,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1341,Z5741,Z1341,Z1341⟩,⟨Z2560,(R (R Z6839 u28 28) u95 95),Z2560,Z2560⟩,Z4107⟩,⟨⟨Z485,Z5410,Z485,Z485⟩,⟨(R u65 Z1701 65),Z5841,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2836 63),(R Z7001 u95 95),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4736⟩,⟨⟨(R Z885 u20 20),(R Z5509 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6156,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7538 u95 95),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R (R Z4873 u43 43) u107 107)⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5629,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z2188 u110 110),Z6514,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3425,(R Z7765 u28 28),Z3425,Z3425⟩,Z5200⟩⟩,⟨⟨⟨Z269,(R (R Z5343 u43 43) u107 107),Z269,Z269⟩,⟨Z1430,Z5768,Z1430,Z1430⟩,⟨(R u116 Z2644 116),Z6859,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z4339⟩,⟨⟨Z561,Z5435,Z561,Z561⟩,⟨Z1755,Z5954,Z1755,Z1755⟩,⟨(R u116 Z2909 116),(R Z7132 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩,Z4796⟩,⟨⟨Z910,Z5544,Z910,Z910⟩,⟨(R Z1976 u110 110),(R Z6252 u77 77),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z3200 126),(R (R Z7602 u95 95) u111 111),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4937⟩,⟨⟨(R u7 Z1139 7),(R Z5658 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2280,(R Z6576 u95 95),Z2280,Z2280⟩,⟨Z3506,(R Z7793 u95 95),Z3506,Z3506⟩,Z5232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5269,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1239 57),(R Z5694 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u63 Z2404 63),Z6674,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3651⟩,⟨⟨(R u1 Z389 1),Z5375,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1497 u77 77) u94 94) u95 95),(R (R Z5796 u43 43) u107 107),(R (R (R Z1497 u77 77) u94 94) u95 95),(R (R (R Z1497 u77 77) u94 94) u95 95)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6897,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4523⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),Z5466,(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨Z1820,Z6010,Z1820,Z1820⟩,⟨(R u121 Z2949 121),(R (R Z7256 u28 28) u75 75),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4835⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z5574,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6406,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3319,Z7708,Z3319,Z3319⟩,(R Z4995 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5292,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1296,(R (R Z5717 u43 43) u107 107),Z1296,Z1296⟩,⟨(R u57 Z2515 57),(R Z6757 u75 75),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4011⟩,⟨⟨Z469,Z5393,Z469,Z469⟩,⟨(R u1 Z1663 1),Z5818,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2812 126),(R Z6972 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4627⟩,⟨⟨(R u1 Z828 1),Z5486,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1905,(R Z6068 u95 95),Z1905,Z1905⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7502 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4859 u43 43) u107 107)⟩,⟨⟨Z1058,Z5610,Z1058,Z1058⟩,⟨Z2151,Z6468,Z2151,Z2151⟩,⟨Z3380,(R Z7748 u28 28),Z3380,Z3380⟩,Z5029⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5319,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1389 u95 95),(R (R Z5753 u43 43) u107 107),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z6843 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z4227⟩,⟨⟨Z489,Z5418,Z489,Z489⟩,⟨Z1712,Z5847,Z1712,Z1712⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z7008 u95 95),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,Z4746⟩,⟨⟨(R u84 Z894 84),Z5515,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1951,(R Z6188 u75 75),Z1951,Z1951⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7568 u28 28),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,Z4881⟩,⟨⟨Z1108,Z5636,Z1108,Z1108⟩,⟨Z2255,(R (R Z6536 u28 28) u95 95),Z2255,Z2255⟩,⟨Z3441,(R Z7772 u95 95),Z3441,Z3441⟩,Z5208⟩⟩,⟨⟨⟨Z292,Z5350,Z292,Z292⟩,⟨(R u84 Z1434 84),Z5772,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u116 Z2649 116),Z6868,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4379⟩,⟨⟨Z587,Z5441,Z587,Z587⟩,⟨(R Z1759 u100 100),(R Z5968 u77 77),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2914,(R Z7138 u95 95),Z2914,Z2914⟩,Z4803⟩,⟨⟨(R Z940 u20 20),Z5548,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1987 7),(R Z6276 u77 77),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z3228 63),(R Z7633 u28 28),(R u63 Z3228 63),(R u63 Z3228 63)⟩,Z4946⟩,⟨⟨(R u7 Z1146 7),(R (R (R Z5663 u43 43) u100 100) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6588 u95 95),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3524,Z7808,Z3524,Z3524⟩,Z5241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5274,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1248 57),(R Z5699 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6698,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3691⟩,⟨⟨(R u65 Z421 65),Z5379,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u63 Z1560 63),(R (R Z5800 u43 43) u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2751,(R Z6905 u75 75),Z2751,Z2751⟩,Z4543⟩,⟨⟨(R u80 (R u79 Z790 79) 80),Z5470,(R u80 (R u79 Z790 79) 80),(R u80 (R u79 Z790 79) 80)⟩,⟨Z1827,(R Z6020 u111 111),Z1827,Z1827⟩,⟨(R u121 Z2954 121),(R (R Z7264 u75 75) u95 95),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4840 u43 43) u100 100) u107 107)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z5582,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z6416 u95 95),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z3325,(R (R Z7733 u28 28) u95 95),Z3325,Z3325⟩,Z5015⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5296,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5723 u43 43) u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2541 121),Z6794,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4067⟩,⟨⟨Z476,Z5398,Z476,Z476⟩,⟨(R u1 Z1677 1),Z5826,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2818 126),(R (R Z6992 u28 28) u95 95),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4663⟩,⟨⟨(R u65 Z849 65),Z5492,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1921 u69 69) u103 103),Z6086,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u57 Z3020 57),(R Z7524 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4864⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R (R Z5617 u43 43) u107 107),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6492,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3388,(R Z7753 u28 28),Z3388,Z3388⟩,Z5037⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z5327,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R (R Z1393 u75 75) u95 95),(R (R Z5757 u43 43) u107 107),(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨(R u116 Z2602 116),(R Z6848 u95 95),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4263⟩,⟨⟨(R Z514 u15 15),Z5423,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1726,Z5854,Z1726,Z1726⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R Z7043 u28 28) u75 75),(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,Z4774⟩,⟨⟨(R u84 Z902 84),(R (R (R Z5523 u43 43) u100 100) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1962,(R Z6212 u75 75),Z1962,Z1962⟩,⟨(R u116 Z3115 116),(R Z7590 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩,Z4891⟩,⟨⟨(R Z1123 u94 94),Z5643,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2259,(R Z6550 u28 28),Z2259,Z2259⟩,⟨Z3489,(R Z7778 u95 95),Z3489,Z3489⟩,Z5216⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5355 u100 100),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u84 Z1438 84),Z5779,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6877,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4407⟩,⟨⟨(R u80 Z591 80),(R Z5448 u100 100),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1763,Z5986,Z1763,Z1763⟩,⟨(R u116 Z2921 116),(R Z7171 u111 111),(R u116 Z2921 116),(R u116 Z2921 116)⟩,Z4808⟩,⟨⟨(R u84 Z952 84),(R (R Z5553 u43 43) u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1995 7),Z6352,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R Z7649 u28 28) u111 111),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,Z4950⟩,⟨⟨Z1191,(R Z5670 u100 100),Z1191,Z1191⟩,⟨(R (R Z2293 u100 100) u107 107),Z6614,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3550,Z7826,Z3550,Z3550⟩,(R Z5247 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5256 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1207 u20 20),(R (R (R Z5676 u43 43) u100 100) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6636,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3637,Z7845,Z3637,Z3637⟩⟩,⟨⟨(R u7 Z335 7),Z5363,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1461,Z5786,Z1461,Z1461⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6888,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,(R (R Z4435 u43 43) u107 107)⟩,⟨⟨Z657,(R (R Z5455 u43 43) u107 107),Z657,Z657⟩,⟨(R Z1791 u43 43),(R Z5996 u95 95),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2939 57),(R Z7227 u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4821⟩,⟨⟨(R u84 Z999 84),Z5560,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2042,Z6374,Z2042,Z2042⟩,⟨(R u126 Z3303 126),(R Z7659 u95 95),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4963⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5281 u43 43) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1274 121),Z5709,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u80 Z2498 80),Z6720,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3752⟩,⟨⟨Z452,(R (R Z5385 u43 43) u107 107),Z452,Z452⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5807 u43 43) u107 107),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2770,(R (R Z6923 u77 77) u95 95),Z2770,Z2770⟩,Z4567⟩,⟨⟨(R u80 Z800 80),(R (R Z5476 u43 43) u107 107),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1871,Z6046,Z1871,Z1871⟩,⟨(R u121 Z2960 121),(R (R Z7356 u28 28) u77 77),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4846 u100 100)⟩,⟨⟨Z1032,(R Z5592 u100 100),Z1032,Z1032⟩,⟨(R u121 Z2117 121),Z6430,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3355,(R (R Z7740 u28 28) u95 95),Z3355,Z3355⟩,(R (R Z5021 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5305,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1337 u94 94),Z5738,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u121 Z2550 121),Z6818,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4091⟩,⟨⟨Z482,Z5406,Z482,Z482⟩,⟨(R u65 Z1695 65),Z5838,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2828,(R Z6997 u28 28),Z2828,Z2828⟩,Z4715⟩,⟨⟨Z873,Z5501,Z873,Z873⟩,⟨Z1928,(R Z6130 u28 28),Z1928,Z1928⟩,⟨(R u121 Z3046 121),(R Z7534 u95 95),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4870 u43 43) u107 107)⟩,⟨⟨Z1079,(R (R Z5622 u43 43) u107 107),Z1079,Z1079⟩,⟨(R Z2183 u110 110),Z6506,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3420,(R (R Z7760 u28 28) u111 111),Z3420,Z3420⟩,Z5045⟩⟩,⟨⟨⟨Z247,Z5338,Z247,Z247⟩,⟨Z1427,Z5764,Z1427,Z1427⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z6855 u95 95),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,Z4299⟩,⟨⟨Z548,(R Z5431 u100 100),Z548,Z548⟩,⟨Z1743,Z5864,Z1743,Z1743⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R Z7128 u28 28) u95 95),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,Z4789⟩,⟨⟨Z907,Z5536,Z907,Z907⟩,⟨(R Z1972 u110 110),(R Z6240 u77 77),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7596 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4927⟩,⟨⟨(R u7 Z1132 7),Z5650,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2265 u43 43),(R Z6566 u28 28),(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3501,(R (R Z7788 u95 95) u111 111),Z3501,Z3501⟩,Z5225⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5262,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1226 84),(R Z5690 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2344 u77 77) u110 110) u111 111),Z6658,(R (R (R Z2344 u77 77) u110 110) u111 111),(R (R (R Z2344 u77 77) u110 110) u111 111)⟩,Z3645⟩,⟨⟨(R u7 Z341 7),Z5370,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5792 u43 43) u107 107),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2719,Z6893,Z2719,Z2719⟩,Z4459⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5462,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),Z6004,(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2946 57),(R (R Z7252 u28 28) u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4830⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5566,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z2053,Z6398,Z2053,Z2053⟩,⟨(R Z3315 u127 127),(R (R Z7694 u28 28) u111 111),(R Z3315 u127 127),(R Z3315 u127 127)⟩,Z4981⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5288,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1280 121),Z5713,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2507,(R Z6739 u95 95),Z2507,Z2507⟩,Z3866⟩,⟨⟨Z461,Z5390,Z461,Z461⟩,⟨(R u80 Z1652 80),(R (R Z5812 u43 43) u107 107),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u126 Z2806 126),(R Z6949 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4603 u43 43) u107 107)⟩,⟨⟨(R u1 Z814 1),Z5483,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,Z6058,Z1897,Z1897⟩,⟨(R u121 Z2964 121),(R (R (R Z7367 u77 77) u95 95) u111 111),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4853⟩,⟨⟨Z1049,Z5605,Z1049,Z1049⟩,⟨(R Z2131 u107 107),Z6448,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3373,(R Z7744 u28 28),Z3373,Z3373⟩,(R (R Z5025 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5314,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1358,Z5743,Z1358,Z1358⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z6840 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z4111⟩,⟨⟨Z486,Z5412,Z486,Z486⟩,⟨(R u65 Z1703 65),Z5843,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2839 63),(R Z7004 u95 95),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4738⟩,⟨⟨(R Z887 u20 20),Z5511,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z6172 u75 75) u77 77),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z3071,Z7542,Z3071,Z3071⟩,(R (R Z4874 u43 43) u107 107)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5630,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2242,Z6518,Z2242,Z2242⟩,⟨Z3427,(R (R Z7767 u28 28) u111 111),Z3427,Z3427⟩,Z5203⟩⟩,⟨⟨⟨Z270,Z5346,Z270,Z270⟩,⟨(R u84 Z1431 84),Z5769,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u116 Z2645 116),Z6864,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4343⟩,⟨⟨(R u80 Z583 80),Z5437,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1756,Z5958,Z1756,Z1756⟩,⟨(R u116 Z2910 116),(R Z7133 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z4797⟩,⟨⟨Z915,Z5545,Z915,Z915⟩,⟨(R u7 Z1981 7),(R (R Z6256 u28 28) u77 77),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3201 126),Z7608,(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4939⟩,⟨⟨(R u7 Z1141 7),(R Z5659 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2281,(R Z6580 u95 95),Z2281,Z2281⟩,⟨Z3517,(R (R Z7795 u95 95) u111 111),Z3517,Z3517⟩,Z5233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5270,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1242 57),(R Z5695 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2423 u15 15) u43 43),(R Z6680 u111 111),(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,Z3661⟩,⟨⟨(R u1 Z392 1),Z5376,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1498 u77 77) u94 94),(R (R Z5797 u43 43) u107 107),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6898 u111 111),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4527⟩,⟨⟨(R u80 (R u79 Z785 79) 80),Z5467,(R u80 (R u79 Z785 79) 80),(R u80 (R u79 Z785 79) 80)⟩,⟨Z1822,Z6012,Z1822,Z1822⟩,⟨(R u121 Z2951 121),(R (R Z7257 u75 75) u95 95),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4836⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),Z5575,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6408,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z3321,Z7714,Z3321,Z3321⟩,(R Z4996 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5293,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5718 u43 43) u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2518 57),(R (R Z6769 u28 28) u77 77),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4019⟩,⟨⟨Z470,Z5394,Z470,Z470⟩,⟨(R u1 Z1666 1),Z5823,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2813 126),Z6978,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4639⟩,⟨⟨(R u1 Z830 1),Z5488,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1914,Z6074,Z1914,Z1914⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7508,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4860⟩,⟨⟨Z1067,Z5611,Z1067,Z1067⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6472,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3382,(R Z7749 u28 28),Z3382,Z3382⟩,Z5030⟩⟩,⟨⟨⟨Z163,Z5321,Z163,Z163⟩,⟨(R (R Z1390 u75 75) u95 95),(R (R Z5754 u43 43) u107 107),(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨(R u116 Z2589 116),(R Z6844 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z4239⟩,⟨⟨Z490,(R Z5419 u100 100),Z490,Z490⟩,⟨Z1718,Z5848,Z1718,Z1718⟩,⟨(R (R Z2874 u87 87) u103 103),Z7012,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,Z4748⟩,⟨⟨Z897,Z5516,Z897,Z897⟩,⟨Z1954,(R Z6192 u75 75),Z1954,Z1954⟩,⟨(R u116 Z3105 116),(R Z7578 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4886⟩,⟨⟨Z1112,Z5639,Z1112,Z1112⟩,⟨Z2256,(R Z6538 u28 28),Z2256,Z2256⟩,⟨Z3443,(R (R Z7773 u95 95) u111 111),Z3443,Z3443⟩,Z5209⟩⟩,⟨⟨⟨Z293,(R Z5352 u100 100),Z293,Z293⟩,⟨(R u84 Z1435 84),Z5775,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2658,Z6869,Z2658,Z2658⟩,Z4383⟩,⟨⟨Z588,(R Z5444 u100 100),Z588,Z588⟩,⟨(R Z1760 u100 100),Z5974,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2916 116),(R Z7141 u95 95),(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R (R Z4804 u43 43) u107 107)⟩,⟨⟨(R Z942 u20 20),Z5549,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1990 7),(R (R Z6284 u77 77) u111 111),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z3229 63),Z7639,(R u63 Z3229 63),(R u63 Z3229 63)⟩,Z4947⟩,⟨⟨(R u7 Z1148 7),(R Z5667 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2290 u100 100) u107 107),(R (R Z6592 u95 95) u111 111),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3545,Z7818,Z3545,Z3545⟩,Z5243⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5275,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1265 121),(R Z5702 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R Z6708 u111 111),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,Z3696⟩,⟨⟨(R u65 Z422 65),Z5380,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u63 Z1562 63),(R (R Z5802 u43 43) u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2761,(R Z6906 u75 75),Z2761,Z2761⟩,Z4547⟩,⟨⟨(R u80 (R u79 Z791 79) 80),Z5471,(R u80 (R u79 Z791 79) 80),(R u80 (R u79 Z791 79) 80)⟩,⟨Z1829,Z6026,Z1829,Z1829⟩,⟨(R u121 Z2955 121),(R (R Z7322 u28 28) u77 77),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4842 u100 100)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z5584,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2083,Z6418,Z2083,Z2083⟩,⟨Z3326,(R (R Z7734 u28 28) u95 95),Z3326,Z3326⟩,Z5016⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5300,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1317,Z5728,Z1317,Z1317⟩,⟨(R u121 Z2542 121),Z6795,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4071⟩,⟨⟨Z478,Z5399,Z478,Z478⟩,⟨(R u1 Z1678 1),Z5828,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2821,(R Z6993 u28 28),Z2821,Z2821⟩,Z4667⟩,⟨⟨(R u65 Z854 65),Z5494,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1922 u69 69),(R Z6092 u111 111),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z3022 57),(R Z7527 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4865⟩,⟨⟨(R Z1074 u69 69),(R (R Z5618 u43 43) u107 107),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6494 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3412,(R Z7754 u28 28),Z3412,Z3412⟩,Z5039⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5330,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1421,(R (R Z5758 u43 43) u107 107),Z1421,Z1421⟩,⟨Z2611,(R Z6849 u95 95),Z2611,Z2611⟩,(R Z4267 u100 100)⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z5425,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1729,Z5855,Z1729,Z1729⟩,⟨Z2878,(R (R Z7044 u75 75) u95 95),Z2878,Z2878⟩,(R (R Z4775 u43 43) u107 107)⟩,⟨⟨(R u84 Z903 84),(R Z5524 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1963,(R Z6214 u75 75),Z1963,Z1963⟩,⟨(R u116 Z3117 116),(R Z7591 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4892⟩,⟨⟨(R Z1124 u94 94),Z5644,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2260,(R Z6554 u28 28),Z2260,Z2260⟩,⟨Z3491,(R (R Z7779 u95 95) u111 111),Z3491,Z3491⟩,Z5218⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5358 u100 100),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1439,Z5780,Z1439,Z1439⟩,⟨(R u116 Z2697 116),(R Z6878 u111 111),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z4411⟩,⟨⟨Z609,(R Z5449 u100 100),Z609,Z609⟩,⟨(R Z1764 u100 100),Z5988,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2922 116),(R Z7203 u75 75),(R u116 Z2922 116),(R u116 Z2922 116)⟩,Z4810⟩,⟨⟨Z958,(R (R Z5554 u43 43) u107 107),Z958,Z958⟩,⟨(R u7 Z1996 7),Z6358,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7651 u28 28),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,Z4952⟩,⟨⟨Z1197,(R (R (R Z5672 u43 43) u100 100) u107 107),Z1197,Z1197⟩,⟨(R Z2294 u100 100),(R Z6618 u111 111),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3613,(R Z7827 u111 111),Z3613,Z3613⟩,(R Z5248 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5258,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1219 84),(R (R (R Z5677 u43 43) u100 100) u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6638,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3641,(R Z7847 u111 111),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5364 u43 43) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1464,(R (R Z5789 u43 43) u107 107),Z1464,Z1464⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6890,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z4439⟩,⟨⟨(R (R (R Z673 u16 16) u30 30) u142 142),Z5456,(R (R (R Z673 u16 16) u30 30) u142 142),(R (R (R Z673 u16 16) u30 30) u142 142)⟩,⟨(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),Z5998,(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2940 57),(R (R Z7228 u28 28) u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4824⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5561,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2044,Z6382,Z2044,Z2044⟩,⟨(R u126 Z3304 126),(R Z7690 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩,Z4964⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5282 u43 43) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1276 121),Z5710,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u80 Z2499 80),(R Z6721 u28 28),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3756⟩,⟨⟨Z453,(R (R Z5386 u43 43) u107 107),Z453,Z453⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R Z5808 u43 43) u107 107),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2771,(R Z6926 u77 77),Z2771,Z2771⟩,(R (R Z4591 u43 43) u107 107)⟩,⟨⟨(R u80 Z803 80),(R (R Z5478 u43 43) u107 107),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1879,Z6050,Z1879,Z1879⟩,⟨(R u121 Z2961 121),(R (R Z7357 u28 28) u77 77),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4849⟩,⟨⟨Z1044,(R Z5596 u100 100),Z1044,Z1044⟩,⟨(R u121 Z2119 121),Z6434,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3357,(R Z7741 u28 28),Z3357,Z3357⟩,(R (R Z5022 u43 43) u107 107)⟩⟩,⟨⟨⟨Z87,Z5308,Z87,Z87⟩,⟨(R Z1339 u94 94),Z5739,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 Z2551 121),(R Z6829 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4095⟩,⟨⟨Z483,Z5408,Z483,Z483⟩,⟨(R u65 Z1698 65),Z5839,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2830 63),(R (R Z6998 u28 28) u111 111),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4723⟩,⟨⟨Z882,Z5504,Z882,Z882⟩,⟨Z1931,(R Z6132 u28 28),Z1931,Z1931⟩,⟨(R u121 Z3048 121),(R Z7535 u95 95),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4871 u43 43) u107 107)⟩,⟨⟨Z1082,(R (R Z5623 u43 43) u107 107),Z1082,Z1082⟩,⟨(R Z2185 u110 110),Z6508,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3422,(R Z7762 u28 28),Z3422,Z3422⟩,Z5052⟩⟩,⟨⟨⟨Z267,(R Z5340 u100 100),Z267,Z267⟩,⟨(R u84 Z1428 84),Z5765,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u116 Z2640 116),Z6856,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4303⟩,⟨⟨Z550,Z5433,Z550,Z550⟩,⟨Z1744,Z5866,Z1744,Z1744⟩,⟨(R u116 Z2905 116),(R Z7129 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R (R Z4790 u43 43) u107 107)⟩,⟨⟨Z908,Z5540,Z908,Z908⟩,⟨(R Z1974 u110 110),(R Z6244 u77 77),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3195 126),(R Z7597 u95 95),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4928 u43 43) u107 107)⟩,⟨⟨(R u7 Z1135 7),(R Z5653 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2266 u43 43),(R Z6568 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3503,(R Z7790 u95 95),Z3503,Z3503⟩,Z5227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5266,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5691 u100 100),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R (R (R Z2345 u77 77) u110 110) u111 111),(R Z6664 u111 111),(R (R (R Z2345 u77 77) u110 110) u111 111),(R (R (R Z2345 u77 77) u110 110) u111 111)⟩,Z3647⟩,⟨⟨(R u7 Z344 7),Z5371,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5793 u43 43) u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2735,Z6894,Z2735,Z2735⟩,(R (R (R Z4479 u43 43) u100 100) u107 107)⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R Z5464 u43 43) u107 107),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6006,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u57 Z2947 57),(R (R Z7253 u28 28) u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4832⟩,⟨⟨(R u84 Z1004 84),Z5569,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2054,Z6400,Z2054,Z2054⟩,⟨Z3317,(R Z7696 u28 28),Z3317,Z3317⟩,Z4984⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5289,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1282,Z5714,Z1282,Z1282⟩,⟨(R u57 Z2509 57),(R (R Z6754 u28 28) u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3868⟩,⟨⟨Z462,Z5391,Z462,Z462⟩,⟨(R (R Z1654 u94 94) u95 95),(R (R Z5814 u43 43) u107 107),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u126 Z2807 126),Z6955,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4615 u43 43) u107 107)⟩,⟨⟨(R u1 Z817 1),Z5484,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1902,Z6060,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7378 u77 77),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4854⟩,⟨⟨Z1054,Z5606,Z1054,Z1054⟩,⟨Z2136,(R Z6456 u28 28),Z2136,Z2136⟩,⟨Z3375,(R (R Z7745 u28 28) u111 111),Z3375,Z3375⟩,(R (R Z5026 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5317,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5748,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z6841 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z4115⟩,⟨⟨Z487,Z5413,Z487,Z487⟩,⟨(R u65 Z1704 65),Z5844,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2840 63),(R Z7005 u95 95),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R (R Z4742 u43 43) u107 107)⟩,⟨⟨(R u84 Z891 84),(R (R Z5512 u43 43) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6178 u75 75),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7548,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,Z4877⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5632,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2253,(R Z6524 u111 111),Z2253,Z2253⟩,⟨Z3428,(R Z7769 u95 95),Z3428,Z3428⟩,Z5205⟩⟩,⟨⟨⟨Z290,Z5348,Z290,Z290⟩,⟨Z1432,Z5770,Z1432,Z1432⟩,⟨(R u116 Z2646 116),Z6865,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4359⟩,⟨⟨(R u80 Z584 80),Z5438,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1757,Z5960,Z1757,Z1757⟩,⟨(R u116 Z2911 116),(R (R Z7134 u28 28) u111 111),(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4799⟩,⟨⟨Z917,Z5546,Z917,Z917⟩,⟨(R u7 Z1984 7),(R (R Z6260 u77 77) u95 95),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3204 126),Z7614,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4940 u100 100)⟩,⟨⟨(R u7 Z1143 7),(R Z5660 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2284,(R Z6584 u95 95),Z2284,Z2284⟩,⟨Z3519,Z7798,Z3519,Z3519⟩,Z5237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5271,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1244 57),(R Z5696 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2454,Z6688,Z2454,Z2454⟩,Z3663⟩,⟨⟨(R u1 Z396 1),Z5377,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1554,(R (R Z5798 u43 43) u107 107),Z1554,Z1554⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6900,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4531⟩,⟨⟨(R u80 (R u79 Z787 79) 80),Z5468,(R u80 (R u79 Z787 79) 80),(R u80 (R u79 Z787 79) 80)⟩,⟨Z1823,Z6014,Z1823,Z1823⟩,⟨(R u121 Z2952 121),(R (R Z7258 u75 75) u95 95),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4838 u100 100)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z5579,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z6410 u28 28),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z3322,Z7723,Z3322,Z3322⟩,Z5010⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5294,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5719 u43 43) u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2535 121),(R Z6772 u77 77),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4055⟩,⟨⟨Z472,Z5395,Z472,Z472⟩,⟨(R u1 Z1668 1),Z5824,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2815 126),(R Z6982 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4651⟩,⟨⟨(R u65 Z843 65),Z5490,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6076,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z3018,(R Z7512 u28 28),Z3018,Z3018⟩,Z4862⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5613,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6476,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3384,(R Z7750 u28 28),Z3384,Z3384⟩,Z5032⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5324,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1391 u75 75),(R (R Z5755 u43 43) u107 107),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u116 Z2598 116),(R (R Z6845 u28 28) u111 111),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4243⟩,⟨⟨Z491,Z5421,Z491,Z491⟩,⟨Z1723,Z5850,Z1723,Z1723⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z7018,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,Z4749⟩,⟨⟨Z899,Z5519,Z899,Z899⟩,⟨Z1956,(R (R Z6200 u75 75) u95 95),Z1956,Z1956⟩,⟨(R u116 Z3106 116),(R (R Z7588 u28 28) u95 95),(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4889⟩,⟨⟨Z1118,Z5640,Z1118,Z1118⟩,⟨Z2257,(R Z6542 u28 28),Z2257,Z2257⟩,⟨Z3446,(R Z7775 u95 95),Z3446,Z3446⟩,(R (R Z5213 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5353 u100 100),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1436,Z5776,Z1436,Z1436⟩,⟨Z2665,Z6874,Z2665,Z2665⟩,(R (R Z4387 u43 43) u107 107)⟩,⟨⟨(R u80 Z589 80),(R (R (R Z5445 u43 43) u100 100) u107 107),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R Z1761 u100 100),Z5976,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2917 116),(R (R Z7142 u95 95) u111 111),(R u116 Z2917 116),(R u116 Z2917 116)⟩,Z4805⟩,⟨⟨(R u84 Z945 84),(R (R Z5551 u43 43) u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1992 7),(R Z6292 u77 77),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z3231 63),(R Z7647 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩,Z4948⟩,⟨⟨(R u7 Z1149 7),(R Z5668 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2291 u107 107),(R Z6600 u95 95),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3546,Z7823,Z3546,Z3546⟩,Z5244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5277 u43 43) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1268 121),(R Z5703 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z6713,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,Z3725⟩,⟨⟨(R (R Z436 u75 75) u77 77),(R (R Z5382 u43 43) u107 107),(R (R Z436 u75 75) u77 77),(R (R Z436 u75 75) u77 77)⟩,⟨(R u63 Z1566 63),(R (R Z5803 u43 43) u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2764,(R (R Z6907 u28 28) u75 75),Z2764,Z2764⟩,Z4559⟩,⟨⟨(R u80 (R u79 Z794 79) 80),(R (R Z5473 u43 43) u107 107),(R u80 (R u79 Z794 79) 80),(R u80 (R u79 Z794 79) 80)⟩,⟨Z1831,Z6028,Z1831,Z1831⟩,⟨(R u121 Z2956 121),(R Z7338 u77 77),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4843 u100 100)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z5587 u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u57 Z2089 57),Z6422,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3351,(R (R Z7735 u28 28) u95 95),Z3351,Z3351⟩,Z5017⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5301,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1322,Z5730,Z1322,Z1322⟩,⟨(R u121 Z2544 121),Z6802,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4075 u100 100)⟩,⟨⟨Z479,Z5401,Z479,Z479⟩,⟨(R u65 Z1689 65),Z5829,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2825,(R Z6994 u28 28),Z2825,Z2825⟩,Z4679⟩,⟨⟨(R u65 Z856 65),Z5495,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6100,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7528 u28 28) u111 111),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4866⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R (R Z5619 u43 43) u107 107),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2166,(R Z6496 u28 28),Z2166,Z2166⟩,⟨Z3413,(R Z7755 u28 28),Z3413,Z3413⟩,Z5040⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5332,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1422 84),(R (R Z5759 u43 43) u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2613,(R Z6851 u95 95),Z2613,Z2613⟩,Z4271⟩,⟨⟨(R (R Z518 u15 15) u43 43),Z5426,(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨Z1734,Z5857,Z1734,Z1734⟩,⟨Z2888,(R Z7085 u28 28),Z2888,Z2888⟩,Z4781⟩,⟨⟨(R u84 Z904 84),(R Z5529 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1966,(R Z6216 u75 75),Z1966,Z1966⟩,⟨Z3120,(R Z7592 u28 28),Z3120,Z3120⟩,Z4899⟩,⟨⟨(R Z1126 u94 94),Z5645,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2261,(R Z6556 u28 28),Z2261,Z2261⟩,⟨Z3495,(R Z7781 u95 95),Z3495,Z3495⟩,Z5219⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5359 u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1440 84),Z5781,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6884 u75 75),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z4413⟩,⟨⟨(R Z621 u15 15),(R Z5451 u100 100),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1765,(R Z5990 u28 28),Z1765,Z1765⟩,⟨(R u116 Z2923 116),(R Z7204 u75 75),(R u116 Z2923 116),(R u116 Z2923 116)⟩,Z4811⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5555 u43 43) u107 107),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1997 7),(R Z6362 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7652 u95 95),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,Z4953⟩,⟨⟨(R Z1203 u20 20),(R (R (R Z5673 u43 43) u100 100) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2295,(R Z6620 u111 111),Z2295,Z2295⟩,⟨Z3632,Z7829,Z3632,Z3632⟩,(R (R (R Z5249 u43 43) u100 100) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24327 ok24327)
