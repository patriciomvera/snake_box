import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s35749 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 57349) (lf 57349)) (node (lf 990879889489084556) (lf 8855355973274968883224) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115288703129) (lf 9150503904843137646664) (lf 106115288703129) (lf 106115288703129)) (node (lf 16711950549) (lf 891787499989942280) (lf 16711950549) (lf 16711950549))) (node (node (lf 13490135177) (lf 981868287690473483) (lf 13490135177) (lf 13490135177)) (node (lf 11476983971) (lf 8265123215508996046876) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 9150666041026793046100) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212065) (lf 5903633724897170210836) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1543675923) (lf 981890280943468608) (lf 1543675923) (lf 1543675923)) (node (lf 90068884532267569981440010) (lf 8486340042399976734772) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120453641) (lf 134702523645972) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177933) (lf 891797395594592282) (lf 16175177933) (lf 16175177933))) (node (node (lf 17593863946260) (lf 1080989262411497483) (lf 17593863946260) (lf 17593863946260)) (node (lf 132503030849709) (lf 8265042167208377647162) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040845519) (lf 16442523728) (lf 16040845519) (lf 16040845519)) (node (lf 2105589) (lf 909820588586516522) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1204359) (lf 3309873) (lf 1204359) (lf 1204359)) (node (lf 12819112095) (lf 8486529178191163850776) (lf 12819112095) (lf 12819112095)) (node (lf 104466155454634) (lf 1008916274808094792) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610379350171) (lf 828743704692031500) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 95118293049477) (lf 1035913683047514123) (lf 95118293049477) (lf 95118293049477)) (node (lf 15369281699) (lf 7822230229749414133804) (lf 15369281699) (lf 15369281699)) (node (lf 46734412161093) (lf 1026943867457142880) (lf 46734412161093) (lf 46734412161093)) (node (lf 1035953273856082082) (lf 6494019607249497178132) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 29139004465171) (lf 1035937874518523976) (lf 29139004465171) (lf 29139004465171)) (node (lf 24741830492172) (lf 8486403092794760036404) (lf 24741830492172) (lf 24741830492172)) (node (lf 99739700883462732043010058) (lf 1103473178908606496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194319) (lf 8781442900588476366880) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805780617) (lf 8043483061248158040088) (lf 10805780617) (lf 10805780617)) (node (lf 3959857203) (lf 8855446063959214129210) (lf 3959857203) (lf 3959857203)) (node (lf 101553901283135817486237712) (lf 666607517010395144) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2105585) (lf 111063023091786) (lf 2105585) (lf 2105585)))) (node (node (node (lf 4630683653) (lf 3244369) (lf 4630683653) (lf 4630683653)) (node (lf 53328528744465) (lf 8486313007608072929308) (lf 53328528744465) (lf 53328528744465)) (node (lf 12953575599) (lf 8855392030659290234956) (lf 12953575599) (lf 12953575599)) (node (lf 15101304989) (lf 7453178237092054122508) (lf 15101304989) (lf 15101304989))) (node (node (lf 647215) (lf 1116987273641295879) (lf 647215) (lf 647215)) (node (lf 10847144907794593103878) (lf 7822320301741961707564) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713432342661) (lf 1117024657037197418) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 720658409120333846) (lf 1892455) (lf 1892455))) (node (node (lf 99516339658901) (lf 1026937269984591879) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 954862084163272756) (lf 3288719403) (lf 3288719403)) (node (lf 43985633099844) (lf 1103489671985922086) (lf 43985633099844) (lf 43985633099844)) (node (lf 140753663541484) (lf 1071944679627030560) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 120407194837147) (lf 8486313005409049673752) (lf 120407194837147) (lf 120407194837147)) (node (lf 29140413874196) (lf 8855337980866691924032) (lf 29140413874196) (lf 29140413874196)) (node (lf 14698569875) (lf 720650712538939400) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 999907975236288582) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 106113677861009) (lf 8043681221830785957916) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691389105) (lf 8855419056655101018196) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321423) (lf 765688909446594572) (lf 15101321423) (lf 15101321423))) (node (node (lf 3288473613) (lf 98963160465419) (lf 3288473613) (lf 3288473613)) (node (lf 11879620745) (lf 9150539918246993887276) (lf 11879620745) (lf 11879620745)) (node (lf 98531217785703672605851654) (lf 1103503963624030216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 720660608143589402) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10256524826167014998022) (lf 1080983766396960858) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040452267) (lf 1035926877456089140) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 134702926594110) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 101166210482214) (lf 1859795) (lf 1859795))) (node (node (lf 18143888187405) (lf 8043645190834743672856) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819259543) (lf 9150593972437638709312) (lf 12819259543) (lf 12819259543)) (node (lf 1630359) (lf 792708308187611144) (lf 1630359) (lf 1630359)) (lf 3326223)))) (node (node (node (node (lf 548869) (lf 3162407) (lf 548869) (lf 548869)) (node (lf 2214846491) (lf 8486457120597125791768) (lf 2214846491) (lf 2214846491)) (node (lf 16711688377) (lf 8486457146985404858440) (lf 16711688377) (lf 16711688377)) (node (lf 16711950537) (lf 999873890375827464) (lf 16711950537) (lf 16711950537))) (node (node (lf 352267) (lf 1080947482513244184) (lf 352267) (lf 352267)) (node (lf 15235113123) (lf 8486511165991677591580) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 8855446081551400173658) (lf 13624713411) (lf 13624713411)) (node (lf 17248821409) (lf 6051225691885624573972) (lf 17248821409) (lf 17248821409))) (node (node (lf 10403094675) (lf 1035933476472012864) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 7822284277342989189172) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 57729259970569) (lf 134700107366420) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906480301) (lf 7231862355198526914592) (lf 15906480301) (lf 15906480301))) (node (node (lf 10268893333) (lf 1080990363466727526) (lf 10268893333) (lf 10268893333)) (node (lf 12953460909) (lf 8855337977568157040698) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412361) (lf 5460866824533992112136) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007261) (lf 7305766433879904206896) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1597587) (lf 3309887) (lf 1597587) (lf 1597587)) (node (lf 14966579355) (lf 1035911484293300248) (lf 14966579355) (lf 14966579355)) (node (lf 1564735) (lf 1026930673317609544) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 7453151215494289850380) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 774704907479523460) (lf 810742494416699403) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11611185285) (lf 8486313016404165951532) (lf 11611185285) (lf 11611185285)) (node (lf 46734412128261) (lf 9150621011627589025888) (lf 46734412128261) (lf 46734412128261)) (node (lf 57181383442468) (lf 101165002522644) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 46732801155093) (lf 1080973869248479243) (lf 46732801155093) (lf 46732801155093)) (node (lf 95119232770189) (lf 7822338320538517733428) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410282221763) (lf 1103490771094913056) (lf 120410282221763) (lf 120410282221763)) (node (lf 1080995317645164718) (lf 101165808025632) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1269787) (lf 8855139800492854706200) (lf 1269787) (lf 1269787)) (node (lf 12148170915) (lf 9150611983537613340730) (lf 12148170915) (lf 12148170915)) (node (lf 5704933443) (lf 7305586267904576503816) (lf 5704933443) (lf 5704933443)) (node (lf 17249018049) (lf 130854232637544) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 87046200935750735069642768) (lf 7379535384781250838556) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1564859) (lf 8486511192379956658252) (lf 1564859) (lf 1564859)) (node (lf 8265136760400524181660) (lf 828750301761896460) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 1433745) (lf 900818890580885556) (lf 1433745) (lf 1433745)) (node (lf 15503515811) (lf 8486403088396713525292) (lf 15503515811) (lf 15503515811)) (node (lf 125908377247941) (lf 1103466580228128776) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 101165136740374) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 117110136316053) (lf 116555346771979) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154468903) (lf 8486484157588052852788) (lf 3154468903) (lf 3154468903)) (node (lf 121509793849541) (lf 1103512761730449446) (lf 121509793849541) (lf 121509793849541)) (node (lf 140753663541424) (lf 765702101975515172) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 102815008776339) (lf 7084387477402337886232) (lf 102815008776339) (lf 102815008776339)) (node (lf 1098979476296319140) (lf 9150503900445091135552) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 46734747664404) (lf 7453223270889304653832) (lf 46734747664404) (lf 46734747664404)) (node (lf 3260681) (lf 8781650087062056714310) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1368199) (lf 116557292929035) (lf 1368199) (lf 1368199)) (node (lf 8264866511433774596240) (lf 900805694495195164) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 141300197744817) (lf 1008922871877861460) (lf 141300197744817) (lf 141300197744817)) (node (lf 14967070879) (lf 882806691430170636) (lf 14967070879) (lf 14967070879))) (node (node (lf 5435957257) (lf 864793387331960843) (lf 5435957257) (lf 5435957257)) (node (lf 101166882275492) (lf 8486511174787770613804) (lf 101166882275492) (lf 101166882275492)) (node (lf 127007083520195) (lf 1103472078054785036) (lf 127007083520195) (lf 127007083520195)) (node (lf 66528037642341) (lf 7231889373497756303386) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1252017190627065862) (lf 1117012562409111563) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1450033) (lf 1116991671688314932) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 16443179112) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 891803991053746214) (lf 2040053) (lf 2040053))) (node (node (lf 17594132365324) (lf 9150449835259330035736) (lf 17594132365324) (lf 17594132365324)) (node (lf 104465954128022) (lf 9150611986836148224064) (lf 104465954128022) (lf 104465954128022)) (node (lf 122059885166742) (lf 101164197216264) (lf 122059885166742) (lf 122059885166742)) (lf 3227927)))) (node (node (node (node (lf 286739) (lf 3309863) (lf 286739) (lf 286739)) (node (lf 2080595991) (lf 8265123213309972791320) (lf 2080595991) (lf 2080595991)) (node (lf 32439015923739) (lf 8265123239698251857992) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117015867118911640) (lf 1071931485487693832) (lf 1117015867118911640) (lf 1117015867118911640))) (node (node (lf 80999653353768227677749252) (lf 810733698323546123) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 29140078338053) (lf 8855464061865049227292) (lf 29140078338053) (lf 29140078338053)) (node (lf 14161600707) (lf 9150612001129799385178) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 6125039689778361270292) (lf 7181475939) (lf 7181475939))) (node (node (lf 12013723795) (lf 1116998268757737483) (lf 12013723795) (lf 12013723795)) (node (lf 102266259726498) (lf 864790091615698996) (lf 102266259726498) (lf 102266259726498)) (node (lf 13490495625) (lf 1103478675795738646) (lf 13490495625) (lf 13490495625)) (node (lf 62129856929871) (lf 7231871362397781671968) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12416393367) (lf 131950455947370) (lf 12416393367) (lf 12416393367)) (node (lf 132504104607917) (lf 9150503897146556252218) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843418185) (lf 7305541231908302716936) (lf 62127843418185) (lf 62127843418185)) (node (lf 17248805055) (lf 891820490707484740) (lf 17248805055) (lf 17248805055)))) (node (node (node (lf 872488965) (lf 3162439) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843104918) (lf 9150666008041444212760) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1432179870104141854) (lf 8855473093253559795784) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 990912328639266970) (lf 8781316788803793485836) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 918828892453707908) (lf 918828887084204043) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15369281669) (lf 7379535393577343860780) (lf 15369281669) (lf 15369281669)) (node (lf 112713432342723) (lf 8855473108646722584676) (lf 112713432342723) (lf 112713432342723)) (node (lf 130307497681061) (lf 891794097059708948) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 46732801122309) (lf 1026932871938015243) (lf 46732801122309) (lf 46732801122309)) (node (lf 130304007577741) (lf 8486421107193269551156) (lf 130304007577741) (lf 130304007577741)) (node (lf 119860593524939) (lf 1103473179177041956) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129856716849) (lf 882793494874718240) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 50031738724379) (lf 8043555118842196099096) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466515) (lf 9150666026733141884986) (lf 1466515) (lf 1466515)) (node (lf 1745107) (lf 828747002958528520) (lf 1745107) (lf 1745107)) (node (lf 3162371) (lf 891820483728162884) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 123705863954589) (lf 9150422815860589019164) (lf 123705863954589) (lf 123705863954589)) (node (lf 1564831) (lf 9150611993433217990732) (lf 1564831) (lf 1564831)) (node (lf 12913153249393756454942) (lf 828752500785184780) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1695879) (lf 954862086109429812) (lf 1695879) (lf 1695879)) (node (lf 15503515811) (lf 7822338316140471222316) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172896167502018) (lf 1103475376321282056) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143297191) (lf 882787997316579350) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 117110136283269) (lf 1117009263874179083) (lf 117110136283269) (lf 117110136283269)) (node (lf 7449468967) (lf 8412724202890844700724) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 1103486374122078256) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 101166076461092) (lf 974899) (lf 974899))) (node (node (lf 981871590655615122) (lf 8043618169236979400728) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1098979476296204436) (lf 8486457142587358347328) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832804037) (lf 747672310303211528) (lf 14832804037) (lf 14832804037)) (lf 3195149))) (node (node (node (lf 79791760533807327459983364) (lf 702645113813434392) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1335331) (lf 8855355975473992138780) (lf 1335331) (lf 1335331)) (node (lf 141300197695649) (lf 1026937270387376212) (lf 141300197695649) (lf 141300197695649)) (node (lf 1826975) (lf 7453367388276404027404) (lf 1826975) (lf 1826975))) (node (node (lf 9731940489) (lf 1026922976333217803) (lf 9731940489) (lf 9731940489)) (node (lf 101166882259080) (lf 9150611975841031946284) (lf 101166882259080) (lf 101166882259080)) (node (lf 15503777987) (lf 134702523580428) (lf 15503777987) (lf 15503777987)) (node (lf 13282160193960349040712) (lf 765696606027989018) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1237139) (lf 1035951066443415563) (lf 1237139) (lf 1237139)) (node (lf 62126769446957) (lf 8043645209526441345082) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989319) (lf 1103490773510832196) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 828759099868315690) (lf 8121147495) (lf 8121147495))) (node (node (lf 86322065875085) (lf 8265042148516679974936) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526453) (lf 9150666030031676768320) (lf 12953526453) (lf 12953526453)) (node (lf 1745049) (lf 855758701360300040) (lf 1745049) (lf 1745049)) (lf 3162395)))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1106053) (lf 1106053)) (node (lf 6375596055) (lf 8412724187497681911832) (lf 6375596055) (lf 6375596055)) (node (lf 32438948806682) (lf 8855419050058031251528) (lf 32438948806682) (lf 32438948806682)) (node (lf 51683154083914) (lf 6051198665889813790732) (lf 51683154083914) (lf 51683154083914))) (node (node (lf 86321394720901) (lf 954848891969896476) (lf 86321394720901) (lf 86321394720901)) (node (lf 10773348923200854310916) (lf 1116978477548781596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8338874188302428700867) (lf 1080983764853407834) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789635) (lf 720657311219318804) (lf 15369789635) (lf 15369789635))) (node (node (lf 7748434236364146507923) (lf 954873077803057163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 24741897609229) (lf 7822320306140008218676) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829040083011) (lf 134700241584150) (lf 58829040083011) (lf 58829040083011)) (node (lf 13503521126143666798638) (lf 828755800662294560) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 101715094446217) (lf 1117024658043895920) (lf 101715094446217) (lf 101715094446217)) (node (lf 16174686353) (lf 9150566947541339553850) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192777) (lf 5903624711100845686792) (lf 62128917192777) (lf 62128917192777)) (node (lf 17181687998) (lf 108863999836230) (lf 17181687998) (lf 17181687998)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 1409392645) (lf 1409392645)) (node (lf 35736342732825) (lf 7379508363183486566428) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691405471) (lf 9150666034429723279432) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853197) (lf 6125012663782550487052) (lf 14832853197) (lf 14832853197))) (node (node (lf 253963) (lf 1026915279751708683) (lf 253963) (lf 253963)) (node (lf 125906229436549) (lf 7822284272944942678060) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311491) (lf 9150666049822886068324) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099008066820260004) (lf 828747003898052630) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 99516339626131) (lf 1080976068271767563) (lf 99516339626131) (lf 99516339626131)) (node (lf 1062946280693907596) (lf 8043735278220454035508) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535388921925) (lf 134701180911652) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129789599792) (lf 909815091028377632) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 85232590831888008332066826) (lf 7527082313574408159256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 29140480991253) (lf 8265042170506912530496) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794259) (lf 6272613635771236352008) (lf 1794259) (lf 1794259)) (node (lf 3252619) (lf 999906875724660804) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7231862348606289805445) (lf 3309935) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 123705863938201) (lf 8486367050803601473564) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362584096) (lf 1117004865827848268) (lf 4362584096) (lf 4362584096)) (node (lf 15101321435) (lf 7231889365801174908940) (lf 15101321435) (lf 15101321435))) (node (node (lf 927837191354318982) (lf 1008905281637974068) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12416589991) (lf 8412670155297269645356) (lf 12416589991) (lf 12416589991)) (node (lf 8412670172895966150788) (lf 1103489669972656136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130857387475110) (lf 999881586957221910) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 7822230218758660702340) (lf 1035947770123173978) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819243183) (lf 8486529193584326639668) (lf 12819243183) (lf 12819243183)) (node (lf 1062962225558880396) (lf 134701986218032) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 64877763379250) (lf 8191246171619522560036) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1286173) (lf 837753100688637976) (lf 1286173) (lf 1286173)) (node (lf 12819308711) (lf 8855419045659984740416) (lf 12819308711) (lf 12819308711)) (node (lf 1728711) (lf 7453250292487068925960) (lf 1728711) (lf 1728711)) (lf 3211535))) (node (node (node (lf 13490004101) (lf 900803497418096664) (lf 13490004101) (lf 13490004101)) (node (lf 11208532131) (lf 8486457122796149047324) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620231119008) (lf 8855473099850629562452) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6510329888) (lf 891789699013197836) (lf 6510329888) (lf 6510329888))) (node (node (lf 11879456905) (lf 900825487650652224) (lf 11879456905) (lf 11879456905)) (node (lf 58827831894059) (lf 9150666019036560490540) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535120453701) (lf 1103469879568367636) (lf 44535120453701) (lf 44535120453701)) (node (lf 60480320978986) (lf 101165405372442) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 13745439023113) (lf 1117015860944044043) (lf 13745439023113) (lf 13745439023113)) (node (lf 11216124835161333678096) (lf 9150449853951027707962) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966972619) (lf 1103503967784779846) (lf 14966972619) (lf 14966972619)) (node (lf 991350) (lf 101166479114282) (lf 991350) (lf 991350))) (node (node (lf 121506840682645) (lf 9150485864056349065240) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953526425) (lf 8412634141893413404744) (lf 12953526425) (lf 12953526425)) (node (lf 2040009) (lf 882780300735184904) (lf 2040009) (lf 2040009)) (lf 3178785))))) (node (node (node (node (node (lf 90117) (lf 3195173) (lf 90117) (lf 90117)) (node (lf 990878240020267148) (lf 9150503878454858579992) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12416622745) (lf 8043735289215570313288) (lf 12416622745) (lf 12416622745)) (node (lf 15101239449) (lf 8781541966586139164680) (lf 15101239449) (lf 15101239449))) (node (node (lf 7379382255801213173892) (lf 1008889888475185176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12013854883) (lf 8855419025868775440412) (lf 12013854883) (lf 12013854883)) (node (lf 5033730115) (lf 8412724223781565628506) (lf 5033730115) (lf 5033730115)) (node (lf 17248821471) (lf 828744804740546580) (lf 17248821471) (lf 17248821471))) (node (node (lf 1812111379) (lf 981890277923356683) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 9150422829054728552500) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259986953) (lf 1103489670777962516) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177901) (lf 6125057710773940551712) (lf 16175177901) (lf 16175177901))) (node (node (lf 17593863946248) (lf 1117018059967332359) (lf 17593863946248) (lf 17593863946248)) (node (lf 12953460911) (lf 8412616119798322495546) (lf 12953460911) (lf 12953460911)) (node (lf 1071978770998051014) (lf 134706147213392) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2105581) (lf 8191264189316566958122) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1335431) (lf 3326257) (lf 1335431) (lf 1335431)) (node (lf 14966595743) (lf 1026904285038542872) (lf 14966595743) (lf 14966595743)) (node (lf 104466155454618) (lf 8855446071655795523656) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610245066955) (lf 7010429357724455305228) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 112710479093893) (lf 1116978477548142599) (lf 112710479093893) (lf 112710479093893)) (node (lf 125905692565667) (lf 8043591158634331406380) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505183301) (lf 8855464099248444571744) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 7453250299084138692628) (lf 1876069) (lf 1876069))) (node (node (lf 46732801122323) (lf 109958276907019) (lf 46732801122323) (lf 46732801122323)) (node (lf 26391299260428) (lf 900818888634728500) (lf 26391299260428) (lf 26391299260428)) (node (lf 99740291179273090748661770) (lf 1103478676466827296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194287) (lf 891813892027105312) (lf 16175194287) (lf 16175194287))) (node (node (lf 12416458905) (lf 8412417942723020161048) (lf 12416458905) (lf 12416458905)) (node (lf 3557187603) (lf 9150593969139103825978) (lf 3557187603) (lf 3557187603)) (node (lf 101553901350691461298454544) (lf 666607518621007880) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2105569) (lf 111063023288394) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4630814725) (lf 3342673) (lf 4630814725) (lf 4630814725)) (node (lf 53330676293657) (lf 810733701947621404) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575583) (lf 9150539935839179931724) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 693631313797922828) (lf 14832804045) (lf 14832804045))) (node (node (lf 81605370723245044590002182) (lf 1116987273641295883) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1324114368157466630) (lf 8043681230626878980140) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 125908377215173) (lf 1103458883646619656) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616135) (lf 720658410730946582) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 117108525703317) (lf 1026937269984591883) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 8855392017465150701620) (lf 3288719399) (lf 3288719399)) (node (lf 43985633099788) (lf 1103490771497566246) (lf 43985633099788) (lf 43985633099788)) (node (lf 1153054011731837104) (lf 1071944679627227168) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 102814874558611) (lf 810731502924365848) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557064724) (lf 9150485886046581620800) (lf 3557064724) (lf 3557064724)) (node (lf 1744981) (lf 720650714149552136) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 108858631127110) (lf 3178761) (lf 3178761)))) (node (node (node (lf 581639) (lf 83571943604235) (lf 581639) (lf 581639)) (node (lf 123705863905425) (lf 8265042150715703230492) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691389089) (lf 9150566961834990714964) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321375) (lf 8781415867995595816972) (lf 15101321375) (lf 15101321375))) (node (node (lf 5435957261) (lf 1080962874132037643) (lf 5435957261) (lf 5435957261)) (node (lf 12416491657) (lf 8486484153190006341676) (lf 12416491657) (lf 12416491657)) (node (lf 12027736546106405347334) (lf 134699302060040) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66528037642343) (lf 6272631660065350516762) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10256524826167014998022) (lf 1080983764853276683) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819226791) (lf 8855473082258443518004) (lf 12819226791) (lf 12819226791)) (node (lf 5436465227) (lf 134703329247300) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 101166210678822) (lf 1859763) (lf 1859763))) (node (node (lf 17594132414484) (lf 8412580072309605793816) (lf 17594132414484) (lf 17594132414484)) (node (lf 12013854871) (lf 8486529200181396406336) (lf 12013854871) (lf 12013854871)) (node (lf 14967005383) (lf 882806691161735176) (lf 14967005383) (lf 14967005383)) (lf 3277077)))) (node (node (node (node (lf 155659) (lf 3211559) (lf 155659) (lf 155659)) (node (lf 2214846487) (lf 954846691000483864) (lf 2214846487) (lf 2214846487)) (node (lf 16711622809) (lf 954873079279550536) (lf 16711622809) (lf 16711622809)) (node (lf 15101141145) (lf 74773770665992) (lf 15101141145) (lf 15101141145))) (node (node (lf 614411) (lf 1116976279532273688) (lf 614411) (lf 614411)) (node (lf 8338730055520019054755) (lf 9150593952646429409308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 9150593986731289870426) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564941984) (lf 828747003763834900) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 12013707411) (lf 1035933474257109003) (lf 12013707411) (lf 12013707411)) (node (lf 95669055742114) (lf 8043645206227906461748) (lf 95669055742114) (lf 95669055742114)) (node (lf 57729796874249) (lf 1103512760522489876) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080994217999302828) (lf 7305649331493499338784) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 101715631349911) (lf 1080990361923141643) (lf 101715631349911) (lf 101715631349911)) (node (lf 11879686289) (lf 9150485882748046737466) (lf 11879686289) (lf 11879686289)) (node (lf 62127843434569) (lf 5903588682303826657288) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941725) (lf 891809488611885104) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 12819095703) (lf 8855473066865280729112) (lf 12819095703) (lf 12819095703)) (node (lf 35738356244527) (lf 8855464086054305038408) (lf 35738356244527) (lf 35738356244527)) (node (lf 999920078253867210) (lf 666609716033650700) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 918820095555379332) (lf 864785690750451723) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15369347237) (lf 810742498040643628) (lf 15369347237) (lf 15369347237)) (node (lf 55530505150469) (lf 1080987063388291168) (lf 55530505150469) (lf 55530505150469)) (node (lf 55531914428452) (lf 101165002719252) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 29139004465157) (lf 1117002666804314119) (lf 29139004465157) (lf 29139004465157)) (node (lf 130303739125925) (lf 8043699249423435006004) (lf 130303739125925) (lf 130303739125925)) (node (lf 120410416439491) (lf 134700912476192) (lf 120410416439491) (lf 120410416439491)) (node (lf 1974385) (lf 7305793446681575456800) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 9150287705672744402968) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148170899) (lf 9150620990736868098106) (lf 12148170899) (lf 12148170899)) (node (lf 5704933395) (lf 675614716265152520) (lf 5704933395) (lf 5704933395)) (node (lf 17248952545) (lf 7305793463174249873470) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221568645) (lf 3342687) (lf 13221568645) (lf 13221568645)) (node (lf 87046201075363972919787536) (lf 7527109337371195686940) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12819325103) (lf 9150593979034708475980) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 7453205258689818394636) (lf 1826911) (lf 1826911))) (node (node (lf 1695889) (lf 900818886352863243) (lf 1695889) (lf 1695889)) (node (lf 1433767) (lf 900814490588217388) (lf 1433767) (lf 1433767)) (node (lf 117111747289221) (lf 1103469878763061256) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526599) (lf 999900282413105174) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 99516339626117) (lf 1080980466318344199) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228243499) (lf 981883681927544884) (lf 4228243499) (lf 4228243499)) (node (lf 130305886871749) (lf 1103478677137915946) (lf 130305886871749) (lf 130305886871749)) (node (lf 140753663525040) (lf 8191120070829955956772) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 120409073901723) (lf 7379535382582227583000) (lf 120409073901723) (lf 120409073901723)) (node (lf 1098979476296319124) (lf 8043735284817523802176) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5704810516) (lf 738665112659066888) (lf 5704810516) (lf 5704810516)) (node (lf 3293449) (lf 111057654382666) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1630343) (lf 123154362793995) (lf 1630343) (lf 1630343)) (node (lf 8265006124671624773784) (lf 8855337961075482624028) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197744801) (lf 8855446078252865290324) (lf 141300197744801) (lf 141300197744801)) (node (lf 14967070927) (lf 909828289194442764) (lf 14967070927) (lf 14967070927))) (node (node (lf 3288604689) (lf 918836583665713163) (lf 3288604689) (lf 3288604689)) (node (lf 96768164659336) (lf 8855446056262632734764) (lf 96768164659336) (lf 96768164659336)) (node (lf 127007486189767) (lf 1103473177566429196) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454227529) (lf 7305676349792728727578) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10268893331) (lf 1026943869403299936) (lf 10268893331) (lf 10268893331)) (node (lf 35737416622125) (lf 9150666023434607001652) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302214727) (lf 134706147819630) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 891803992664358950) (lf 2007269) (lf 2007269))) (node (node (lf 88521223397525) (lf 7527172385566955733016) (lf 88521223397525) (lf 88521223397525)) (node (lf 101167016493206) (lf 1035933474525855808) (lf 101167016493206) (lf 101167016493206)) (node (lf 1843413) (lf 999900281473581064) (lf 1843413) (lf 1843413)) (lf 3277079)))) (node (node (node (node (lf 548883) (lf 3326247) (lf 548883) (lf 548883)) (node (lf 4228112411) (lf 981868288764755992) (lf 4228112411) (lf 4228112411)) (node (lf 34088820293674) (lf 8412697192288196706376) (lf 34088820293674) (lf 34088820293674)) (node (lf 1794139) (lf 5534689831825006821388) (lf 1794139) (lf 1794139))) (node (node (lf 81000833945388945089052676) (lf 837755296490422283) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 55528894341157) (lf 9150611967044938924060) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235342531) (lf 1035947768177016922) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 828750302298767380) (lf 7181492323) (lf 7181492323))) (node (node (lf 14161207443) (lf 918844284206678088) (lf 14161207443) (lf 14161207443)) (node (lf 1417261) (lf 8855301945472603127860) (lf 1417261) (lf 1417261)) (node (lf 110514207752328) (lf 1103489670912180246) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129856929839) (lf 7305658338692754096160) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 88520954912905) (lf 131948912394251) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030833297) (lf 9150539925943575281722) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192781) (lf 7453115184498247565320) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040845503) (lf 909834889216999492) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 1409359877) (lf 1409359877)) (node (lf 1318945) (lf 7379472334386467536924) (lf 1318945) (lf 1318945)) (node (lf 1432179320012783646) (lf 9150620998433449492552) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 999919527894007962) (lf 5903633720499123699724) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 139275) (lf 954857684640038923) (lf 139275) (lf 139275)) (node (lf 99517413499013) (lf 8264979109117012951084) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853827) (lf 9150621013826612281444) (lf 117111478853827) (lf 117111478853827)) (node (lf 125909316706469) (lf 909808493958610964) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 83418980732527781374738436) (lf 1035940071326973963) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 130303739076749) (lf 918833287144243252) (lf 130303739076749) (lf 130303739076749)) (node (lf 119860459299010) (lf 1103475378200330276) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129454063665) (lf 891800692518862880) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 50031738740763) (lf 8264916047727113371672) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824099) (lf 7527172407557188288576) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 7305604282303086018568) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 8191246189211708604484) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 106113677910169) (lf 7379562406379015110684) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581121) (lf 1035940071595622476) (lf 1581121) (lf 1581121)) (node (lf 1576312102422429726) (lf 7453223273088327909388) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 1433759) (lf 954862082686615563) (lf 1433759) (lf 1433759)) (node (lf 11879637157) (lf 9150503889449974857772) (lf 11879637157) (lf 11879637157)) (node (lf 7822338331541218279556) (lf 1103478674856214536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130857387704518) (lf 891795194960723990) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 6641530511650192507012) (lf 1008926169741606923) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 8486511179185817124916) (lf 7449600047) (lf 7449600047)) (node (lf 130305886822541) (lf 1103489672657010736) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 7305793448880598712356) (lf 811091) (lf 811091))) (node (node (lf 981886983952629915) (lf 8264979098121896673304) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819308723) (lf 954868681233039424) (lf 12819308723) (lf 12819308723)) (node (lf 14832803989) (lf 747672311913824264) (lf 14832803989) (lf 14832803989)) (lf 3244301))) (node (node (node (lf 9740205138888510980100) (lf 810731504870522904) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 2617548835) (lf 9150503880653881835548) (lf 2617548835) (lf 2617548835)) (node (lf 141300197630113) (lf 8855464092651374805076) (lf 141300197630113) (lf 141300197630113)) (node (lf 1843297) (lf 882782498147827724) (lf 1843297) (lf 1843297))) (node (node (lf 10805715085) (lf 1035930175722176523) (lf 10805715085) (lf 10805715085)) (node (lf 1400875) (lf 8855473077860397006892) (lf 1400875) (lf 1400875)) (node (lf 15503843527) (lf 1103490769752735756) (lf 15503843527) (lf 15503843527)) (node (lf 61030076801099) (lf 7453277323980437848090) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1302679) (lf 123152416636939) (lf 1302679) (lf 1302679)) (node (lf 62126769446929) (lf 8265006138411358617658) (lf 62126769446929) (lf 62126769446929)) (node (lf 7449731143) (lf 134703328395332) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 7305703380186586021930) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230805) (lf 8412616101106624823320) (lf 121506572230805) (lf 121506572230805)) (node (lf 1515701) (lf 7822338331533634011208) (lf 1515701) (lf 1515701)) (node (lf 1843401) (lf 855758702970912776) (lf 1843401) (lf 1843401)) (lf 3195163)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 6375858207) (lf 8486511163792654336024) (lf 6375858207) (lf 6375858207)) (node (lf 105015911276699) (lf 9150566955237920948296) (lf 105015911276699) (lf 105015911276699)) (node (lf 51683154083866) (lf 6124985642184786214924) (lf 51683154083866) (lf 51683154083866))) (node (node (lf 95118293082253) (lf 954848888546885643) (lf 95118293082253) (lf 95118293082253)) (node (lf 10773348927598900822020) (lf 9150666010240467468316) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1613893) (lf 1117012562409242714) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 6272631656766815633428) (lf 15369789603) (lf 15369789603))) (node (node (lf 1220629) (lf 1008916276754251848) (lf 1220629) (lf 1220629)) (node (lf 26941055082509) (lf 8043681235024925491252) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979623499) (lf 1103512760656707606) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503521126143398363182) (lf 7453250305681208459296) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10268876937) (lf 1117024657037197323) (lf 10268876937) (lf 10268876937)) (node (lf 132504104607889) (lf 8412724206189379584058) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750363153) (lf 828743704423596040) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753462083774) (lf 999907981276201030) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 2483134469) (lf 3195211) (lf 2483134469) (lf 2483134469)) (node (lf 53328528777241) (lf 7527082315773431414812) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575611) (lf 8265096220299510841420) (lf 12953575611) (lf 12953575611)) (node (lf 14832853149) (lf 6272586616372495335436) (lf 14832853149) (lf 14832853149))) (node (node (lf 385035) (lf 94565113888779) (lf 385035) (lf 385035)) (node (lf 8412526040113556504708) (lf 8412580083304722071596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182403) (lf 1080990361923174502) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099004218327990436) (lf 6125039690877872898070) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 117108525670547) (lf 1117004865827602439) (lf 117108525670547) (lf 117108525670547)) (node (lf 1062944631225090188) (lf 8265096207105371308084) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388921869) (lf 134701181108260) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129386946608) (lf 909815092638990368) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 85232590957989897410068490) (lf 7822230218754297856024) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 29140413874196) (lf 8412616123096857378880) (lf 29140413874196) (lf 29140413874196)) (node (lf 1728707) (lf 828750301493461000) (lf 1728707) (lf 1728707)) (node (lf 3260675) (lf 107759119499332) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (node (lf 106113677893777) (lf 9150449837458353291292) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738289045536) (lf 9150666036628746534988) (lf 35738289045536) (lf 35738289045536)) (node (lf 15101321423) (lf 7305676342096147333132) (lf 15101321423) (lf 15101321423))) (node (node (lf 1187857) (lf 1026919677798285323) (lf 1187857) (lf 1187857)) (node (lf 11879637129) (lf 8486457131592242069548) (lf 11879637129) (lf 11879637129)) (node (lf 8412670172896167501956) (lf 1103490769484300296) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1071983720075411622) (lf 82470352060438) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7822230220957683957892) (lf 1035947767908483083) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040468655) (lf 1026919678201331764) (lf 16040468655) (lf 16040468655)) (node (lf 1062970472097464460) (lf 1103503966308384816) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007267) (lf 891802893152731172) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236565) (lf 8855274908481676066840) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819308695) (lf 9150566950839874437184) (lf 12819308695) (lf 12819308695)) (node (lf 1728663) (lf 765686708812726280) (lf 1728663) (lf 1728663)) (lf 3244303))) (node (node (node (lf 10268844169) (lf 918817895927611416) (lf 10268844169) (lf 10268844169)) (node (lf 11476967587) (lf 954848890023739420) (lf 11476967587) (lf 11476967587)) (node (lf 1153027620231053472) (lf 9150621005030519259220) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 53332622835744) (lf 909804095912099852) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 11879587985) (lf 918839882200645643) (lf 11879587985) (lf 11879587985)) (node (lf 58827831861283) (lf 7379535397975390371892) (lf 58827831861283) (lf 58827831861283)) (node (lf 57729259987013) (lf 1103472078591655956) (lf 57729259987013) (lf 57729259987013)) (node (lf 60480320782378) (lf 7305793443383040573466) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 18143619768329) (lf 1035953265466703879) (lf 18143619768329) (lf 18143619768329)) (node (lf 11216124835161333661712) (lf 7527172404258653405242) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16040714443) (lf 134703462809670) (lf 16040714443) (lf 16040714443)) (node (lf 991336) (lf 7453367404769078444074) (lf 991336) (lf 991336))) (node (node (lf 121506840682637) (lf 7822338305145354944536) (lf 121506840682637) (lf 121506840682637)) (node (lf 1515673) (lf 8486421118188385828936) (lf 1515673) (lf 1515673)) (node (lf 1646745) (lf 7453376393276635529224) (lf 1646745) (lf 1646745)) (lf 3211553))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 155653) (lf 155653)) (node (lf 990879889489035404) (lf 8043735262827291246616) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 16711622837) (lf 8265096218100487585864) (lf 16711622837) (lf 16711622837)) (node (lf 14295834777) (lf 909801896888844296) (lf 14295834777) (lf 14295834777))) (node (node (lf 106507) (lf 1026904286984699928) (lf 106507) (lf 106507)) (node (lf 15235080355) (lf 9150566931048665137180) (lf 15235080355) (lf 15235080355)) (node (lf 5033746499) (lf 8486511200076538052698) (lf 5033746499) (lf 5033746499)) (node (lf 15101321377) (lf 675621313334919188) (lf 15101321377) (lf 15101321377))) (node (node (lf 1812127763) (lf 1026926277217255488) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 7379562419573154644020) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729796874309) (lf 1103490770289606676) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676941) (lf 6272631663363885400096) (lf 15906676941) (lf 15906676941))) (node (node (lf 17593863929864) (lf 1117018059967332363) (lf 17593863929864) (lf 17593863929864)) (node (lf 16174686383) (lf 8486403096093294919738) (lf 16174686383) (lf 16174686383)) (node (lf 53331750412365) (lf 134705073422430) (lf 53331750412365) (lf 53331750412365)) (node (lf 2105565) (lf 909820590197129258) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1597575) (lf 3162431) (lf 1597575) (lf 1597575)) (node (lf 10671579287) (lf 8855464059666025971736) (lf 10671579287) (lf 10671579287)) (node (lf 104466155389082) (lf 9150593976835685220424) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245066907) (lf 7231790286609372577804) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 112711552835717) (lf 1116978478555529244) (lf 112711552835717) (lf 112711552835717)) (node (lf 125906229436579) (lf 8264952087519248678956) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042054213) (lf 9150612004428334268512) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 828759098391920660) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 29139004497941) (lf 1080973869248479239) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390292645) (lf 8855337974269622157364) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813212455107) (lf 134702523744288) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040911055) (lf 101165807829024) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416393353) (lf 8486204919017992585240) (lf 12416393353) (lf 12416393353)) (node (lf 1482931) (lf 8486529196882861523002) (lf 1482931) (lf 1482931)) (node (lf 1728595) (lf 5903633718300100444168) (lf 1728595) (lf 1728595)) (node (lf 2105537) (lf 12348883024) (lf 2105537) (lf 2105537)))) (node (node (node (lf 9463472261) (lf 3211615) (lf 9463472261) (lf 9463472261)) (node (lf 53330676293649) (lf 8855247889082935050268) (lf 53330676293649) (lf 53330676293649)) (node (lf 12819325103) (lf 8855419052257054507084) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 8781343810401557757964) (lf 14832803997) (lf 14832803997))) (node (node (lf 1187975) (lf 864790093561856052) (lf 1187975) (lf 1187975)) (node (lf 1324114368627269638) (lf 8265042159511796252716) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 117111478853765) (lf 1103463281693196296) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616103) (lf 828752501456273430) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 99516071190661) (lf 1035944471588290644) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228259887) (lf 9150539922645040398388) (lf 4228259887) (lf 4228259887)) (node (lf 42336164282380) (lf 134701315129382) (lf 42336164282380) (lf 42336164282380)) (node (lf 132507124990128) (lf 828755800930730020) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 120407060603027) (lf 8855247886883911794712) (lf 120407060603027) (lf 120407060603027)) (node (lf 99517816152213) (lf 7822338327135587500096) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704925252) (lf 6272631650169745866760) (lf 5704925252) (lf 5704925252)) (node (lf 3211529) (lf 1071965570347958342) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122439) (lf 98965106622475) (lf 1122439) (lf 1122439)) (node (lf 123708011454617) (lf 8412616103305648078876) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744825) (lf 8412724220483030745172) (lf 141300197744825) (lf 141300197744825)) (node (lf 14967070927) (lf 828759097855049740) (lf 14967070927) (lf 14967070927))) (node (node (lf 2214731785) (lf 1116991671687872519) (lf 2214731785) (lf 2214731785)) (node (lf 12416589961) (lf 9150566939844758159404) (lf 12416589961) (lf 12416589961)) (node (lf 12027736546106338197510) (lf 1103512759717183496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454243913) (lf 7453223280784909303834) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1252013892092182534) (lf 1117012562409111559) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 16040452263) (lf 9150620987438333214772) (lf 16040452263) (lf 16040452263)) (node (lf 5436465223) (lf 134703463465030) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 1071957877524906022) (lf 1728691) (lf 1728691))) (node (node (lf 17594132414476) (lf 8486367048604578218008) (lf 17594132414476) (lf 17594132414476)) (node (lf 12819161239) (lf 1026926275271098432) (lf 12819161239) (lf 12819161239)) (node (lf 14967005335) (lf 891813890416492552) (lf 14967005335) (lf 14967005335)) (lf 3162391)))) (node (node (node (node (lf 286731) (lf 3227943) (lf 286731) (lf 286731)) (node (lf 4228128799) (lf 8855392002071987912728) (lf 4228128799) (lf 4228128799)) (node (lf 1531963) (lf 8855392028460266979400) (lf 1531963) (lf 1531963)) (node (lf 16711950489) (lf 1071931485487497224) (lf 16711950489) (lf 16711950489))) (node (node (lf 1155085) (lf 1116976278524854283) (lf 1155085) (lf 1155085)) (node (lf 1351717) (lf 8486529180390187106332) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 8486529214475047567450) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 693635711844433940) (lf 1859683) (lf 1859683))) (node (node (lf 14161191059) (lf 1080969472745799744) (lf 14161191059) (lf 14161191059)) (node (lf 102266259734699) (lf 8412580087702768582708) (lf 102266259734699) (lf 102266259734699)) (node (lf 13490512069) (lf 1103472078725873686) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 738678305187987488) (lf 1957999) (lf 1957999))) (node (node (lf 10805780631) (lf 1117019160485757030) (lf 10805780631) (lf 10805780631)) (node (lf 16174686381) (lf 8265060181606887161914) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192783) (lf 6272523563778688778248) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753864851676) (lf 891809490222497840) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 873787397950718084) (lf 3178821) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 14966579351) (lf 9150620972045170425880) (lf 14966579351) (lf 14966579351)) (node (lf 35738356244511) (lf 9150611991234194735176) (lf 35738356244511) (lf 35738356244511)) (node (lf 999920078253867162) (lf 8191020978444014092300) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 918828891648401540) (lf 900814488306286599) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12148056197) (lf 8855247897879028072492) (lf 12148056197) (lf 12148056197)) (node (lf 97926090784102505085681668) (lf 1117015860944126048) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57181383196708) (lf 882786896194338836) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 46731190509573) (lf 1117002667811340360) (lf 46731190509573) (lf 46731190509573)) (node (lf 130303739125901) (lf 8265060178308352278580) (lf 130303739125901) (lf 130303739125901)) (node (lf 981897982156300482) (lf 134700912672800) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856913489) (lf 7453367399271520305184) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 50029859676187) (lf 6862963498122637312024) (lf 50029859676187) (lf 50029859676187)) (node (lf 1532083) (lf 1080966172667363386) (lf 1532083) (lf 1532083)) (node (lf 6107586627) (lf 675614717875765256) (lf 6107586627) (lf 6107586627)) (node (lf 17248952513) (lf 891817185193279550) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 10000375941) (lf 10000375941)) (node (lf 88521357631641) (lf 8264979100320919928860) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325087) (lf 8486529206778466173004) (lf 12819325087) (lf 12819325087)) (node (lf 53332690034767) (lf 720652911562194956) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1302663) (lf 918833289090400308) (lf 1302663) (lf 1302663)) (node (lf 15503581351) (lf 8855337969871575646252) (lf 15503581351) (lf 15503581351)) (node (lf 125907840311429) (lf 1103472077786349576) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526567) (lf 7305793441184017317910) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 117108525670533) (lf 1080980466318344203) (lf 117108525670533) (lf 117108525670533)) (node (lf 7449468971) (lf 8855419039062914973748) (lf 7449468971) (lf 7449468971)) (node (lf 112713566560397) (lf 134701583761450) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 828759099465662500) (lf 974947) (lf 974947))) (node (node (lf 120409073868947) (lf 7527109335172172431384) (lf 120409073868947) (lf 120409073868947)) (node (lf 9002839869819446395028) (lf 8265096213702441074752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916741) (lf 8781388844198808289288) (lf 14295916741) (lf 14295916741)) (node (lf 3326217) (lf 122052770775120) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 126452897726475) (lf 1122313) (lf 1122313)) (node (lf 8265006124671624741008) (lf 9150485866255372320796) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115288670369) (lf 9150593983432754987092) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967070879) (lf 101164465651724) (lf 14967070879) (lf 14967070879))) (node (node (lf 5436088337) (lf 954865381221548043) (lf 5436088337) (lf 5436088337)) (node (lf 101166211170440) (lf 9150593961442522431532) (lf 101166211170440) (lf 101166211170440)) (node (lf 15503794375) (lf 1103475376589717516) (lf 15503794375) (lf 15503794375)) (node (lf 66527500738633) (lf 7453250302382673575962) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10671562903) (lf 1026943867054456843) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446959) (lf 7379562422871689527354) (lf 62126769446959) (lf 62126769446959)) (node (lf 6375989323) (lf 134702925742142) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 91266445082662) (lf 2007253) (lf 2007253))) (node (node (lf 88521223397517) (lf 7822320290746845429784) (lf 88521223397517) (lf 88521223397517)) (node (lf 104465954029718) (lf 9150620994035402981440) (lf 104465954029718) (lf 104465954029718)) (node (lf 1745097) (lf 101164197412872) (lf 1745097) (lf 1745097)) (lf 3293463)))) (node (node (node (node (lf 548899) (lf 3162411) (lf 548899) (lf 548899)) (node (lf 6375596059) (lf 8855419023669752184856) (lf 6375596059) (lf 6375596059)) (node (lf 34088820293658) (lf 8486484168583169130568) (lf 34088820293658) (lf 34088820293658)) (node (lf 52232909905947) (lf 5682263784414951669772) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 81000834017446539126980612) (lf 864776894657298443) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 55528357404677) (lf 9150620974244193681436) (lf 55528357404677) (lf 55528357404677)) (node (lf 14161633475) (lf 8855473103149164445786) (lf 14161633475) (lf 14161633475)) (node (lf 7181459523) (lf 7305631310497920057364) (lf 7181459523) (lf 7181459523))) (node (node (lf 12013756563) (lf 954873077803057159) (lf 12013756563) (lf 12013756563)) (node (lf 26941055131685) (lf 9150449850652492824628) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 1103490770423824406) (lf 1663051) (lf 1663051)) (node (lf 62129856897071) (lf 747685504442744864) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 101715631349909) (lf 136347495776267) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953460881) (lf 8486484160886587736122) (lf 12953460881) (lf 12953460881)) (node (lf 53331750395921) (lf 630578719991365640) (lf 53331750395921) (lf 53331750395921)) (node (lf 17181819102) (lf 107764488208452) (lf 17181819102) (lf 17181819102)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 2483101701) (lf 2483101701)) (node (lf 53328528793625) (lf 8412490002516081475612) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575611) (lf 1080973869248757832) (lf 12953575611) (lf 12953575611)) (node (lf 15101305051) (lf 828744804203675660) (lf 15101305051) (lf 15101305051))) (node (node (lf 385041) (lf 981879282806915083) (lf 385041) (lf 385041)) (node (lf 125906229502117) (lf 9150422824656682041388) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571876035) (lf 1080989262411546724) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307497435301) (lf 909808495569223700) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 86321931657363) (lf 112157300195339) (lf 86321931657363) (lf 86321931657363)) (node (lf 792728653582860428) (lf 8855355988668131672116) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119860593516738) (lf 1103478676735262756) (lf 119860593516738) (lf 119860593516738)) (node (lf 62129789796432) (lf 8191246169420499304480) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 50031738707987) (lf 9150359763266782461976) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824083) (lf 7822320312737077985344) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 693629116385280008) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 891820485338775620) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 88521223381137) (lf 8043645193033766928412) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738356162593) (lf 8855473095452583051340) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321435) (lf 7453232280287582666764) (lf 15101321435) (lf 15101321435))) (node (node (lf 1695903) (lf 981883683873701940) (lf 1695903) (lf 1695903)) (node (lf 12416508069) (lf 8043735273822407524396) (lf 12416508069) (lf 12416508069)) (node (lf 8412634141899923931268) (lf 134702523547656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130857387704486) (lf 8191246163922941165590) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 7822122132367603810436) (lf 1026940570868416602) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 1008905279691817012) (lf 11879702699) (lf 11879702699)) (node (lf 1062970472097464516) (lf 1103490772168654896) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 811059) (lf 882795692287361060) (lf 811059) (lf 811059))) (node (node (lf 981886983818403986) (lf 8412553050711841521688) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416606375) (lf 8855392024062220468288) (lf 12416606375) (lf 12416606375)) (node (lf 14295802005) (lf 828755799051681800) (lf 14295802005) (lf 14295802005)) (lf 3326221))) (node (node (node (lf 9740205143287027277830) (lf 837753097467133963) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 2885984291) (lf 8043735265026314502172) (lf 2885984291) (lf 2885984291)) (node (lf 869299194036617376) (lf 9150611997831264501844) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332689952801) (lf 7453376395475658784780) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 11879456909) (lf 1116994970222804999) (lf 11879456909) (lf 11879456909)) (node (lf 58826892337187) (lf 9150620983040286703660) (lf 58826892337187) (lf 58826892337187)) (node (lf 8486430125394151096454) (lf 134699570298892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076604459) (lf 101165405175834) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1253401) (lf 1117015860944044039) (lf 1253401) (lf 1253401)) (node (lf 11215908654132681342992) (lf 8412580091001303466042) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449862223) (lf 134703328591940) (lf 7449862223) (lf 7449862223)) (node (lf 8121139304) (lf 792726999885283370) (lf 8121139304) (lf 8121139304))) (node (node (lf 121506572230797) (lf 8486403077401597247512) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416622745) (lf 8043699260418551283784) (lf 12416622745) (lf 12416622745)) (node (lf 2040033) (lf 7305793433487435923464) (lf 2040033) (lf 2040033)) (lf 3244315)))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 1335429) (lf 1335429)) (node (lf 10805829787) (lf 8855446045267516456984) (lf 10805829787) (lf 10805829787)) (node (lf 105015911211163) (lf 8412724213885960978504) (lf 105015911211163) (lf 105015911211163)) (node (lf 51683154018330) (lf 6272559594774731063308) (lf 51683154018330) (lf 51683154018330))) (node (node (lf 112710479126669) (lf 981870486713761803) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611185315) (lf 7379508371979579588652) (lf 11611185315) (lf 11611185315)) (node (lf 46734143692867) (lf 9150666044325327929434) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007363) (lf 6493992585651732906004) (lf 15504007363) (lf 15504007363))) (node (node (lf 29138736029715) (lf 1026930672914726919) (lf 29138736029715) (lf 29138736029715)) (node (lf 26391299309604) (lf 8265042163909842763828) (lf 26391299309604) (lf 26391299309604)) (node (lf 58829979639883) (lf 1103478676064174106) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194343) (lf 792721500716531744) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416393365) (lf 6862891440528599253016) (lf 12416393365) (lf 12416393365)) (node (lf 8855301943827497320592) (lf 8486511182484352008250) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62128917192721) (lf 7305577260705321746440) (lf 62128917192721) (lf 62128917192721)) (node (lf 15973728446) (lf 108864000032838) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 4630618117) (lf 4630618117)) (node (lf 53330676293661) (lf 8043591149838238384156) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575583) (lf 8486457149184428113996) (lf 12953575583) (lf 12953575583)) (node (lf 15101305045) (lf 828747003226963980) (lf 15101305045) (lf 15101305045))) (node (node (lf 647179) (lf 1080958477629521964) (lf 647179) (lf 647179)) (node (lf 1368103) (lf 9150449846254446313516) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 1117019159479009382) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074083391570215076) (lf 828750302432985110) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 117110136283283) (lf 1008922873824018516) (lf 117110136283283) (lf 117110136283283)) (node (lf 1062946280693858444) (lf 8412670159695316156468) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 42336231399437) (lf 1103478676869480486) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192107185) (lf 999887084515360800) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 87421711769747) (lf 8043591147639215128600) (lf 87421711769747) (lf 87421711769747)) (node (lf 3557179428) (lf 8486403099391829803072) (lf 3557179428) (lf 3557179428)) (node (lf 1728659) (lf 7231844327605877866504) (lf 1728659) (lf 1728659)) (node (lf 3293443) (lf 999906876395864132) (lf 3293443) (lf 3293443)))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (node (lf 123705863938193) (lf 7527172387765978988572) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738289045536) (lf 8265123246295321624660) (lf 35738289045536) (lf 35738289045536)) (node (lf 1843423) (lf 7453250294686092181516) (lf 1843423) (lf 1843423))) (node (node (lf 1140957193) (lf 1035926879402246196) (lf 1140957193) (lf 1140957193)) (node (lf 12416508041) (lf 954857686116761644) (lf 12416508041) (lf 12416508041)) (node (lf 1630279) (lf 1103492968507588616) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 6051252716781923729434) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7822230220957885309060) (lf 119853881704459) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11745452199) (lf 8855464075059188760628) (lf 11745452199) (lf 11745452199)) (node (lf 8707854107422429315212) (lf 134701986414640) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 90166933454884) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236557) (lf 9150422813661565763608) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416508055) (lf 8412724209487914467392) (lf 12416508055) (lf 12416508055)) (node (lf 1827015) (lf 765686710423339016) (lf 1827015) (lf 1827015)) (lf 3260687))) (node (node (node (lf 110511187435657) (lf 954846692946640920) (lf 110511187435657) (lf 110511187435657)) (node (lf 12013838499) (lf 8855392004271011168284) (lf 12013838499) (lf 12013838499)) (node (lf 1153027619828400288) (lf 1080980466318524500) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6510215200) (lf 909804097522712588) (lf 6510215200) (lf 6510215200))) (node (node (lf 792721505079361672) (lf 954868683179196480) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 90067113590792198824411146) (lf 8264979113515059462196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 40136939708425) (lf 1103473178103300116) (lf 40136939708425) (lf 40136939708425)) (node (lf 58830449360938) (lf 882790196339834906) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 18143619751945) (lf 1035953265466703883) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879702701) (lf 7822320309438543102010) (lf 11879702701) (lf 11879702701)) (node (lf 14966972615) (lf 1103512763877933126) (lf 14966972615) (lf 14966972615)) (node (lf 17249018041) (lf 891806190077001770) (lf 17249018041) (lf 17249018041))) (node (node (lf 720662262378037388) (lf 8265060162915189489688) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 2039993) (lf 918844282260521032) (lf 2039993) (lf 2039993)) (node (lf 2039961) (lf 891787498379329544) (lf 2039961) (lf 2039961)) (lf 3244321))))) (node (node (node (node (node (lf 286725) (lf 3309861) (lf 286725) (lf 286725)) (node (lf 1302559) (lf 8412670144302153367576) (lf 1302559) (lf 1302559)) (node (lf 12953526425) (lf 8412670170690432434248) (lf 12953526425) (lf 12953526425)) (node (lf 16711852185) (lf 909801898499457032) (lf 16711852185) (lf 16711852185))) (node (node (lf 221195) (lf 1035911486239457304) (lf 221195) (lf 221195)) (node (lf 12013887651) (lf 8412724189696705167388) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 1008926170412744794) (lf 13356277955) (lf 13356277955)) (node (lf 15101304993) (lf 675621314945531924) (lf 15101304993) (lf 15101304993))) (node (node (lf 10134659219) (lf 1026926274868150283) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 7527136372163099492404) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535120437257) (lf 134700107169812) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676909) (lf 828752502127362080) (lf 15906676909) (lf 15906676909))) (node (node (lf 84122774184073) (lf 126450951569419) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607919) (lf 900822187169611834) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843434573) (lf 134706147213416) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007277) (lf 93465468338218) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1335443) (lf 3277119) (lf 1335443) (lf 1335443)) (node (lf 12819095707) (lf 9150611964845915668504) (lf 12819095707) (lf 12819095707)) (node (lf 102816283967642) (lf 8486529204579442917448) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245001371) (lf 7305577262904345001996) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 112711552966797) (lf 1116978477548142603) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148121765) (lf 8412526040109193527340) (lf 12148121765) (lf 12148121765)) (node (lf 55531042086981) (lf 8855473106447699329120) (lf 55531042086981) (lf 55531042086981)) (node (lf 57181383442500) (lf 7453277320681902964756) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 46731190542357) (lf 1080973870792310856) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390292621) (lf 9150485879449511854132) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410416455883) (lf 1103489671583268896) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911023) (lf 999900283084193824) (lf 16040911023) (lf 16040911023))) (node (node (lf 6789122479188201341064) (lf 702645111867277336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550840499) (lf 8855464078357723643962) (lf 12550840499) (lf 12550840499)) (node (lf 6107603027) (lf 828744803935240200) (lf 6107603027) (lf 6107603027)) (node (lf 17249018097) (lf 130854232637520) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000343173) (lf 3277151) (lf 10000343173) (lf 10000343173)) (node (lf 87045020344130017658339344) (lf 9150395794262824747036) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12819325087) (lf 9150566957436944203852) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 6051252709085342334988) (lf 14832738461) (lf 14832738461))) (node (node (lf 1302673) (lf 864790088797028363) (lf 1302673) (lf 1302673)) (node (lf 1368227) (lf 8412616112101741101100) (lf 1368227) (lf 1368227)) (node (lf 125907571875973) (lf 1103464381204840456) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273252903) (lf 828755799991205910) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 117108257235077) (lf 1035944469373550603) (lf 117108257235077) (lf 117108257235077)) (node (lf 7449485359) (lf 8265123228703135580212) (lf 7449485359) (lf 7449485359)) (node (lf 43985633050636) (lf 134701315325990) (lf 43985633050636) (lf 43985633050636)) (node (lf 1153054011731837104) (lf 7453250307880231714852) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 120409073885339) (lf 9150395792063801491480) (lf 120409073885339) (lf 120409073885339)) (node (lf 101716973625493) (lf 8486421113790339317824) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704925204) (lf 828752500516749320) (lf 5704925204) (lf 5704925204)) (node (lf 3227913) (lf 999907975907491910) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1237127) (lf 112159246352395) (lf 1237127) (lf 1237127)) (node (lf 7084274890716363292816) (lf 8486403079600620503068) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115691323553) (lf 8486511196778003169364) (lf 106115691323553) (lf 106115691323553)) (node (lf 1827035) (lf 7453277316283856453644) (lf 1827035) (lf 1827035))) (node (node (lf 3288473609) (lf 1116991671687872523) (lf 3288473609) (lf 3288473609)) (node (lf 828759099600830600) (lf 8412724198492798189612) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13490512067) (lf 1103463281961631756) (lf 13490512067) (lf 13490512067)) (node (lf 66527500755017) (lf 828755800259641370) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1252017190694215686) (lf 1117012563415990362) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 16040583343) (lf 1080962874132480052) (lf 16040583343) (lf 16040583343)) (node (lf 6376005711) (lf 16443179088) (lf 6376005711) (lf 6376005711)) (node (lf 134155586912434) (lf 7305793449980110340134) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 15944663597068) (lf 8855301930079440338968) (lf 15944663597068) (lf 15944663597068)) (node (lf 104465954128038) (lf 8855464081656258527296) (lf 104465954128038) (lf 104465954128038)) (node (lf 14966907031) (lf 909828288926007304) (lf 14966907031) (lf 14966907031)) (lf 3211543)))) (node (node (node (node (lf 548875) (lf 3260711) (lf 548875) (lf 548875)) (node (lf 6375612447) (lf 9150539907251877609496) (lf 6375612447) (lf 6375612447)) (node (lf 34638576050203) (lf 9150539933640156676168) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711753881) (lf 999873891047030792) (lf 16711753881) (lf 16711753881))) (node (node (lf 42334217805837) (lf 810733703893778460) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528894275619) (lf 1026906484061798428) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624729795) (lf 8855464095949909688410) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 6051252713483388846100) (lf 6913040483) (lf 6913040483))) (node (node (lf 10403111059) (lf 1116998269764829248) (lf 10403111059) (lf 10403111059)) (node (lf 102266125508770) (lf 8486367063997741006900) (lf 102266125508770) (lf 102266125508770)) (node (lf 13490512009) (lf 1103473178237517846) (lf 13490512009) (lf 13490512009)) (node (lf 62129856929895) (lf 738678306798600224) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10268893321) (lf 1117019159478976523) (lf 10268893321) (lf 10268893321)) (node (lf 106114751766673) (lf 8855355991966666555450) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395977) (lf 828739306377019400) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248936127) (lf 104465953521726) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 14966841503) (lf 1116976278525526040) (lf 14966841503) (lf 14966841503)) (node (lf 11732417495893935505438) (lf 1035937872572366920) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 999920078253801626) (lf 666609717644263436) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 918828892453732493) (lf 900814488306286603) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15369412773) (lf 9150395803058917769260) (lf 15369412773) (lf 15369412773)) (node (lf 97926681079912863791333380) (lf 9150666047623862812768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497681093) (lf 891794095449096212) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 46732801187861) (lf 1117002666804314123) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390243469) (lf 8412634130898297126964) (lf 97318390243469) (lf 97318390243469)) (node (lf 113263389532354) (lf 1103512761327796256) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129856913457) (lf 882793493264105504) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 32437539397651) (lf 7379472332187444281368) (lf 32437539397651) (lf 32437539397651)) (node (lf 1466531) (lf 1116994970223198266) (lf 1466531) (lf 1466531)) (node (lf 6107586579) (lf 6272586614173472079880) (lf 6107586579) (lf 6107586579)) (node (lf 17248821441) (lf 891817186803892286) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074117765) (lf 3228009) (lf 11074117765) (lf 11074117765)) (node (lf 106113677910173) (lf 8412553052910864777244) (lf 106113677910173) (lf 106113677910173)) (node (lf 1564847) (lf 8855464088253328293964) (lf 1564847) (lf 1564847)) (node (lf 12913153249393756454942) (lf 6272631652368769122316) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1433735) (lf 918833285130780683) (lf 1433735) (lf 1433735)) (node (lf 1892519) (lf 9150485875051465343020) (lf 1892519) (lf 1892519)) (node (lf 125908377182341) (lf 1103473177297993736) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008828350631) (lf 882787995705966614) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 117110136348821) (lf 1117009264881107028) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 9150566944242804670516) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871693) (lf 134702523875376) (lf 130305886871693) (lf 130305886871693)) (node (lf 974931) (lf 101166076264484) (lf 974931) (lf 974931))) (node (node (lf 837756402579759250) (lf 7822257240352062128152) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1098977826827436180) (lf 8412670166292385923136) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14295916693) (lf 7305658325498614562824) (lf 14295916693) (lf 14295916693)) (node (lf 3178765) (lf 130849266532432) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9739988966106397196292) (lf 131950455947275) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8265006124671490523280) (lf 8486421093999130017820) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 141300197695665) (lf 8486529211176512684116) (lf 141300197695665) (lf 141300197695665)) (node (lf 1827023) (lf 7453340366678639755276) (lf 1827023) (lf 1827023))) (node (node (lf 5436219409) (lf 981886979388424203) (lf 5436219409) (lf 5436219409)) (node (lf 101166882275464) (lf 8486529189186280128556) (lf 101166882275464) (lf 101166882275464)) (node (lf 13893165251) (lf 1103478675124649996) (lf 13893165251) (lf 13893165251)) (node (lf 66528037642313) (lf 765696604417376282) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1253527) (lf 1035951068658057312) (lf 1253527) (lf 1253527)) (node (lf 35737416605713) (lf 7527136375461634375738) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449731147) (lf 134702925938750) (lf 7449731147) (lf 7449731147)) (node (lf 2007221) (lf 1071947978161913894) (lf 2007221) (lf 2007221))) (node (node (lf 121506840682651) (lf 8043681219631762702360) (lf 121506840682651) (lf 121506840682651)) (node (lf 104465551376534) (lf 1116998268758081600) (lf 104465551376534) (lf 104465551376534)) (node (lf 2040021) (lf 7305766411889671651336) (lf 2040021) (lf 2040021)) (lf 3326231)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228112407) (lf 9150566928849641881624) (lf 4228112407) (lf 4228112407)) (node (lf 34088820228122) (lf 981894677043822664) (lf 34088820228122) (lf 34088820228122)) (node (lf 52232909840411) (lf 5903624713299868942348) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 81000834017453136398098442) (lf 900805696441352220) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 55528894275589) (lf 1080949679992946716) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235375299) (lf 9150621008329054142554) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 720657309608706068) (lf 15504023779) (lf 15504023779))) (node (node (lf 14161240211) (lf 954873081225707592) (lf 14161240211) (lf 14161240211)) (node (lf 26941055131661) (lf 7527172400960118521908) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829174317131) (lf 134700241387542) (lf 58829174317131) (lf 58829174317131)) (node (lf 13503521126143666995246) (lf 747685506053357600) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10805780629) (lf 1117024657037197319) (lf 10805780629) (lf 10805780629)) (node (lf 16174817457) (lf 8855419042361449857082) (lf 16174817457) (lf 16174817457)) (node (lf 62127843418129) (lf 630578721601978376) (lf 62127843418129) (lf 62127843418129)) (node (lf 17181819070) (lf 107764488405060) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 4630585349) (lf 4630585349)) (node (lf 53330676293663) (lf 9150359765465805717532) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691405487) (lf 1117002666804592712) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853205) (lf 6051225687487578062860) (lf 14832853205) (lf 14832853205))) (node (node (lf 647185) (lf 1008900880973791243) (lf 647185) (lf 647185)) (node (lf 125905692565637) (lf 7379562415175108132908) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289283) (lf 1117018059967381604) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099008066820260036) (lf 81370840432660) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 117108257235091) (lf 1080976069815566412) (lf 117108257235091) (lf 117108257235091)) (node (lf 1062946280693907620) (lf 9150503893848021368884) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1679437) (lf 1103486373316771876) (lf 1679437) (lf 1679437)) (node (lf 62129789796400) (lf 891800694129475616) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 85231410240267290920763402) (lf 7379508360984463310872) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1482805) (lf 8043681241621995257920) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 6125039683181291503624) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 909834883848290372) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 106113677893785) (lf 8412580074508629049372) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362584112) (lf 9150621000632472748108) (lf 4362584112) (lf 4362584112)) (node (lf 123710025195727) (lf 828755799320117260) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1695919) (lf 981883680853491723) (lf 1695919) (lf 1695919)) (node (lf 11208532105) (lf 8265096202707324796972) (lf 11208532105) (lf 11208532105)) (node (lf 8412670170696942895236) (lf 1103486371437723656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 127008761233574) (lf 891795196571336726) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 7822230220957885309074) (lf 1026940568519524363) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879702695) (lf 9150593965840568942644) (lf 11879702695) (lf 11879702695)) (node (lf 990904631520952460) (lf 1103492971191943216) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 679987) (lf 891802891542118436) (lf 679987) (lf 679987))) (node (node (lf 981886983952621714) (lf 8486340027006813945880) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416606359) (lf 9150539929242110165056) (lf 12416606359) (lf 12416606359)) (node (lf 9003002017000365523092) (lf 7305676339897124077576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162383))) (node (node (node (lf 10268778629) (lf 864774700399067160) (lf 10268778629) (lf 10268778629)) (node (lf 2886000675) (lf 8412670146501176623132) (lf 2886000675) (lf 2886000675)) (node (lf 1153027620231119024) (lf 1035944469642133588) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510329936) (lf 891789697402585100) (lf 6510329936) (lf 6510329936))) (node (node (lf 10805715081) (lf 1116994970222805003) (lf 10805715081) (lf 10805715081)) (node (lf 58827831877675) (lf 1116987273641803820) (lf 58827831877675) (lf 58827831877675)) (node (lf 1646665) (lf 134699570495500) (lf 1646665) (lf 1646665)) (node (lf 60480320979018) (lf 999900282681540634) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 18143619768341) (lf 1117015861950873696) (lf 18143619768341) (lf 18143619768341)) (node (lf 11216124826914795126800) (lf 8855301948771138011194) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 13893198023) (lf 134703462613062) (lf 13893198023) (lf 13893198023)) (node (lf 8121139304) (lf 101166478917674) (lf 8121139304) (lf 8121139304))) (node (node (lf 88521223348365) (lf 8855337958876459368472) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581241) (lf 8265060189303468556360) (lf 1581241) (lf 1581241)) (node (lf 1843353) (lf 882780299124572168) (lf 1843353) (lf 1843353)) (lf 3293467)))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 1597573) (lf 1597573)) (node (lf 10805829783) (lf 9150593950447406153752) (lf 10805829783) (lf 10805829783)) (node (lf 102816351084699) (lf 8486511190180933402696) (lf 102816351084699) (lf 102816351084699)) (node (lf 50033282596890) (lf 6493920523659648335884) (lf 50033282596890) (lf 50033282596890))) (node (node (lf 112711552868493) (lf 1035913685262712860) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148056227) (lf 7527082324569524437036) (lf 12148056227) (lf 12148056227)) (node (lf 55530505150531) (lf 8486529217773582450784) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007331) (lf 7453223277486374420500) (lf 15504007331) (lf 15504007331))) (node (node (lf 46730922074131) (lf 1026930672914726923) (lf 46730922074131) (lf 46730922074131)) (node (lf 26391299309580) (lf 8412616116499787612212) (lf 26391299309580) (lf 26391299309580)) (node (lf 58829979607107) (lf 1103472079396962336) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192058063) (lf 792721502327144480) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 101715631349897) (lf 7379400274593406222360) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466419) (lf 1008908578226700346) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 7453151213295266594824) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105593) (lf 1071965575314260038) (lf 2105593) (lf 2105593)))) (node (node (node (lf 2483200005) (lf 3178833) (lf 2483200005) (lf 2483200005)) (node (lf 35736342700049) (lf 8412526031313100505116) (lf 35736342700049) (lf 35736342700049)) (node (lf 1581247) (lf 954875278302806092) (lf 1581247) (lf 1581247)) (node (lf 15101305037) (lf 7305604284502109274124) (lf 15101305037) (lf 15101305037))) (node (node (lf 385055) (lf 1080958476085461003) (lf 385055) (lf 385055)) (node (lf 1324083581831888902) (lf 7527172396562072010796) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 125907840344261) (lf 9150666050922397696102) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099008066820014244) (lf 7305631311597431685142) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 86321931657349) (lf 1008922871206674443) (lf 86321931657349) (lf 86321931657349)) (node (lf 1433647) (lf 8486457135990288580660) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 1103486373450989606) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419363505) (lf 87967910199328) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 102815008792731) (lf 8412526029114077249560) (lf 102815008792731) (lf 102815008792731)) (node (lf 3557179412) (lf 900825485704495168) (lf 3557179412) (lf 3557179412)) (node (lf 14698569923) (lf 7305631303900850290696) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 909835983359918150) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 123708011454621) (lf 7822320292945868685340) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362469408) (lf 8412697198885266473044) (lf 4362469408) (lf 4362469408)) (node (lf 15101321375) (lf 765688907835981836) (lf 15101321375) (lf 15101321375))) (node (node (lf 2214731789) (lf 98965107064884) (lf 2214731789) (lf 2214731789)) (node (lf 12416589989) (lf 8855392013067104190508) (lf 12416589989) (lf 12416589989)) (node (lf 12027628456416746422278) (lf 134699301863432) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500755045) (lf 828750302701420570) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1237015) (lf 1080983764853276679) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 9150611980239078457396) (lf 12819226795) (lf 12819226795)) (node (lf 1062970472097415308) (lf 1103512762401538096) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007219) (lf 891813892429758502) (lf 2007219) (lf 2007219))) (node (node (lf 15944730714125) (lf 7379562404179991855128) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819259559) (lf 8855446067257749012544) (lf 12819259559) (lf 12819259559)) (node (lf 1826967) (lf 7305703361494888349704) (lf 1826967) (lf 1826967)) (lf 3293455))) (node (node (node (lf 13490069641) (lf 954846689523597323) (lf 13490069641) (lf 13490069641)) (node (lf 15235063971) (lf 9150539909450900865052) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 1117009263874359380) (lf 1597507) (lf 1597507)) (node (lf 15101321437) (lf 8781559983183671934988) (lf 15101321437) (lf 15101321437))) (node (node (lf 1204243) (lf 954868679756480523) (lf 1204243) (lf 1204243)) (node (lf 90068884478223274941366282) (lf 8412553066105004310580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874311) (lf 1103478675661520916) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175177957) (lf 891797393983979546) (lf 16175177957) (lf 16175177957))) (node (node (lf 144128933447761928) (lf 125351439925259) (lf 144128933447761928) (lf 144128933447761928)) (node (lf 106114751783085) (lf 8043681238323460374586) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714439) (lf 134703731245130) (lf 16040714439) (lf 16040714439)) (node (lf 140754200461496) (lf 891806191687614506) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 990879889489084564) (lf 8486421091800106762264) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953526453) (lf 8855355999663247949896) (lf 12953526453) (lf 12953526453)) (node (lf 15101239497) (lf 8191246156226359771144) (lf 15101239497) (lf 15101239497)) (lf 3277089))))))
set_option maxRecDepth 524288 in
private def p35749 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eee3dd80168f6f1edc00b47b58f6a005a82cc06120b141f6082805f20f940663b49018878b014c1e246b98ed61ae21e6c76f07990f3e3b783ce89eb01ac27a408380ca020a35bc76b0d6d1afe3b586be8d771dac35d46bd8ed61af22ebc76d0bad0f2e3b783ca87a31dbc1e843c98ede0f223bfc7690efd40163b790049fef012c7fb51238f461e32890c7050f1942a607390a8a23f11c43c6870507fe0aea88ec709066d421e1a280eb08aa0dd240bd087102d446e34391198d121e3288bc2230d0a09a2846d08d1053212441447f190be1fc288ac2dd07dd444e080817702c1444601484d8a21f087c06c510d80561362885c16b023144262be86daa20f1a9465842c180c20b023eec1730461030e3ee80c2a14b0184852509ba1360252882c57f01b1440e1c180d8a2030e1406c50ff81f203623f1c8570fc543f639885a0a1f720c43e150f987f60f9a87bc4b10a2541661a490589077218441d50f586aa03623ebc05d01861f5c42f87c300e6001c82e50f187260362419c05101551f6e06187d70fb6217c42e87c3106643c426f50f380d20d5c06c50af8426021c85750f1801201ca877c04f016143b62ee86d6a1d71f1c40c50e78ac6017424290e6a1d30174873c50109c1439641f85a0a1c703d43a550e186c20c423f0c7e10185437e06187d710be1f0c03950dd80a202a20b1c05d02f6058a86dc4890a693fce33a8ff2904f030c3ee8857104e10ca208c4110eb1091e0bd8246a1b31f5c06150d7881e10ca82ed05d0581435621483eea19b017486650d3869e2042868c7c7103d1f9602e80710f86217c3f28162a19f039403ac05d00e9433601a806ea19705ec0728343102141a622a837890230174846884910220afc008800720d1423602e87cb0fda4232864c05d02f6059a863c857104d431684287f4a0df005c061906f0f6906de1098087036d20be42e882e907309ec19c47f7905620e20dbc42f036e20a442487f6a137426c06147d98fb2030a838c40f018641c40db4ff38186168c7f987d6a1871f1c3e942fd81120bf2123c05d01ca082c1238161210a1ff23eac84310561f52853c0f5065e429a505c28106ba0c424d3c9a713862d040938a42934f269c092812914f5269e505812f134d43062d385c68fbf1f7c06150bf87420efa85ec3a1083142ee1fb8476a1730b4c1f350b785b20fba85ac25f08f542ce08481d6a1630b541f7504f81e6413a857c1050f71205642f8814901b217440650ad8ffa1f1e42e87c6a153018485447b980be1ee23f4c3a107791ee606187db0f721fa40b450ab902e421c1bb4193808e064a854c03300dd1f4643087d0a0a7414c1bb50a7809e02a2852c0c30fb61ee440682c4a147202c850c861102d427e12f847ca1270184849509d84120774061809321371f5c42f87cea1030144056480981c20c6c1bb47c1808a011c10147bf9072030c3e087e08f67202440887b30f7e1f0c41b9080a1331f6c0615081a10201ca84bc85d106542564088849106d424e13b82c0a123009c188508f86be0c42846c06f000a0582845c09106ea42263e8908790c22072841d0830185421642e87e8a1071fa442e87da90431efc410508180121382827c1f7209d41fe42f87e4a0db017c836505180be00d4072817b00de030c82887c2a0c7018483180c2a0cb4194404507d8422058283dc36307d541e642f88088fe721843f9507784f60c42418c85f106141d60dc9073818641c63f9906f90c21f623fcc7f90491418e83187dea0db0414835c0c30fb61ee43f48162a0d3058403790678fca419642f87c2a0c70afc830c7bf1021417e34886f6a0bb204406187bf0fbd416e1af830ca0b309dc15f5057821e075a82ac37520a7030c40d905190be1f5a827c04d0151413616786d4a0970e5c3a542858f421c743cb428385060a143b3501f8c8e407a824c5990ced0eee08d828d0775411e03f8512a08b08ec33c504382de0faa820c09d0abd40fe3b886e70ee940f60d881e2a0731dbc81c503b86d2115a81cc3a5079540de3b487a70efd40d6800802ca067169c30d503184861162817c23d08b140ae201902aa05b13c424c502b8eda0e9c0a483caa053108c21283b30615409e8128766870f0e6c1c380d8a04b009c01486a0a0470a24810c3610615407e12d809d040140761af8308847f0dcc11f845ea0370d7418547b18c861c1426485548b5f169c2d784ad895a005c416885f0f6140663cf877ea02f006c01484d284fb09f413d8426a02b108c213827b20270d7c18545e38bce178c08c43c5878a042c0a950118aee123c29a500f820e054a000c00700020d0c160900d86ee202442f881a904b217c412500b8f4a1e32804c0cb01aa09a20c9c06501ee064c0415007906a1fae42b87eaa00b0e9c1e4500381a200b2800c27d04fe1d9a7ffc5790a693ff63a0874b06b63fee2c080d89ff318fc2ad4ff781ee01940d08511010509be31f855e84d709bc063826a9feb03ec1ce4ff390be20fa7f8c76f055e1afa340c22304ce09a43d786810f190a9615c82a500593fbe384875d1fdb191c3c64feb8a3618627f4c36106193f9e14083089fcb146c37d4fe38eba3f863848fdf8c7e1e327eec2cf07d53f6e28d861e9fb3045c0e845b78b6a16dc0164fd78ef21d441de4fd586e21cea7e9c37106393f462c885991895) (ReplayFast.packedGroup 6 0x3cc71552558aca140487d84e2a4a7177424987950d9613d2928c73121571bd4855524f806214ec049524d8bba1b4a925c05302b148be01d922ea493169c7f552478afa0362861d0c301211c6637a8718a48b0d7c06c524381ce01ba920c101020a385291fc11503ad48f611080d8a0d7017c83550eba1d60bf291dc057005948e63d18794a46f03dc0d08082a46b1a743b3481786820dd440b82fca4670d0413a831505fd48c62b986c309c148be29d831b012a42241bb52178aee485a841c20b2106059a80ec41d203948b62f585f309a548ae19880f5015948a621a9227875a1082912c647014e0812911c5390ced488634786a8a43f0e2423e521d82820f2a90dc2a70791486631e878c82bb04240e7415782ba006c0ab5217891e13d290ac0850112484e1498320a4231d54355520f8dfe1d2a26dc08b010a1512268c4d1003e136a906c6eb0e75482e2538544a4131d5435352078b66175a15ac2b5079d4816053855ea40718e40539201838e080a8ffc4c90bad47f60b785e8a3f71eb41cb8742a3f31eac3c651f78ec21ae435b80570916134a8fac4c90d7947ce0b783e8a3e3192c31651ef838e47b61d68422a3d71ebc12f8478a3d318ec8f251e78d321ada8f2c1c70c59478e14382890ecd478634d802ca3bf021c04591b4a3af1eb41cb847ca3771eb43c651298b8e263e3a78778930f090c33e495b829a175a479c69b225121b643688f30cce256a479c86d0c9646ea436c86d0f3e263c8eb88f30892261c3ce51d7810e022420c87510ef143c62d9862a92fb071c4b8c5b90c59251e38687949217197434548a1870243c2436d1d71142251c48589710cba25f443691dd8f2a476e391872123aa1a2a8ecc72301b1475e485897112fa19743458233010e02140f251d584ba094406c51d386e20c7a8e4c3670e51251e4858971128e256c8c9890b12e219648e451d1825e079a8e4c7950af647228e6c2af07914726394898b86ce1e624c3c70d0116022437d8986928f242c4b88087011646d42f5894692fb021c04586350c7a262a499c42908b1242e4c380870116022449986fb0dfa1c343a987970c3e47244ad890b0c764732499c987126647144be91cf8ed61e328e6d1bf1141472e3338798a393021c0448429082e10ec47951bb810e022c30e498b928e46d44ad4933926646ec4c54933a38e24cc3828987238a25f28e3c08b010a47028e2c08b011246e28e1c38908ed47062c98542a37f021c04291bd847a07928ddc08b01121bfc4be898723731a4437e51b78af61ca28dac5a70c3d46ce0308837212e418484c800d058146c607980d8a35f14c429a848904dd46b624285032357138487dd0fb00e510be1a28455085d46a601b80e70a1201ca8d3c6410409469687d80709e5b392c29f8f2ca34739fc3648e74a34318d431f81d1003602aa8cfc665233b16e4315519b844a043c0e751998e121572312c6251fb1465e2ed862aa32b085c0b051938b7218d432a862aa323042410e81eb039d463e0e781d3022e18aa855c31504ea42aa8c6c03500e5462e3658766a313014c17651878d421d9a8c2c6450f19460e24984910ecd46063fb84dea0e302241a59070a2ff4194160447388e61e328bec7210f2945ee2d38618a12b42541615179874a0f228bbc7c30ace21528bac067045603628b9c7a30cba1e628b8c0310a0e14fc038916fa186024a0c5c18b04cd418e1a482770112418a887c067221d45b63d28796a2d7190c3c64ffb845e3fea895c27505fe44ac14c51698902137a3fdc24901261f443fd5167891a135a8b2c2c1002a13828b1c3e10ecd3fee1b38ffaa12b425427150ada15a09228b0c3a10825457e29f8092a2bb1b1c73e515ba25a4332232c4650f19456601584d4a2af002426f500d86861b14397900d05811fe642a87f8a1cb21548725155804e0aea8a9c139053e00b28a8c7910f1943160b090c50371453e80082baa29b1f1c039514b8afe452624384f4a28f1f0c8a2d079057d450e36390af21254506363848109c144fe1b39104a1570d0485582fea27b009c08883cb057544d689a87d2a277121c26b5139809a05740a980b1004e1ec415d513780de1f0c83f8162a26b42140b0448d891a122c3b35133842a2152898c06f20ce41f2897c7a30cba1e52896c7c320fe0582895c805103144a634c802ca24f169c25085c4a24b42140b45113901e43a63f58168a1b305ec83e50cb901a0afa857d09509c142760828168a1170214845509b810a426a82ec06120b941a606f909c8b5f16b42d747b380c61eca828c20b20a121861a2906890bf0d3c857485d8416444a0b1c20b02c5216e10590ca90b31594874407380ba01ca037c05d00dd01c602e8070857f018415f4095810a025217fc08905fd06e604381b88377021c0dd44e180c61382048c0850121148e045852289bf018c26f44e580c61392271c06309c50b0e03082c2858b0184162416980be05a20b2c05f02c9059e02f816682c3017c0b0452181161482049c0850125025e042809690af164c2a0430181120c023dbc85d0f6d213e42e884e900b2174402485590be4362429c85f10a920ae415885a90a320ac429484b9056212a421c82b108521264248858908f212442848079092201a401c857108d1ffe42b87fe8f6b21843da47bd90c2200a00bc7bd002d)) (q (ReplayFast.packedGroup 6 0x1940348dcf00ce36a42c4859b019a031443d8dbf04d209b42318def042e0d3c42f8db303da07ac6c88d9d010a04043dc487b89ee4c9403581ab00ca18440338da90b1e38042828df50a4236740bb888b10f61bb426488849be71c2490241ab8b3206ac27f932513331dec4cc4db584e64c0a0d5c4f90a0213fc2c4858f0b3613dc992806900ca009400c93351bda338c99f8dd31bf220ec9a884d30c2205d40d587a10e824d343c98db510be37ca9a8c7a100ca13fc28084f91bf2174427b883b2673338c3c6483b804a006438086ff09a906ae27f850100ca4c9427b84f91bf214846d1933f19c64cd406680c503564cf40d182690c2209b499c864508e21e32290c19d0baa18420d5c20b0c2604040d581611b6a1f9c313883b0a42381a9a7c1a304d94d160688025268914862428520a0db0844836534d819a00847f681d0a697169c2e2534985261ab29a3c0cd018a05d4136932ca68b1c04297534380d601946f284ff1bd94d0603580651b4613fc6ce51ab802a001c8d5533f80d6019c0328dad09fe36a299ec06b00ca370c27f8dbea6771bfc35b533991064cc42c7870110f54cb6033806526594cde3e1883109bd4cd60358065266a3f1c2858dfea66b140427f8e0ea6671c1c3c653319106166444450d1a1a20dda86ac39f21a94cb6741932d1b36019c032932f82ee369a996c0671d0601946dd4e83a65a05ec0be8e82a65b3a4c0bc8ebca227444c160489f9fda227a995cdab02ee3682994c01900461c1438482baa64f18ec0e381fea64b0ff480c5323923621e412188f8a64304048354e8582f605f4742531f9e5e142479f531d80d601a438e86d8a637140c76d5319a61a2212447c43b08f521c64478870a62f18ec3c6531580d2019c2249313875a0fba988c06900ce0e941f5530f80ce01947648de902f63c92986c06b00d24c2e34b86d6a61301a4033843f07d94c163e488350a02137c0048070885f08342175303868641723d9c7b305814bf63b0876505154a16139917d86a20b028a6c59f229a2102862c04501e2020a41ec82f107942762bf84f499771e848be4c9981aa032c0c6826c98ab15345d6c4890a592e5e30b81ba96ef0d4c2194af38422427254bc05f04321f7a541c0f303da02a2538c5bb092e1d9a4c8c0550baa13623a2c7450f061d224b1c1f102b9258610b816892bf18e4293919e8357084408281db02ee4312096c7a322e644bc32e8429025a4b840d581af16ee1a2c45ec23308b106be2249172835718fc31a84490e1a2e3c5cb92fd175904b63b8812d197645cc096930308521d4464c81ab250a2a5a0d5d173225e0d9c39289910cba1e8c97f412da60645cc89783670e1a10a43b887510e9e1d3422888bd0c7a18fc320930912c229c4541872515e6257c4b18c4501b2036c20984150dee0bec17c81ab035e146428b90990f6e12a409685c895e718fc3208a710ea24a12541cc9525fa315245ed17308a210fc3a8842924fe4c0c897870d0cba1e8c3b888bd01961c942bd868b15e632542fb92fd04ce315405387091ff122f63d191730cba44bc1b3930308a21ca498285eb087e1d44214927f0e1a22f498489610d1647545414961926e4bf44b0530998c24bf46205307840242cc8d34a83a25e1c342fb8a830e9e29c47f7c1270b8d2a0e50a92fd140129c654192fd14e122f63a7868b0bee22f47fc85570e12126c2e28ade917b46c4079806700d622f41338fef0bd14c1629a9011004a1a742dd85e907c21d9c3458787236246ba981d173085219743a8863512e206a420a53018af6125c29752ffa3aa4b9297ec74d25414bee1fb8478a5f319749704b3d8a2a1bda53bcb3d25ee268c0948a76a5ef04940978a06967b26fc51f8127167921c6438887d025e21ca447d2f7111e04a444c52f7824e049446852f58e3a1e52979c7710ee94bc62d88766a5df1ebc3c652ed894a4bae34886a6a5d305bc2fd92dea5cf1d3c2e352e58c821a2a971c3f520714b8621f9294a5bf16e431592170bd14b7635492db8e9a1dda85ac78321694b6611092448f5310243d452d78f164b5610081ff009a02b2969c6970d6d4b4637092cf8d1e1a9a966c08f0a8d482690483bea5971c3c34986f6a5931c240538338a58f12d4263802ca223006c88852c580a202c2961c4ed0dad4b068bf8072a57f192c33d52bd81020bc295dc42905094ae62148796a56f0c6c72b52b58ec217a2959c5990e694ac62c986768f531ea43bf426584ca11f2957c4a70d4d4ab637f878ca557191c2ad4e8b9d263a2c0ee8e20a55310a48b952a78f160ce2952ce8f03ba3862951c6910d514a8628d86f6a53f1a4417b851b0df94a762d3929b8252171a94cc5b30c614a5e3c58200a52b1e943cc52938c96186a948c2f7083146b62b591aca51f1a5c3b3528d8d264a2e17b86f8a51316e43338632a50f1dbc3c6528583621052941c5b90c61390e0f081db1c854a061b48738a4ff0bdc209527d8f02478a93dc7670512109a93cc08906821f7a93bc52f0a6a18e44b85275811615b442a5273869e086c84c5271844e10740e7526f81f648f2936c63f0a961e32935c0fb24d3088c06c526786aa0c9413d8308a4cb012404152638dda1ba461852618dc61b9c36f8c2aa4bf1a44355525d8a7614e4712525b86e2115a8d2d1a509bd49662bf8794a4af) (q (ReplayFast.packedGroup 6 0x1c24309878d0d0637fc2b3864e8b13019403580671b5207e46f28def1b7e082c080817702c242143fe8dfd01da06ac12481d903c216246c841ab8cea06aa2c4c0ed00ca01ac0338da9041604040bb81610fda20843f580691b9e031402d801901520c4c2c48dd71f620c9c2cc858b1bbe21ac1a180c28b1303b4032806b00ce36a4105810102ee058484287fd0fce42840348dcf019a0084044834904ee41ac17e8589081a09240e781db1b653ec6062801901520c4c034806b00ca373c1938ddf068603ac1bb4f9b8072037c0494def80d601940338da902023e6c701845300ca01ac0338da908c637bc10b80691b9e11b46ef834302d21fb441484309f371a247d8864109ee17ac7ac806500d6336c7cd4fb1834601a403580651b9e019c6d480cd018a008488b82671bfe11b42318ddf1bde37f4077856710be36cc98981ce90f7009400c863d10f53e6e76a878c8ff707843fd4f918ec2175a6ded3570c2136866de8dc109f236fa0fccda103f23d6603580651eb237d46fe85051c013d660328f591e6a37e27acc4fb09f23d560328e0a9ea714146fe4f3589fe4d4a795c4f91bf13b3e0bd90ad00dd368676785090a0e36848ff4f2786360252767cda103f201ac766cfb10a163ed275bc6ff25a537de0358fb49b43140c28084fd03f23eea6cec17b1da107e627b89371b3a06742ea8021003205641e3802509ae37dc0fc864b1d9936767678d9d1d6e3682791c46f0f1936860328da09d9f3674032850109fe368a6cec06b00ca3b3c6ce4ed984e60afa767c93703f2192c27b8025004200642ea8df7033a135c0ac83c71d9b1ae4758c06b00ce4ad249bc0651d623b3449b8de89d9b3ac428093429d6301940358de50b37166c7cc4e0f847a19f2704c0e70686215483587c3000a01ba4ccc293078525ae1a49092910b085c408487b8c7e134a433c7030f1919fe01280190eda1dac26b41f990ce07e4758806510f622147078eb103f2219c43d888509ee19fc341896b09f201944cc8df91bef175476a499980ca4ce24b5c87b10ce019475881f91c16221627b8065004a006427f84fb1bee38246f485d509a63b54341819d269921ee43381f91d6213dc0358065004a00646fe8de51bfe0674341887b0a0a3c9c6fa487b90ce01940358e0090cf07e4758935110ce17ac27e8507093601ac0338021003221ec7e08ed3033a1a140ac81551e660f1c0ec80e502f6082c4b58f5690cf3ac40358867033a22147cc89378a063e92442c06b0a02166a433c1f926a23ac4442868309ee01ac012801910ce3c9c49b48679d6207e49a888850d0a1a0c4cc867f10ce17ac07284f700d6019c010801902b205543b783c703b21e3476a8ecf0a023b3476c8f529d9f03940338ecf1eaa3b66105896a9dab009400c84d70e0a134a4ccc4f700d6009400c896f1daa175426b84d3033a266276acf250a023c8a4b7cf2b0a023cba442c4f700d6009400c896f1daa14044428fb91db23c9e2ea84d71332134a76cc19d032e3c9a442c68911093b56035802500323ecc7cd8f350baa135c269819d0d122666382934c92df219c035806700420064072896f1f663e6c76a85d5033a082c0ac8155078e07644b58f5892df14042818fcc92d742b4866486789ee01ac0338025004200640ba88670baa135c26981550ed61c147f686890d0622140bd8ed50a023b62442cf3d0a023cd2433c06b00ce219c2808fb31d9a1a1444248679f723b3c342817b1e5d07e69a8932512ee07e481f896e83f307e49a88eb110ce4c944bb8065133225ac6fc84f91c1526664bb84f700ca14844b58dec90cf13dc0358025003214047c889990baa4c3426b41f983f23ac4035886726b2142c7c88998a6b3219c0fc806b1f6a141c7e14867a6a24c944bb806b00ca25ac70041f99d6207e499284f700d60194290886683f34c9475884f70a4207e29a0c751077d3ac60358065268236766ce8eaf0a163ac29abc64326ab16c42eb496b8dce25aa9a0d3410a023ade2818eb692d71bb44b7930d12d54d0603293411b414d463399350a6a713ec6fb5351835619da98cc88b207e1dec44386ed26314d3e34b86b8a69b008400c815902aa4cd63b78feca0d3021c8344f919f2213dc992852123fe481627e8fbaa3ff01ac7e14fab841620427c8c4f70a12140c992806b0a423ec27b3d1bb1c053bee89489449c070334062934e933324dc28484fd1f3924de7c885031f2d21ee7cc84fd1f2907e60358f98835701ac03281ab03f2219e6f2859b8a163e720fcc8670a0e142c0d585890b1e166c2cc84f7264a01ac033887b02ea26640fc85211d9a22160bd8f2a83f34c9406680c500d601a40338025003209a413681eb03f211c423189370c221db43c6888509aa3b347b38fab10be3bea49bc76b0f1a1c1437f8936933321ec433850b035601ac033899902f23b5a4ccc1ab10ce142c0358eb0910b1c044cc487b90ce06ac2cd888510f6142c03580671dae3ac40d18033020244dc79b487b8a164c9443d4dfb8b62190c8ff488590ce142c992819d10f71dec445486f869e420a433c5990b1e06ac032806b1bfe219c2c4859b10f605d40ce81a31b3a36fc032806b00ce36a4105810100d2373c8358351069e380c3c98dee90cf01940358cdb0116021c433886f1bf636cc38086270f424d3243dc06b0356) (ReplayFast.packedGroup 6 0x3982465c8e101164b2a454c0850112232c46d87071151232e37586e9119617e447348a9863e22a27b3c7831eb70ff43bf4f5988761e5a7abc43f0f2d3d568d582c29e031d8c36b4eff82f6434a76bc0e70f653b563b283ea9d9f419c0384ecd874e108a73cc57b06c21ca23d9d1ab0f6539de33389709c071e8c3cc4ba58dd21b8c5d24df7894e497a6f8ca251402129c5064de18dd61b943778cb29ba314046ef4dcb884e0c9480a4dab963e301c0978a649b5331ec2538c569b2f1b7437586e9186536566169261184d218e01888629b2316cc31649898452057249bc767091a227e34f802c910b1eb43a3487b8502406a431c0dd218601ba41dd1e306211fee02185050d4a12ba3e9c6410f56219a3ddc0332485166e364917c8b13191c10241ab80ce06ac0328589267e36aa2c4c5890356019c280931a835716242cd84fd0a02140c0d58fba8cff190c2eb459b83563d622a5c1ed01551526382876b03f318fc89141ab835613dc6c889370b1207e4032859b0a9205e47aa87bb0bde152c6e085d109ee19fc03480651ba21b1c4c686ef131220ec2f58f668a9705e427b87bb0202019436087d30ff6152c6e08e050ad612142f580651c06118c2728df1106a085c87447d380ca1f4c73b8dc08ff705e427b87bb0ba219fc3c647bb8cfe0194012801909ae134c76a87fb261a1eea3fdc77d0c221f4e3448dc08f7701a40328f550f761b1c6e847bb928a049c44f459b83f205dc2a4cd910b3506ae6c881f9004a00642a481770356220c91684f703f215240bb8d910356220c43d886301da082c2c484ff0a0219fc49b806900ca14dc3e98d971ba615342a98e070ff637843dd803f05be372a3fdc1770aca37da3ddc589090a019428084ff00d2374c0fc81771b22218c080893700b6378479182df10ee372c13987bb0fd6465422b47d380721fea2a4c58909fe140427b8d91126e15243e9933d0cfe03340628065004a00641348e77110a134c26a85d10f1a1c1c0568d96910b19fc03286470f1a154c6cb47d38a92162427f850109ee19fc6c8893700ca39e43e98d97110a154c12f8da88fa724dc27b858909fe140433f8d9100ca009400c84d51b2e031400c8885015a097c3838da88d6b202c15f45498b1236440fc8937007215246ca85eb0ba213dc33f80250032008c73c8e031cee11b43c686b509aa14dc384911f01c613fc280806900ca374c6f087d31b951ad607184ff0a0201a403286b51ba6381c6f08dcb0a761f4a73cc5012679365627b854b1b2a162449b8d910a921744280867f0f1a4cf473bc4711c05152e06880250a9614ba6cac589126e36442f585488fa709cc1a187d31e4d152627b867f0a023b54012808d1b2a006426985491cee4cf4344926c9cef13dc308877d0f19365627b8ed5004a006426980cd018a36547fc864704d24cf26cac0250032134c76a855a9b2317dc2c481f9126e36446ca8e7709fe068c2fe933d03561dec4bb4e77834605d4080806900ca38146e88dc10ad6121410581610fde1fdc27286c71c1537de0808e789b2b37dc27b8025003236542f884d29b2b37dc6c88937034605d40fc810100ca14dc2a68d951d9a37041058e769d9b07e401c8d91126e068c0ba80e3267a082c0d587fa9b2b36442c480651b2a13fc6cb4e7986861ff273bc1e1226a3e6a72ac75d0bd11ff610587fc9bff1e843ca4df79b223d626f7c085011639526c8c58903f224dc0d181751b2214042818f3e9b2304046c847fd81d641aa341c7a10f19166e99293188b131624035859b03f2162434187fc90d709cc1a1886b0fa7432c3e94885819a031400c826704d202ac343855325dd21ae18d80908d07068c341806b00d221ac0bc810110c622142318e030d0a37bc2858f691f163f048548219225937be0bc806b00d2016c7b58fc31f1a3f1c1a180e9215208648bb488590d601ac0348def1ed63f0c7c68faf068603a44424def80d601a42858f691f163eb41a180e7110921ae035806710d5375e32293549b9f0dc422f46839bae1a0c6e74dd788da13dc0358dd71bbf3b3428385091f85375e06780c5004a006441d839d0e121c1c26a4dcf88da380c343846d2232380a6d4d11b1c051a0e27b806b0cfe1a0a3fec5890ffa01ac799806b0a163cda435ced30a163b5a3fecda903561624285886b03f2039401987fd1b9d06ae33981aa9b9f01ac0338ed69b5316240fc806700d63b4c080817d1b230394019913690d716240fc817d01ca0334062806b00d2019c010801903b207840ed886b1ed23b4c73b8eff041602a40e78313081a364485383271eae3df48668273069243aa6c8c06700d63b4c0348da91ed121ae2c4806b00ce142c76b85890a1601ac0348f6b03f207642c4850b1b220784035886b1cf136ce31c855a90d7033401081d10b1207e40628019015602a46d990a7064e142c283806b1bae377c2a68dcf1eb63dfc045886a9bbf142c2838df69baf01ac2b385631b9e15343138fb29b9f01ac7df4db3841605f40728da9902201ac0108343069e0d247c492711ee536460ed806b1e0121ae1a490508ffb082c76746839ae214246bd458980d601940fc8de51bde36fc2c48dfd0ce6019403580671b52082c080817702c242143fe87ef1096336c06680c500420064076824903b207840ed8d911b6602ac05481d12342)))) (q (q (ReplayFast.packedGroup 6 0x10743cd808b010a1c7c2bf8e7d10da1b1c73a40bd84920e1405e80850492022404583851cba1c0c43d86ff010e3904432878301920c2c186827b083a394c1cc8972817b02140458e7b017a39d438180891cba21943c188591ca609ec185836106aa1d2242cc06b010a02240458e5d0e0621ec6f780871c821e0c05c88ab1cfe39f43a486c506aa43d4942830d044e203c2068e6f218e2dda05ec0850112022c72e870310f637bc37f88650166003c05e80b9017613744578e5304f60c2c15d83610092468c6c991b310b122be26e8def011602144578d9300ca22ac8d186d910d922ae37f8703010e02140458e41011239743c1873d1fd20d8420e80d9043a22aa457c0b3017a02ec04580850a0245743d9438590ca22c445c88a90a6e36bc1c288be8c5314c429785b30912175a1c2c865116236bc12488a90a6e021404486ff070a032c47d852f0056007c244848f0576396472d8e4f1cbe13e482388ae870b219445888b71b5e092445485370f160214044862911e20e142bd85771cb602140448e631cbe25b4059800f00060214044850100e61f0c41892311cc10e161248089010a021c3c58865115214dc45b88b11b5e18a44788e3b268a22e43c18531038203641c2808b01122602478c087010a21ec47880d70af615dc185830d00560a2429981c7120d23c6298852f005612548f2830e8c5323c44328249010a022445485371cbe18a400f89390a5d18a612480850112397c43288b11b5e22a429b8629127315ec2bb8e5b127225b66c68e57127f0b943a249398166000c280893900e518a604280891cbe021c71d86ff10ca1e2c298852f0c5200ac0148489091e0aec72c8e5b1c9e13e44578513010239840a986a51c3a175c53b48af923e0a4c4574939801e02f499b48f190ca22c46d7887b117222a429b893901ae0d84297848f11e124e643d88a90a6e0c2c015852f0af615dc478c08b01121b64498886c89b71b243d9424990ca22c445b88b9115214dc26d88f1117e09243c5878301e61a2c07a88b911e2022c04486ff12723e0c7c08f1b0cea47144b64939819221ec185830d04f624e2491c7530c3d092645c88f1115214dc056804d008a02bc0ec80b3000602e4043808b010a02244918f831dda376475181ed1e3605f403787c90ffe092433a8542924714dc056801d10f60c2c1aa8537015a011402782ea89b7219445888b7117222a429b878b1246032c07885310a5e00ac00f8489092a123c31688f111f602c40f885d7117e2194454853701621bfc15d84da924722e445485370f1636bc84080af015a007400f8045009e248c29780d70aee0c2c26d88be9167071c3168765084d136e454878b0f06021c04486ff09b622cc7718f4b1e9207b43458f050cea25b4253893e9167144c459891f0942250a459c293116536be47888b9810a022445c4993810e022485e4923803e0134903853291f70324065830b117700ac29748b7916221940428089116e22e64c988bb0dfe484c4bf48b790ca22c4042808911f6248c45b8daf051a0c8445c4daf810e022c0448eed0452021472e86ff115223c429b8f471b5e03d49158f851f02420400c80451ef6376428386a5123e144c1c292469b5f0224045878313031d2438686fa916f248c43288b111f623c443d88b701920c2c186827b073224e637f8783010e022c04289391c82394c20e8973915603dc175493981e20baa45bc865116223c443d892311f61bfc00680bb0116021449c8def12e6399c45b827b05760c2c73e804900ae0d846c98e711cfe46a4362917e92e7021c042808b1c8208a443d8def0e7a0d5473e8e7f06161b14011828910da442487a48b7810a022c0438e4104520bac03287450b020d8406c48ab811602147378e671c9611ec22a88b7115524e643d88a90a6e02b400e8045009e0c2c1aa82ea9247219445888a911e214dc059800f000602f4043808b010a02242bc852f0a6200ac00f8489092e123c31389231c763ba477580ad01e23bbc6d784f900e61f0c41884e112631a4c37e4923810e021443d830b01920d8405689079c8a38fc71c86c90db621b247dc8a911e214dc45fc8bf0e16022c04280890642151437e828d09361a3435d48b991e222fc37f91c5117123c6383870311c747144c048bb93261c0c45d48b3894e22ca45bc293120d22c643288b1115222dc470d1c712e5236e1c4847a916f219445888a911b617cc49148b582360f0a458c8a911621e0c0458089238a1bec37e870d0ea61e5445a864b1fd6255c8e3865912d922d63c187950c961c1c7f588b5238e196445b48b18116022437d808b010a022418f87310a8522a63c1808b010a022447087070dfe1c1449a893911621bec37e870d0eaa1e5c18f842906e223ec93f88a891c323843c18085011224c43848701117226044bf831f06e2241c043808b01121bec37e870d0eaa1e5c20c843b11e1238690a88e30e122382475c3ad07cd238e8e288ba91c3471449a48a9887623aa432c8651151236e04580850b22150a465c6e90ef5219604580850a86219446588e30e62022c04486fb11c1233e33387949153233c38288a890cb219447188cb8dfe22a647091c511b5219643287830116021404488e11152232c43686fb238a1bf438688db0d1a1e5438386d50da61e5c166887b0afa08bc06c8f7501ea) (ReplayFast.packedGroup 6 0x1dac37f8682a847122429754218ed60ecc34d8766a83f1bbc3bd541d8b26163c60c541b84b611eaa0cc2cf0d2e1b52940d28108f54e5635b93950d7d505e0d482f312454ec69d883bca82b046c7b5512d8e0a44b2a09c76b28231c147f6540f8352187aa06c75507794e0e21a938324514e6e1b8939aa817023410154098352501e1d68449084550167e9940385e650061d6844908414ffe377873aa7fb046c2e553fb811e422a9fcc371272d4d6e1b88738987f1c14097935a95bb2b745e98c3f18ee0dc42c986e30e754fde34b86baa7eb164c7075385a45210d49c253f386360f0a9f8c4890a654fbe3cf8794996b32d437486ef185132d665a86ed18694f663c593d8a7db13249f5c7050d6d4fa611d81e2a7cf1a6c35b53e58d3e1d9a9f1c04d01ea02a29f0c76d0e02190c34153df90f610829eec4272026108a9edc76d0e02190c8dd53d98bae4f5e08d9340a7ab0eb449c53d380aa13529e8c69b05421ae29a0d3410ef106061218180a79f1a6c15186b8a79b126c92f53cb811e46f29e4c3fb27694f1e1d6844508414f162f88a26a787015c02985d6a22f1bfc88b536b8dfe4daa7cdcf9b0615412e3d6904a910b1c0c44253c186d24e029dfc4a30d4d41063239040a037406c29953bd894e12945fe4f9b8d363e6a908d21107794eee2d393b9894e17129dbc05709ad4ed616788eaa7670a4c7eb53b1873e10829d7c12922514eb6013830aa7570c2c21053a99efa1bda9d3c29325454e963ad86d2a7471c343a25377811e4dda423c847106d4e862268798a73f0e643a5539b88be4e6c19151e18d7e1ae426691e0a73b10a481d539b83c20f0a9ccc39708ed4e5e11e845ea72b1d8c80a5393875a0faa9c8c28d0d714d6e2e385cb0eae126c9ad83c0a71f034c133538d811a0c8a9c5d36708bd4e261498f34a70f1e9c7ad538590f623aa9c1c87b27051dde1e183bf0eae1d442e486a50eed4e0e1fb88eaa70308cc22f510187324402976c6ed25d94dfe16790f8a6fb08f48de831708b54dee2fc8b22a6f3417c386917ca6ef417c191870d06d21d127bdcf7b0d554dd63b88778a6e7129c8dc8545063237da459c63b11654dc6146934ea6df04bc731536da0be1c343a0536b8f4e1d029b4c75d0f194d9e1b4874aa6cb0eb421a84229ce339c41855363811e0c829b0c08f0a894d7e02780aa928f251c37b535d859e1b5a9adc28d0d7d4d661c692b4a6a708f42138421035210a48de845b011a0da419c5307825e4c1a9a8c4970d414d362bd87409e933d2435e53458852115a9a1c28d07794cfe3d5933d8c6a1e3299cc57b0e8d4c6e2e081cd0c594c66046833ca6271e848654e619cc21722983c4a70b954c160979128a5eb08f4979c58f0cf94bc61d69234a5c7123c2bb852ea5a31d9421152b585560cda94ac70d20bd49ce2238420923706ac48d495d811a46f24a4c95d236a2522937c23d04722862936c1c30405498e37486ed1649498637486ed14d5495611d867ca48f04dc8854eef9dde295a921c6ed0ef548b637486eb186d256e32184cb12b548ae1fb83eca42b1e7c3cc51ff835624b247cc1ab11f112f632184bd0bae18140a951e58996157a8e3c02700520c4406b8534a357046c85f51a3835242f28afc029003e0562012c02522bd46860d491b4a2ff097c3d792e4849b093406c517d859e1b628bbc5a7116245c624d85c4a2bf034429a515d892e14d28a9c49b116145363d28794a27b10a43ce5137825e42fa491c9230df9445e24b91169ce30d547384289851209ec35c50a9873e42a289ac6e325e544b625f92d2a23f0fa488dc225021e074288cc7570b8d445e24486b6a21310ec94a50eb835239d2874c4490f39435e396867ca19711243cc50ad897e3c9a854c1a90845424e097908b847a07a2841c68f0dba1a9a840c5a70b9141c62d38f82a07f0eb43b48766a0371da41d68a709fcf16f43b34fcd8b7a05c42f44fc7847a19e27dfc0ef21c93ee63c2874a9f6b1e843cc4fb387221d2a7d8c023019e0c427d7c0d304d93eb63d0879a9f3709ec35e4f8d87120cf27c4c0570abd3e16260855e9f0704bc2e34f7f856e1af27bec755077d3dee3a985c49eeb2a6c0978c80910b0e444424f73899a157a7b5c28d07853d5e09783be9e97017c8414f498d1a1bf279ac12f078523260d588c89e4f0aac35f4f1b94da1ba45354f05894a497a777c23b13c53bae1888ee986c21d1244bc1ab112d3b8e09785ca922f06ac48b4e7f847a39f62cc867c9ceb08f40f14e7186c21d0a737c0c9018e0c4401381ce9ccf08cc214847a9cc7171c730c757077d396e1a28e5981de414a725c0e92299391632093069c830ab48a94e3f842641c271cc107227937be070908a9bb315ec93b4daf8dbe4bca6c9c0e92609363625192d0972f01849394b7781d249524c0c34b21ad25f601d8f2692e7140c79a496d842a2e5a49cc76d25e1241e36f926291e3038c8af48e386b249ba45fc7ab0e9522e6380874a916f038c8b8486181d62182458c6471be522be36e9220915718ec4be485d80be2172454c7a51ead21961d384208283050497148598f424bd23a4c2290c491c7e3cf8796870b0d747f34249809e0aea05ec8b110ca22a429b88b9017a22fc38388e2817b0924043808501160e1472080891cba22dc3c1870310f637bc05e80d7061a)) (q (ReplayFast.packedGroup 6 0x155aa39c29317ae497c24d9401282e0bcc28a851b24263f4c621808d1902191c380855ca8d311241f988eaa87f1e84a1f545385e61c3437c543f8e023fb2a19c593130d501692d8c80a7bf1c8c1c393bda83603629cac4a7094a2ffa5fbc4a7094a2fda9c5c293280923ae1d693df11d54dce0d481fea2ab014c8aa50a9885242a298ac51b26e54a66276917ca503164c33e527b86e24d6c33a845ea49b51ec50351a1a30629c42dd848d0d3a1262882c1291cc531f6214925a97a704a41e14b4b86e251ea596c49b0d552cae93d93dc96131da4a344b078cf608cc9404ab98d221be24a3c94717a52a8e2c08798954301ac8824a9f85260ef254ec6e12441284e32281c7253126ee9de934a928f2f3c58493a71571233620290188817129c97542a583fe08040f9c04d02b10096a408025074e071c509402583e6504c3cf8025262a0a920f9c1f318fa1ea40f9840b291e1bfca1988cd16aa2d1c5968a9f167523360f98c7d0816523c37f9433119a2ccc5a08b4b16224d2c54e84a10a722c8c4c3860f138523360f98c7d0816523ca1988cd16722ca458489471632163c4c385fd1375233637f87a1119a2c2c2fe89bd04864e2a466caa10dfe23349a5849b0d6e518ca1f4aa18dfe2a7e28d8a9da696126c8d0939483e7102ca1283a728e607cca29461588762194a4e830a881750cca47949b18fa102c59d85f928ed102e3d4840b16662aac5b38b110b264d6c386947d27dd102e2058b3916862ca42c98b091542528ca4486150ced102e2058b2b15462d34585859326b61c3438793ef169226e634b924c8817527c54e8b07153e0dc480c840b08be090c4dc4a9d8b4e164c89394a5294617e454e54a58bf22c12a51d35b1fd65286386864b27dd527e59a91270bf22c92a4ec36122d9526e15783f3200952663868796a92f06a49495495859e0fcc475521d8806487280ac5790a610ae62dd8766854b0e9c382901503860ae4a1f86b70d7212e41525493835240caa48c2430cf10ae60a582b9079d523e1db9481a90231f2630c42924292b56502947b18c20dc456a5475a8ea52360288202a917163c4c354898a363f6c30e87530c961bdc38693eea90f164c39c5485a58e1adaa41c3710e6d52063b594698f3e0eb4224942b2802432ca34871ea8e31694318544d873e4d0aa10c129077d408e3c1847c98fb00940e383ad14274f742dc942090f716e43b340cf8af214ba012c025019e21ec63e8b2b169e408c5a38aa30ed62c2ca15940128d62d342c98371226a1ce45098b4898fb009443d80cf20465134a19947118fa251aa3fc51b281246d2a3ec64b0ced251e59488d115422c2428d89471686164c1b892cb0e722cfc509c70d0d2e1b4a4a3c51b0f42284c0d48fdb0c3a1d4c3258946a8e350cc63e8b40a89b50cc59d85a728125132509c6ff202a4e541d983b5258d27ee390874090f700944fd8a13188e322c3b59023089250aca008bdb28d621ec64e88eb0b2619f412183fb142d50c616486d69f3705bca154bcb87f6410a509cc7d286651c24fdc9fb17960eb4224940105e621ec9a0812914261de43a6874f0ea21be42e283bd0e1a126c14687970f061afa509d0f91425317613d943097973174a198ad50ed61124a159401204651ac43d8bcb18c223ac1b8845f04860fec5024c5da8663174a15816f275e28424fdc025019e27ec63ec76b280e06a49a5849b2066192c7cd9428987750247ed46d389da1b4a5e2c64b0f312b4637f934e93f72b444fd4add8dfe1afa568cc3b28661daca03942b280206a4179887b28d6408ca338c7d15ba1a5c96149fb987650cc568876b28565004811946b178a31040b7837113f651ee121845e987750cca03940103520bcc61d5441a8821862a3cc64b10b151de5968b1d224e2d1aa3ac1ff040603cc05654738dfe4052a38cc6318fe310c28d9417a80e505ca00546f8b4e3f6aa36c01d0056134a811d229075a1daca1592e1115251ac33785e506c24a3c39440cf804a1daca15940128d6112443d9433019e1e0c86587970bce408c2c083610dae1ca2a35c449075a1e84865879728d3408c2f28766819f500443d83ad0ed647dc144876706161a641aa80cf05621afc634c04b05d530ee61d8c5d18d2519e28d8922a8c31de43a785c4a02b518480a86b8a51f1dac94754658a361502a31c2b10d7d50fe34d8699287d4f9e33388aa804b0094a0351e789721af2012c7051ee6009425c9315075a1124a1f8289084100960e38f730e0a191c01293e723ce50fa7b9c6470e0a028c7b954618ec61a6c9ee545f9916169c636545d835621e2067c289019d516ea1e8420819f033ca1f5459813a0362012c0250aa9515e29894558af215ec9f75453855e0f3aa28c6930e1e1be2a27c06500d6144a067c0cf061551365a38b2d1fb62d52a25d439084608840ff54498dde2c82a23cb670dde2c8aa22c0ad0409510ea1e8422a883192c884543fa87a00b40e193dca87b0ecc1da802ca87716647ea543983fe080c079826ca86f10a43cc5435803a02b2a19c3ad08921084a19830b0d364f52a19c449075a1084a1583610bbe43a2a18c355061540a63d2843b20521094a17c3610f2d50b624c802ca8570eb422493df07dd50a61d690e90892509e21090230ecd3e6e3b290e9089210841b087650f3210843c18f9aa84b) (q (ReplayFast.packedGroup 6 0x53362d88936a99713242af54c985e606a420b52b7897616d42eb4f718dfe1ae27a2cf71256e3d12a63c1d7040153161178422a987525c43d5315838a4c52478c03d11e153061d383caa97f0bdc18e54bd844e075aa5dc489005952e6299869909121af2a51d4a3155d040e1a5840f020552de2be84f4837b06f40ff821f023152d61d28766a96742743a254af8c7652baa58c5bd023152be2e081c5295e033c31854af8c764e64316852f038a400aa25c1c10c59063609d81c3023207fc0c6944aa95b00d45bb54ab97261fa45a254a9a92e1d9aa53c3a124fd52961f581130ecd528e58182f716d1379627f850b1bc90eae09c802c87530ea41d5802ca92f0ebca4b549f87ae1d9aa4dc5b92731525e1d8802c9c130184704542ba85650e2144c2890621524e2de83b10ecd47e632091f8a8ef029c955547382de0fb2a35d1fd0c2151a6085810d0ecd50c606580d504d9093612a824ca853080ca14924aa85f08a4a15c22303fd50a6100819704054f7e3239198a73318ec315538d821208029c0c09b04014c562e0862ca5fb05cc2f452fb8b3250745fa52ed81360ce294ac64125dd4a4e04d838f06713fe62df852e8a4b3fe48d785251ffd49ee36f86e916c5493616392fca3bb0bcc8ee521d838e18c28eec5150df9475e57a829316c940b62a982029f372dac3758b269d9b0bbc93282e899571b8465f4c87804a31c63d7825f086a4bea62fc44905092f7e27483c8979b04b43bc4ad9894e2b625a3c65d10b12cee21d9172965b4a5489748ab8caa22aa589caf905262daa584c1af00492c1e32e90ca95d70dc49c041bf889a06fc2114ad9894a3002556c4a715592b5e22587230f2d2b56330879a955b12945fa4aa58f4619048ee4a238dba1c3c56a49b3889650bc21049b18d261be20dbc4b72059040e08181b68307095c0c149678ece227e34e889e928f1a7ca18494381020bb24a0c4b70bad185636f9220804b185401248eb87ee1eb49cc46158eda18523bbc2930eed219632586788eef0f0c1de811b0eaa2cb42eb46f3889223aa30ad42b0b62177ca1444e9853e0ab40164295859e1a7427486d68307101c8eb41818e02157a012c181004a060c14a8c650c2a2d449f38c831f364a7450c4615804a32849f38c830b4e1de43a684491361060e9c18295004a06040c1946927ce18545ad912902523e6c51146158892501ca15940111d606a41ee82f30ef21d343a787710df2251c3868c8d0f3a179c36c418395b231c45e7894312824f9c62f9407285650040d4815f05e6248c28d851d1f36281c9268243130e40c41b8836f06d619e40c1877b0436142c872429583022c240128c75004a2c2414a8b5f27ce324494e8f9b144d0a560128b09074e0a54814843b038e2194648861504f60f3c08d90c0852b1dbc0128b0915e232dc6528be927ce32442d382951d9a21940d482f328de46d4819894718a21bcca1f927b19710a561d3842908b2090c90e8a2683034e0c56b8aad03020a544b38aa50eee04a47cd89b292cf060414a8ad7155a4f9c224896727662d524b3c69127662d1c2d38966852b2ab40c0876f052a50aca00946b11962baa14acad7155a4f9c0c084491d9a06a45838295190e169c30d864b0f321e743d0870d19561ba4a4142958d22219417981d90df21c343cb87a1052a32242d389b0852b46e434886f90ade4bb437483711fa6474c975873b052a038c47884a70faa167a583c8650ede50aca3588cb17bd2b5e9c1818115ae2ab45e6946916760a4c224940105e63f4c63582851b5e319a556d3e703022c24645945f08922c24656869112cf501c4b3940093633b34432896783520bcc4a3c61b291e1be20c0d3e7128e51a40c0896708922ab4894812913c23e6c4d84aad9b5e1dec55486e9050a2ab24f0cfd726961a943bd4967928e0604a3484492706259c9d993e713c2501ca0081a905e640cc465864b28e61e643d08b6693c336bc5a4828511962d324b3d46927ce259c4f08daf253a3e6c4f282851196279a4f0d4691b5e1dec58786e9050a2c4a4b3cb0b1f364ebc4f04181928e51a49f38b0903022abc572929d1f3626d20c0c4491612251ca3481810b4e2c1c4b393df262a4e34a3b929d1f36501c51881a925264c4aa3bcb6b166e1e84a1f87990ebe192ca498422a7bf2da494e8f9b145d4e369c5931506e22cdc22f864706e2169c11985c7271a046ca4d8fd4960f251c22481810b4e40a4a4b910892cf06045849469162a4a747cd89e883032c249f39469169e0a4c4b38bdb1f3650ac50b815f025206024b3d3e719361a444b390290f4a44248b681bf0c9619bc38693df193a2c1c56a8df720be1ccc6238515064651dc355549d8f421c743a0549b83fe19d4a49538d8b8e171408d86a5271a1622a39cab90e1a1e743cb864b0f4219e481982431f36285256dc2f315712b569518737062a2ae24a3d3e7004a51cca3493830892251c6d78adb050a232c56f4947928e3e6ca03940103520bcc56a870d15724ecc5a04ad58f3a1e5c32587a129362b524a3c9470dbe1ba45e8828517a9526e4c7861aa91f192ca40c70d0f3951f60778731068e414aa39d3e716122b8463f894f18c651a45a2829328e640a43d2843b221206fc3cb864b0cde1c349ef8c81274e417c58385150a361ccc92f8c43064651de24d8647011a) (ReplayFast.packedGroup 6 0x3a7618c83171d394a963848feca39b0fcc1d291cc9dbb0a3419a4ddf8a06377a744d2a51d11391e7238edd03be3a3ab06c2dd0dad582e18a8e1eac1338643528e24ac0f175426b5605859e1b5cb01c76307cd58062dc8632a3c31c148f055ff859e0e3438182e905d60fec862833c9f23190c2648f9123e93ec619d833d1f6243d28f2c09f0e120cec18291e5005957f60a19224abf757e4182945aabf300b40e694429eff1c1c2678f7eabef0cecafac0f5015557ce34d82a323e90e8e20f876682430e8c09083beabd7338caf58d80abe3287c2c98a02abcf579c5a255bd8ed21db43b78b6b2b7a3202af0c5010a0e5782af7c28d05e157b63c087870e955786af08d7aabd714046bd55e9a4f62d643718b5cabcf129c59b55e581d2039c6ac55e3a1e61b529dec37f277957866ba80572b99577e04f833cabbb153426c55db8f121dac3b68489175a1364313948cabb303ec19e55d784f65522aeac12f14d9574e8ec912eaba319bc65d551faa3e2b02ae7c04b227557363b5876d2275572e3b587690eda570aae4c6e31449571e4e38293144d571653f8129148d570e63a8c810dba31eaae0c75b26b956fe3b5876d2b7e1b8c3748c6eab7f1dac3b68c730dbe31e2adec129146156ee07a8204ab7317a42f6909cab6f088c88455b5883e1d24a1355b38e1a2ae2ad8c09b067956be2ee86d8ab5b0da4a8f51858eda4612ad5c2f71fa5188e24a86230a6956a63d2843f238526264c4862aab4f478c18552b98e1a4ae296ec29325b956961828426ab470e941e75159803a4562ad0c04d01615666383833cab1f0aaca7cc7070d7126e64dc93eea9e753e4016526b8b0249aaa62c6710f31369611494c49603039c6d24aa995522c0417b8b609b4b03ac0778dc0841308441048da4a48f00ac011801d28b520f62d983ad039a491a129c253087e1e5c23a826123b1148e3b686370f1912be2418523107a12ba022c04529e5546e383951aab1b5664ac6958eab3f1c1435f559d8c8a175aacdc3f322f156660f0958eab2f0d0cabac6c72ae93bc604480871de1136e2b984daab2b03740394aa395461ca2ac9c7a508821e62ac8c6e925d5563e72481db1c7956360ef8edea5df18f43b692eeab17009c0a94309a3c60c22ac4c7930db5561e242856b09c156160188070ab07023c4da5581839e55f600d957caaff1accaac481784ea0c5440b557d80521352abdc1771c4155e60ee803b01252a2638386b694b32a244d2824314b1403e023900eaaef011c0ac528581ee09b2428c6c5250a204c42886f0aaeb46cc2709573801e55c600a905caadf554c318862d0d7655b624480cea3f71bfc8fd556b8f060cda173d0c505cd55a63818336aacf18d432c862caacb18dc73b556381ce4344039556180ae443415d555f8d3a525c821555d8d2e4d72aadc5630b414d76276935caab3015c15d5557824e172a34ec69d2aab13c436b55538ec218b43188497019d55462bc852c9d071dbc741554f85e64582129c253087a11d2148c2910fd155361f89178aa3f1a44a8f86a8aa971eb423d554980ae52eaa4dc6672935318633c864b18c21162aa3c6c90d8a3e7276bc3431dad55161818024aa8708740e741fb83f61e3287ec0ef21f955060f881d0a1bf017486f553f81de0ddc2d08843104554f629c87faaa770d7406c55398ad6121426f553788d61e32a9ac21902d14e769ce8746a6130fe498455338b2619ea6c8c6371b2154c6381900aaa5f10a45e2552d81ce01caa95c42b08ad4b460e392d0aa5303bc22f4d938ae609cc6c9497790ce009249ec3a10829246e261933a91b301ac03385b92a51220ea9388830bda246a441c93d11b24c944bb891b0bf64ebc44155298cce17a2a93c3f3262154960bc81771b85548e03480670ec60faaa90c7a10f2d547e55c828d05e60cda9f9c06b00d2019c36b876307dd4f7e24d85129303084c4c04ad78f422b5a9e7c0a727bd487631d921ca62b1bfca314f278e0e3c9a8fac70523e925f6070897ca3b71e7c4c551a58c764c52857c707279d21ae06e886a90df1e848ed455980c221ba2abc5590f16155a6c9c6c9215e166a009c17b1b2614043f58163002600148d2506d810e41b21c7d3f308bd0dfe1c7837f01b154763d1890aaa031e8c31a95009317262c3ca551b85564d3aa8cc2a70679545e3938796aa2b1bfca4e55138d6e4f44963551180aa134aa87c6630d1554363cb83611366109408a81d0aa170e84a84c125077d476639091d8aa0f24cc8b955058a4e18aaa81c5a71fdd49ae1ad926a8883110c22080d8aa03196434554ff80a201540fe54fda42e1552a7dc17107d542c685883e8a9f3525c7f354f782d60faaa7ac76507d1412e37f904aa99f53d403483fb299d53d6a1e802d026a070c2de910aa9e703c405654f18d3212ec35b54dd8c765372a77c6bf0d721a6426954ed8dfe53ae2679462a9d31a6c15082c7075e0a2aa73c6b929cb1d8c1f454e383463fdc17654e18fe61f12a6fc25f234d53769cc8631233e08a406c51f9a3f200920c6d43d0c8a16dc0c6802c821b04341014faf81923ebaa6dc21d03ad536610282010212492aa6bc05502b153569338eeaa9a71a6c7b854d1805a070ca2144998b761262a67c3ad20850e0619d833d07020c42997c2f721793a0e1d292349b373a0c6dd932f1b35))))) (q (q (q (ReplayFast.packedGroup 6 0x384c2ac8e23044e08bc70a86331c5a185c5fa421f8d82004c713820701aa194411684f5242e121c7148e250116087a328c43120ce386a116c6c10026389c2188e1b040e14347178e251a8600dc71890df0112022c0438e1d1c52385473c82272c81087e01b90de802738ac0098e13043e385c0768565044a385404382070862386c030822b1c460d3c42a883f045a38b433a90d91b1214042cf85370186200c06a86510c26185c71490df175a00dc71250d98862386c0308e2b0026384c10f8e1701da15941128e15010e081c1158e23069e426484b80c721b2063c041804b1c4a450627c9168a1b338ac2b280131c26089470a8087040e10c470d8061043e385c076822b1c460d3c84c909709ee144471791411c49004e71596091c2e03b42b284311c360184103960b1c46089c70a80872c96004c84c90972ce6138a009c4311c360d0c70f8e2b2c12385c2b280ed00264362b25c4312cde386ab05ce2b2c12385c2b280ed0862386c1a7966f2ced582671585650862386c008821d0442362470a8e2301d2217a86cd6671b11419e1a78e23248243648338074a48308841158e1702f6384a6a1c3511a853bfe2188e1b040e08b411782231c26388c77f8e168863081c2188e170586087411182211b1238547168e23010e388416c82d51c5e387c70c80e7068a00d471592318a1648c2218d13f0862081c0bd80e51c2638841158225045a0b5416c8e231c2a38b47178e191c3e0d1404380350bc2389c281857121bd44c607580e7221f385c1618d88a1b3081c11582271c2649040b04379868e0de2218d64b1c32443c0d08d89006a039c03787c320fe436471083dd1c2644c4218965b1c294366110822b044e385c86c8e12a607595471152318ace437a8a1c5e11c4d44fe0d08d88a21f3d5470f44319eaa10c286cd0d91c2910c66c48e23040e387c1a28430a11b022470e4f5585b23882218c0e508aa423421843798e5e0de238bc06b01b249141b183591c3a386c70f808904ee44fc073871726051c6e1a885610e352bce28186c71ea9214607d910e906b0d94270c57f0e510b6e16d96631c3d0b0e00881a185ba3882008ce2f01ee386c42881a11fee0044713850f15e648dc9328e1d003e00bc70c960904ee48c2008d1431c5a3fdc71288511c3638bc07b86c709f612042b884e1106e425c830884112d638741b080111c26443c2bd8e2b1c52599c70f80ef0e66556a008ce1b1c5e1b1c7fb8e2509f612048a18e2d0ae2138441b9061106a1fac16180112a6948c684e86c112d6202c3de8e2105320b94b0548519fee38c4b2c8e251c5e386c91888510a0a38aa918c1a11c5e03dc932850f1c5648c471356599c5e1cbcb3448519c325824428527989ee142427a84871c492bce2bf80f700ca4b641b08e2301b2443c1a7821d1c26385457987ed20c23b64b2c513f8d8e1b14713913f1c61212671887310ad203bc360833f0bc2384c02f82172cee386c1ae8e1d109249e2b3bc21700be444c84c87b9101a59da889c00b001a444a7dfc7311f7d59fe2b985751c4e59f62ee8e2cacf7384c1f28e229fe7159c7f956798d8a38bab2cd6591c3159de00882c0a1ff019487f5065841a0d1442a42c5a0ca0b1291dc48d247559d671083dd1c25450e03280f71fee088c71285dd1c4e38ac240856509f238bc918858101b20cfc1b083651c3a450c70d567389fe38bab38c4e12cdf1b1c717566d806a59ae0748072908f211c27052319fee38942408e312c9e1cb470f82e1246159a670f966785ca3882b32c0ef0e66168ab31d64f1c5d598628084f91b123fdc712565f862a0ddab2ec3dd1c4148c63618e252c1213ec9188847908e1bc2311c5790c45596e10e8e16acab0f6471052c1834a3882809c0ef06a2140426d47178d8a25ac409882b0e2e1bd4b2a8e288e2f1cbc36283430e2d403639786c520260224043800d1c3a3854806841d06be0c4c18650138686018482e905304e209dc18990131c39350e36292c11a8559661718e20acab38acb278e2720225964b2a8e22acb3086c1098e2d0c4e3852b2ace2b2c9e389cb2a8e1504220854b2bce130bce38b2b2ac6271c5a0864709965387b63882960c003001a4b02b28c08b0ac61f5ab27c731068e1b0c27f856509c620dc424c8490e35593670f834701de140426d8e1b295b52b4b25c2d51c4152b671786c3295a38622cdc59b1c4d592604d8204a5af1c0496b56478f4247643a355b9879240e40298154ab1b16c4adc4e8bab1a3a2ab22cbd714b604bc58a5643a92e0fa2a25c63b289559063d094c4ac7f191c2aa4ea59d4a56347494ea588aa5634752563dac7a3acc29e8e2aac7b14fc29c8e28ac77120491856399b5232cab1bc661197558d66c38d7b0d92351aaeec05709b15736028876b0eda57320adc05502b5573624495dcaab714e4aad510d8ed61db400e910c9a870d443eb4a7994f21b143638d7c94f335243618d428fab1f542d04a4180a2573238cc34d0e3126964d28a7902522902b19c2290c42074ab18c115039d58be01a91309e571404795562d8d264a82b15c23d20794d0e9a1934eac530b3c17756278c8e0802b12c28d2b35588e894962182365862b0fc63b250558761679472ac3708e40f1561987e640e2b0bc125268158563209122ac27192c9705611871a0aeab07c2f71571) (ReplayFast.packedGroup 6 0x389c0b18e1b0d92193c0618e13016a04441058e170586136a0b1c16906ba387404480b506ae387c89880c31c26017c1b18e23042e426484280ff05b2385c83581632af60b746c442d9858636240b4835706ca38c40388e272c9a38aa0b4c0c31c2602d407f864f05b238c40b487b9042e4c0a16cce2b05b2362403894ad1c4d0b6603882db1c4d092e1258e1b05b2030c7098219021e385405a80ff0c9e1ee40448e1d083a282a16cc2d90186043c70a811507d10b660388e2701fe030c70995350fde1fdc1258e1b043202d416c83791c3e137c898800f0f710de616e8e2f0a063622125c64f049505a60878e150052009c044808b1c3a05a4714424b8186384c10c80711c4e02d40d0d66f022105a62bd8311039a14d2088d1b32ae61392087c1a901860ec4a5840b78342386a038c0c31c2602d407f80710ac215f42bb8e2d1c5238ac10c808b043e1ee2038ce2b2cfa087c014807109ea1b042de80c31c2602d407f8ce70432159c3dc80872226385470d811508fd01c60b487eb0f92143c6c480b71c3601c470f850d021e3892038c01100e20d5c879967f022102de2878d8902d21fac3e487ed20c213dc05a83010496387c05b8070849713dc05a824b00e50c06a96824b800e0afa0b4c0c31c2605a40ddc2192cf905a60618e1301fe05a2038c0c31c26017c05a80ff00e20d641aa8e231c3a085c04491250c9e4262038c0c31c2602d407f80210022036487f80db01f638ac6c48e1702f6082c0b0906b0fd6000c3e4855900e1062e7aa8e1a822338c4368824a821f46a471740c3816a03fc014810f1c2a021c06187fb022238c41ad836706c20d9470f8e231c3a386c898840f00c2062c71385e71c5a3764714896d0ada41ca0c5c0c3022238c41b28e1b06c2387413b80b5031659bc160418b8186044471883651c3601840878e1506ce388c1b08e1d081e0d6c70f91310ff6035c04380b501fe00a4405880d0fe61c6c84c41118376202c061818b1c3e0d5c70d83551c3a09dc2cd80c30316387c087835902221c342f1879c8377043c70a80c30316387c1ac8e2306aa387420783571c3609dc3fd80d7016a03fc01490a10fe60c040dd86f50909062e8a1859f1c361ffc6c4805d021e385406183631c460d7470e91310ff6032404380b501fe00442b987df1c7e20840ec837908a6115470b818b1c410de689883791c5d1ffe0878e150186167c70d83631c460d7470e840f1c460b0c70b84552262205c16b8e188b3f44c42ef8e2d0aea1fec030810f1c2a021c05a859e8ff7043c70a82150feb177c71644dbacc2136c6c440c381861f5eb298e228e3706ec2b584858c2614d471440c3821e385408880c3218e10a4013848513023872109c5350a5e18e431640c38c9e043c70a82132cba386c0308087016a030c3288e2d1c5615942f38e268ca3159c715464f843e38aa2cfd099212e178471386c92ae21392242c423062111fe3678766816b02d47aa8e1f068a4c0a218c169200e54e2125c3990e51044e3668766816b02d419f80ff0052006c01080270022386c1a8834f06860d247188e231c3e3874715824b11c643fc70b8d8908621034a1e841d1c2a0c2c6e588a11c321e4c39480351c5a19d423f81130b82384c29a817b1c524334a70896c88ff1b0406080b519ce1d9c8c58e271c5e14048d68e4b1c5214dc98044319c360cfc1a490911c39092e70d83491c3a0cfc013831106a238c42bd8e290afe389c24285811c5a38ac1a48e1d069e388c06080ff081a107470a896d0fea425cb399670845b086c1ed8e228457083c7f942078d8a0d44160881310561c6a009c3430586385c075857f0416018428780130d8213d490b85dd08fe121c7148e2d1c4a49d492e882d0ff638ba009c34301d6082c13982c1101e418440185dd1c5a159c54b8675011638a480886130c9d0046116859f1b12004427b8e2b018e004c0ba8083009638942828e2e802738ac2cf8d890586385c33a8567043e10c470d8061040e004c709822b044a388c70a834f010e030c3ff882f0495004e71585670b3e36241618e17002213dc10f80131c4e10c470d8651044e388c1a787d70d82485c714808b1e9519462cf8d890862386c32883432cd1194670a8e2b0ace087c836459f802238ac2acc50b1c5d004671580110ace08b6716801302db177471340118b3e3624960859f1b12004c713850f1c56004470b8bad1c4608bc7168675043e05b432884311c36081c06392650106386402582731c4a41741a88e311c5e15641164bad9c56087c0b687d6905f1154b3447d78862386c715821f0ca2081c1a790a48ca338ac10f84311c36021c05d8e15044a089c70996771c45167e0088e171c56087c2cf80870006002c70a8225044e384c711817b1d9e46522cfc0111c2e38ac10f816d0862386c1038eff0fae38b41a783430cea388c92080750f921ffc22b824a802338ac10f816d0862386c1038011043a08846c48e151c46021c1a787d6843f03a4076910e82db1b040098e27043e3624287816c8ab3004c713848f0862386c1a78e23044e08bc6ec422d9c5610c470d8061040e034c714963d0906167c420883f105e2154a9e83490686386470e8e1f04f60c94185416d8586385c0098e271c5610c470d80d5018e13d490b801f090e124471485570106022c92e817502da)) (q (ReplayFast.packedGroup 6 0x384c00280131b12016405b8219041638b470b92570172389c80987931c6102e600781bb1c2502de0088e1f001e384c0098e091b1101660078e13000a036c0098d8901722042008c00f1c26001406d80131b1203ec7d58e168017003c7098e23042e001406d80c50026362403880591c360304044808b00163874714828100223894aa48e19016e495c70b817b22b502de0058003001e384c05b87c320fe258205bc0131b12001406d855900e50046060800b0006003c7098217000a036c0098d890022387c07d8e2b1c2e141c0bd87e4802303040438e15011638a40448e1d0016003c7098217000a004c6c480710022030c92b8e1702f611540b082470fda076441480b68187001406d80131b12141c06187cb0f9a20844218e2f0e6616841bb8537062623ea061c013059a3622060c00f1c26085c00280db0026362402e88550f8638ac06082cd1c4903060078e13042e004c6c4800501b603140388ce71c420f540608e19006a156486f40c184f248ea02cc00f1c26388c10b800501b6004c6c490d300263624002800f1c2605ec70b82bd1c46085c06d80c9018a01c40088ce710be59dc1f78e150d821d941d681cf03ae18ec06085dd27324b7c24784f70a1a525c01780590552437c184908c8183004c6c4800524ae003c06d8e270bd2140406186270221003e007818b000a003c07d8e171c5617842ef8e271c5a159410780c1069e1f5a007d14302d21f0c70f965d1c360d0cb3785df001e38b20b4ce1f2cba386c3fa83430026362400285710182083c70b92572cc2087c18080092302204a060c00501b60682007c5711062001406d80131b12017427184e50a02003c92b82db10a900160b48e27000a03042be822d1c5903060608e23000a05b40b48e2700d6004c6c480110496384c10c8e2d1ff60b0471840c1800a05a41618e26800b38ac0b680c1000a386c1a180131b1244c416c8e25006e141c16690df0f8600348a242d9867e3874715816d02d2389c03580c1000a386c1a180131b1244c402e8011090e0b6484c808b1c5215dc92280d91c460d847188849000a386cb3c886c85b30cfc70e8e2b02d2389c03580c100220b641ab84f5248a0364711836110910d5e06080051c360d0c89880131b1201740b681691c4e15dc714808b1c5615fc718873120a60c4c06b833f1c3a339c2ec95a6867f05b406080051c3644c483142d98026362406080051c3613dc0b142cd806e141cb3542c3842e086cb2b42c18e2e38ba0b6c16d0ca238b20b6c16902d9092e8a181699c5603040028e1b0686004c6c491310a021594b3787b2818701743ed400581820da40098d89000a0d947188e2b0186593471340c382d200141b28e31018238ac1b18e2306ba387419f913100263624717850b04960b3470c9217018505a600283651c62030471587310ad20d7470e808906c6388c19f80692262004c6c484f70496386413c96631c4e38bcb3e80131b120174038821b24622154017883f02d1092e044805d006a0c5413a80730f861f2c40a882124660bf41608375085a1c4442a40c384f203040098d89000a0d7470e83651c62035c03480711c521bd406191a91c4a015c01684871c4e140c36182cd185d00160028e2a845b08b4710400580d203041b480131b120044717850b01b2092c713964f1c6216042bd8e2d1c520b64b3a84312a7200143fb87cd043d0b061a0965e845b08b410c8e128183030470f421f8a0259aa060c0c11c5d081e13980352cd60a6440387ca8183062c06080110d8a1b1c7188e2706b62a82060c0131b12081c034806b0c9e386c71385031c420b7c70c8273006a01cc3e1883120f20b0406084e2840f087c718801105860d5c70d86d9040e43d406c8e1d0c9e0d64044896b1c4620342ee967f172e38b21abc2cf0587062c10f8e31002636240088351040e43d470e864f12d641e43e183571c4e15cc16143578026362493c80131b1201cc01b8e25090e143427a420786a2004c6c485610c9e0b0c713857d0aee38ac7168e290e5a142cb288207042a086c13b8e151c46387420e926704e63862161c5030f65087e0098d8900220d6c71580d9043e15842bf857b1c4e38a4873883720c246b401a8e1905a6386c0098af31b1105a60168487091e389471485052ab5004eb3480131c5502de0b481ce802702dc71780131c260d5c8a183430aca13fc36396651082425c406916480270d0c8988e2f0586385c10580131c4e159427f957480270b0c70b820b06860184717873322620de421787df104221847118e21201a0b8c71880131c3110be2b3967c86f3022c71482c31c2e082c1a1850f242e1b0488943578586385c33a87f485b7083c70b424b9c3e1ccc898857f0aee38c4714824b04f20a0470c90ab1c39092e2bb8e290afa38b42bf8e31226201c416c913f0a16092a16cc219043659ea125c05d01160d1c2b08fbf21be49740178487200505a6206842e82c70d0c3e3880d060104460458e28821f176ca4f40c3802201a4a9d8e1d0f86214c06c90f306ca387c718872f0ade1c6205ad6551c3501c601480711c4e043c70a80b50ac215c42b58e2d1c52189c29a40b59c56193c0b18e1b00e2389c0618e13016a044470b820b034104460388e2702c6386cb308021022238c41258e2d24d6387c1618d892cde3b5a088ce2b00e2) (q (ReplayFast.packedGroup 6 0x53409d889e9093169c9a592230c3120b63ab8414822320b45ad811116ce21245b48aab1646270c36f8b610e3a4a62555c82d16b621249218b6892b3186445fc5152c7d20b60888b67105a54545b0482d90924dd45b4474590922da44658b5a822304444e1471586da1c5439b4111905a2d54395884916d2256459985930dd22d6c45f8aab02221d14588935b152f1c34a0c49c3967221269bd89c30f4e2d9c4168b550b3221224e1c82d16aa270c5998a970b1e4dea4bbc63b12ed2a5e4168b5510931d144248b1094871c0c8c249c398822d042fc8b23105a290c5718b5b16aa1d145888a9716ce1664375867d130e3f5411989c32bfa2aaa54bcae316b617e45918701293a2d8434786e1152e1a9a620cae316b617e459184a50b8a1d4c35386eb270e2d9a5d6d2a500492e56333921507b64b7a571ca430e0a1da47f64a43972a2d9c5218745162220b45aa8ae31c1d2e562fe8b9516b61c043bf882d0e8a09ac4e18b1116aa290c11e85f90bde2c8c5a08157024e3a642e585090936366417186be972b290c2fe89c30bf22c8c2f78b41094a555a579c3f70ffd1d163a28af30f522da45ca895992b204425cac7a916731dec5b447ff8f4a1ffa579cb33105a2d543a28b6711bf164c46f4ae38b324dea46fd6130ced1d163a28b5b23f61c8446f87bf0f5a1d145ad839b241d1d163d48b6911be57449708671070e36bc5b0871d0e892a863b592ac952f12942f78b4094eb19ac65d407d80fa026c07e495996ce1ba44ac944685a30b441454a4585960b3c3944a3da80e0eb4224911e934b06c430d49898b4e430430d898182364dca4b6c3f723d525ae34b91f4917f2d9c08886e9117d2586167922a92b344b45ad495584b24b92483c7090f1923ee3b5933290bf089c0e9482d905a217c2f994470ef522fea8d8b5a90bf20b432e885926ea2d82429d43708b121262fe867d0486270a41fc7ab0c7e1a2a417c49b259920b62fa8b6890571c1c1c492b4905304bc0f148178cd2512a40ac4bf26751c5e2ea871690270154b03481187f60fcc0ab480f81f609b2405c68f255d200e21f82b28fff11e43cc47fb886a0eb48f947f58b261cea22ed13d08b91fce333863925d11fbe3868731257e1e723f6c5650b410f36a0686a880c7018c1e647e5870e552a3efd395181a128c62047d7829a1754a16473f8e7e1cf43c647cd848e1a84812801d02a51efe220964123b11ee633087b38e4a1e5238dc4bf2b3d11e63d2847908ee49ac3cb4719839e0754114862a8e2f01548af84d68ca3023418b8f448c9f03249c745e3804e00aca3691e109ad04e60a58139113d176e02a91668bb30f1c925459f934a167c093812f1381167e5048125167d166e07980ae8afb157c31c85350aad15de27e856e843f087c2b293368ae7080402681fe8ae3014c02782028adf43eca9c456b858e410a2acc2f728a11396381852289c7262494144db82120742242cf390a7a3932218c0f301570134055442fa5f65074622400b8016378421786ed0dce32c2217cde119721a8c6f08caa879b58ec2b987be86f31c0c96b437591e61aea1b2c5930e690d8e24b853286bb1c043d58fde84e3052c1384357aa264f4447992c728c50cfe3d687031f650cae265867e828b0e941fa814507990c261d283f523e504b6180812d0ee23214a0c8c832532490c6084301825a44ba16dc38b05d50b661d283f520850b0e1c68703117d0a9e153959a857f1c2419e42b3874a55341f890b908ed09c61598058825b1dec3b8875104e204b438e87230f421c846428959192619748b990cb085211445ca80d924fe2b8c1c982bd8e061d2a138c7710dd21bbc13882bd1822557464142bd8dd20afc15e42c18cc6114470142bfa61a255215ec7250e4e1bbc32e87a325fe17ac3a785f70be627bc6018fef14c109c664285f3182904b60968c88849719c497e42478052007c0a9422d845a049c0948a44845b29f40928b4283df07bc53a8125167107be0938129147906ee2bc926883432a6c0928b6a83171e0c23b416d9d923aa40bc8de882d353d42f441678452075a088cb610dc62d9a06dc3a105264cbc17b921303be0f02061c70f0dca1cd2060c7070d7902fe24d828d24bd02e601685b7096e567205bc709004902d6384947680e3159c10d885480270d9c91e401182125502007c7850409002e6ca89071b2e30e2002c01103163884005800f1c26004c6c480711c2e05ec00280db016a386486687c320fe02fc0b340b580160d0c16f8e1e80e3001407d80119c3e002c1a28e23068602d2005c00b1c5600442178e2680231594715400b8022386cb2a800a80b30e9c1e74011802238641399147002238640098d89006a003c709800501b601bc039817b1c2e156492b4011801e384c00280c500263624038801102f6385c92b80590f860b3471280b7102641843fb80b90112022c70e95d71c5102e60098d89000a003c709817b1c2e495c06d8a971c5a1774713850122ae087a05bc005001e384c0098d89002205ec70b925700b21f0c1668e2500ae0afc0098d89059a389400280c500e209c4003802d043e121c71340598016004c6c4800f1c2600440bd8e17000a036c02e807119ce41e402c88550422086415f90591c2a38b41388e1d24e240740f7832b22a1016600682be8023004470f800b001e) (ReplayFast.packedGroup 6 0xa6e4968883019a2434062826d10ee090c49085ed121e05e44c68899006a0a6c6d78b77130d263644c8d9b121a23e403580211d2a176479b8f0b04e600d414d86df1df5253e490806b00ca4f7a496c90f121a06ac43b80cd018a01ac03480651d62220c13682431e2636dc0bc8e911e2a24b478880371f7d24b6066890d018a09b403480651b6e01ac789889911f206ac01085d529ae3c5c2ec83b71e0600d46f08b77043e1f1436f80150f7a0a6a0dcc6130371243e43b8921129e243c6cd8921121a03340628067004200642f685f32a4e2514136815911ba04a4740490fa6ea226649085ed121a366c490898d121e222c43b80cd018a01ac03480651132253c758826d125a05e46df8db70d8e5492758c5f3124126362fc898c913324842fc88991242243443b888b129f090c4a74899924222644a7c5f311052266066890d018a19cc13688f900d2008400c894f11323a424a7c90d019a0314339826d11f201ac0108019129e226474a494f819a2434062867304da23e401080190d8e3a6444cc3f302b121f64908d9b121a21dc06680c500d601a4010801904ce17e42f685f302aa220c44c823d10fa2634445894f024e3a4474a88a58d8e3a6243eceb1124217cc4418877113208f42f6890d00d2019c452887d11a2542486a8458914b22646cd930526ea237244cc9210bda17e44868899114a3ac443891289d630fcc47c492d80d601a40338ebb1d7e1b1c76149219b3606ac490932503564dd44964d9b80d201ac36c86d71d621e4c9f949178a2a464a487c3fd11f124361fd88f892131c3c0884905814e0afa480c7a30f2d23e648088f9203217ec47ec06b00d2019c44588fd0ef21dc444383ed2a465622480d31102ea23e40108019120205642f99346920317b447c48fd80d601a40338ed50bd123e648088f9023640648ff88fd2252245a47ec877035617ac2f8932311f9240643b823311fb019c034893307d923e60338065034e366ca2e48c58e064a1a43bc8f90bf617b443b88fd21e2243447c85f9121e2364480934b253a126c46290fb263a242436f89050dfe3fc287dc8f90bf21dec48750f58e1e1cd2878d325121e1dec371890900d601a4374930b1209439e12d93809c2b0154a464e0b984a1bac6574dd19ba2382c9028fc29c0330a493f8ac69ba3374470a8e00971f2e3c5bd859317112e3e2c78599171d10062009039829240e2836d06d0e693a261d8897c99431144b2047bf8f7e1104a9041e199420bdc5cd41df83c23a220edc1db03be077474b41db800a076c7264e4794160cda65accb5196e48b466041e19c8e07840ed8e36a1b318ec86c50dd811e001286cc1fd004a075a869c3151ca1434626b84d30e0a4d3a642cc852696319a866c7790e9e186c7e3812ca19316dc2eb50c7894e151a85cc2b929e542b63d195168b7f17042df802c9d0712547414ed78ec23b5a855c70904dd42962c987390e1a4fbc850c64b25610d263c184492802514c3cb42ff80f6098c07e427784ee0d2417f5091870a416c1f3508d8af614ba844c5c1023142160439132a0eb021c83a507b844e106cb18507381ce43448d4506d8a721bda7d4c6df25d53d8e3b6916a938b0a4c3f449a99f52551c7b1422d845a26a409789c49d3b3a74002506b95ea2be436e8af0a0cf1e5c9358798a0c700cc072817d00dd418604483412131223e3d2888e87e34b8421f83f108f13c763838f1d215e4b1a82ec55b21ba155282bc2470c5140d632c8e02a02706a43188d910af218a2808c64b1fd5403e2279516a01b0ec48855007a17e2942801c1252c553fee1fe8e9281871664061411783aa074c88d81170052035427a85e89fe708a40e94fed890e051c27a4edd811a3b724bec16f07f60fa2404c97d211220227dfc481043d3ece11094c49f371a347cd4fab848640c4a9786789f37126c0604f559cfe28927a5c57b21b53d061c6920e9e3b3c7435b4f2b82e20462790c1b110513c7647982b70d7d26f6a4b89bc940b0a74154802c82b7405c0ad49bda0f6590a0f7c1ef140a04bc4de4eff9dfe5714093812516893bfe50789ab025e271a76bc119113d3b3e5d086e3173906860d08a309d93410c754c7630da9392e9318f9a9c7f0e84a104e399d3254947614e319c623c743978f409c631ccc3968f209c5f58c481381ce9c5b1d8c1d894849c5712947714e29aafa175a713c99f14a6090c5314e239c464b7a712ca9116ba31cc9828cb89c47177c8cd89709c4306a48f84e1f8b72199cab28cab2336387697185e89c371d7c3b2883a9c33498454841478cde496209bc137028e00b270bc20b2191385627f8f2a9c27037cabc4e098ad243f25adc02716b53786285966c9bb31c2485644e58f5a139241ac56522810c0633983008da31b4441a49418c8625026e5c187201d365e1fb95a884ff09fcabf4d95ab7e572a6c4c0dd2b09350e1c8956899cf00c4aca47b98f461ee2655c63721e110c60fb8430844b089482b4c938eda5332641c44b2a19311613d94d490df19044374c418b7253725b4c3b129490e06381838096cf15a4a3e4b6181c248ba5adc01b295d2d5600d8e3896831dbca5a49fb8f4227ea59cc66d27412cce383935896470ebc9f24491890e12442eb454b81e6152a588c05320692b8e02884890a9a1352234c4690f192aae3138ffe9387)))) (q (q (ReplayFast.packedGroup 6 0x229600387250e4e1fa435285c9023604a41ff9225049a27e2254c00700161a4437482cf13c2392c1d283f3054e0f9c566842905ee105c37c81b10e1a12a470c449f81c21a54445877b186e4a8c975849b0b4e127c2e348998e12029c19d4897ab5a1cda445c5a7185a30ac5dd8c2910e6002c16788871d52171c08d8889163e4ebc5e589f291130a9c1f983d1158e0a34ad54887800e0b3c392872700ce2c7c1d093af0fd23d5c1df89f3051a299408d83fb049a0ba4176922501f20e72033c2cf18520e9415383f3158e0f9c17b806690e71dec616469583662e0a2d6cc191196306a255cbc10dd22f0a24fc28d0236568c593829307fe22c456741b39712232c5c540e183664e1c07041b381c206cc5f9800717ea169c5fc8b7b093e1c7442c82850c9610a41178bfd0d22269452e84ab0ea2104c93f82f3157e113cae8870311424bb406c44ab800e1d641d08b17059e12a6b0c81390da9127e6008bf91b5e2fea208d077067106d66d78c08836706cc6098c0318362ab4a3041b3836603840da93bb1816303c28d86910dfa0bdc5608daf0e06527460444058a36417a0dac1b301c2301c61685a71852146c7ed8feb0c96216461387710d26104449841b397062dfc9dd8b7c81c3127c0708bf517e6169c80c85fd13d6101494d8b1681c3127c07081b318062ab480c85fd080a172c4f78129163506ce070849f10e612a49dd8c0d03661ea45da41b3a776245448c851b20be46e4386871105f652249f781b3036a192c30c85ad225e301442b90a509560dcc3db9060895303844dd8c0a81c3127c4398c071852304c28d85a71856247c48e879f1fb63fac0d881b3036a192c9658a6527de309c386806910f21bdc17d82f9183a1a5442b864d2382429425480e120dd21ce5c38b8316fa2dfc5c4851b094e220c205449f893e30045ff88cb17f121a6b09903287e3001c1f8449f90d2300c5be89191816303448a8c07181e146c24f8bb520be1c346068c07181e1ba46018c0b0a3645348979015180a164c7e5449f8dd2146cac891b920be127c25582fb05f21c34388887310ee3f6c30e87570c9621f689e841490ef06cc0da906e90e7165c1b9873a90d321cc43b887d10d221cc43b887d094e221c60d9591182d221e439887710fa129c4438cb50a36220e441905e910f129c9758871186d220e396854090fb30a46158c130a36169c7ed8feb035206c43258a6510f2307486092812382046c119808d03f921e600387a324721ee4701836725fd21de5c38b8317122e2c374840a90e721cc2538877186a30e47d48c3090ef129c8418c2f2b2230ca439cc13185230ac613851b259521c696d92ae90d34eec60c48318d1a1a9a3edcfbd1f6e185c77e4675a5a248722a9c76524390166146811b00b1137e38e88ce8917303c56c8c2c88db26dc14989f2881311249e443ffabaa303a1d5c65924710e5e0038bde843f21645c241ab8cce4852086c2f3063d03361828647014e033424584952331033600394d1005a107408640c5800e22cc8f483050b7d01a63cc879500cf10a438684130eaa1be2032d4db0409008e380826e8043039c8ad4019800e052c1d54007800e006420490190033006410f80070cea008c01083ff02b1008e003883109be0e2406680c5004200640328023015a537c86c82048047019c03280230356001c41884df0c8e16242a98f2280cf19d4032932d11f9019600384df00d2019c23687da804700643b784df000e0e24011876b057601a4032839708c20bb21cbc00700d2019c91541aba89e06aa10fc5ed035706ac2f5821e8357001c1fb91ff09be001c1cb867506d206ac444887926624ffa0d5c1ab09be001c1cb88831062087c322876d00d20194493886908ce11a4987932d0b26053c489932905d921a6034806707d9087e33a86110cea5174418821f000e097c33a802100324cb498881589063001c41883ff87fe4c42418c019004219d40a980071062222c8ff83f7019a031499685f304d120c6434867528ba17b44348675106221ca434c67510d221dc43888d12182236446a48778bda2322434c8690bda585c44b48698cea20c643893408fe312046c947db88ce0fb233ad309000d137e0348065043e0bba14dc7011ec5087e1fb800683731ebc84f41059b7637ac33a8de881a31db431e912280d713f4799405b8c6e481a00ac7ab1541001e003890d1132366c9ba8886800f24842f98006801341e43e1952c800f253c43b88830486033448680c504da24b44908d9b00d601942f680071b7e370c36389450b9604a4a9388dc800f253c43b88830486033448680c504da243c43e81d9035603440358179002a001c40087bd10621fc43e28ce700123a5c7998f2f1c9a54e40f88f391dc2315410881050371002649085ed121a23e40d5806b004259ac004803500b63a542ec8f0a80b7159426f4015921e05e449085ed10ee220c12180cd121a0314136892d113206ac035806500b6008400c83b702b2116422f91291d2a3a5c10b834f160221a42b287da800f243c0bc89210bda21dc4418243019a2434062826d125a23e40d58021131a0a6c00a800704e6087c74b85d91e190a6e4968883019a2434062826d10ee090c49085ed121e05e44c688f900420a6c6db85d91d2e15944528b769b6f3c342b28b770d8e3c3a5bbc1ab2129) (ReplayFast.packedGroup 6 0x30da496cdaf1231249e2538bf71f8e2972490c7a117763074532823d0cce1e6442c84291c46116c3c59366922f23f403380e10cb218d448ac8591c4523f607088fd0b72199ca4d92e328d5244e441932e91fb019c46c80e091f3001c55248d9800e196455248bd959e2afc5658ac9094e3ea2033d32500cd21f636585e8882f4df420b4751a31e18ba09ccc0518c217f412189ec80cf09bc070806702721d4443e86670c7222f446c88df8e12402a45ec6390eba18ac8a685ad186d21f65e1887d0cce309445e88d9959e18e42dc862b186e145417b91b8917b303c31c85b91cee18ac61b81a90a2a1a4437b870d0f3a10a420a87570b8a126c21488b1205e29b2441c1a91ced21f632c8bc31c0610a445e95008ea30384333826f1106038409c863900ce1de43a885b91cee18ac61a81a90a2a417c386887c8b5b1c342d648898e1a44f2441c8cb00cd16b628a905e8273094403381390b5a303209cc067027220b44418c39110f1f7ca30488381c2232c600848b184a215c2c985152936383c536482d97662f0c2558870827304e45e68c388273019c46580e11802122c61b92eb122e220a033c0e1036a019c603826f02722c7c61693af13e621cc00582cf07f6221c764413997760384137882d183a001c6168c2b074a1dbc89a8c27054e0fcc1678ac707ce0fac2dc83710852458c614845b111208f409c8a64905b03840338c0704de30ac32c8bbb185a20b400588872471019e6158c0704de03845fc8067177611e446f8c1c80cf2fe46168067163e44dc9d78a6513e6526c2dc866711ab4b8c8fe40679856019c60e85932502383c1218a65028227ca033cc2b0cb220b40058067247120b61d5870d29061a561538ac6893f4ac4a50836484df09bc5be88cd15f6441424f426f970603845c5869504de12a621f82851b5e2e1223cc65925c109be5c58b7d16da12a45bd826f170223e457d93051492244c9d98ab084df001c53a87010cb211e41d5883f1c06126c3918451236209ba254c7a116fa21c436f84df170911e632c8859170a3ea45c3425181c206d633392e081c303849c3847881c3222c07084790e021e841288c0316fa301c60784a91582271458c933514be06d40d88859050a192c214882d0c3512a6070847904a22df45da891314be300c0d884a88c3f19e432585579b5e216460444a9981e4dd486694791811094623c80e111b2094430f88d50952304c60d8bb71822155c53044a98b4e23f42548bc314a6243c4d244a9922a43041ff84a9164d24562d38daf122a24643258fc713c212a451c491990b237fc5648c2f0e1a583a48aca63183e51e44d248fd8f422b1c53281b12066192c42c8c270f2a1c349468c2891ab187c07084790e021e8499a88d51826306c58d93b315852356070847911b2187c46a87010f424cd447e8b27138a2b3a47ec5a72696126c6d789e10e021e8499a8b2128f2256246ac701185a4dd4a4e8c268c3f094446c847901c2235430f891311fa306c58d930514c1244e3d0838d120a4b2413d835f862243841af879691fb169c489864711f9244e2d3934b0b8e126c08d88fd0e9b029c9e782030a2a503a30fc8d506261e841db84a918362edc608874d0aaf08f433c864b1b5e216460a44a98b4e1e8438093350aae2f0c5368c2503624d2c24d861f095246f22abc7a10e024cd42ab8a53036240cc487c64b10b236bc5de45578b4e4d2c24d8daf0e021e8499a890f0362269430f864b0a2a21642ab895d183d243e3d08a670e3a4e7414248d58e0230b41538b1f260a44a4532811b0c8e029c1c68203067223460d482f32179094646c847901c223544898915121e234400385a70e021e842e2849b2c7e410428a86190c964b9412895d2922b30b458f93af0bee27ca489c76f06b92356070863f08f223643d088c511aa2374487c90f18360c061808778921f169c47ec8fd20e229b47eb877b121b1a942e248fd8b4e2c9c51c89a50c9636bc42c8b2091bb1c043d080a7016a0e3499c91ae91ab11e43d080e10c7e23146168b1f275e27cc46a8dab2251236607084790e021e845c18b8b16da236455888fd17024ecc46e8afa91fb2e0c070847911b22ac431f93b315f62dfc2d387010b8a36bc24d8b850aaa21647418ffe91b32dfc46c8b8111f2278457d48f98e021e8446ed335149208f410fc6790c9636bc10f48d98f4218fc4628afb275e272c46a930514912356053825912aa198c72248d19636271456148c98bbe0fa223cd32508f1229614983cc893f17f44e54479893e11e46068c07181e0fc44528b1891670e2448248a58dd2365c96e8ac088f3127c23c800b0bcf10fc97083f72c0a179c4b0488b800e10fc579459d97061ba45c44479893e167423c83f1164e365c56793a7186d11e6003849f0b3a0fc44658c19164a10fc970847907f24a744fb474d95862c6c4458a608b3b127c6098b83185a30ac2d3891f123a30a43ba874d25c222a432e864b0e1a307481986190e6a1cdc37c90c10b3a147c28e834105f64d2c020887691171dbc952449f893e17266068c070b5b232c607449f893e16b460944a9811a14542ab449f8d2a03842d3888b093e32d400584ab0d2212a461c82cf114a2b3c1b882f7297e1be414686a505261c342e48b271d52046c1e748a5859e169c1538e4b114a3aa48828bcb13f1)) (q (ReplayFast.packedGroup 6 0x2f7c3748bcd125224944fb8c2304864ecc22c867d0cf210b421585671cb12f7e61c8e0b13f250cc6004bcd8dd227dca3d8c22978301646158bbb0be2307402c876d164627cc121928117f2256c5dac95d0276270caaa802c92bb36f434e84cb129e25740b8893307dd21c65c28870976748949e0890490e3297402c86450b6221cc5d988710baa22c43bd8b270eee2b3a438c5b112b625044a7864510e12ece47e877b17132f0c61c89f9180250cc6124b879fd2416c3ce4b858be201625bed4e305da489403b84d48f7f1efc5934359873a0d641ad879c96f70bb456a82e896ef0bb4174804b15ab03e40414a5d93da01622cec59d171527b60a7961891fb17ac02c48718eda175c3b3849b10611efe1498ace8663431419882ea86930e6c3d28348872b57443df4349870e278456a405991160162138c39514b904e653688cb14d5019e32c910880b301645da8271180a019c09c87a11f5617f44f6430981ea02ba033c067027201646038c0f1b5e317c604405996ee0d245e18059160a0c249828a52861304e41a4806704e22eec5e1830911fa2eca184c8710dbe317c5de4059869209c45dd81390f42019c3b7805917661c045d6878d0c722edc2d38a531fde171c18489de80b3129c5df869100b10d261a48b77a70e04e202cc5cb00b21aaa003c007219116fe00385be9633001c76b4b17800e42e2588c00716212c1e0039066940b001c5024137800e04da580c0071e3926f600389bc95e7001c71649c3800e270a3ffc0070ffd2b6600391008faf001c3eb4375800e0dd20ddc0070375178e00385e2913f001c44f4967800e259a566c0072abd1f9600387e48f7f001c3df4ac1800e48ea55fc0072a91004e00380128173001c05c4ab1800e591a556c00727792a9600395fa9543001ca544a61800e57e2479c00711e5297e00391e494bb001c8814253800e094a524c0072b2528e6003945a86ff001c1bf4441800e11024f0c00723b10d5e00383569377001ca68424d800e09324c6c007188125760038c92831b001c0c64959800e52ea4aac00729850ea600383a8929f001ca4b44e9800e13a24a2c007287924de0039442925b001c8f04927800e24da490c007258d245e00392d891c7001c92248d9800e238a450c0071141232600391b090df001c8ea4695800e21ba2dbc0071c810e1e00383868807001c7fe40d9800e0362016c00700590ffe00385b686930d2413881390f42019c2018c25164e0ffc47e8a6d047a1a521ffc0670916172c9a583ff27ce306a201c34900ce04e456b95d104e21e8420188d9119223f6003870115ae57443d08bad27ce191c3af81bf01b2027482090db0ab523660038b1f260a4ebc8948a6513e6046c5d68647049a1d7c10281bf28b1100e033840311924f9c6d793130c961124a038285035240cc60a4403983a2fe458f930514ca4f9c60988490c964c4a1a4c34902721e843b7806704e22eb42018c2514da08f4429c6790c96214a201c067027209c43b787a106922eb4380878d0c72100c464cdaf2626192c45e8fc718be299a45ecc5f183d221ea4e8a668807304c989864b281240ca1a4c2710272019c20188870ede1e84989864b0cce249c324934b0b8a1e3460b87530691221e0338c1d14ca08f42e4c8652625100e1388067004a001c09c8067074e06fcae888a10e062b5c06c809b2a310c2608d840284e304e43d088bc827309c45da83090272172230fd15325d50c2618482710b910c26184806684e3187c13846958cf2192c865461f8f3e019c1d6844921960ff4464445d8472541a184c79f160d09c634a89150d2a187c13888d900ce0c2461c845d18491d3622491f288bb29b411e8e0f0cf2192c22e874d164e0ffc41490c10352306c416c6391ced1d3611e83a71b9e2b3c384935305e62ae461b445d8e1a1cc422e430984e2019c3a68a6b260a2c942249407061206a44fb81272c351d364658695977630b41388a6511b230749828b1f047a30ac6e786948c3f2364138861f105a09c446c861f0e9a30e46008a6d27ea30923a6c8cb110d09c603393e704e2191c320891704e2191c47e806727ce232c3ef934b183109c63a68271122b2f044658bc284e31d3448a892104e230e22d6c3ad089225f2138c06727ce306c2d385ad04e22c9a490c74d00ce24549f388cb183224844f08b249243019c138cb090ede0e9c13891671be51d3646c8067122a4f9c60985a700ce4d2c2e3849b02361d34012491591b2019c9f388fd122a245e61c8c010916309460d88570a3630da48ac06727ce232c5ff8c1910e227840058b250892525247ec06727ce2fe460985a7187630a246cc7a3117b2c1c03344038806530230fcc2b1776307453293f517f116b62e2849b11624e2c567455787f628f2128c3e10bd1038632c95671ff218ba033c067270e0384128863900ce155c33389148aaf038403388d90b72199ca4d885904df485ca354251800e019c3d0826f01c209446038c0f0aae16b460586672ba2233cac988590e1a0e6c6048e2315721b7c3c582f72a3d155e6078bb50b5a297c2ab8c05047a187a2abc6590aad16b63d08c0b119e16b4a4d425184a2019c3d0826f01c223f448b89210b72199c46788590e1a1c8c711878b0f1220ec45e838d066e4a9c9af80c71c5e51ac9718632917b216445e892d2c1e) (q (ReplayFast.packedGroup 6 0x4e402c88fd02862c9c5c584ab164e1e845218bc317163094536823d0f421cac9cb87e9205e0a34214842b2bfe1e5c3cc8c33186e1c34325868f20be1be433d840f16c246f20a1c23f02420d4c4fc412182420fd411f89df177636bc2048bbc8257290c012412187ea08fc47e8121025604e402c814305ea0dbc6d781ad117a40bc214828515920a4c1de839f12f90dbe02c813905ea00946d7840914cd0bd63d087031486148c7b18daf110e22f48178429050a30545fd95210e1a101461741ad963a1724590414393e206b40128142835b1e845218143882e267a095c3f5024223f411f8059205604e44f884170285048647e83f5047e04e43d0891d123e27cc60e8607163e11b4563802514ca08f4817845f08520d141b782852a4204846138c290e1a1e6434986f90dee192c333831705ea19ec60991bd03d2158c28f81ad025641ba236c1390f4201643818a430a463d8c5328c1317f240bc21482852a42309c614870d2c590fd609c83f508da2eec5828b6d074236bc5de8285085252743818bbf24fe2ada2e4d2bb205d11b65c283f5047e04e402c89f3139611b44d787a11486267c2f585c888db26dc23687e887eb0d4c1fa88fd027208fc4ef89f30b9327c420bd02f1b5e10a414289f487eb08fc47e814306a701641fa9038828704e402c8143133d08fe09c805906a623f411f85c91786309420b8601164d0e3e1c781e8882f309411c876d074e16c43b3868d082e116421494272a41105e3d087030a463d8c60d8c01082e30da2e4c23f06a623f409c871f177208ec2e4471f91fa0d4c09c823911960d4c11c88fd02721e844298c1c882f146c37e82f326a508fe1a9871f171608fc1a988fd0e3e30945e1823903b205d413581390f4201641538acf118a57445c581d9183606c481e91bd0236023465083f303a62b6475284168e3f0d4c47e81390e3e24644879617160924661a98b832a162c7a487c23911971e8422c84291b5e0a143cc8865183d1c7e38f835311fa04e44658bb90476243c33c48cb82721e8438f835311fa08e422c84291b5e0a143cc8c1f0c96411238fc35303b205d447e826b02721e8402c8bbb04720fcc650871f118b0a6c70f471f9706076460981d303623b7a1a9c13911fa0d4c38f8a5314c6212e3d08faa8e3f016409c87a114861c7c58487a1148619142d888cb10961ddc5938daf1189232e55b8777160923163d08a430c8a212c3bb8b1d15f6090c33c864b1231212e7d58ac48e3f04e43d08bbb1f5630721a9c8fd027201640a18a6d14ca1dec36f8a6703671c7442c82cf2b5d050e3d0876d0c8a053c462878d004a1c041a985b10bae55f42ca9474827301642f781b310e6050c09c8c3914d61c7c5ef8b248273212c0d981390e3e232c4fc8b27024a0f0c6cb87be922b2a8c3cb484b909606cc439c43f07f21ffa425c14314ca30b438f884a90e3585c4f9471f87e206ca303d02b00b118060929031077e42a473a45858b62259a11fd50b164d06ce02c81b3177617bc48a41b380b206cc438823f0c02181c2c2859d13e208e422c84290e3e1c346108827a8062ae22c2c059047e18040a186070b0908fe02c85f1027221c40d988fd047e27dc6118c39205e585c3bd8429164a5254005423f881a232c497892b13f2309411c8e0f208a40bc11f845f0b1a086c1a2882690e321c447e8c1d028629946158bf310e506ce02c85ef0365167611e8c608b0b298c7138c60836701642f8858511fa04e402c85b103662df45e68bf700160b3c2ce8c39184a2fce5fa93968b3b1ba45f98c230b3a2c925fbc1390ef627e411c8f28979b050c09c80590b623074439800b059e2f342cecb41205e10a4b014139828604e453241b387fa0fec47e8143036616741f98bcd1e36392c5f9950b13f12fd63998e0e97e71ba45efd61713ed2f366168a65109727ccb0b8b1e836721cc0d98915028621cc09c877b125e24ac61c89f9184a08e48178679272e383c216842b06e616343f083f310962c9c80186529783199c7114bb586fa0e2c06c4b7d8286016447e8a5d8be209aa494c0cb01aa099a492c66f01b11ece1c4888e8a7b14f43d9853b0a7239a23d9cf930a7e39aa29ece6d1f4214f47ca4661a97a075c3318e02888302748bf86610cc6036422083832169187e33787b280cb01941014595a97a53140eb41439116050a1a9c14f0c8a526c467857b0c51050e02c85ef00b217c40a1835311fa00921a9c3530b0b24545dd43538626050c02c861f185627dc2f58c230486161429b8449280e50048f781a905e6306461a89231572117c22c867d0cf215b41a9953e8b0b24944948bff08be116433e8679068a16542c2821b20a5187e0a188fd14ba50041798b7d119627e46128c371572090c86b861e9713046c5d94b7d91962e2252ecc2d13e63074121877b08be1ccc33e4143828621c62f7805885d3113c856414391fa01640a1887114ba17c417444ab8f7e1fa2174c4ab0c962df41748e0a96fb1ba44fb8c23048621946114a5d80b217c460e8bbb13e6090c4328c1c85d352444fc414394ba23f402c864510e2002c2ce82cf196a16c45e084ab1c962ed40a183fb0bae126c92f828d05d20bb407c818f06b20fac5be84911e012ed63b68b23179a256c5ef8e0b176a27e25efc95b0eda2c8c37489f718462ed61218bb4979b) (ReplayFast.packedGroup 6 0x4ebc50c409982d6026412a876f074a5864acd811b0b6e053c63990c1191e29c4a4d44ab838a4222200d6192b360b3c34e85b686a71604556425581322d743b98255001617ec512877300164ebc2f68c7284ab02645ae888b059e02640b5877317ce095451282430d3a4ebc639876d0b6217b4615835312b62a844e1895c86a7522c6274255859e0fec09c9473208609547548f010afe004a16dc7270e4a036213fc305137502660b5809902821b8cb0c82a72b3616dc0f08aef07e228845a58be283c30b3c34e40999116026209cc2cf02de2b3409f8077034d026616d86e30ee602640058ba516b204e451090bf0252078209cc7730bf6002a04cc2db0dde05ac1678139082a10041a9809916ea2c344f18be526ba13b494c87610ec61c9c12580d904fe11b61f787930bd109fe03f935d0d3e1d8c3b084ed2b820e8414a82cf02e2227c13f82eb10a20e2c55d8513252206a4a7f427f851a2b045888bd32b3a2f3a04cc6ef0272105416780990852114422780d904fe40c44df427f80fe3f5c146903b05d502660b586ef02720b6c04c8aff0e8a26fc1219281165e09fc9ae92990d1a1a7c38690e111324a2c553427fa5022cbc17182df26ba13b494c869f21c24b2413f8512882f04ec00340998dde04e420a82cf26ba13b494c87610ec61c9c12583ef01b205c403f889f01320dbc17588510a2617b42ef94d7001e1e621b7c28d1fad0d4e3778139082a0b3c236836f2c520bb42148451089e0da414680d90716115c1a98b7488031bbc2fd813886df13b4b024353957652fc5f242db86de1b8c3b983fb05b6002c1a98b5885b705ac1d686ef059e04e420a9401280e06fc14a80252a8a070c50280d900fe0b6a1b7c6e30ee610040058b5909d20d4e51093af03c317b4637416b83c20d4c65183f50dc6327c1dc836f02d50ee621a83f7276905ae5a886e3193e05ac1fd8a872c2e28620b5cbdd16a20b3c14a8a87075a4ed41f5842902d628641358239024a3a4c0838dcb2312054a0b5c08102d60bb4502925b15cd0d4e1dc8a9103c20d4c20b8b5d06df0fcc1b74417882e0fecb0b8a24882f4ed42148435205e2f9a1dcc1e10dc6105c546840107e61bbc5328a3f1fae4d041dc84aa882f078437184e507e60a9c1b7841689cb222c0f086e309ca2d6428f83fb09d5147e27484ebac2e2882274c3ad0e99139627283fb17e62c34b0b89e289cb0784200c44927690dbe80282ad054e1dbc1d682cf07d62d541cb889f23061b5a0f0c1e11522293c5438a8f0dde1b8c5328a8d052a0b3c1b78a5709ca0e941f982a707d628d4848840105ee09ac4d182431e31139651f83a1095728fc1df85fb0bda29da1b7c1e115221b8c2f38a8c83c307841b78ca30dc6327a1b7c77303c2002c1a986e3174a0dbc5ac82a7082f2bbc1f893f917c50dbe85f81250bf628820f0c2cf0bce07846518be7047a0e1c1b78b5d2c2e17c45124387874a0fcc49983e683c31bbc02185e7059e0a5420b8b9b17ba0e1c5a883a507e60a9c1f58ae7212210040f0826b143208e478c438787420efc1c3812507f628621c3c3a10fd20efc1468125070d105e20b84a987e60b3c1d283eb052a11b4176817109d1105e2f384a9082e0fec2558bf3161912ae85f85ed25ed12a65f98b74882f105c236c415052a0b3c03c807f129e0f9c1f5844f22e9105e167962905da0da414693970fd22c3220ac4eb0e4a45f2200c081028a10040b5802c88030b1c14f82ec828b0ab40a243f5983a1bbc65143879286286217ac2f518dd0dbe5488c73260a2d721a9d37519610bd65ac930515190b9e2dd8966843f101c10f42b39eae303a132c0a72c4d094e3809334847f0e241738f8c843f1ebc1324121a0ae033a06dd1e3061d019e1d682290845016688d83ee808701642f7813900b21db4090804301b6019c0d6c025028740a421d92e1028622a2021c043035a29b406d8acf171630b409c87a100b20a6c600821f0f7e30dc04782f70641087e02180db159e06b45368c01011e23f46128b8b0242016420089f91c3e08ec60d81b103c906b611f81208087048409c87a100b21db4021843b01b6019c09592e111524d940a1d5b52451019e9ed843b0eda18f489180672052050c1a490b51fb2074426d8e28828710ec3d086632b6e1e6c39f847a81b7048419f81388087050c09081390f4223f4021843f25c2365c159823f043e06b412986671636036c60b4253a5c2199c56141ad96fe094c0d6421f8272048421f82851b5e299a0d6cb81139608ec10f40438286048409c87a1035a10fc97088a9050a192c3868d9705ea200c0d889a50eae187420c808b00864a440888c2f05261852021c753115a2b2c56482fb25421b7c96785af00861aa217ac1211b2e22a4386823f1466583c534423f827222a421f87a100b21db4322873f217506b60a18121095204e20a1cb83024204e40a18b1f035a2b1c11f8a6510e20bd460982538f424b841fc8a750cda0e1c12942f583624cbc614423f835a2b1c1d081390f4201643b686450f1a1c046148bf905ee42f470081a908520a14613877112621a4c28a851b0eb251c460941ad874204e43d0805909ca1c0c1c88a4318263d8c53281b1217a0bcc20a8d43067210a49af80f308f5050e1f881218286048461681390f4211243cb870d104e30da0a1c121185a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50c4a22485187de0b2c48a48178852112449e8b8f1d9d1fce03b80990b761744a1246618ef219dc3a7861b025916ee03b85b127b2214a131c6670c6e4b7a0d3c84f2602233a03bc099045a0edc3b58077034e1e8c8b9912f25f219741318fed089e11247e685f729ae1fcc394857b2326198440b82a110062b042dd8250902f17dc7e682f5102e17a43b091f72b1e1e2c34594751251205e1ed83e516ed1fce3d18359aba20d620d3c773034e184210dc3f7043610fc8b68a4516ed069e1b787c100ee126c11681a70fe6205a0d3c16f09360264428878b0e0e222c0d38489109e205a0d3c3fb09a6544402581a705da0bc41658ff490a305bc1fd876b0d7253bc8fb94e500aa012c028843f089e11240d382f110760cec7fa42f58e0a0bd23e0d5d1194202643d0835995b2483a03bc22d00ee00a4438822d00ee00a42de885301321daca4986b102e2006c44587070f0621443b988ab0c2219c433783fb137a036403d888680ef214c44580990e0e1c143c58783045a21441db807722e644bc32e844f089217dc39480cb028e15ec8cf83590d16198449487c1056202b4a1447c18d760dd43b087c10bd20f6c17840778ee622b403b8610915b02643b5801f0d320ae4a26837491571e64a358795089e138203bc09910060dd404c86bb0ec6214c445822d10a21c1c1fd816f179601dc165888785e23fd49eb81a690e344bc32e909d1f99214e04c836f0d7d214637f87a11942574456e933b262a2b643b1869911e61d0ca5981711f9a1e4c8584445889e1c8ca90422d81321dac34b949310a216c459181e1888a4fdc0f0822c888b12ec222485181321dac34b94932a2a1dcc16794192a361efe34e87270f7e200c3c1878b27ee4344445804b02720bb47fa83fb12161842427c66723391b9e37386e328911b9e59286e716c521360d4932e8e4b19143828dfb2b3e04ec39241b987ee0e240dc4827966a044428d8b4c902f205c37186ef182a4d2c6044817902e30649a58c0c902f1b9c63c934b1929200e15882a100591efe9a793d1056200b23acc5b924391d36263892111e642bc145802520b508b63b586b70f1608b2222c697099e11123a2c10908451c96a78876b0d6e1d84116469581020fec178465780325862303d55d0131173618583551dd116be52c8239047a286a272c5cd0ecd116e067931286d74d7c19c42f58d7e12e4496426fa04a51a2131c4510cc61e6204cc26f013258dc3d5826322e6328489785eb0cba112456c86950e9617dc2f9878b00862f0437686e7191a31bc546950314410af61c682bc84df098c04c87a105ea09bc22d89ed148604ac1b586df16a62ba44e28b9c88b709bc22d809904de098c36f8c670e4a31244c793b884df09bc2f6937504c616bc637826f0bf628849d784e5225116be36f826f0132098c39285fb0b5e181c63b8a2918a64ebc253811127fa5862303c2630dbe02643d086071f5628244ff86571381181e36f8fab1fae282435294608b5f026413785fb04c61b7c39285af17a22fac5e389e5094e37dc2e5828d0252566c587426f813216bc13180430dda1b9c5f1826f0be21c94510948b189909be13180430dda026437382f50ee631bc0218725189a449c646949b0cce16e413742f58c0e098c17a836a8de31c3459e42f58c0e098c17a86f115191cfe386952085eb181c3a282f5047a026413186e70e7d1d1630385af04c62f8c378c6e705eb010c2f682f50c0e116e131836ba6ea327a17ad3750c0e16bc04c87a104c61cac5f1897b151a0bd411e82a715de1cfc378884d109e210433c867d08b603bc1b585670b4242149e5473fa5e63134392c7010e3f1e8465095d115b21d2a32bd6251bed181e30386ed0c2b17b4021460784c61b7c30386150cae1dbc1f986cf874a1874adc4657967e167c894461da04a524a30ac3b70b3e4d02303c6ed0bf6010a300d183296d0fd63d583f488b719e4a97845a8b9310d447545b7803602b22d7c43f11d602622bfc5b10bd114966c8857909c50706127863b03824b5228fc5b9102d13ae02d95811b21138e2d9863709c513a612d81fe89531db42d98766888b1db41ff8aa080fb093406c88a100f910563c28554880326442894151888a111c06c413d82a204f21fac701117203d429243878ec21b3c2f4426383660262116cb110bad04e602b8c68813304e404c877300161b7c374822d0bda31e2116c6e90dbe17ec51593af2c4649ea09cc0990dda04e42f980428273179c04c86ed0086098c04c86e90bf617b4254822d18d6252c4a68a7d17aa2d0c506823b027108b6374822d2251098e13180990dda010a131c40101321ba427685ed26ba4a643b0826316861de43a784150e4e092c06c807f27be1712131c0990dd20b3c2768f01179617b41318a0d18d6252c4a68bd5048604e2131c0990ef21d3c4868fd684374b842c088a882734ecc33c867d08be116410d85671cb502663b98099027213a2009c263002504e61fa8099027217dc5128a91059e1dcc2f59173087e2f9c11c83871c4904e61fa8099080217ac5ae8c730272289409490c11c7e323c4558ba682730fec12c813887eb0fd4377804289d317cc00544e5ac422d621fac5f3013104f609e802c84ab0ec4a7b416b8cae45fa04cc16b0132328c1fa86e3193e0b3c2008b5126ba17b43b18c651796) (ReplayFast.packedGroup 6 0x270602a84d6937f03740728e48937b1644250808f1ce526de06480d304d10c961928c5c935f032441d49a59b92373437a8dc4933f00cc0188004885f10bc6e849919c1a381437a8dda931f381c6ee86f51c2125364a6898f0a1614146f1498f9bda141c7cb43e587ca37b47d285011f390f2e09e83ca92f70bdc57049738b1e316a4aec35b0e5125367d28de90a123e524a5c59924a9250625289378b8a1d4c35348f98cba23e23d8c63b11f5013e479894f1271001e7c884c90c861c1495b855f009e001caf980a9019614d43d840e1858218d4499865907561d442bd852f01c200a40e74933889240d2497c90511320d5441d4775a5ce1dd2496c49b0a8d24ae31a9122924b18ec0e395528dab3e4426495f3056e001a20fc639109d0ae61b492b4849b1c1cae886d515ae247c15b82a30ed6228412680d9299e026c34c82b903fa107c19c491f914256c406c491d9f8e388473a44038992016a1fac3f50805246624d9356922f22ac0e382a4921f3ffc989490d829a04ec47948fd9162256405a426f8f422f120aac26f02a923ae2cc90f484a71e8412948678f42219a465c6711249193e32788c8918b1e8452148bd8992567a40bc81724de3bbc5ee4447828e494a033c44700cd21c627b8870915b18ec90048ab80522d6a03cc69900f11f5e2da89408b9f173c3eb486b806221aa44fc3a52b71221e0698c828aef00dc2bb465186d219422f1c01d0bc521e6075906490e3142caf048538af2576a417c89923ba4f3a413c64b1111205e52b89a304862a1a40acf971f3a13e47d24525814a01542af44e3867a0cec1be831082bb138c29780d502ba14923f9c48d09b3015426c44eb81aa13aa3e0c5dd0f290e5e0b883968897112c06c47bfac1a144a230c0770ef50e0e1c1846127551dce12f8641271a537a145c2c90515070606381c08ee3196443c428b860a0a2a10fc389043d1d3e8b991c9225d1d362618f268e7b070c016472583961c9431787651b491c960e5863086f3391c17541c9889a00a400d8a39126e0c0c0e480d8849f1e840638443049e0de423d82290e7a3eb2373c6f70df2146c17b8b708a1b14342f446e38f4253144f095208afb1bfc38d84bf102a22e485386990af91b5622696408da341ec113815d07951ac637f876b2375006635882ad053e0062358c3c907a2052c1d4401980320ea41e54669838626ec101842703fe046404d868908d6326448b466189921c9230dc7a11e810dae1b583368bcb1c348fd459f81e60ce22c2c7091ec5139634b93ec89c3163c41744a98eda1612217cddf12e63d4c6fa43e59bca37a42818f9887c316c431b862b0c6212a4334963086eb10a43ff436f82ae00121acc7ab11710ac62508c4e8543227c36a41e185ae0b8c1f540998ed61acc272407989724faa03bc0770bda1f0404c807706ea16c43b586971646524c0f0407780ee02643b5836f0f8201e415782a10dce0ac4359949312410ac63e0836f013201dc03c82af0dce0a84158835907ca1dac0b883e1082b00b447982b887cb02643e0836f00ee01e415786e706b2113c15082b10ed610541f287830d62524c58b802d0eca139c24c842f09c10f9620a80990f820dbc03b8079055e1b9c1ac8449089e0aac1ab86b70b7a1a341f285150b3e199c427878509c1167e08888270dc62cc428d8b48882b02643e0836f00ee01e415786e706b2112422782a10bf60aac38293eb06ae2bcc3b0868d0d3219841f284e10a2a10521f2c1110dfa4dd455440798132473403b87c101320f941b7807909361de43b89461167d0f963e0836f01320dd603b91cd0dcd0dbe04c876b0ee61a5ca8a82cf2832546ca49935d0f7d086e2f283ee80ef01dc2f680770132086c2fd85f306ea131c25a894f0c360dbc368817107ca1d342cf46d18c361124227809900ee086c3e08375098e12d44a7876b0da21d3c3c187070d5e138482d924d162d1d3e1ab850d1f991b4610d87c100ee17ec30d843f08a2113c214866f01b201fc303836908ae1de43a78771275e2f4230dc09900ee0dd426384b5129e186c3b5817106ae23cc3c187670bca1e6230dc09900ee086c3e08375098e12d44a7885107de1e0c1ab861b0f3a1b447e6461b813201dc10d87c10be60dd425f849b0c96199c30d459f876e4d049ba859e8c371de43b8946118f232149588c3c86eb01dc04c87c104360dbc03cc3590c3605c41ed83e506ea01e4176474f93ca1b8c4f346618cce19bc7ff857d0aaa58fc89c96330231186e1ac8451089e1aec35f87610f06138433780d900fe1774289460785e20f6417544e18f2a13842f4435986b205c41ab87830b77177c3cc435986b20ac415090b10ec62bcc4a793eb0f06139c3cc8499085f199c80a43598d761afc3b1878310a1098e3d08ca106b108b61cc920e8437181c03bc099045a01dc2d885bb099e132425d894f127223cc0b882630baa04640d487f3085e08b404c80770b7613243f9861b099e12ec4a789390d6617c410d85b111e605c42ea811903521abc24d85eb2b1a1e74874844f05120cec0468429102e24f42a38ecf139a261c5b7461b80ee1fcc04c85bb099e12ec4a789390d6608b42f8821b099216c447981710baa04640d4826306c61744429842f8c9619843bc874f0c3610bc09648538bd656342bf879d21d213d4228918f0196)) (q (ReplayFast.packedGroup 6 0xa2a168c69f05a119a601386688b9f021c43b41218af20482199c13b0b9d0cc6199833089f700648a7406389f6018a115c0ed04550ece3218a5e85170ecc1454745876a1d122d7c4530b5d07be0ec81ee8fe718ec48b47dd8a2a47023bad46f02211b4e3d6812a84a321ec2dc825085130de414486d306c224fa1e8c44507a1155e2248aa50aad0c4602683108ee703a4b17447d87f2095c23e474f8ec22434ace47238f060d5a38eca4528e51b3e26784bb009d16de2db86ce8de7097c32092d482bb057402d42d1875e0b42278c2e7005a1d9427885e88da7282ca7c90af211e580a368c435211d1b3e12f86410ee6531a354c43f0ffd195e3d291848c2b251432283ff005a175433445bf84660234007457d8cce442207cc0f906790576123815c8aef04bc3ba431194ae02ac064831080b30164211455d8c6a18b2289c42f0a26010a273c48d074d136e06984511229122e38e86d2880716ec1f74277a0b2428c13b43f3942e146c50143eb8ec221f43ce43c998a2324428d8cb687532f245f7851b17b50e9e8009186872f0bdc93f92b90df10bfe381891e85b31d8c58c40078806001a156cca5152608f45f442a78dfe1e844fd857c853f26dc23d417f98da129c625401980320e943b783f3059e0fac8d0839682bf12947bd414b8dd625020a4c05109c50066466801907e605220a2c70f145d006615384610032051412982ad0c8e0fc43b783f3074a0504b0c91cd2b36046c0a5828d053e2a3416c8657162e29dc8c1868d14361aa450e8a33001643dc03682d707d6057c0bf42d98f4617cc3a7951d0086459c0a38193085d0ab64f681458032051438087a107e60ab48e686cf05b2566c169874a858f29c42ae42ada7c200620a2c2a707e611843b782ad074a0b640a282c7239a2c5c3468ac9079217ec146800b0d510ab61f991cd055a1b3a157c0d9119611443ee42ad88c247341d285ed0bd6566c49c804300160a3434686a91526289c65c894b194906261b4931882ab2994175401987e600640a4c3a724361bca00cc2a707e6406400c407ba3b61ca200cc07b07e611843b783a5151e4734b0c89ed2b361fcc1468ac302923284ae8801901b2139c823414980f605244f68576829301ec3b79615239a23e4385407b87e601ec80282ad053e05242df82af29820e9c3b782ff0ece199c0aa81890d410bfe0a483f300f64014156829f074e1dbc31b83a914e2213a0a4c3f300f653041d3921b200a0a7c26d413d94a6122a03dc2a707e604f43d095d100f6199c2dc87990da2580493b8497168101ee3b7813d07e6098c0a4861d152204f4ae88461119a328456c83f3074a2a3c06c814904c60bfc5638a3500f657bc52c804285ff04f40a4876f04c60fcc89787232c32568430e82ff113d052609e82630c2a0e9449c868d07e217acb0c814908c204f4466811b155a098c5638acb149e1b8462b948b19512b2e5f68d8d1791293e9df8c4b14e62e44b158c4687a31b8c22880d8827b0fcc80c8461027a4734b128ac2827b17b42308a4f15960fcc1d289390d1a04f4563804300164efc62d8c4b18ae23ac62c413d855e1a6434d813d07a12b2e1f987a30bd619743a781470bee3f3444f498d931a316a561cac9158658e44578cc118b637dc6404ac9996e32e465987df28a12b1e6288cb717522a4c64887df0362519a17fc2c12c6e2b6417f80d88fbf1f7c65b4ac58b6217b47144a33943a090c6548a33195d28765188a1d14592b0e355925f0d1e32f255dce8526552ab655689e8956f00146c581791c652ab64da8a0313564fec50f4a7797e22fa453b8bec9553456424686a0954f3fa482d879693cb19e462549df93be2792054c55f009a02a42aa80cb22b92a7674e8e9a8d9f1dbc367418989260622548c5fb113d1d462bd8750902f1aa440b4a8f889e0b2c1f34a8d90f64d44a4d44af8b3212ba543d035058219641d58635089e46dc3a84a4f8c6e17b45e0496f949e25bc1218a8a8c03485c3008caa89b74f7454384da92df27a45278a5a80d736844b7850700d52a1e069830b24e529f661b8c010a36306a53bcbef14462af2535c08f063d08c61188bb505d527de518925b13d11bb637689aa93cf27dc4f38da294d30b843a54a678096020a532c04b273e020a3efcba905ee2bc2275d3f12ada13ac31442b18fbe0ac24bdcc7f12f62e4a44bc6dd112d295eafb833694a7294c52b8c7494c7318c0d88a7e94b3294c54e925f1979295e25084a518a1294e25184a5188527c67e889f0842718b4319878b269a084a527c23b04722f82521c6dd14611bb650f823d13d10f2e1e586ef0dda289251fc0c9141928d681b8610946722bc6524a2984323bda50ec8af144d286e64890c118e926362538c808a57147c295898c8adf039401b856e941b20ec19a457782821842073c0e70aed0ac61588c7294132bc43758af8831306242f44a018bba4b8c65549ff9e7e140479b49fd8a9a471c19c49f79c7205f40bd8e8693c327846d642e79fce0b9c016458389e6160a4fac02909ad27ce7988d9d1bf127c661c8c010b2630924f5c531202a32ea4f3d5251b590d461a8905093cb27dc4f5859313e1278676d85071da1277e4ef8a1d0b2227f2295c52b01b10f2e51886eb144d0ea61d483ca93bf163c2cc8a009397272c36286c71f3d272e7af86c31ec9) (q (ReplayFast.packedGroup 6 0x146c5098c9680fb00541768bab00321e845b2812b18f601f4659876b0dfe504c98b8c57192e00948939105186628b45808135049901f61768bab058606fc00a87a1025631ec00c8b65197a00943819105145a0e344d98ab1019601f448f8c33051a3c12161c01505da2eac3d0812b18f61d7c5d68da912ee4d2c64b401596c64aa44458bed0c820bb45d58b7d192e071c00a8cbf24b62bd422c82330ae61964062401596fa325c32082ed1756222c5f682c3002a2bd4659829308b208cc45a932696fb2df462b8b89196632f45c7c51b16592e264458bed0c821dac00a8cbf24b62bd4383961496fb222c5f68b7d197e496c57a8b8388b2115c1198369244a50544824b7d85da2eac1618b088e4319042b6cb8308b10bb65be82ed00322d941d0888b17da15b43f483bf051a2e222b6c88b17da0bb400c8b650fd20a342b6845908ae4584119836905e61bcc3c583368adb10a48b982ed0e4232f462b801916ca0e844458bed197e0efc08d8429174e10b43f4828d081a21b465485931776032406b8bbd0f062e3c7d8823304da023433d845f238215b41b98db507f60b2c7b04bbd88521e643cb864b0e1a19ec22a8738971f00645b283a1077e046c3c18785171d2eee3908cbf18ae32a42c982ed197a00645b283a1077e046c2148ba70fd20a3448a87830f0a2ee406c8bbb171f003c0ff808d0352470485e86f505e62e3a5ddc56111162fb4216801916ca1fa414682ed081a21b4119943108be0da41b98db507f60cdc5058f6097731e143c1809b2bb259225d3c0d301aa136c3948785285e1e72390c2ed00322d944458bed088a1fa41468ba5085254843908ca105fd2e963f4828d08ae45841b482f32ad12e3e176801916ca1fa41468899066e315c5bac369290d0bb600c8b6505da32cc8eb87e885db2e3c1768af511162fb465f873fa552496a176caf500322d941d0888b17da32a45d28c570fd20efc146811b0e7e32fc5ba925b0b26373c214935b0466090c3868a2d0f2e0fec3c2800f008a0bb239fc01916ca3dc439f8cbc974b2bd45d28cbf171f2bd400c8b8f16c92e964458ca900322d945f6925b0fd210a41468dcf048628b474482f4971f32f45c2c7e9051a3dc439fc68d0e7d2e0e11986f293db1c244f688fc96ff0fdc90f4b7d80322d945bac3a1152a0efc5618b6d824a2db25b7c3f729c92db62f88a2c96d33df437c4b6380322d92296c57b260214b499d802b003e58425b0c6272aa104663b0876302312a960cd85d529ad29de53b8b5e953b2a9454e49ff803a562a074c9ff01d2140c27f8dc081d33ccc2858dbe81cb03940748ec096bb23cc9f547e58fca096c06c495d9ee62572010c10100412d6e3b587a528212d662a48449280e50040e18f7312ba0c1401244158ed610525aac2ab0049257638288f323ce26ea340d32508c230e20fdc43b0e0e1e5c884891512ba03241b0847b067207ec34042e9824a08ec81e42b78f720b0417480d885470adc151802c93ff27fc6e14b538ec642dca72499f933e01ba5a8c0f326bd2d361a18ed89693081410081092aed052602b8148861b00941864adba13a1d0213dc27b00320aea417d2eb2546126c146882e910b37dc14688851a861c3456d4b438ebe109a5a0c6f50e71225e3878896967f468c9414b3d8f5e2c9259ad39106392c963b58b24966326d417b89dc8fdb13e43f6468581de414c87283130a6e011220dc41b247d157634295430ab92ba61028ae9040527d600d89f4965f4c7c6e04b258e0a3f7a590ce971b8205e47604b1f8762409a58ec3890556241258dd5c71369040e7c78f791d56040c77c4a198c7a1a2a4f1c02700360aea4d1c9a313c63d5450c4b1985a60ce2587ce311e7e3d0c3988f1e961b322ca2f8feb19592c16af88a3095df2bbc582407b80f64fba0edc1db1dc2076c7218e8c960b1c1c2714aff929e2c5a57dc46706d52bce857802d056e0bd2577c7070d360a8c35e459f8ec23dfc1ff436b8b3e0daa574c21d101d2b9e179945095af32dc1e492ca959b1da4566493f927e22c2566c79f254929661d88a58815f26d450181571dfe02bc86e89aa8e7f0e8417b927f0df210a439f48bf8b4e4d2c30c849b117d1dfe3bf878325a64d3c34b8769059e4c2c5b4848710052b2e25c84cd129d2b264ac855a958f2a640978c7e958731ec0978a94955b2b840978a36954b001474e831b1d412a4651b812513692a3e1d894fa82d305cc1118168848f091c3eb46d186720cf413d86d0951b0ec40838fdc94ef2dac36e8b6493e3423ca39497393e232bc4b98c3894cb478c52b4a5f8c8615522b5c0530575104e18a8412873b0ebc2b542ed85da0bc4165839d1fea56ea52cc5bd1e55293e167869d16f6253ca7d8a04946b0c149234a33859e095414a8a0510ed28a63af92a4943b00c4ab14a1ba5460442051c64701463e2249fc0a70c8e489449f820093db191c0518f849303070c2134417853a0aa420b8a04928716cc335950488fb09c423d43538f4a10ec0df89b322120d4c3cb4215871211f2108c21114523ae2108c211042a3b2a49fc10929ad245ea6b855e8de742fc4c0893c88d711ac15245b78de616dc0eb490d85260c7247cc02903a123362148fb486230c44271489f859e1a82228c45115b121f62038389257921de16789428fff1e8ca87428b8d3e) (ReplayFast.packedGroup 6 0x1e8c86582c10c6a09643a8801284cf0eac13383670af6464a3ffc07710060d643ff8014907b26d4557812915c11ffe09484cc86b301dcae14267858211e413380fb0cb21e8c8658a8706b20382327c1ed0c9d1c963878cad17de50cc62c46b992122daa35bd50915091a1e0928a8a8c7f0604487457188c24c944e3452d8f463d6a269cedd23790fd637f83f50ed64cfa1fac5f509a617cc1fa86ff0f5611842968a7d0ae23adc35b842f0d322b6a2b8c3f508c21eac2b8863f25ca14b432f85f700321a2c31e8eff09361ae43438b371dc6310a35cc1111dc631fa343c51b0b96318a296c3f500321eac37f87410e9614b42fb85710c7e4b94230868b0c7a3bfc0ab870d0be6134c35c8b270d0e30da296c6ff29724fc429646b99d6a3acc2858d9e8d0f3bfc9d4465f95322a1428d8a7287e70fcc517465b80322c9a269c5f30c7e0fd42b886ff0f5629a435c8add0d32012c50c84d28c7f1eac907865b0cbe2b6202cc3ad00b10fd62b895010c7e1ffc41f86ff0f560fd2313c05302a5188e34c86bc8ae31bfc3d58687239d149e5019583135511ee21c847a83031e840c04287939626a2109c5df232d060629381810c721c04989862716861e320c0c5270302189c98941818e0206042938e71050e14a431c82130e021d043c9842284274da410945278e0218e43c687011b661d7490e81810c721c04871905c8303149c0c08639123e1c942b8809f278e03622edc5f1048d15c60c08639233d149e0c08639123e1c9404f8303233e03620c0d3130e0218e431385270302176c2b8878c8bb71d7c1c68da50846109c471809f123915c61c681810a521c04502827d867a55ac05283050059060613e93130c4614a429386270c721c04013801b076a29846d2842711c6228404f833d030222e42b8817101fa0b8c16b93928ae31eb43d5826b201a0ed400d87810f5a09ac41e89550d6617ec2ed427da62614a429386270c9618e4053920304ca046c119822311422414964827d0ae20c0c016886f030204ec24d85cb0cf21f5248fc7011b6524763808339067a06041828abe8aa7154c213436f9dfe0dba486c045169123468628b48916b0914a94867c90f30c0c21b8424903710a44b641f1809a04240f881528573191c05382b9113100ae015801f0575200eaf48a768fab1f543cf8f5b0fab118463646df9142483a1e6c3cd14350d9e437865907560d9c70146d18f4a3d62364cf6d1f9e1b247e146199ede1b1c7e245c194761fa4525411984520464016435b81920d6caf145af883a423a2b9c86110f2206a29ac6130a69155e2b2853f09f212f2258c01902a503766c480dd22dd061e0838047030e12c2266c4cd2b92289a266c6df148513066eb8610897b038c3ea8092815700640ab401192c607c4008815112be02aa258c01902b10e3e684878c85db1b4423b42c3837602d215cc8d1040509fe03c880305e9093615588bd1bb22c941268f5b0c21081e7478e971d22366474c850b040d093638382ab2b3e1dac3c68551215e138c266807900fa155a068cf7516d501f603e8265244a042415582f480fb01f406880a70c8e1c1c15590af15e6138c09a926c81a312e434c8a8880fb01f43b58689282101f605a807915e62c74a188535163a029c323876b038a17048d282030446042c458880f0ece1acc482401591162fb41768bab002a2a540688c7b00fa32a411e8019049a2d920c4c23d08be0624845407d80fa09fc383876b01a231ec1768bab03f224ac62b8c9728fe32f213fc015152a034463d807d11162fb4659827f00322d945618e61093612946d48c33215602340f482390c1628b213fc01916ca034400a888b17da2a54654823d18f60bb45d5824da05e20a40dfc429035247b2068c5eb11162fb400a8a9501a232fc6548e7f049903464458ca9002a2a540688c970eda01f45f688670f42190c62b8cbd0a3640bc21495210f321c3432586f70ea61862068c0d118ae01f43b6863710ce32fc00a8a9511162fb49fa85eb195103464458bed00fa0bb45d5876d0c6e219c65f85b30032005454a870901a232a47e3891d1cfe192c08d8c3326360cac25e407d802a2a5403e8c7b00322d9456191191ead01f64458bed15ea01f41b88cbf06d200645b28015152a09fc0df83590be216bc1c741bf95ea00645b2888b17da01f41b88cbf037e32cca7686ff27a209fca788015152a315c058808f000a04dc0f48239145909fe00a8b6d152906fe00c8b65002a2a548eb8b6d078501f64458bed002a2a5422f823d047232a43018a2c802b0bb45d5801511162fb403e8cbf15ea0dc40df8cb300322d948eb890d08ae04ae17984292761005603e81bf1966222c1768bab17da00645b282b9002a32f4348849b25d62e0c355800b08520a3426084b104fe226200accbd002a32a403e8cbf18ae164c15c849b00322d94176812b17550ae600c8b6500fa32fc00a8ca905da2eac4588c570572164c65e812b8a8e215c046851b0256325c63d88ad0236398215cc1bf1966315c6d484a3049b17b461941bf802a32a403e8cbf0572315c2c9824d05da2eac01281bf05e632f416193e7192d0b0e28d94651f361bf215cc24d05da2d645d5424d85da2eac00a8b54837f222c1268bed268a06fa126c2ed175600540128707057106fe1769227175504ae1768bab0a2a)))) (q (q (ReplayFast.packedGroup 6 0x204c2fe81970336405c29b860700de369c6dd8db102ca1f9c3e88e131b1e15442a693e30c6223ec3c8810480df14dc084817101fe00d407289bf00de1f0c3e2907f0fa2059475e8eb91c2638d2072c28d076205c41f486070d46042407f855127c60c9c18988fb09161e4413a821101c904166f68de71bd604146d880770c2e322a072c035053220043de907f0f8a0584072806e89173ddc7738dd50ee63b1a21fc76b15961acc58b430788c225ca10dce1b0671051e34b848a80ff01fc21f82e680ff17ec0a3821b15ba17e49fb80191e4e118438d86bb0d7e005434687830f16069c2f682e708521124183845708b20da4119860700fe24344b780ae860f2fc455e89e917de2f2439286e685cf086c0a386bf0f061aec3b193f715ba16ec428421b84c617ec2f681470bf20064445828d1e4e086c2b884770ee2118458a8b4b155d086e10d80251fae08b677f83c284373f5ca5587e917a627720a3c147117e086c26384b5129e24840b885bd07de143416588ca8437009c1168b010ed6131c25a894f0d361d9c45f94e91416086c5c3422d85ce22fc1169401004e0c1c3918914875328d4012414785ce222c2fc84bf098612d445f822d0ed60324065852f0e5224540a3879d0f0601fc3258357292605c47448b5308c21b8c33c867704662c1407e9491011a0ea2371cb0d18950b9e26384b5129e1dac2768697128e0b9a116c7a1045a1b8a45fc4c7096a253c3b58449117e524c4678b1687532f841d48bc923822fc2471c7a1241d233ea748b0120b522fe227843f085217e426184c7097e1d8447986b302e21184286864b0cce232c03f860706d2115c5eb8bdb17de49245e448779a021e32437ca91155d135e3f48078857f134426b8051057d21662b890bf00f11fee5019509166d1ba619a8a0b05d5167600c877087070eb41c193848aa742fc07044df811a24b226dc5b300b62b8c3184359899a0064401812906b217b400544cd899a28ac51084c18dd2005224fc593177a115a129c1c70aa50876238826a818700645a4407b843a07b4494407980f203842fa883e80f301e44ce883f00f616744e4407b8f5220fa03cc9d900f601e44eb407b907e030c12989d5093e2b3403d89ac893f094c4ea883f0f3e030c4e685ef139e4eec24f89d109be276a129c83f0bf2193c06189b92a2a1c3495989da80f74a8c00c82930ae101e603d89d10d8220fc12985f90c9e13044ed936b0dfe17bc4e79127139a01e47b9909d269622fc24d864b1f9a2d72260c83f0bf2193c06188ea84a720fc4ea8253139a4eec26d407b8d8220fc31d884f0cce515403d85f9172a40da129c83f159a26b40618a23274e276c1298570818720fc2fa80e10ff627544ec885913b613042fc89d70186193a3fdc83f10b2276c37587fa90b34e1c41f43d1aba20f4241fc46113b91fee2fc864e89b717bc4e741cf848e132422d8a5e828f199c427949b2c021e1426d88cf2196262c0e78729028e3f323dcc4570fd20da4146954f066d193e992846113f1189e1e386268c7f190447d421d843a193a22dc63f08b5037601880dc81c7038c9274169844205a23d3c3fb10ed18063b686008eff1a5ca7c439d87f60e721fcc3f90ff50a2e14e828a8ee311845b5441b844e106a3a8c70913f9045e7f981168aaf00f42ab473d8636422a393c12527d11b5639e93dc8cb326c400a4009806a00245a6463597860dc456742b3874217ac15946258dfe4f44599838d1dd515de1fb91c2839b16cc32189430eda501ca0092f1039a072c18183b301b11576573842089830ff43bf4477a64a11845ab43ab88920eb4a138625280d0e8e149939a84d31d241d1418bac1e4ae493f40f387124d9421a83f7031611dc23a8f8d0f5e07b4079821d0ff609a2133cbf1195e383c54d415b898209aa070c461174617e4070815b174600647eb8afc82b7006457e80e107561f542fe8bd313a503861338b81051a056c5d080e10dde1b945d18b9d1ece4d3a0adc28d04ce2b445ce938726ea2e8a070c28d174203845ce826708c24d3c7b38ba281c30384146815b0ef62e8a0adcb81173e1c3c3d48b7328a2520c39a82f31566164444c8b8c81c303840ad8a4d051a15745d186590aed056e1d587d5149a04bc1db826717021c1c38286ff0c6a2acc5c6815b2b4226f45d0465984ce2e049a78f5b173a1e9c3728ba08c6b29341d587d504ce2e0438387050dfe2acc5c68ba1011e12842c88005258a3ab22bbc3ab0faa2934097855d174615dc755877d1eb515de1d583b702ae29342ae85fd174515761d587d5003201dc2bb8afc88f3190c36a43ab8bde11845d142679736099c5d1924317010aee4588bb30936046c904426797022e6c9c38ba10dd617bc4a087d481c3006457e40138bd6118407087710ea217d400c826707561c9c32c87a30f321ee442c84790b72559c0d4822701b218d4a8082330026232477f886f1266157482d802700362c9415d883f153a2abc4148ae090df24cc07086590b721e8c13383ab0e4e1e64ab382270f72540446487090ee2036431a8e6f067120fe5288a5b1536291c54c8a93146e0dc414994be81c303843b8c77104cd1d4632c87a32196006432c87a304ce1e643dc83ab2a021dc400991911b22055a31ac0fb2a01099e133950086cf2bdc3878af884cf099c81a83ab0cb2) (ReplayFast.packedGroup 6 0x20547cb8ded1f4615bc794416181f2144a0aec16100150516321852482071c1c155810302e21b3c35f41038e0e014c49c874d0be20aac081869b0d4617bc18985eb028a0ad46fd84611e4e133c36780f914b206a41fb815d08520f642d782270c0e295c599880f038a070c4b9836302ce2aec2b8893d00f1059e1038ec11b823ce40bc83f282bb040c029870712721a6c3a685f10556051479383f70d9e296426780f908c237ec2f586990bde2d4c1f7959906f2152c0c6861b015620cc4b980cb1e7e29147188266828b1d342f587070556040c2f785210d7d040e3a6870729d61c1c155805312721a6434d804f02e20fa408186430c8a174c52b85af14b1040e02985b1251e24e434c87070556013c2f5817107d217c407c85ef11f6040c1c686bf08c222f42ea801512e61e3c0b68fa7028a28c2081c2ab05e103f62a98476814b1a841d38065803a2992029c763014a2a242f785ed0be2014c462806500a61914081814d075e0ec41d2802d02ba065c07e80c901060b2c17783f70d3a0a342f5800b11fa1dec1e6819a81fb01940298645020605341d783b1005a05740cb80a5075a386c9648167018e026c100833903ae1c0c50080fd05c6293c021800b1029059e029864502ba1db42d88065014a040c0a683a5075e059c0f883b1005a020c15784ef0a25059e1d683af076200b429581971c36080419c81bd02ce1e0c38184ef02d1065e1d682df05a60cbc1be838b040214ac20d822507d905760818053029a0ebc1d8802d0b621db40cb837d071614ac0ae4197875a065c8628a3f0105065e0cb82ea82c31c0c1c680f906f1057602980a50c8a040c0a683af07620e94032802d02ba43140f881610085065e1ea82f082c3253421783d707aa0f4c2ee84ef046105761d683b1075e138c10087830b29014e08183a5014a17ac1d883af075a054c1e28053009a011c230815d07021ba40cb897306d20e24133920d0335040e05285eb00ca0ebc1d683a50b62567402d85f126ae175c3c5878516fe034c15481030086076c230897302c202ac1718f2482c302942d885d70f0a253421783d30bba1e62081c5eb218a57d43a581610085034e23084e3032e02ac8628379071a25cc59740a580ca0ec41d78103014a00b425985f1218a034c1c483f708ea0f7c177419b8336010a069c0d30e061db42e8868281a717ac08183af0762029401685f1096612dc046849b074a0e7c06985ef08c225cc2a387fb14e5034e2f58103075e0ec401684870be20eb42d8864501a6147c97e81670baa50aa069c64502060ebc1d88959075a034c42781d683372fa46528c5129164f12069c64502060ebc1d8802d096617c43678065074a1c5c0ff40a58bd6040c2ea80a50fae253a052c5d1020617b42f885ef00ca175410283af076225641d6876307c216c438c80d3033602940edc38d188a0ce2052c3af0762040c4ac83ad0ec601942ea85d1040a0f842f685ef0b621c64069828d09360eb41d2846112e6076c05285c083370a3403283a5073e1e0c384870316fe11844b980ab0cfa066a069c49b09c60e04384846101a5040e24d806507620ebc1d687630b623dfc2f5805300aa015c262805102920e043c585ef040a13ac23083e10e32034e4b981db14e602965458a9b0cbe215a032c3af075a01942f585f1014a015c02881490f060d7c7d98335160e119c40740a5875a0ebc03280d300a716c438480a50656014c27140d380ca17ac2f885b101a6175c0a6888b04d5034e1d6878b0f0a191413589b71c362bec2bb40658bd6222c2f88faf01a6222c08187030be250c42d8876d00ca05a61d883af0ec61e543cc872922c613c2032c3af1116040c3c585f104d6034c2c2943107620eb43b182231192199c29880650bba0cca081c88b01a6461452e40d38bd6253c3c28783075a0e943b685f101a611cc08185db136e386c1b541038f0a1e0c3b680d32a6e11cc3d685ef08a617c41e583ad03b217b412d81690fae4adc10883ed14160ce42a589610016040a108c3e31d9905a61e5876d0f0a1e0c0698473075e54dc1d883ad0ec616c40fb9191067220ec50580d707da23f42f085df12e214c419940d38be20f2c3c183ad04d610fc0b481f70436034c0b982211c362c641f641698f0a17c413583cb0f060eb42d887d7092208440b4854b043709b440780c9043510fe3c283af0be209ac3c183ad0b621db421f43cb8f0a1e0c1d883af075a16c43b68471005a17c41e5826b087f138c497843100f6124410843cb88e20f5c3c28783075a16c43b685f104d60f2c21f87d7092217a410882df0446152c19c89af04d910fe2ea83ad08e20ebc2f8826b03ee0f4c3c187630932177416f833921c21e721e5c3af0bda0b8c1d883a5073e256424785ef051a10bc23083bd164d0846a1592fd287106f61d883ad02ce4bf40eb40f9a18a03e4041419b877a11da05cc5b10bae17ac0539225017206f440787510ab5065e60d864f164e2e2c61282e914d905962348b5282c311844b980ab165d04de3f48570815725bc376406f80de1754055410587ee2a32072c3cb0c9d01be0138029026e17ec80b89f501ca01bc0ba817101fe0fec7628197033605947838dc70fd63d443e490cf0a163d3a072c01b004e10fa037c3fb076205c41f4828d004e00a409b8175021216f407f85f70bf6)) (q (ReplayFast.packedGroup 6 0x50a0aec99302c1050e045808702ba1ea44b48143236a25420a1c7a9028617c4446414382ba1ea44b491df12a200640b4815d0f5225a405e88e70eda195c00888a705d2050c47b416982ba25e44a985ef23be1f520b3d0bd11a5059600c80bc82c30064473415d80321ea4473857d02b7264c47b4151817a4c5a0a2c735291e19da08ccd0719fe1cc4685410587861fa44ee81291725040e21b829e81f3118400a40f18c72237a074ca73179208f462540e7a1ce21e429540d39fee020c078820481732aec59040a58f4a442433386710cde221c1bf88cb04c2223a04fc70d0541019651c88f90849014e41c833c808f00b44a295a4802317b403280110206014c2d8876d09ce027c02386450022040c029876d082e460c1718512813f011c03280110206014c2d8876d12720e9c27384932b3a027c0c9842f0085027e0238011020616c4322876d00a617c4800806509ce24e49a883a7092618742f7809f02ce2314005409fa18a078416b820107ce084c22494bc808f01942f88011020617bc02985b10eda011c49c9001074e139c9a884930bd609ac05280190f9a091c2eb805b0f161e1404f82e124ca43140f082d70192032c88d874b0a7a1ca4745828714dd027e135816700160e3404f40a5808e17c43b685b100a6040c00880650bde139c2f58939074e124c80093510d1a187431385d705c609ac14682df013e205c79d8dc31e623cdc0738f1e813f1e2c7dc800a808f01941f885f10022040c02985b10eda24e427387cd002216c42eb93570f161e14023406580220aa416785b100a61db491a80112002029432187090b0a03a40b88a8f07de119405c806502c2027c279866f1f99027e3b6805302e20fbc3848643151e11942f885eb04d604243848643089e157c04f82ae80cb014c49c876d002216c48009235014a161407482cf02e20fbc3848643151e119405c81030bae0b6403280d3109e2b8c16f833881a7089c06940b982e21c2432185f100a616c409d8669095602e2074c053095102962d880530eda48d4008810309aa02942eb8b1100a617ac16785f10bde04ec082817107de10a423080e8814b174c2d880530eda48d431b864500224004052832926be00b40638a5901a750040e940a5802216c4029876d246a0b3c80080a505be4a9c032802c814b014c1678a8f0951011e5bf83f707122d4417640118be217b42d88011008e029406985d70f160b3c1fb823e81a7029402382cf07ee2dda052c047020617bc02980110bd616c43b680a50f161c243818939246a175c34684d509360144167813915d2118407c80ab12e619f4705819a814b011c3b685b10022046459185ef2b3a014c1e7935708c217ac055805b02b60b3c06980590852029208cc5d1008e014c00885b10eda046419b833d00a21e3493e8927059e019208cc145008e0c9c168810315c6014407a8053002216c43b68939246a249c26a817114b2029c0ae816502a204642ee90f30db10546029893919560e1c0a8885f07dd0596337858282bb1b2c366846c828b16c4008804700a61db419d8355127248d43c6883b028a501c2248aab07d643a40b8817326020ecc16d414586aa20ec5918145059e054636c85e102a1051636586cd00ca092c16d9407109e2ee40e840f988c21a9c0cd40e98156029622c8be117864bcc5e4406582e229642d783ee808f040c02180470e1216c43b680110fae040c02989390d42478c19b88990d1a187419580f926ae126c32185ef0bd6019430084f50bc20354804816503a2109c1c6815d13ce1a9c4d14065808e004438485b10eda1f5c081805312721a848f188990b0a0cac07c85eb00ca08741f24065808e1c2400887d70b620cac07c922501d2014c2f581030bde1db449c85850d42478c19b83e508de0e34055800b0ef5011e08180430022040c02985b10eda24e4554959d0bae011c3c591830149011e02989390022040c2d8876d2b3a175c217878b01f2007c0524011820617bc02985b10eda0044381893900ca0514141804700161a842468043102a0b742174145828a011e0088709020616c4029876d246a4f4c0328783201e144c0238083218a259c1c58a0d08921d120a2c0110206010c029893900ca00643e6814d0eda1e0c2d88b7b06621c5c201842f0892113c1728a0c80cb014c00889390f06111a008c10300a616c43b681450022007400f804d067a138c9ea86a100ca11fc0a8c4f307de0e2c0a840658022040c02380550a25004608180530b621db449c816900220a0c44f401182d2014c0a285d507de05b400880531272040c35084f3005a04ec08485b10eda174c2ee92770aaa1124032401182da051402983ef127205a407c85d50bd6040c2f785b106261db434f91e309ea485c84e833b019603542b085d30aaa10c400895d10086002c4f08ef1037a065c4f989df1f7506f66ee8dd3131e09da0cbc5071eba3cfc7b683511f9d05b60a2805307de1db42bf85d322a105a602980f91272124c2ea81030a2505862d8876d1272259c4e1806e828b17540b081710b621db40b48065028a12c2032c065062105a6029893902c205c4081816922f227fc0a987cd009a0cec2ef8a3d1b2216bc9da416980a624e408185b10eda0f741ed8059084218dc10991e30bc229c49a886d9039a42320b0c103029a17840b041679f3a) (q (ReplayFast.packedGroup 6 0x3345078eff1e6a056e404908a82a304dc066861b146104de0668a31145e028c00c8453136a054450183f3026e056c4d5852726c2150c24d815d07ea003450f80ab04d63cb484580b129da3bfa0aec9b50032289c58d937682b72c2409bc0a302a20fcc51780cd146200642b88079166204dc3f48931144e0a34568801482a328bc4da80cd146200642b8870102a2289c3b5815b23f22e1403c415b803215c40668a3102a2289c38089ab187e283c0e78dfb023621620a8ca2f136a00642b88691052604dc58489ab27120f0c3558a0f0236246209bc9b5003215c4093c9c500f1033651780190ae203345138137024e26d458d8371074652fc4d58143961220fa09bc0cd144e28bc05180190ae2114c04383f31659049e00c8571024e046c09b80790fd20a345d980111dfd04de093811b003228bc38480cd144e1cac09b8eff0eda17b407292eb093607e46de4137819a289c00c8571145e1c2444b80150516049c08d86910e5620bc5c18bb301ca10a415482951375049e0668a27014600642b88a2f0e1221641e183bf051a0e7c44b8015059e112402c84230c8e029c5d981c30022245a066c0190ae20334093807d135604dc1e1828d0e0e1dac0c481f9143d04de03e811b08f23bfa093c0cd145e028c1f98105a59602ca066ca2f014626d41b880cd00f22cc4a5f810507e6514437d8a97002903364da83710e5600642b88453019a280c08289f702560c72082c705145e0a349a7871b002a193c38786e5290503364da8a2f0e56028c50b85370a364b2c6e7801504660334146934f27ee1e0c3c5849b0a82242c58240cd803215c4395845313ee04ac7e940bd8022283a05bc079003204da051c0a3141e02f441f80190ae24f9c9b789aa814702f441f80b7030228c400993e70022028c4da40b79406004c50f80bd107e02dc5138453020a033449289ab01164bd421482e713f1041605e83ad107d033605b8a270ed621ea05ec0b7144e00642b880bd2356033205ec0190ae202f485f40cd8026287c31b805b0936130c264864f1406213c2c785150a8102f620680b7144e00642b88eff0c7602f403e8a2f1662220c85e40bd8c76004c05b8a27143e00642b88a03145e02f44da87070f621e843dc8a31160a031621492812562115432594810e7102f600c89130ae102de00980190ae2114c3518087003215c431c80b70b661ddc00889b4816f1a8c00c8571016e4f9c03c810510b20a3458d80bb82360ae205bc0190026114c4d580ab1dfe078ca0488588167546c00a40a388a602ac6e7408b93d202ac22c4087943e280c5138a2f076e022c5079307094e37dc04389ab1cc20a3458d8a31160a046c42b90c707e6023431d851f15d2081445692850dd1022e5138a2f14060edc348801116361aac044c4a30bda27e2043ca27076e37dc1468b1b0e060e3419b82f327462ae2042cb37148e023c55740558b0a055c05394d8801b445c22d400388c200342f78085001a1e7c02a81430006022404387d5237e23fa043d1df12a6240c7d58880800701540018087011622748da889a810b006405e8085001a1e7c3b49218810b006405180030286021c0428895118e474447f40a38032000c0438085014602cc0f28127047221fa059c0191122264c0d7889281471834006405580aa000c0a180190026224446391bf08ed015602a800d0026028c07084490355028e006879f00aa050c05188e91f5617f443a40a3876e02f4006879f0ed21e34050d4070c42432a044c5fd0019015600180550032264c448405580aa0064009899308ed01568df814300320152006c1431222000c4538087010a07948df823912f22234301895123a20582001c0030142230c00681431222021404491d313360fd44c2921302c102860068013000625a400180a2801b000c0508969001a230c051c087011646d400889508143000c05093e711ed0286001815c801b000c00c88e702b60c4c0124003828617d40018025001901564c988c6801b003400180550112021c1fe8ee680ab1e7c553400d8f3e000c5538165010a02241fe8e568007028400185ef00320032001c003014202cc05d8647016e021c042808900aa38ec13282030a4a03340438085207e38f48ae8195286101560598769175a000c042808900aa10743be8e5680ab28d40e180030166191c05b88b111fa028c02a89050bfa2ba205dc0b7255502ce0598003010a022c1fe8e6a8167406c050c76900321e7c0a8405380a62afa001c76900321e7c0a880030f3e00640b280a7010e022c044800d230a0cb4a2b8eec801b021c044800d23be23bc85e88d6801b021c044816711d9000e3cf8165014e0c4c3b480b3001a000c05d80870116022405094571dda0ca419380c51dca1dfc77986a310da0a64402881f06ee51444708934818b1da40b2879f0142021c045808902d2255c491897e8143026c0508b39262e0314196866b089610920b4c79f014e021c045808928ae3bb41969185010e022c04491b9129105963cf81f50ed205943c64143828617d40b44127810e02148e881e7024e15c20b4c165028605a42f5895082d305a445381430f5e021c045808523a246d447389690ede4cf20b4c99502d247144c2416982d2050c3d78087011602243d8892312d105a6461899502d200644738087265e10ec47b416992da) (ReplayFast.packedGroup 6 0x1f40b28c4682d32a1489b81678bda318a0b2d615066e2dd46454161824e222c0b0846117b62b9439f8ae5191600949fc8a8482c3049c0a8816108c205945728b9917b60e842f68c9b18c60bdc1df9451025200543d3808682cb0a342308ae517322f6c1b894bf193505860938461183505760d781ac82a30064093813788c22d3a093c5f90f3e049c2fe89ef1f5617d460841278f522eda087c10f0aea159c7e2410f9f8215a47e440f581ea0c6418d8d4a81eb34cc18b8d3481e717643b68b1081cb3d1432883191e99033624784970db502fe2ec83c722a902de230808a8167043c2f08d54815b01dc77f40658026329200dc1d303a2006c0324089a14232aa03cc0ad011218dc427851500f1022605983f300f302dc51380b3140602b404389e900220e5403c80890a8901e64da8a2f016602b405e808713d200642b8808d0a4e1b4c322825b00f2213410040b7815a021c4f480bf002202da05fc6ff0cad02de4d589b50166280c05680bd143e28bc05b868d0d26246c00a864f09c23ada05bc0b3145e1bfc04389e90f5a02b429183f30bca1bda059c0ad0c861db404389e90f4a448400c808713d202b4321876d11be289c0598571136a28bc9d385ed01c902ce04389e927b602b2057c49b210102b600c801f1356283c9b7857081471eb47a0401f814628bc05e8025166201e400c8571003e145450790bd035202b43239283142e185c0578233131102be00c8571017a28bc051802500f22cc450f90bd003e14540d480ad0c8e4a0c50b86170cf102b600c8571017a28bc051802500f22cc485e81a9003e1454b0f83f28147021c4f4801f0a2a0064051807d07e61ec431d88ab10560bcc057883f038e11ac33a40a38146007c28a80b4814702f40518a31144e0c4c043801f0a2a283c51780190ae2280c58283f3094e18ec05680af0eb220fa057c01f0a2a006459f8570815b1a440ec851505e61bd4129807905f21aac2a382971bde1ce2051ca27010e27a41c8801f0a2a283c51788851406191c0538905017e466200fc01f014628c4043833f13d1028e05182f3003e28bc8dc94510166289a051c08713d2007c50780bd01460a346a180ad144e0e2488e833514062c1404690c6815b021c4f4882b003d028e00f80a3010e20ac4f440a3810e27a400f8a27071228bc50780190ae237dc50183c325923bfa00fc0bd145e00642b889b5003e02b45988319014502b65178019141e02bc0568b1b0dfa1d4c349801522e24fda056c0190ae202b426b40af803215c405e828d01460a3405b401f936a28bc00f828d015e2cc419040af851a02b600c8571017a028e012822c803f00642b889b5017a28bc04389e901460094598801f24262d6c513401f817a028c5078a1f010e27a450180af019a007c299863b238228c4358920b144d007e04389e9136a00a400f80ad0196096c298863b02a1033605e80cd145e009459880191c9e2c6c05e808713d2412c5828e5e819b0094186830f01ae22ea057ca2f017a028c0128b31003202bc7298e5d16360c3ca698b051cf502be51780bd0146009459880af1e8e02f405180af145e00945988019163602f404389e91f02412c58240af804a0c3418780c92869028e4da80191dfe055c1b780cd014602bc05883090196007c2978e9f062a3a9a051c0191dfe03cc2a680a32b3e2c6a066c01906de26d406680f30a9e15341908a2f00323d2458d40f38032055c77f80bd1d3e2c6c38d8610819b00640ab8eff015e02c406480cb003a007c185852f1d4502f600c80bd019a049c00983f301e626d429385eb1dfe055c057836f0192032c05880f50a6200747538e9f06160c5475140f38022049c00c8eff017a021c4f48571217e03cc41f4127819a02f404389e90f5e190412f8127026e1ec445589b5038205442d9816b2ade00642b889b5145e021c4f481c700f20e8493f842908f9054600c8571145e0a940d481c7265e01e20a1d3f7002904de50b85eb141e033404389e9140628bc8bf864b2491049e2f581270236289c0668a03141e129c09b9081142d049e517808713d2097c32080cd140607fc0d481270022283c09b946f142d04de04389e90caa45fa093c08713d2190412f81ff035228bc00c8571136a4cbc0a140cd817a021c4f480190ae2033445989b5026e049c5134137810e27a406687af2825033605e808713d2033441f80f3010e27a459e8161003215c458d83c2819b058400c90bf0ae102f604389e9026e02f408d8151019a029ca6f40cd8032021c4f487af026e05447f180bd023628bc0668a27051a3bfc9e6867e82a303345138a2f051a280c6fb85eb141d04de14680190ae20f0c00c80cd136a289c2b8815d024f2c2409340cd851a00642b884d7019a021c9c189e8819b02f43b5808713d20064383929525de3bfa05ec28d014700641e185708117021c44589e8810f033451887a1003215c40a880a3017a04dc2298087011603345188703116202d47a58740817b04dc04580cd1462028c3d580bd11ba280a05eca2f02a2289c0668a31026e1c0c0518a170a364db2045c151144e04dc00c85711356022c50193070179022e0668a3101161eac0518a1702c2430414d8a0e82c300640aec5eb1dfd022e09b80110115056e0ad83c28117114c00c857102a226ac04580ab08be0d140438537143e))))) (q (q (q (ReplayFast.packedGroup 6 0x306c0d48fdb186d05a60a8868102ba29b40038bc302d22e2c021807d159e18d492d8dcf085208cc134811b07860a345ac42698c8e08140ff808d0386474c19182f3051a491c4ae416980861c140b493710fd105a600a8c3702ba29b4021807d159e05442ac868082bb05741d08007178605443408f57181e05a461293f900222b3a0b4c2b302bb05443408b8b280230dc179815d28a200520aec1510d0207645c5804302ba2b3ca038449280230dc0b4830505e60eb4947859f181e04bc5b441698ed61c34387879d002a1a5c134415d800e2f0c0a8868127f206bc612400787e22c9c0b48a6d000e303c021876b025e42fc0ae8b8a800f010c1f88b2705be2e2c16b8acf02d229b40a88681000e300404782e114fa47042f58c2485c330dc1f88b2705be2e2c1d082d7159e18dc2d983bf265e046c8094007a356001a16fc76d02bb0b5c0ae42d9a17e2e2a16bcc3702a21a0416c804282d3010c0b48b8b05ae009403e870705be05a42be8b8a85bf05a45c58c1b14fa195ca2085a7181d05a60a8868107e22c9c0b48acf008630dc16dc3a1077e4cbc3f4811b03520a342ac8015269e4fdc3c5870528e905a661b83f1164e0e840a8868105ae0efc3f4811b051a0ae416c83f7002205a216cd51b10562b9c00a42d787e22c9c6388b8b04be1ebc61b82d316fe2b3a169c3a1103649fa168c2d705a6281c3ea846118ea1e7c16842d788c217d463a42d388c217f463a42d19f561ea411642c78032044423082c7158e0afc1e182931b2e2bda163c7a9057f0afc1638019057e08b42308c7f14f61f5411e8157134e09ac7fd42c788c217f463f42bf803204442309325195a2fbc54c8ac7047a00640888461217e20a4a048bae855319dc154917a856b228438192ed15610abe381844507a2574465083930136104417f42a98b1a12ba153c16b111d0a963478693196d05ae59d816b0543004400d416b8f52118421d82330f4a00648e591090c9605ac33c847715161f54a2f8f8282d705ac00d429f8d0e11da14dccb91626488214ad007148d0a2e5d48293160503967a280e521a63992125c24b0d91075e08081d684b708048598204813b096c80f809d21661622143c7990b021e5a141d3b7057d09de24682c684cf1cf41e141498d3242bc38382a3005a052435f424b8c321b143618f68848f1c1c3d0958f0ec627ec1258799089a091a125cda5048f2284471423f8726577a118c1a9105108b6992846117ad08ae21486f284431c14a65418b8456062c11087d517ae00645a2831318fe00945c9897b07421fa493f90bf052610a408d8c7505ce098c6078c810b32474c6e785bf177908ae53f8c7f03162f5c11087d5047a4fe422c8c810852117c3d0952123960a141b4870d18c60054b1688b91885088611585f7044108ae897870d22e610a40c58bd7062608ac63a83f5280908ae63f8691161225ec37c4221941e004c631818b17ae006453f8eff047240f40d78b9283174be40c5831318fe006c5c98019168a0e841ca80c7019257443d2927f265e10a48e587e514c5062e00c83131902006c110818a80371e948849029087615f401288870ce207449d6801a831731fc3d28019168a0c4c5c9897b074249fc0c58559085231d400a916d23964d3c3868c630e0a3f946214221851a52aa10ec76329f107260e486b48007000c2b9421b80064c8210ac0030d09084e00184ac8423000c3fc40638006018a038c00300e1081e001822a83eb000c83741e78006437a0edc00316cd075e00187fc839f000c5cb41cd800643920e4c0030f69070600187e0837b000c3ec41ad800621520d5c0032131005e00180168337000c3db41978006414a0cac00320a905a62688973027a3e520b2cc5915a60bdc5c84161825e0f02093c52d0bfa28543cf8c890f523eac5ec4087824e11840438c9d0d0218243d48c890f3e2f643078fab1429021e230808700861c7c2fc8c9100322d3c3818ae505261c046238c9b0bda37dc631414799164e5c5ed408787ea412c0438c1b176e30443d08fab0bfa193a043c3f5003205840a387a10bf22d3c645801515ca326c5ed869302ca021c3028c6303022e6401282a7150a05a4623418187420e5a0b4c08f212505961fa884b1915058637f89fb0f422c0436f8625018e07220a8c2630085049e2308161024e05940a88b99035e10ec0b48c8b0f4a44243cb83530c961c345148c470b2605b633d82330e720da4447416b875a0d4a0b4c1af19162a1497088730c9641140454151824e054460d83a10fd20a340b486b710fa022a0b4c3a1077e1e942f68c63025208540454165824e306c0b0815102d605943f4816882cb326c0b28c910bda318c6fb8f35188e2a143f48b99060a501c0e189ec82d7049c64d815118360594648869117b6259414b828f02d60bcc55c94510dfa00540b68c470a3206040c4c01118c5060600187130e22102c253872d0e5e39842a3845708be048c10680df20dd05b664d8691051a05b44178bb30d4a17b408d8e6118c505b654285ed18c644dc5cc8449059e01620b5c12702a2306c0b28c91051a326c3488bdb28022e641d083bf02d6005436e92cf0e1e1cdc8368369223a311a0b5c7a7010e04a40b341659936546c00a945105e605940b4d40117310596a8d801519365144179870f0e0e1dac3f4828d02d2) (ReplayFast.packedGroup 6 0xce4a9f80951c12158c0008ce519ba1b0473c40978ed21dbc3b8876b0eda558456f8af90a6e4c1404b40e38ed60c4c18b827b19a102ce67180b319be573466e856300f601d40108ccf068603bc056876b0eda1ccca9f83770a6e207caee9097090e336c3639586816701ec3b5876f0626278c05980dd8042035c1fd82ee8167337c03a876d0ede492c6628ce30e6601dcade40ad8042035c17584f70ed61db405680b319b2337c9db848719b613fc67140b3815a337c2828ce2815b02b40598d7302ba3602062c1f702ad02ce05684f7016635dc2818d8081671dac3b6802101ae04e489d40ad90e201ee01082b280eb035c6ac8cd300ea142c6ae407581ae356466995e5004234f4003807b00ea353c0ce876901ae1dac3ad8d5d2586133203ac0d71ab2334c0108d3d2bca01ec3b4876d0ede33fc0598075018a02b203ac0d719de01d43e287d10f8e1e243b5876d03b2080c43188b701ba038c1898d530a6e355c244910d10a657746ad80f50ace073c80e8d508167035c67f8d5919a6008469e95e50166035c6ac8cd32bca01d43e1907f01ae353c0c881a31a22217469140c581ae0fec6a740b381ae33fc03d87690eda1dbc05680d719fe01d43e1907f0f8e02cc688907d10ba34740f68d228167035c0598d4e80f701d43e287d10f86017406b8d4f00f633fc0bc8d1107b635441a780710bbe356a056c0ad1ab902ce06b875b07b602cc2ef8d510aca073c6ad407b82ea035c3b5876d0ede457c0ab81d900f633bc01888f10126354c29b84d880f705d43b6876f02ae035c0f981f7020e348c0bd8d1080eb035c3b5876d0ede0b346a9807b231a339c03980751a6a33bc019817519fe353c05f915f02ae029c26c407b81ae0b346a9876b0eda13dc2808d55090e29044e08cff133e17840bc8d1080430b3c06b876b0ed21dbc0108d591b02200c03b807b05ca03141498cb906e20fdc5f440c581ae065caf282cf0ed61da40108d81001613dc03d82e5231a1f2c41082d51ab21db43c3876f05b20cf430383fb0ffe35b4683908702ae07dc695407b9ace008606b8197059e1e243af87810f0e1dbc1248279018a0c4c0ed838507ee181c1fd83dd0846079c6ae8d3b1ade346418d821719ee07c403d838f13ce00820f3c0d70ed61da43b6876f00ee1ffc26681e71a2233fc0bd815703d6348a0f3c76b0ed21db43b7873319722fc45898d3719f611540ab81eb1a3d076e18982d70286076c1fd876b0ed21db43b784cd06b233ec827804d02b2347c083817b1a19076e03b876f0ed61da4401876d052632e439983fb07ba1ffc0ed84cc8287035c6ae8d3b062a3532062c2790492035c0cb82cf0ed61da43b782cb0c0e0fec1ee80c51006050c6ca41db81ae1db467f8d11102207dc0bd8d22818b035caf2805d1aba34ec6b78d19006a0d1410b81db1b0e39e40628d7f09ee158c0f342cb8492035c0cb95e5059e1e1c19b82d91aba34ec6a682cb09ee57ac06292171b0e49446bf42cb81ae0b3c3c38249066e0b646ae8d4d0682065c69d80350f02558c3988d870596181c55142d98ed61da403b906a84f3092406b82f08493065c16780d705aa353c16a8d6900ee21c413c873304920c4c17382d9065235846788345143909263b4876b19721e243b687870ede55641248d630abe263216cc76f0ed21dac401828d08920b62173c2d51ad21ccc3b480770ede1dac401828d0ed2500416cc7e91761065e0cb82d519a9065e1678ce300ee1da43b580d719a6337c3998cb9132e1dbc40180ef0f0e0bc466682d916260a4c19e95cd19ba181c1ee856319ae331c1a28217032d06ae10b81aa85cb34e416a8d6685c31b7426042df8d4a347a16ccccd0d4a336216bc0d701ea33bc674831519d90b1606b8d531aaa34d43f88d3c8567035c175426994f258d2117c75b2585070668286c719f905f63b5876909da13320b9c4611a5a05f4045416986860b14a96415d8a12141466f4151800e1e243b5876d0f0e360467184f91aea13444fa85e300962b22082c7f70381035e06b817301aa04143c4875f0f021da43b682cf2b822f2c1f788d9045e1a2c30840d7820a1d6c0a880d706b50546082875b02a203ec16780d909e61b5a0a8c1050ebe1da43b682cf2b822f2c30887890f021a2c08282cf0eb643b2082c0430ed61da40a8810507ee35a20a8c00b0bf636543b7876b0ed2200c0a1c3591cc50416021876b0ed204142f9912f001635a417280c4820b1da4230801500861dac3c0810500160544652814317d105463b487810dba32bc5f881439f5604ae2fd808a820b1da4230876b0f0235a40828ca502562fa2082cd690ed2010c2308781020a32bc5f8812b9f560fec04541059ad20b943b48461002a0da43b587812106126c39b85130e1a1f02062cd8119c6001caf5914b0a0e35d2021c39907a1001e99284610cb6010c0b48c0102a21a040ae8a6d000e2f0c3b5812b0e0e04145c587b92c2a30944b980c4820b0544340812b02d230dc0a18a7d0209050e0ae93e714d904ae0a88681000e2f0c5678aeb159e0544340815d14da30dc09582db171504ae00381510d022b3c0b4863504d2046c095828d186e05745368c01264e00948d38a7d011a1514965849b028504ae0a88681000e2f0c3f4925b063a04ac5c5426985b20574536816918020efc3ab93e7280e)) (q (ReplayFast.packedGroup 6 0x17c1a380ef0aca20d42319097035635ba01ec769000201b43b5803c808313dc01593a501ae1e1c3c0874300021e243b587690eda1dbc0208359009601146b98d031aa6344c6938d710e6215940ab834700be082c10a8b48809700ac00080d71abe360c68d8d6b1a5e35f4077856504160b74acb8d48808b000406b80451a9e0b7417182c4808b1da43b584cd06b20d1c397804b01d6011468a86c300c608d4653404b800234ac6948d250aca120436182e305be211a022c05f0e5e0d1c00087890eda1dbc075820b00c635dc6828569042a030c0ab40418056035c6c38d191aba36046bd8d751a5a0d1c2b4805f01de20d41058104806b00ac9d280d70f0e1e043a180010f121dac3b4876d0ede001c0058d871a3235746c08d7b068e15a427c8d7513ea3fdc5528d2d071e05dc0eb40318bba0086018802b0eb600d472a904d0042001c01580d70f021e1c3a387890ed61da43b6800b242e361c6ae8d811aea155439882b0806b00ac06b800109ee14442878d711af635546be8d151af235dc087872f068e017c10c80ef039a14fc10a8cf28063137472a402b800200ac17180310002035c3c087870e961444287802b034a00d423087890ed61d6c3b4876d0ede1efc1ac8d5d1a76010441e81431cf20c6c2aa804519ed0106018800101ae1e043c3874b006a1dac3b4802b034a1d6c288850f0f7e0d646ae82dd1a8e0d0c6bd8d75090201042308d811a761db43b78eff09ee0cdc4588e79012a14e46bf4035800200c4287804b0eda061c01a8e548097000401582dd006211843c4875b0f021da43c3838f0a1e14443df81c1002900c601583fb0096001c230802b0002035c3c4876b0f021da43b687870ede0b8c86288d1067a3bfc018836f19f633fc18d82dd00aa0e3c0aa8a0880971184015800101ae1da43b687870ede03dc0cf82e30326020c862801d00960cf402a883d20420b5a02ac78701ae0cf43c4876b0f021da41c78cfb19fe340c00286a506362bc201ec359030a133201ac02b00021d7c3c99114806300043b6876f0332055a015c00101ae1dac3b68d4f005613dc6b4850f0a2257b46b38d651ac603bc3998565010220d441b9097104221043f685a30a6e14fc6f88cf1008a0c4c1bb837b068a40c2017c081000100ae6b480070056359427f8d668057001c0108d630a0a359a010c0010ed61db4ae7400988c2294a001c4610279000600080d72bd9000600183fb00120004056800700ea0084015802f0ed200c4399817280631dac3ad87691b024b0c1ac402f8056000c0048001015a001c03a80210ed61db43b7807b005e34ac6838d8122be055c92580bf020e24fc68b840102f605f2017c7890f021db43c3876f0e6634b41c78d472496041c42d8d188057000c00080ad00ea00843b6876f005635140188d0702ae00bc0ec81f71a7221ac67a4031806200ac3b5876906b23602018c021015a08bc003402f81ae57943b5876d0ede055c05f81d903ee0c4c01e8cf4805702b400380210eb64b0c03a80090e621ccc00180d70002579405680210f121e043b687870ede351c6c3802b0f86339c0398cf7006603141c7402b868601740158d850ace01c40d68d6f04320f6c68c402ba0f21e043c990591a9a0d8448a400981ae008417783f700ea00840568001005600bc1a1876907f6002401a8031006f11845f840358f121dac3c0876d0ede347c69680772b7a33e48af80bf0626015483995dd1a4d00c600384610ed2022c12185f3195d00be06b95e51a4200c4019802f033a33f2018c0730f861f2c83f882110c234fc1ed8e171a1d00be3b5876d0ede00bc0198037006200d467e8d4119d634c40ac815703e202fc13291108057035c01082eb000600843b5876d0056351c02b831300c202fc03b95bd19f901860d1800280af000c010802b1a8e035c00095e5015a068c3b6876f00ee56f467e815703b207dc675803d8062430c673402b81ae0004af280ad00ea0d0c015837702c6207a015c07500060a343b4876f0ee20004056802b00ee0fecade83c280571dac3b7831313c600ac3b48771051a1e243c0876d0f0e1d7401e92dd18e60fec0798a2502520e3a01ec7690ede1dc43b58cb9007a05a40198998807b1dac3b492211971000e06b802105dd000666a8001012e06746624001812e331402b800119b201d40108ccf0686018466f80ef015a1db43b7915f02ae076401e8ce1000633942b480b30a6e14e429f8cdd198655445b081f303ee184c66480ff020e082483a400381ba02b466f8021199e018403a83430002336402b8097198a1db43b78157007a33840ec8cdb0aca155c3c98cc319ae07dc0018cca81bb02b466f8021199e018403a83430002336402b8097198a1db43b78157007a177467040b399aa025c662805700ea0084667834319be03bc056876b0eda54fc2d08313108202fc4068b4d199900f60ec8567040e332c0fb8cc30a7e00f425e409780ae037423095bc80af01d402b8cde812b09cc030876d0ede02545948571023e072204ac769016e04a408e82128003337c03a800100af1ccc671400180ea01ec02b80b31986038c0108ccf0686337c077876b0eda0ddc40e87d1012e0a7400085370a76444455f8cdc8003035c3c380b3015a337c03a80ef00f6330c02b80e30042333c1a18377103a1f444118843012e) (q (ReplayFast.packedGroup 6 0x4aa400c8b5f0e422fa20a0c88b0282289c09c8be918a2522c2f6800682832bc40ec8be902822d7c1d087e9028e104c22b4157a2f631d20a8cbe902a2097c06e870b049e05640ab8ba882b310ec1a4888e82af2fa40a880dd0e16093c009801916be1e9465b8af1081a16dc1cd941b0852529a0a8c1510cae04e44398a2682a300945d4801916be1e943c5870b072a42fc08d84e90306289c0da8139158a16520a7c11b029e42fc5af4089997231440a881570a2a02220abc01916be215c24d91ab00b50546628800d03620544047815580222bc20a8c1e504764f120a3cbe902ea2a4c578801916be42fc08d81470f421e8c65c8ca51b9e08cc3c28150828f2bc46288be9085a10ac214840d13061e5c38681551972373c9ad81470b2e161c1084155850a32dc3ef8658828f0dc424f414395e200645af8cb90272289c33981431526191c0128ba9217e046c0a38be91b9e08cc0a8ccb915e22fa41b88673004a081404687df063d051e12b840706ea1bca0a1c01916be31d433981d9025e050c15693830f4a2ea4860800d0cce32dc3ef8068828731d400c8b5f025e078c0d490c1027b20b4006413998ea00648828b5e826f42fc5d44127a17e049a096c43b02d6236a075c70301d5049e00c8b5e823f047c2f682d0823f00645af91050bf6289a08ec7091ec6190c1d680a700e2000408cc4cb0c29044e2308c8081771fa485f828d017500ae95883650fea15d41a3802a821f004c0064001800209da078c00101e1041e00083aa820b00040fd40f780022bfa07ac001163d03ce000825081d7000498b40e38002219a06ec0012c29036e00080da81af0004a9840c5800207e2061c0010fa502fe00088de817b000448340b380020d72056c001158102a60008112812f00048c5409580022a82043c001254901ee000949280f3000459540778002400203ac0010f1901ce000876680e322c4012406d976203845bc8b4b156901ae00c829b0d720d9c38788a5196d018e31c800c80c300049e184fa80574ac4940802b041e065202fc4bb099e253a02ec20129920ce202bc6e5000d0036992800c803f1f440de400d88c201740438057001a324464e86eb003e311c25192eb1935015e00f8c47001a3244251828d00ae1c0c1c6833d011a151c2c7874b0f56322a02ecc9b001a324402b801f188e37dc0c4405780322d3c00f8c47001a32445728293077a1d5435584a3094e059c0034055894617fc003400d801a015c1238c9d00aa326a02bcc9b001a0aac3838057193a2ccc1c6828880af003402ad51b002a0aac383870f13620bcc19b83690e6e1b94043400d801a00645a78ae500aa2e641318c9d05b6326a02acb090019007e00f80551939007e00f805d010e015c64886eb003222945a74057803e1984006401f801a00645a78057003e441463140578bee021c6458055193a1664631800d0296324403e8b5b15ca2f6c92d935b104e19da02ac001287e0032017c591000d003601785f70019012e0af8006805f00bc230800d0bea02f2020c4a5000d00be0178086806b06fc0f1402f8096004401a8055005e32440208057024a2664572402f8082015c0928f6b000200bc01a8055001a01045ed823900ae0494025863d02ea017c62381e9011e2b94383912280bf18f427b84c90e0a3e444b591f5015253f42af824d218a1a240354057803200d45a7805586020032025c035003204dc0ba8041003207bc01a84611cc6318a020c035001a19cc542812d0ef100d62fa800d801a4e1c01a400d805e012c020803500ae1bfc2308a8500aa2e6400c8b4f005e091c572814704ce046c097812527a2318c03c94f1001a53b462383ff005a4f2c0d4900c80af118400c8b4f150a00bc01a872b1922051c817834500ae318c097930702b5015e00c8461150a00bc6488147169e00d402f8ae500ae099a02fca85205e10a43d08285010e161400a8d8d188d01760088ae480af04942f88078801b003437f84c914bd015600c81370fd21184542805519220a4c5728087002238ac631405584c600d2022c64b119900d601a812708c2327201ac045005e00d4025c46117b500d60178035003201145b88a5516160e847ab85ef04590116022804b010e0154a0f8a8480ab0114025879f0bfa3eac4d0404b9cfe021a022c03500960114508404b803211dc540812501f901162fe804188c2322a01ec421084a0e7c0d484d3077900d62308035024e327201ac461006a4c94645403588c200d40438599147a383c1fe8a84806b00bc9928bda806300047f0402f8f5211846cb802f193a17240178c9d173200c48258c9080632b9400c89c5169d00be04385e711521c3400592f92566322a015c0ef048219f2010c74f0d321a6c26786d480171b943778014800300ac06b87810f0e1d0c010800b000200c4171802e806300ac000850f274a063c3c4876b0f021da43b687871ad20d640c38876805f0004287851109ee00ac018802f1b0d00c601580010a1e4e94288818f01ae1dac3b4876d06b20b740c38269023233ec8838d02805f00046bd8d751a760b743f88d4680170084015800100da1dac3b4818f218a17849d2800b1af635a41718150804300c401a85f3006200ac9d280010042035c3c387810e8600d40178511008208cc07b822304da00f46c38d191aba36046bd8d751ad2) (ReplayFast.packedGroup 6 0x6c481e8e671279038e23080e3025604e45d7412b88c2028459d8bee81c7118400a80a117de002c16380e305422eba07ac6e1000d038e00c87e9022102a6230800b002a004416340a188c20064088812b08920eb421181a900162a640548cad047a02844148c7e8143004423080a11982002c54c80a9195a4fe457b40a1801604ac22495211f6a019c08384491f6a019c14287a1075a108c12380e30e92028407a81d0815306bc09540598892240416087a300260eb4211888700b23f640548914825711845d7814108c22ebc00c811100162a6409684610256050c0088af6828711840058a9927f2098c660412b88c200640888baf074200540958a9f15ed04ae2308baf0256050665681398bd604de23080190222002c54c812da26e31fa095c453001619cc00882be8017118400c811102722ebc1d0888b17de04ac0058015153e0abc57b412b88c204ac57b888b17de00640888139175e0e841de829300160052095c4611982222c5f780190222004463f800b220a0054095812c8017002c00681390281002e23080190222004c9f3863b195a2ebc09b83a10852050c57b826319820dc41de90bf051a046ca3d8dcf011608cc0a3866b02921e5ca0c878303fe07141ab8007001650ea0a4c46107f633043868a4526b609542c982f518b1051e3cc879d234a1e0c3868357269e520c0058006828701f445581492b1d050630981430c361184309814300fa31641898baf028204dc2158cad0d46006408883a11982164c1de90bf007e046c0228147225642f20a3c1a9040607fc04682332382185ca99414388c22ebc0a08137085232b400c811107422bdc1318cc106e20ef485f828d023651ec6e7808b04660fec0a187830f0a07fc11294e682870fec3cb82870e39050623087a30c7e0fd457b873f198104e62308449003204448b98025002231fc88285ad011504de2068019022204dc230801902222e943f48af704c60a4c00a413788c22ebc660925b08b22bdc11987b90f161bca096c14b000d049e38284b90c45047e333800c8233469400640f18b660032075c3ad00e5005e4038016803f007c049402b8b26261c015405b80b6003203ac6430e1201d444c8305116212dc08c40e794160fec1ce89f081cb04fc47e40d78c8e070c48b409d8a2a0266315800c81133644006406586da54aa030c19b1031017602f8098806b12840034015802a022c00c8b5f00c22a4c092805d17d208e401a8061002a022c00c8b5f1526049409b406180c22ea45848015011600645af910502b5018603085eb028d018600a808b194a00645af805d17d20184006929d18ea17b4003824308b239f4a48842904de32e200ac5f10bee017400c8b5f18ea005454982ad025e20a485f81a9280e2ea200acc75002a3144030800d224e047c00340458f161e145de87b8802b17dc02e8ca5002a0184156806500c22a4c02e8be9008a32e49cb837102a9011602e8be90cf2011422c406598ea017403082ad152618e400c8b5f046239da00ac5ad001a017400c8b5f1752005454982ad1e4217c463a40159752329400c8b5f196e17c405d8af102861e843808181293a0a9400a405d81ae1e940448a930c8e01d402e80e500ca097c8bf84410cc6096a032c0e500ca035c3d280891526191c3ef80751752027400c8b5f194a050c85e814f035240b49aa408981ca2ea40738ca50bd60222073c0d700ca027465c81430bda001c4a593c481af03945d4806515e2027465c845300322d7c6288cb702a22a4c04780d723824cbc28a83c903524a2206bc06501ae17dc65240e5a706019603280c782d61eca032c065194a0564549821f018d022600c80e716bd019600c8b5f17520e8404e80e500c203c4549808900c903965d480e5152600645af801101cf44dc63a40e5801a027465c8ba900322d7c3d2808718a2164c65b8ad7079200542a1808d0022187c63a8157253a51bc3258a27035201a45248261252e0bcc94940d7818e2a4c2298150818f00640458b5f024a031c00c8b5f270604da063c08b00322d7c09287a5024e04b45d4409d996e114cae883950192031c0da85c91752035c04e8151056a41dc17f40d780322d7c54981b5001a0e541d081b125c219749978af10022035c3818c750c920584146823e819f06d40064035806a1162032cf5718e90186030851f00ba2fa400c8b5f0c764f9c3338e77293601945d481a9028215b43f490bd08520a3417991cb0f3a55ac2bd8bb480c301745f4801916be18ec9f3866700ca2ea42b684291f6a32e403080bb0285018600885f115e22d2c045405d803218ec0ac80cf01ca329402e80610be2050a072c7010f5a01d2067c05d194a0504072405d819e006402e40cf8c7602fa02ec63b16be314409c85b900ba2ea40e391e9243a039c067405d84ae056465280eb197218ec1c4840708ea408c214893d00ba06a404687dd0c6104e62dc808b16be004463a8129027204da075c7ad01d504e631d81c723d2487443c90e703761fca030c06101cb00945d440618116329409c85b315e218ec5af840d074205042f6895b196e49fc21483f712be018406d80e50a3e09c2072c0e508ea413c54184da82b7004463a415988a62fa40dc8be900322bc45af8cb7190e0b4c5d4414798ea19cc032814717d20034970864b04be19044c4414788a6)))) (q (q (ReplayFast.packedGroup 6 0x1e44212842306061d941cf876301b2076c04d956d04060eec060400d8396071c10a8119001a1d8424a8046838301f4123870702ba546c15580f928a20bcc0e0833716020da402b8736808f1c1c02382a31c2a1af210ac1c70396079a109c439045211ec1928424841740f40fc81e8840f42fc09541f9820a023c095402f8ee200bc0b0418182c204940ab4179802a07ac0c09349005e081a003c17903f2001c6e141799b7e07cc79b41338d221aac97581eb032d04062f784c314ce032c17180c909924d3c394914905ba03e412585eb060d00ce7578dfd1da600cc080817902661f8c3e490630f763ccc7c58faf1fe9001600283c3010908260db8098840f4b3404540f581f203d400a418182c222940b140cf807202840048771019e496a09ec60b005d033e06784291c0504463d1870d18fa1e6a067c0cf00121672067c477011600e49fc80a0817f150c01dc5ed038900e6045803902c2044405f8013029206c4a37803a817f022c0048771017e052c01c8161021e4fd423b40bf819e004c0a4808b036200e40b080110eea051a01cc0130292022c38480390f4a02fc7b18063028e06c44344039816600e40c0813c837b06d408f800c8303052c23b80090ee2004c0a4808b2c5606c400881890bf60fec0f68ef4807314dc0098181007211dc08782c103a506063d280bf00c658cc0e984430f3100e6009814900121dc404581a9062606040a58e75047a46f401c81bd272e019421683732136163433e400789fe001a100c58b000d07ee27e800683f3140400341f78a0e001a0f9c50b000d07c6281800683df127400341ed8b32001a0f5c6eb000d074e30981d283ab184c0ea400d8c5a00320f3c62f0019076e318800c83af18cc00641d18cda00320e7c6650019073632a800c838f071c00641cb8c7600320dbc637001906d62dc800c8367002448a41a78c8608820b6c5b5036d02f64c380b68027004c0b68639017a199c20f895f1cee4c6c29481b482db003400881470b4e004c059847700121dc40d3816d0b32001c2e385fb031105b60458013016611dc00487711c1e052c36891090e1a192c0b641a78022051c0099177001901462fd80b6802700240288015002611dc0d3801102c2002c00687710b260644a3241a783661c34368814b0012004c23b8161034e1dc20e4d3f5011506ce0058051002a417c004877102c2004c23b800b0a360034063814b034f4fd49f3808a802705840058013001a146c0288107965a0052028c1af0e0e0584004877100161c3c00881470556069c23b85932c5a003496594510a2a0bcc1298a57067601440468106834f00243b8800b00d31c3c009962d001900ee0088146803f01a438688a900d21dc400587130e220c4c0cc814908ee14dc0c0814b06e20c7418f803b24b64fe46e7842d048a007a034c3130332002c3b8814900d2052c55c80150e0a069a034c4770f4a2ae400a89b101f201a4896864b2092001a0d3c3710df21a3459a41178b26058201ec3b7030608f4817845f08520da401e82f30016514407c951b002a1fbc55c4107a18e3c9c00a406782be056c0ab90eb00cd03ce3bb8014818b0fe405b4067a3da10a407440438946001a004d3870f420024131801500ce010c06288b901e5031600580c5001a06cc07c8043274658b2079c01902c604ac4e28160818b199c06287010f161e847da884f034e4b8c07940c594ea1e843a580c50cda2b62062c7a114ea1d2c2288fb480130024033c7a10579002600480250f421124865879700ce041a004c52d00160fd400a85f3168e001c00480f90dc24a8a059c709018900260058019002644bc006870d001202cc20280c382c20a4c0b14009800e2d1c07c86e1002600342f5865d22e61a8c38180c30892031408b89eb001213443ed41c58b1e001a0e0c3b5130106fe3ea822d205e006a074c0e908b2057a0dec459029506ee0b3910502c106e60e2800c836b072c3848a05176a09f20d7d51b01f106b61fd80b6802b118400a406d88c201b2035c46100d506ae230828a834b118414a418b88c2062a0d1c46105b50686230829e82cb11840b2408588c202120cfc46110dd067623089e481d31184074419b88c220f2055c4610155034623080d083331184a51419788c22c4a0cac4611559064e2308f7483231184af3417f88c205fa0c7c4611c1506262308efe830f11840d0418388c259120c0c46111c905f623088a282f71184460417788c225d20b9c46116f105a62308be082cf1184621416388c22b4a0b0c461166d057e2308bc882bb118462d415b88c2312a0acc4611275055e2308a7282ab1184545415188c22a6a0a7c461146d052e2308b1482931184581414788c22d120a1c46115c105062308af882731184576413788c22af2096c461195d04ae2308b90820b118455a40e388c22ec2054c4611725029623088f48147118452840a188c22aba045c461148d006e2308a7e801711840508bef01c6022c5d7801b08c202845f7808b175e10ec3d282870152028c005951b0209002e23080a117de022c5d7800b0149022e230812b011617c409b412b88c20064088800b01c632b40508bef15320ba406740e38bd611840508bef026e2cec5d740a988c202845f787a500162a6400c8111002a038c1498af7071202a410f80130256022c0068baf024a) (q (ReplayFast.packedGroup 6 0x8409d802b016217c403785eb015609ac002810b021205c408d85ed003216c42e9802f03b600ec2ee806b00120c1a035cf3d1e72185c770403b815609ac0b88fcd0c9600ec1838f2f090a067201dc0b715ba0a340f083c3000e052c4c38476805f16c40908e1c8057008409d806f000a04242f6870514be139400287050c8600a4a7e8fcd0af214d407d40218be2001400c81530cc217c4002801902a600442d8802b004203aa015c00504c6046c2f580110be202dc00c811700da052c23b94330ee1001600c85ef0056190c0db86450c7a00442d88015000a0ebc03b888b011e0e7400e80b113fe025413581a90362077c03c817a800b00ac3218011002a1914017828d21de15ac2f685f1016e191400886430c7a023c002818100d60682017c02b0c8600443228015036e18f401781a9011e00ec2f88095816e02ac0f281e3024a021203dc1b70c8a16c4b1981d52336074c2f48029022a035411385ed07de0b3c27a403b8f0a00ec04a81d523362dbc03d409587f248a41c18103061500ee21a843d03a500be015864300220054322802f0b364b142f880b70bda0044321863d011e00ec09c816300d7071492a403b811e19142f880b70c8618f404a803b00d502560b08181133101ae31e806b017e11dc11d8f08811f191400886430116023c0a7402f8056190c3228015012a00bc045808f82ae0a4c035402f805618f432286430022025400a802f018600ee149808f08ee02fc01d8546812b00440508095217e501c0824095802217c40cf402f8056190c0088645002a06dc31e802f0142058c035c0bf242100be017806b075a108c9b2842708520bcc9b180e880d7052407081f91ca206b411d8125041500be0d88e370fd20212015c5ef0bd600bc445802b01fa17c407980110b6200242f680b7002a046c0058691012a03e407a806b0df201b40cc4095859e05344e1809502da1bc4066406da17e01b2017c01101e60054015811b111604440508009005d04464cc8110822f081c0b040fd82f203cc015811b002217c42f581a50bda02dc00a85b1022e03f43bb823b08ed05ee0d5810481fb03f40c281f724a905e6008802b01e600242f585ed002a16c408b87770ee2007c0bc411782360284088d0bf020903ce2f5809b0b6203ac015811b001217b42f887cd01360ee400580b7002200540558133030a07dc072c67d022e04e2060c1b914b100ae2f78009005502fe2f68042805702fc2f58011002a16c42f685f10bae00640f580b709360394050817b027207b407980c1020a1fa401580c312b61f5c4a7883100e503ce05b9255029d03962d885d7093617b42f58015017e07ac00c801101ca11dc0f680f3106203aa079c015029204440b085470fea0c6c35640e58b6203ca05fc011002a16c40a080e50bd604b400881410c8a06dc321815102ba023c05f851b001503ee0db81bc81cb006407d40558222058435187710142070407c880301ca202c841847700aa051a0e0c11102c21dc40508371038211dc3fa81eb001652fc146947b038f1e9c05b41c1821e4a7c00541118142103400f811125f2052a088c0a1081a007c32e840d003e1dc4088960f001506ce050840d0a92007a0c6c16b028e14dc004811f0ee2036406781192772005458080a124b622249ad416b828e00d42e240d78392052a03ac019008a044c06880190ee201140a8815d0f0a1e2c77190bf0936129c071801525a60efc1cf89b3089206ca023c0a3025e02a2022c0d70c82191400c87850012011c0b58147045a1f54089818d177a011403a416b839605ac06b92490015011e0e586410c8a1e2c023816b01ae038442480a881b3036423b418d8faa164c08940d78c82191400c878b008e191c0b0812b02be056c0dd80b70012057406b80450bf60c1a06bc64703961904322801902c21e2c023812b001205740b390bf02620e840ad816b02c6035c00a81a305524d2a0b5c64b0f16011c3238785003200243cc842902d60584095815f02ba496c3dc816282d71e1432586450f3210a400c80090396191c0b5818d0bf602dc05e9031045902f605b800900324a740a580d90179063600c8645039606340b2878b008e191405481470f7208b20c6c165001d05ae320878b008e05a40708477025a496c3dc813882cb00d49a5411d80160c1c7c38fcb0a360592010c7630041045e0b48dcf025900be2d8802e81f71ddc3b840e586e20b843fa40d9822e1dc206bc16101860ef2017c5ed0eee1dc40a5802f06e207ac39d40c1801a009400c80a10bee17ac0cd80ad9cc6050a04dc00d161101d692d8142804b003401240718b4e003a023c00d01ba0092007c18b0285003600594070352071ca0082f3001a011c38690e90c96004403a400da8020c1418182f3280e070c1d68449001a1c240538647016601c408e89ed000202b4007828280eb40cca338166801f003400a800b003201d400795b30f39003e043809b04ca003c0e180e501ad026e07d82c2808f003400a8ab900150036383800d008e0aaca0090e905e6026c9a780f881371c344d8800a808f3c9c02381af048e192c005809b0a364b2c92481128137002c123807d02ba1c3c0e04047808e1c1c06e9185099e12ec3c883a90319011e3d2843b054e05ac143837f06a6084c10e400d8032004c03e81c7039623ec00681cf03a2) (ReplayFast.packedGroup 6 0x3400e8003005608b471f80508057003400e83a100060064009802f0056006c1df87e9272e062414683690d2900be08f80450026005c2c9800d003a0e8401583bf023600bc0d481e70a2a502c8e0402f801a004c00e87e9051a005c49e90bd08522ef4179879d0e1a4d6c39c814306d255aa015c01d220a008e05b85fb0005007600c801d03220054009867300fe000a00ec0130ce6006400480d902c2005c42b8515003a5194005401d802619cc00c802f008a052c0b0811f031a169404c40038032004c00b800302c200bc0a3816b008a059401a85a5023e027442b4003802e002c00e8015000607ac975401d801a004c339801700120c1c005801d00460e841df811b045a4a049fa82330036011401581430e0e07fc10287b90352023422a90bd16824702015c3130345008e0b2803525024ac42e58ee310ae151c2e2820f01be192c09885150a2e194c2d2884503ae1f440d4932f012100761d0815f02ce0efc011801d0056015c07c951b0346058a015cfd521ea06bc0b1401d802a000c0f58936802f00640048771002e00740898075220a02dc08f81b511aa026200ec0130ce6002400e864b0bda0c1c33b401d802e00640048771001a0e841df811b00b603c404482090352508c49e857b2279005e009800902ba001408981650bf602f2009c00d0012006400b8771025a001408985f7002642fa00bc02b1b2e00ac0058017021e007400a8b8f02be00fc022800d0032058401f87e9217e0a5c147811b00ca010c00681590032058408782b701f20b843879083259643d439b84830a3a03bc2e792a91279010e12e9648807f00640b0803f001900763d1800d003218fc00e8161007f42fc0028022803b002c03481ae802f0064006802b0626002c23b815b02ee42fc3f4803f051a007402180150e0e4d3c07c945100ae005c9654043803a006423b800d0fd20a34004818f05c217b43ea8e3f038d007600c8477001a1fa485f803f0056002c004801d25d600140bf401d851a05dc0ad8313002a1c1c9a780f90e1e5144965801d002f0bec28c8b01053203fc00b402b8016003400c888b005611dc0ad81690272010c1b882f7002a29ac0d18154805700340058049009a058c85f80050236043c28d801900e2066c0ca8fdb04b206a40fe808d00550136024810f0f46002c00682f7217a529c21494991fca1bec0ac815f0a3a10ac8e98dcf052241a2024c0190296043c00581610a360034206819901421e8c37d92b924b5010e23b89c5027100ce004801900aa052a00ec30700ae1cd2006c00d00420072017c00900321dc406b8160805704f42a1401d911600340958009005e038c08280e10b2600740b9925b06e24d6c214947b0e1a02dc0198165005500ee1cf937e80671814038800b20221e72017c00d020a002407192f9004f1cfc0b9401d825600340828009021e038c0708593111605cc92d935b085200ca006c00d0256365c004800b005e03840718593003a03e4a28870f21ea0bcc39c82e106d200541558f2709be0cd200ec009001605cc01780e101c6164ca8d801500762ef43c1801d094e00aa00ec6910a8e1aac046828d067a138c1b4801d004e0b2404f87388077002ca8d80150d22164c81880b70076151c97586ab011a07ac146808120761ba201dc4a700861814054402f8012038c087851b259603e4a8d8106802704a405b400d818e0014006801900160024017940105e6004c068818928a2102407c4013a8020bcc224801900262da4019c70d023e1e72017c01900260034005802f282e146c0118066805f00340048058805700140544029a7ee03e2010cb09003e0edc0028021031616b40c48e628047059c09781568043001400f81950159007e00c8021003e022c011847704760312011d2f9003d008600f8b3b2212219423b401f800a052c067864b028e022c05083ad003e1dc49fc837124b6373c23b8429039a40cc0d481dd021a109200fc08b003e008411e85f708ed008622c842912f9007e00280cf0c96051c04580b7031208e4a4881e908ee02340428023015e0732008c14103da04e2003c0090526007a002c5ef1116001400880070bd617c4010804d029a17b401581a7005100ae05594ed01c900860038005099e16c42eb878b0042012435f4029a9da0c1a010c005000e133c2d885f10bd65674055826b1bf617b405b801900563cbc6e080b903f617847994007800a00442d885c30bda17c401085eb1bf6001c0ec8263008a5674183805f00523ebca1892370d9e4a3c0b88a590386452400580db0e5218a40dc811d006607c44c84029800a00846fd85eb0bda001c13183070be216c4ace8045016e00a40178abb02e21b3a017c5b101a65672014c0050be200842f580070b62567402f8dfb0bda098c18380b71e4a1b3c03981710d5e040405c4007800a00642f685f1004217ac6fd826b015600a437f800729e2013a015c0ab04d602dc0158d9903e63a62015c181038a0682014c0b7060e3a5c0c081a12502061a003c011000a00846fd80b10be217ac055826b0bda0064013802902e203dc34b802b00ba1744017800715aa020c06480cb00120c1c3948e97161e061a003c00b016e2adc4f380b9060e001c0f985cd213a36644d28db90632067a015c0050042296408a81710b62175c3c5807b0d7e112485840218022))) (q (ReplayFast.packedGroup 5 0xda43f7803d0df202a400982f3081e134a003c5f7000d005e00390bf002e02a2007c00b003a16943ab85a70b5216ac1df800300c60004097813102fa0ef4007811f081a008404c83130a2a1bf437b834d0045007600385c70b5a0072011c27500c20bf200ec001025e048c0988007001a004c00780a300ca17dc0aa817d02de05d41fd85fb01ce07b42e288b50cfa19dc0f782370c9a086c0fa82751d8d005e22483ad001610242ae80f8801b003400c814b0b5a001a006c0190002052c0c190bf02e50006001809b003a076400c8001029205cc003800d002e2e0c21483fb2c3a01f400a80f905c222bc14682ba802f00640a4800702ea02a40828371014a052429b925b1b9e083400b828d03564d3c38d80f900ae1c547ea80ed03da08041084017841a0f0c18e832302620d2c06f8093086620943e7400d82e6052438487050016041400a81ab24b6288c21480f900760ef2000c0190012000438487050016004400a8007138a050c2fd80168003006400e8045001200340a581470022029c06e8477000202dca3d949122ee0da43258119016a22c402989048003029c011828d120a22645d9836905e604d409f845708be10a41198265035210641cf800121f20a04016402380fa005445780f900460fec51940238096051a008c019006606cc00a400d8fd2002405d8007003a011406e8023004a17ec09c80110cee003439c864b1112115a012d0bf0236373c11981ff03524cbc005402381ba02ec146801d008a04dc0b48293002a1c6c9a781ed01f219f402b82330456051200ec0090032000c3b8809b01c602ec00480190ee21fa400480190ee2001c0898003051a065c00a90bf0236049c7b9894f2b3e126c9a580c1073a105200bc0410265004e3f480470785003e00385f700060024031811f036a06f404c919b0bf617a490b800f01c6028c070817303da383a007c11f0006018c0da80990a2a06f40d4800b127a10a43ce870d012e417c08a827f0029001e00392f9000e1e8c001800f00620082007c019001e062400380b7002638fc051845d02e5004e85f80a8801f001c3d180b70006021c97c800f00061e8c0438b09001238fc07180270209001e05b9105016e00643ea818b0286001c0c4801b217e02a4a048726800f000c03e80150006006401280a9217e1fa408d828d000e0ae40a1400391160014001400d8cfa08cc22a86f28007000c00c81bb0045000e014800d081a004c00e87e9051a00ac00b85930006062c0a1800b28ca146c24d91c12596023407c8aef09da4de400a4029801a004c00e87e9051a00ac00b85930016519428d849b094e4b2c01480148057) (q (ReplayFast.packedGroup 2 0x1aa4000c009000e167400580010012001c0a88037032642fc0718003016604b4a048e748017002400080070b3a064c85f802101c5001e00080090032000c00380390022007c0a440078006002c0038691002a1c1434980f90eaa4d0a003c00100160034007801b002e001c3ea81bf047a4fe4214845f0286) (ReplayFast.packedGroup 0 0x60ff40004003a0320006002800107ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35749 : (runProg 6 (evenMask 217) (s35749,get4 s35749 0) p35749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h84 h91 h94 h104 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35749 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z702 u94 94),Z4856,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1432,Z5661,Z1432,Z1432⟩,⟨(R u108 Z2280 108),(R Z6867 u116 116),(R u108 Z2280 108),(R u108 Z2280 108)⟩⟩,⟨⟨(R u84 Z187 84),Z4019,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u65 Z849 65),Z5029,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z5786,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2484,Z7038,Z2484,Z2484⟩⟩,⟨⟨(R u1 Z389 1),Z4438,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1049,Z5335,Z1049,Z1049⟩,⟨Z1825,(R Z6130 u28 28),Z1825,Z1825⟩,⟨(R u126 Z2812 126),(R Z7381 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4683,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z1212,Z5525,Z1212,Z1212⟩,⟨(R u71 Z2023 71),(R (R Z6682 u104 104) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3200 126),(R Z7673 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3550,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z739 71),Z4889,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5689 u117 117),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2325,(R Z6891 u28 28),Z2325,Z2325⟩⟩,⟨⟨Z290,Z4103,Z290,Z290⟩,⟨(R u84 Z894 84),Z5198,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1723,(R Z5839 u117 117),Z1723,Z1723⟩,⟨(R Z2556 u117 117),Z7107,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z446,Z4494,Z446,Z446⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5358,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1893,Z6298,Z1893,Z1893⟩,⟨(R u127 Z2859 127),Z7443,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u108 Z590 108),Z4743,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u57 Z1242 57),Z5569,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2053,(R Z6743 u104 104),Z2053,Z2053⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R Z7754 u28 28) u104 104),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z776,Z4947,Z776,Z776⟩,⟨(R u127 Z1588 127),Z5714,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2390 126),Z6926,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4245,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z940 u20 20),Z5248,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1751,(R Z5869 u117 117),Z1751,Z1751⟩,⟨Z2613,(R Z7197 u104 104),Z2613,Z2613⟩⟩,⟨⟨Z478,Z4565,Z478,Z478⟩,⟨(R u7 Z1132 7),(R Z5378 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6418,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7482 u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z629,Z4794,Z629,Z629⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5595,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u121 Z2128 121),(R Z6788 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3328,(R Z7824 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z801,Z4994,Z801,Z801⟩,⟨Z1637,Z5765,Z1637,Z1637⟩,⟨(R u127 Z2435 127),(R Z6980 u116 116),(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4299 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1008 84),Z5275,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1788,Z6018,Z1788,Z1788⟩,⟨Z2669,(R Z7302 u104 104),Z2669,Z2669⟩⟩,⟨⟨(R Z514 u27 27),Z4638,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u71 Z1171 71),(R Z5408 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,(R Z6534 u28 28),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R (R Z7592 u28 28) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z663,Z4830,Z663,Z663⟩,⟨(R u91 Z1379 91),Z5636,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6837 u116 116),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3498,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z707 7),Z4863,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1438 84),Z5667,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2285 108),(R Z6875 u104 104),(R u108 Z2285 108),(R u108 Z2285 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4038,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z856 65),Z5037,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),Z5820,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2499 108),Z7054,(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u65 Z418 65),Z4450,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1070 u69 69),Z5342,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1834,(R Z6162 u116 116),Z1834,Z1834⟩,⟨(R u126 Z2818 126),Z7403,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u108 Z576 108),Z4698,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u84 Z1219 84),Z5529,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2035,Z6713,Z2035,Z2035⟩,⟨(R u126 Z3205 126),Z7698,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z746 71),(R Z4894 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1553,(R Z5694 u117 117),Z1553,Z1553⟩,⟨Z2339,Z6895,Z2339,Z2339⟩⟩,⟨⟨(R Z294 u69 69),Z4191,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z902 84),Z5203,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1730,Z5845,Z1730,Z1730⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7132 u28 28) u104 104),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z456,Z4503,Z456,Z456⟩,⟨Z1108,Z5363,Z1108,Z1108⟩,⟨Z1902,Z6322,Z1902,Z1902⟩,⟨(R Z2874 u117 117),(R (R Z7451 u28 28) u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z599,Z4748,Z599,Z599⟩,⟨(R u121 Z1270 121),Z5575,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2091 57),Z6757,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3303 126),(R (R Z7768 u28 28) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z780,Z4967,Z780,Z780⟩,⟨(R u127 (R u91 Z1592 91) 127),Z5733,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨Z2396,(R Z6936 u28 28),Z2396,Z2396⟩⟩,⟨⟨(R u71 Z321 71),Z4266,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z947 84),Z5253,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1755,Z5966,Z1755,Z1755⟩,⟨Z2632,(R (R Z7252 u28 28) u104 104),Z2632,Z2632⟩⟩,⟨⟨Z482,(R Z4575 u117 117),Z482,Z482⟩,⟨(R u7 Z1141 7),Z5392,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1955,Z6446,Z1955,Z1955⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7507 u104 104),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z637,Z4813,Z637,Z637⟩,⟨(R Z1336 u94 94),Z5606,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6800,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3355,Z7831,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3935,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z806,(R Z4998 u117 117),Z806,Z806⟩,⟨Z1641,(R Z5770 u117 117),Z1641,Z1641⟩,⟨(R u107 Z2440 107),(R Z6993 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u7 Z341 7),Z4371,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5293,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1794,Z6046,Z1794,Z1794⟩,⟨Z2677,Z7335,Z2677,Z2677⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4643,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1182,(R Z5413 u117 117),Z1182,Z1182⟩,⟨(R u7 Z1987 7),(R (R Z6562 u28 28) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7613 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4836,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5641,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R (R u107 Z2241 107) u123 123),(R (R Z6843 u28 28) u104 104),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z716 7),Z4876,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1464,Z5680,Z1464,Z1464⟩,⟨(R u108 Z2294 108),(R Z6883 u116 116),(R u108 Z2294 108),(R u108 Z2294 108)⟩⟩,⟨⟨Z268,Z4059,Z268,Z268⟩,⟨Z881,Z5044,Z881,Z881⟩,⟨(R u65 Z1700 65),Z5826,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),Z7069,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4463,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5348 u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u108 Z1859 108),Z6190,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2828,Z7415,Z2828,Z2828⟩⟩,⟨⟨(R u108 Z582 108),(R Z4710 u117 117),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1223,Z5540,Z1223,Z1223⟩,⟨Z2042,Z6724,Z2042,Z2042⟩,⟨(R u127 Z3247 127),(R Z7741 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z754,Z4901,Z754,Z754⟩,⟨(R (R Z1578 u27 27) u63 63),Z5699,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R Z2346 u125 125),Z6900,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R Z298 u69 69),Z4211,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z906 84),Z5223,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1739,Z5854,Z1739,Z1739⟩,⟨Z2593,(R Z7156 u116 116),Z2593,Z2593⟩⟩,⟨⟨Z460,Z4531,Z460,Z460⟩,⟨Z1118,Z5368,Z1118,Z1118⟩,⟨(R (R Z1921 u69 69) u117 117),Z6350,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2888,(R Z7466 u116 116),Z2888,Z2888⟩⟩,⟨⟨Z609,Z4776,Z609,Z609⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5584,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6769 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3317,(R Z7798 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z788,Z4977,Z788,Z788⟩,⟨(R u127 (R u91 Z1598 91) 127),Z5741,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨(R Z2425 u63 63),(R Z6949 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4274,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z958 91),Z5258,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1759,Z5982,Z1759,Z1759⟩,⟨Z2658,(R Z7270 u116 116),Z2658,Z2658⟩⟩,⟨⟨Z486,Z4583,Z486,Z486⟩,⟨(R u7 Z1148 7),Z5397,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1968,Z6498,Z1968,Z1968⟩,⟨(R u57 Z2941 57),(R (R Z7529 u28 28) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z647 u69 69),Z4818,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1340 u94 94),Z5612,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u108 Z2173 108),(R Z6813 u104 104),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3373⟩⟩,⟨⟨⟨Z163,Z3974,Z163,Z163⟩,⟨Z811,Z5009,Z811,Z811⟩,⟨Z1651,(R Z5775 u117 117),Z1651,Z1651⟩,⟨(R u127 (R u107 Z2446 107) 127),Z7010,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4399,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5301,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u107 Z1805 107),(R Z6062 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2689 u20 20),(R Z7341 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4655,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1197,Z5513,Z1197,Z1197⟩,⟨(R u7 Z1995 7),Z6602,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R Z7633 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z683,Z4842,Z683,Z683⟩,⟨(R u91 Z1421 91),Z5650,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6851 u104 104),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z723 7),Z4883,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5684,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6887,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z284,Z4082,Z284,Z284⟩,⟨(R Z887 u20 20),(R Z5052 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1706,(R Z5832 u117 117),Z1706,Z1706⟩,⟨(R u121 Z2541 121),(R Z7080 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z436,Z4475,Z436,Z436⟩,⟨Z1082,Z5353,Z1082,Z1082⟩,⟨Z1877,(R Z6226 u116 116),Z1877,Z1877⟩,⟨(R Z2849 u63 63),(R Z7424 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z586,Z4722,Z586,Z586⟩,⟨(R u84 Z1227 84),Z5564,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2047,Z6733,Z2047,Z2047⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R (R Z7749 u28 28) u104 104),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z770,Z4940,Z770,Z770⟩,⟨Z1582,Z5705,Z1582,Z1582⟩,⟨(R u126 Z2382 126),Z6919,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4231,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z910,Z5237,Z910,Z910⟩,⟨Z1744,Z5860,Z1744,Z1744⟩,⟨(R Z2608 u116 116),(R Z7178 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z472,Z4543,Z472,Z472⟩,⟨(R Z1126 u94 94),Z5374,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1925,(R Z6382 u104 104),Z1925,Z1925⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7474 u104 104),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z621,Z4788,Z621,Z621⟩,⟨Z1296,Z5591,Z1296,Z1296⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6781,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3322,(R Z7809 u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z87,Z3824,Z87,Z87⟩,⟨Z797,Z4986,Z797,Z797⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5748 u117 117),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u127 Z2430 127),Z6974,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4286,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1001 84),Z5271,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1763,Z5998,Z1763,Z1763⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7284 u104 104),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨Z490,Z4630,Z490,Z490⟩,⟨(R u71 Z1163 71),Z5403,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1973 u104 104),(R Z6514 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7549,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z652,(R Z4822 u117 117),Z652,Z652⟩,⟨(R u91 Z1372 91),Z5629,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6823,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3384⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4002,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u65 Z840 65),Z5016,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1655 u94 94),Z5780,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z7020 u116 116),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z366 71),Z4422,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1038,Z5310,Z1038,Z1038⟩,⟨Z1819,Z6110,Z1819,Z1819⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7360 u28 28) u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z548,Z4667,Z548,Z548⟩,⟨(R Z1207 u20 20),Z5519,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2018 71),Z6642,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R Z7650 u28 28) u116 116),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z691,Z4847,Z691,Z691⟩,⟨(R u91 Z1426 91),Z5657,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6861 u116 116),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z703 u94 94),Z4857,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u84 Z1434 84),Z5664,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 Z2281 108),Z6868,(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨Z189,Z4022,Z189,Z189⟩,⟨(R u65 Z851 65),Z5033,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1666 1),Z5817,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2486 108),(R Z7043 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u1 Z392 1),Z4439,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1051,Z5338,Z1051,Z1051⟩,⟨Z1828,Z6138,Z1828,Z1828⟩,⟨(R u126 Z2813 126),Z7398,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4685,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u84 Z1213 84),Z5526,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2024 u104 104),(R Z6686 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3201 126),Z7675,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3551,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z740 71),(R Z4890 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5690,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2332,Z6892,Z2332,Z2332⟩⟩,⟨⟨Z291,Z4113,Z291,Z291⟩,⟨Z897,Z5200,Z897,Z897⟩,⟨Z1724,Z5840,Z1724,Z1724⟩,⟨Z2560,Z7112,Z2560,Z2560⟩⟩,⟨⟨Z450,(R Z4499 u117 117),Z450,Z450⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5359 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1894,Z6306,Z1894,Z1894⟩,⟨(R u127 Z2860 127),(R Z7446 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u108 Z591 108),Z4745,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u57 Z1245 57),Z5570,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2055,(R Z6746 u116 116),Z2055,Z2055⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7757 u28 28) u116 116),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z777,(R Z4948 u117 117),Z777,Z777⟩,⟨(R u127 Z1589 127),Z5715,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2391 126),(R Z6927 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4247,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z941 u20 20) u27 27),Z5250,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1752,Z5954,Z1752,Z1752⟩,⟨Z2619,(R Z7200 u116 116),Z2619,Z2619⟩⟩,⟨⟨Z479,Z4567,Z479,Z479⟩,⟨(R u7 Z1135 7),Z5379,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6422,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R Z2926 u116 116),(R Z7488 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z631,(R Z4795 u117 117),Z631,Z631⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5596,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2136,(R Z6791 u116 116),Z2136,Z2136⟩,⟨Z3351,(R (R Z7825 u104 104) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3895,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z802,Z4995,Z802,Z802⟩,⟨Z1638,Z5766,Z1638,Z1638⟩,⟨(R u127 Z2437 127),Z6981,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4303,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1010 84),Z5287,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1790 u43 43),(R Z6022 u116 116),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2671,Z7308,Z2671,Z2671⟩⟩,⟨⟨(R Z515 u43 43),Z4639,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u71 Z1172 71),Z5409,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1981 7),(R Z6538 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4832,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1381 91),Z5638,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u107 Z2226 107),(R Z6840 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z710 7),(R Z4864 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1440 84),(R Z5668 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u108 Z2286 108),(R (R Z6876 u104 104) u116 116),(R u108 Z2286 108),(R u108 Z2286 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4042,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z859,Z5040,Z859,Z859⟩,⟨(R u65 Z1694 65),Z5821,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2504 u104 104),(R Z7058 u28 28),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u65 Z421 65),Z4451,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5344,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1837,Z6166,Z1837,Z1837⟩,⟨(R Z2821 u117 117),Z7404,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z578,Z4699,Z578,Z578⟩,⟨(R u84 Z1220 84),Z5530,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2036,Z6716,Z2036,Z2036⟩,⟨(R u126 Z3207 126),(R Z7713 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z748 71),Z4895,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1555,Z5695,Z1555,Z1555⟩,⟨(R Z2342 u125 125),(R Z6896 u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R Z295 u69 69),Z4203,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z903 84),(R Z5204 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1731,(R Z5847 u117 117),Z1731,Z1731⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7135 u28 28) u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z457,Z4505,Z457,Z457⟩,⟨Z1109,Z5365,Z1109,Z1109⟩,⟨Z1908,(R Z6330 u104 104),Z1908,Z1908⟩,⟨Z2878,Z7461,Z2878,Z2878⟩⟩,⟨⟨Z602,Z4749,Z602,Z602⟩,⟨(R u121 Z1271 121),Z5579,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2093 57),(R Z6759 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3304 126),Z7769,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3757,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z783,Z4968,Z783,Z783⟩,⟨(R u127 Z1594 127),Z5736,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2401,Z6940,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z322 71),Z4267,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5254 u117 117),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1756,Z5970,Z1756,Z1756⟩,⟨Z2651,(R Z7254 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z483,Z4577,Z483,Z483⟩,⟨(R u7 Z1143 7),(R Z5393 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1956,Z6450,Z1956,Z1956⟩,⟨(R (R Z2930 u104 104) u116 116),Z7509,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z641,Z4814,Z641,Z641⟩,⟨(R Z1337 u94 94),Z5609,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z6804 u116 116),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3357,(R (R Z7835 u104 104) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3947,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z807,Z4999,Z807,Z807⟩,⟨Z1642,Z5771,Z1642,Z1642⟩,⟨(R u127 Z2441 127),(R Z6995 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4379,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5295,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1797,Z6050,Z1797,Z1797⟩,⟨Z2678,Z7336,Z2678,Z2678⟩⟩,⟨⟨(R u91 Z522 91),Z4650,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1184,Z5415,Z1184,Z1184⟩,⟨(R u7 Z1990 7),(R Z6566 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7616 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z679,Z4838,Z679,Z679⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5643 u117 117),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6845 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3506,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z719 7),(R Z4879 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5681,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2295,Z6884,Z2295,Z2295⟩⟩,⟨⟨Z269,Z4067,Z269,Z269⟩,⟨Z882,Z5045,Z882,Z882⟩,⟨(R u65 Z1701 65),(R Z5828 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),(R Z7072 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4470,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1076,Z5349,Z1076,Z1076⟩,⟨(R (R Z1867 u104 104) u116 116),Z6202,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2829,Z7416,Z2829,Z2829⟩⟩,⟨⟨Z583,(R Z4711 u117 117),Z583,Z583⟩,⟨Z1224,Z5549,Z1224,Z1224⟩,⟨Z2044,Z6725,Z2044,Z2044⟩,⟨(R u127 Z3257 127),(R Z7742 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z758,Z4925,Z758,Z758⟩,⟨(R (R Z1579 u27 27) u63 63),Z5700,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R Z2347 u125 125),Z6902,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z4215,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z907,Z5228,Z907,Z907⟩,⟨Z1740,Z5855,Z1740,Z1740⟩,⟨Z2596,(R Z7158 u104 104),Z2596,Z2596⟩⟩,⟨⟨Z462,Z4535,Z462,Z462⟩,⟨Z1121,(R Z5369 u117 117),Z1121,Z1121⟩,⟨(R (R Z1922 u69 69) u117 117),Z6354,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2897,(R Z7469 u104 104),Z2897,Z2897⟩⟩,⟨⟨Z615,Z4777,Z615,Z615⟩,⟨(R u121 Z1279 121),Z5587,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),Z6772,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,Z7800,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z790,Z4979,Z790,Z790⟩,⟨Z1606,(R Z5743 u117 117),Z1606,Z1606⟩,⟨(R (R Z2427 u43 43) u63 63),Z6953,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩⟩,⟨⟨(R u71 Z330 71),Z4275,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z997 84),Z5266,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1760,Z5986,Z1760,Z1760⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7273 u104 104),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z487,Z4623,Z487,Z487⟩,⟨(R u7 Z1149 7),Z5398,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1969,Z6502,Z1969,Z1969⟩,⟨(R u57 Z2945 57),Z7539,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z649 u69 69),Z4819,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u91 Z1368 91),(R Z5613 u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u108 Z2175 108),(R Z6816 u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3375⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3986,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u1 Z814 1),Z5010,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1652,Z5776,Z1652,Z1652⟩,⟨Z2454,(R Z7011 u104 104),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z362 71),Z4403,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1023,Z5304,Z1023,Z1023⟩,⟨(R u107 Z1808 107),Z6074,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2731,Z7347,Z2731,Z2731⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z4659 u117 117),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1202,Z5514,Z1202,Z1202⟩,⟨(R u7 Z1996 7),(R Z6610 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z7636,Z3071,Z3071⟩⟩,⟨⟨Z685,Z4843,Z685,Z685⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5653,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6854 u116 116),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z725 7),Z4884,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1485,Z5685,Z1485,Z1485⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6888,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z287,Z4083,Z287,Z287⟩,⟨(R Z888 u20 20),Z5054,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1712,(R Z5833 u117 117),Z1712,Z1712⟩,⟨(R u121 Z2542 121),Z7083,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z440,Z4486,Z440,Z440⟩,⟨Z1088,Z5355,Z1088,Z1088⟩,⟨Z1879,Z6230,Z1879,Z1879⟩,⟨(R Z2850 u63 63),Z7428,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u108 Z587 108),Z4723,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1228,Z5566,Z1228,Z1228⟩,⟨Z2048,(R Z6738 u28 28),Z2048,Z2048⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7751 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z771,Z4941,Z771,Z771⟩,⟨(R u127 Z1583 127),Z5710,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2384 126),Z6920,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4239 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z915,Z5241,Z915,Z915⟩,⟨Z1746,(R Z5863 u117 117),Z1746,Z1746⟩,⟨(R Z2610 u116 116),Z7189,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z473,Z4545,Z473,Z473⟩,⟨(R Z1127 u94 94),Z5375,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1928,(R Z6394 u116 116),Z1928,Z1928⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7477 u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z625,Z4789,Z625,Z625⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z5592,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6783 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3323,(R (R Z7810 u104 104) u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,⟨Z798,Z4989,Z798,Z798⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5750,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2432 107),Z6975,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨Z334,Z4291,Z334,Z334⟩,⟨(R u84 Z1002 84),Z5272,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1764,Z6002,Z1764,Z1764⟩,⟨(R Z2665 u123 123),(R (R Z7285 u104 104) u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z491,Z4631,Z491,Z491⟩,⟨(R u71 Z1165 71),(R Z5404 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1974 u104 104),Z6522,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2951 121),(R Z7550 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z653,Z4823,Z653,Z653⟩,⟨(R u91 Z1373 91),Z5630,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6824 u104 104),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4006,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z843 65),(R Z5017 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1656 u94 94),Z5781,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7022 u104 104),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z368 71),Z4427,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1041,Z5328,Z1041,Z1041⟩,⟨Z1821,Z6114,Z1821,Z1821⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7370,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z551,Z4673,Z551,Z551⟩,⟨(R Z1208 u20 20),Z5521,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2019 71),(R Z6646 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),Z7661,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z693,Z4849,Z693,Z693⟩,⟨(R u91 (R u84 Z1428 84) 91),Z5658,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6863,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z704 u94 94),Z4860,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u84 Z1435 84),Z5665,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2283 108),(R Z6869 u104 104),(R u108 Z2283 108),(R u108 Z2283 108)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4026,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z853 65),Z5034,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1672 1),Z5818,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2487 108),(R Z7048 u104 104),(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u1 Z398 1),Z4446,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1054,Z5340,Z1054,Z1054⟩,⟨Z1830,Z6142,Z1830,Z1830⟩,⟨(R u126 Z2815 126),Z7399,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4687,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u84 Z1215 84),Z5527,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2032,(R Z6702 u116 116),Z2032,Z2032⟩,⟨(R u126 Z3202 126),(R Z7676 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3606,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z742 71),Z4891,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5691,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2334,Z6893,Z2334,Z2334⟩⟩,⟨⟨Z292,Z4114,Z292,Z292⟩,⟨Z899,Z5201,Z899,Z899⟩,⟨Z1726,Z5841,Z1726,Z1726⟩,⟨Z2576,(R Z7118 u28 28),Z2576,Z2576⟩⟩,⟨⟨Z452,Z4501,Z452,Z452⟩,⟨Z1103,Z5360,Z1103,Z1103⟩,⟨Z1898,(R Z6310 u28 28),Z1898,Z1898⟩,⟨(R u127 Z2868 127),(R (R Z7448 u28 28) u104 104),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u108 Z592 108),Z4746,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5572,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2083,Z6749,Z2083,Z2083⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3752,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z778,Z4949,Z778,Z778⟩,⟨(R u91 Z1590 91),Z5729,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u126 Z2393 126),Z6931,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4262,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z942 u20 20) u27 27),Z5251,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1753,Z5958,Z1753,Z1753⟩,⟨Z2620,(R Z7205 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z480,Z4570,Z480,Z480⟩,⟨(R u7 Z1137 7),Z5380,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6430 u104 104),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7502 u28 28),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z632,Z4796,Z632,Z632⟩,⟨Z1322,Z5598,Z1322,Z1322⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6794,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3352,(R Z7826 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3911,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z803,Z4996,Z803,Z803⟩,⟨Z1639,Z5768,Z1639,Z1639⟩,⟨(R u107 Z2438 107),(R Z6982 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u7 Z339 7),Z4305,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1013 84),Z5290,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1791 u43 43),Z6026,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2672,Z7314,Z2672,Z2672⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4641,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u71 Z1174 71),Z5410,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1984 7),(R Z6542 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z7596 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4833,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1384 91),(R Z5639 u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u107 Z2228 107),(R Z6841 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3501,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z713 7),Z4865,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1447,Z5669,Z1447,Z1447⟩,⟨(R u108 Z2287 108),(R Z6877 u104 104),(R u108 Z2287 108),(R u108 Z2287 108)⟩⟩,⟨⟨Z247,Z4043,Z247,Z247⟩,⟨Z864,Z5042,Z864,Z864⟩,⟨(R u65 Z1695 65),Z5823,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,(R Z7063 u104 104),Z2507,Z2507⟩⟩,⟨⟨(R u65 Z422 65),Z4458,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5346,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u108 Z1846 108),Z6178,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2825,(R Z7406 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u108 Z579 108),Z4702,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u84 Z1221 84),Z5535,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2038,Z6719,Z2038,Z2038⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7716 u116 116),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3632,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z749 71),Z4896,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1556,Z5696,Z1556,Z1556⟩,⟨(R Z2344 u125 125),Z6898,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R Z296 u69 69),Z4205,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z904 84),Z5205,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1734,(R Z5848 u117 117),Z1734,Z1734⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7147 u104 104),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z458,Z4506,Z458,Z458⟩,⟨Z1112,Z5366,Z1112,Z1112⟩,⟨(R Z1919 u69 69),(R Z6342 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2884,Z7462,Z2884,Z2884⟩⟩,⟨⟨Z603,Z4770,Z603,Z603⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5581 u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2100 57),(R Z6762 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3305 126),(R Z7777 u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z785,Z4972,Z785,Z785⟩,⟨(R u127 Z1595 127),Z5738,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2403,(R Z6941 u104 104),Z2403,Z2403⟩⟩,⟨⟨(R u71 Z327 71),Z4270,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z950 84),Z5255,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1757,Z5974,Z1757,Z1757⟩,⟨Z2652,Z7265,Z2652,Z2652⟩⟩,⟨⟨Z484,Z4579,Z484,Z484⟩,⟨(R u7 Z1145 7),Z5394,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1957,(R Z6486 u116 116),Z1957,Z1957⟩,⟨(R u57 Z2939 57),(R Z7512 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z644,Z4815,Z644,Z644⟩,⟨Z1338,Z5610,Z1338,Z1338⟩,⟨(R u108 Z2164 108),Z6805,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3359,(R (R Z7846 u104 104) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3955,Z141,Z141⟩,⟨Z809,Z5000,Z809,Z809⟩,⟨Z1649,Z5772,Z1649,Z1649⟩,⟨(R u127 Z2443 127),(R (R Z6996 u28 28) u104 104),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 Z343 7),Z4383,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5296,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u107 Z1799 107),Z6054,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2680,Z7337,Z2680,Z2680⟩⟩,⟨⟨(R u107 Z526 107),Z4651,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1191,Z5509,Z1191,Z1191⟩,⟨(R u7 Z1992 7),(R Z6582 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7625 u104 104) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z680,Z4839,Z680,Z680⟩,⟨(R (R u91 Z1392 91) u123 123),Z5645,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R Z6846 u28 28) u116 116),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3517,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z720 7),Z4880,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5682,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2308,Z6885,Z2308,Z2308⟩⟩,⟨⟨Z270,Z4071,Z270,Z270⟩,⟨Z883,Z5049,Z883,Z883⟩,⟨(R u65 Z1703 65),Z5829,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2524 57),Z7075,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4473,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1077,Z5350,Z1077,Z1077⟩,⟨Z1871,Z6206,Z1871,Z1871⟩,⟨Z2832,(R Z7418 u104 104),Z2832,Z2832⟩⟩,⟨⟨Z584,(R Z4715 u117 117),Z584,Z584⟩,⟨(R u84 Z1225 84),Z5561,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2045,(R Z6726 u104 104),Z2045,Z2045⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R (R Z7743 u28 28) u104 104),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z765,Z4931,Z765,Z765⟩,⟨(R u91 Z1580 91),(R Z5702 u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u126 Z2377 126),(R Z6907 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4223,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z908,Z5233,Z908,Z908⟩,⟨Z1741,(R Z5857 u117 117),Z1741,Z1741⟩,⟨Z2605,(R Z7161 u116 116),Z2605,Z2605⟩⟩,⟨⟨Z467,(R Z4539 u117 117),Z467,Z467⟩,⟨(R Z1123 u94 94),Z5370,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6358,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7471,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z618,Z4782,Z618,Z618⟩,⟨(R u121 Z1280 121),Z5588,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),(R Z6777 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,(R Z7801 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z795,Z4983,Z795,Z795⟩,⟨Z1614,Z5744,Z1614,Z1614⟩,⟨(R u107 Z2428 107),Z6965,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u71 Z331 71),Z4282,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z998 84),Z5269,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1761,(R Z5990 u28 28),Z1761,Z1761⟩,⟨(R (R Z2661 u116 116) u123 123),Z7275,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨Z488,Z4626,Z488,Z488⟩,⟨(R u71 Z1158 71),(R Z5399 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1971 u104 104),Z6506,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2946 57),(R Z7541 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z650 u69 69),Z4820,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u91 Z1369 91),Z5614,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u108 Z2177 108),(R Z6819 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3380⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3995,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u1 Z817 1),Z5013,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1653 u94 94),Z5777,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2463,Z7016,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z363 71),Z4413,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1030,Z5305,Z1030,Z1030⟩,⟨Z1814,(R Z6082 u104 104),Z1814,Z1814⟩,⟨Z2735,(R (R Z7357 u28 28) u104 104),Z2735,Z2735⟩⟩,⟨⟨Z546,Z4665,Z546,Z546⟩,⟨(R Z1203 u20 20),Z5515,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1997 7),(R Z6622 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R Z7641 u116 116),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z687,Z4844,Z687,Z687⟩,⟨(R u91 Z1423 91),Z5655,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6856,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z733 71),Z4886,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1487,Z5687,Z1487,Z1487⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6889,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z288,Z4091,Z288,Z288⟩,⟨(R u84 Z891 84),Z5196,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1714,Z5835,Z1714,Z1714⟩,⟨(R u121 Z2547 121),Z7084,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z443,Z4489,Z443,Z443⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5356,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1885,Z6250,Z1885,Z1885⟩,⟨(R u127 Z2856 127),(R Z7439 u104 104),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u108 Z588 108),Z4737,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1232,Z5567,Z1232,Z1232⟩,⟨Z2050,Z6741,Z2050,Z2050⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R Z7752 u28 28) u116 116),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z774,Z4944,Z774,Z774⟩,⟨(R u91 Z1585 91),Z5712,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u126 Z2386 126),(R Z6922 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4242,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z917,Z5245,Z917,Z917⟩,⟨Z1749,(R Z5864 u117 117),Z1749,Z1749⟩,⟨Z2611,(R Z7192 u28 28),Z2611,Z2611⟩⟩,⟨⟨Z476,Z4562,Z476,Z476⟩,⟨(R Z1128 u94 94),Z5376,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1931,Z6406,Z1931,Z1931⟩,⟨Z2908,(R Z7480 u104 104),Z2908,Z2908⟩⟩,⟨⟨Z626,Z4791,Z626,Z626⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5593,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6785,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3325,(R Z7815 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z799,Z4991,Z799,Z799⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z5761,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6976,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4294,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1004 84),(R Z5273 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1765,Z6006,Z1765,Z1765⟩,⟨Z2667,Z7293,Z2667,Z2667⟩⟩,⟨⟨Z492,(R Z4635 u117 117),Z492,Z492⟩,⟨(R u71 Z1167 71),Z5405,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1975,(R Z6526 u116 116),Z1975,Z1975⟩,⟨(R u121 Z2952 121),(R (R Z7559 u104 104) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z654,Z4824,Z654,Z654⟩,⟨(R u91 Z1375 91),Z5632,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6827 u116 116),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3386⟩⟩,⟨⟨⟨Z185,Z4010,Z185,Z185⟩,⟨(R u65 Z845 65),Z5018,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1658 u94 94),(R Z5783 u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R Z7025 u116 116),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R Z386 u104 104),Z4430,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1044,Z5333,Z1044,Z1044⟩,⟨Z1822,Z6118,Z1822,Z1822⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7375 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z557,Z4675,Z557,Z557⟩,⟨(R u84 Z1209 84),Z5522,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2021 71),Z6650,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u108 Z3116 108),(R Z7668 u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z699 u94 94),Z4852,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5659 u117 117),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6864 u104 104),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3495,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z705,Z4862,Z705,Z705⟩,⟨(R u84 Z1437 84),Z5666,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u108 Z2284 108),(R Z6872 u116 116),(R u108 Z2284 108),(R u108 Z2284 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4030,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z854 65),Z5036,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),(R Z5819 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2493 108),(R Z7051 u116 116),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u65 Z415 65),Z4447,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1060,Z5341,Z1060,Z1060⟩,⟨Z1831,(R Z6150 u104 104),Z1831,Z1831⟩,⟨(R u126 Z2816 126),(R Z7401 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z574,(R Z4695 u117 117),Z574,Z574⟩,⟨Z1217,(R Z5528 u117 117),Z1217,Z1217⟩,⟨Z2033,(R Z6710 u116 116),Z2033,Z2033⟩,⟨(R u126 Z3204 126),(R (R Z7680 u104 104) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3610,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z745 71),Z4892,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5693,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2336,Z6894,Z2336,Z2336⟩⟩,⟨⟨Z293,Z4115,Z293,Z293⟩,⟨(R u84 Z901 84),Z5202,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1729,Z5844,Z1729,Z1729⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7122,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z453,Z4502,Z453,Z453⟩,⟨Z1105,Z5361,Z1105,Z1105⟩,⟨Z1899,Z6318,Z1899,Z1899⟩,⟨(R u127 Z2869 127),(R Z7450 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z593,(R Z4747 u117 117),Z593,Z593⟩,⟨(R u121 Z1268 121),Z5574,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2089 57),(R Z6754 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3301 126),(R (R Z7762 u28 28) u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z779,Z4950,Z779,Z779⟩,⟨(R u91 Z1591 91),Z5730,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u126 Z2394 126),Z6932,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4263,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5252,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1754,Z5962,Z1754,Z1754⟩,⟨Z2623,(R Z7228 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z481,Z4571,Z481,Z481⟩,⟨(R u7 Z1139 7),Z5390,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6442 u116 116),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R Z2928 u104 104),Z7506,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z635,Z4797,Z635,Z635⟩,⟨Z1328,Z5603,Z1328,Z1328⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R Z6796 u28 28),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3353,(R Z7830 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3931,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z805,Z4997,Z805,Z805⟩,⟨Z1640,Z5769,Z1640,Z1640⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6986,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4307,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1017 84),Z5292,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u107 Z1793 107),Z6030,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2674,(R Z7333 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4642,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u71 Z1175 71),(R Z5412 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1986 7),(R (R Z6550 u28 28) u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7605,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4835,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5640,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u107 Z2233 107),(R Z6842 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3503,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z714 7),Z4866,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1461,Z5670,Z1461,Z1461⟩,⟨(R u108 Z2288 108),(R Z6881 u116 116),(R u108 Z2288 108),(R u108 Z2288 108)⟩⟩,⟨⟨Z267,Z4058,Z267,Z267⟩,⟨Z873,(R Z5043 u117 117),Z873,Z873⟩,⟨(R u65 Z1698 65),Z5825,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),Z7068,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4462,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5347,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u108 Z1853 108),Z6182,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2826,(R Z7409 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u108 Z581 108),Z4703,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1222,Z5539,Z1222,Z1222⟩,⟨Z2041,(R Z6721 u28 28),Z2041,Z2041⟩,⟨(R u127 Z3246 127),(R (R Z7739 u28 28) u116 116),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨(R u71 Z751 71),(R Z4899 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1574 u27 27),(R Z5698 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2345 u125 125),(R Z6899 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R Z297 u69 69),Z4207,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z905 84),Z5206,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1735,Z5850,Z1735,Z1735⟩,⟨Z2592,(R Z7153 u104 104),Z2592,Z2592⟩⟩,⟨⟨Z459,Z4507,Z459,Z459⟩,⟨Z1114,Z5367,Z1114,Z1114⟩,⟨(R (R Z1920 u69 69) u117 117),Z6346,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2885,(R Z7463 u104 104),Z2885,Z2885⟩⟩,⟨⟨Z605,Z4772,Z605,Z605⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5582 u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2102 57),Z6767,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3306 126),(R Z7780 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3795,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z787,Z4973,Z787,Z787⟩,⟨(R u127 (R u91 Z1597 91) 127),Z5740,(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R Z2423 u43 43),Z6947,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R u71 Z328 71),Z4271,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5256,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1758,Z5978,Z1758,Z1758⟩,⟨Z2655,(R Z7267 u104 104),Z2655,Z2655⟩⟩,⟨⟨Z485,Z4582,Z485,Z485⟩,⟨(R u7 Z1146 7),Z5395,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1960,(R Z6494 u28 28),Z1960,Z1960⟩,⟨(R u57 Z2940 57),(R (R Z7526 u28 28) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z646 u69 69),Z4816,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1339 u94 94),Z5611,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u108 Z2166 108),Z6811,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3372,(R (R Z7848 u104 104) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3963,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z810,Z5007,Z810,Z810⟩,⟨Z1650,Z5774,Z1650,Z1650⟩,⟨(R u127 (R u107 Z2444 107) 127),Z7003,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4391,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5298,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u107 Z1802 107),Z6058,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2683,(R Z7338 u104 104),Z2683,Z2683⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z4654,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1196,Z5510,Z1196,Z1196⟩,⟨(R u7 Z1993 7),(R Z6594 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7626 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z682,Z4841,Z682,Z682⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5648 u117 117),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6849,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z722 7),Z4881,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5683 u117 117),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2310,Z6886,Z2310,Z2310⟩⟩,⟨⟨Z271,Z4074,Z271,Z271⟩,⟨Z884,(R Z5051 u117 117),Z884,Z884⟩,⟨(R u65 Z1704 65),Z5830,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),(R Z7077 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4474,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1079,Z5352,Z1079,Z1079⟩,⟨Z1874,(R Z6214 u104 104),Z1874,Z1874⟩,⟨(R Z2847 u63 63),(R Z7421 u116 116),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u108 Z585 108),Z4721,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u84 Z1226 84),Z5563,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2046,(R Z6729 u116 116),Z2046,Z2046⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R (R Z7746 u28 28) u116 116),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z768,Z4935,Z768,Z768⟩,⟨Z1581,(R Z5703 u117 117),Z1581,Z1581⟩,⟨(R u126 Z2380 126),Z6918,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4227,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z909,Z5235,Z909,Z909⟩,⟨Z1743,(R Z5858 u117 117),Z1743,Z1743⟩,⟨(R Z2607 u116 116),(R (R Z7165 u104 104) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z470,Z4542,Z470,Z470⟩,⟨(R Z1124 u94 94),Z5371,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1924,Z6366,Z1924,Z1924⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7472 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z620,Z4787,Z620,Z620⟩,⟨Z1288,Z5590,Z1288,Z1288⟩,⟨(R u121 Z2119 121),Z6780,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,(R Z7806 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z796,Z4985,Z796,Z796⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5745,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2429,(R Z6972 u28 28),Z2429,Z2429⟩⟩,⟨⟨(R u71 Z332 71),Z4283,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z999 84),Z5270,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1762,Z5994,Z1762,Z1762⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7276 u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨Z489,Z4627,Z489,Z489⟩,⟨(R u71 Z1161 71),Z5401,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1972 u104 104),Z6510,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2947 57),(R Z7547 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z651 u69 69),Z4821,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u91 Z1370 91),Z5615,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2187,Z6822,Z2187,Z2187⟩,Z3382⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3998,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u1 Z823 1),Z5015,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1654 u94 94),(R Z5779 u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z7017 u104 104),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z365 71),Z4415,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1032,(R Z5308 u117 117),Z1032,Z1032⟩,⟨Z1818,(R Z6094 u116 116),Z1818,Z1818⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7359 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z547,Z4666,Z547,Z547⟩,⟨(R Z1205 u20 20),Z5518,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2016 71),(R Z6634 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z7647 u28 28) u104 104),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z689,Z4846,Z689,Z689⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5656,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6858 u104 104),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z736 71),Z4887,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1490,Z5688,Z1490,Z1490⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6890,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z289,Z4102,Z289,Z289⟩,⟨(R u84 Z892 84),Z5197,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1718,Z5838,Z1718,Z1718⟩,⟨(R u121 Z2548 121),Z7089,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z444,Z4491,Z444,Z444⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5357,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1888,Z6294,Z1888,Z1888⟩,⟨Z2857,(R Z7442 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z589,Z4739,Z589,Z589⟩,⟨Z1235,(R Z5568 u117 117),Z1235,Z1235⟩,⟨Z2052,Z6742,Z2052,Z2052⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7753 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z775,Z4946,Z775,Z775⟩,⟨(R u127 (R u91 Z1586 91) 127),(R Z5713 u117 117),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨(R u126 Z2388 126),Z6925,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4243,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z938 u20 20) u27 27),Z5247,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1750,Z5866,Z1750,Z1750⟩,⟨(R Z2612 u116 116),Z7195,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z477,Z4563,Z477,Z477⟩,⟨Z1129,Z5377,Z1129,Z1129⟩,⟨Z1937,Z6414,Z1937,Z1937⟩,⟨Z2913,(R (R Z7481 u104 104) u116 116),Z2913,Z2913⟩⟩,⟨⟨Z628,Z4793,Z628,Z628⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5594 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2126 121),Z6786,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,(R Z7821 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z800,Z4992,Z800,Z800⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5762,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2434 107),(R Z6977 u104 104),(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4298 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1007 84),Z5274,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1787 u43 43),(R Z6010 u104 104),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2668,(R Z7297 u28 28),Z2668,Z2668⟩⟩,⟨⟨Z493,Z4637,Z493,Z493⟩,⟨(R u71 Z1169 71),Z5406,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1976 u104 104),Z6530,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2953 121),(R Z7590 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z657,Z4826,Z657,Z657⟩,⟨(R u91 Z1378 91),Z5635,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6832,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3388⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4011,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u65 Z847 65),Z5019,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,(R Z5784 u117 117),Z1659,Z1659⟩,⟨(R u108 Z2481 108),Z7026,(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨Z387,Z4431,Z387,Z387⟩,⟨Z1046,Z5334,Z1046,Z1046⟩,⟨Z1824,Z6126,Z1824,Z1824⟩,⟨(R u126 Z2809 126),(R Z7378 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R Z568 u44 44) u140 140),(R Z4679 u117 117),(R (R Z568 u44 44) u140 140),(R (R Z568 u44 44) u140 140)⟩,⟨Z1210,Z5524,Z1210,Z1210⟩,⟨(R u71 Z2022 71),(R Z6666 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3119 u116 116) u123 123),(R Z7671 u116 116),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨(R Z701 u94 94),Z4854,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u84 Z1431 84),Z5660,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2279 108),Z6866,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35749 ok35749)
