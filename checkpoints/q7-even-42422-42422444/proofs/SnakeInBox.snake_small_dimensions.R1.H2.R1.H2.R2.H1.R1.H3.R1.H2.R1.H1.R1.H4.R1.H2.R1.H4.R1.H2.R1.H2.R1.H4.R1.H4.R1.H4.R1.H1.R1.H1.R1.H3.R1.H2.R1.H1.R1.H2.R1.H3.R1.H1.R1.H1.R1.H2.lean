import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s31250 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125356540485686) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 954875283403079734) (lf 15369347237) (lf 15369347237)) (node (lf 128107132035269) (lf 16845832214) (lf 128107132035269) (lf 128107132035269)) (node (lf 2056403) (lf 91264163037206) (lf 2056403) (lf 2056403))) (node (node (lf 147335631970314) (lf 14362435670) (lf 147335631970314) (lf 147335631970314)) (node (lf 4228243495) (lf 15301853242) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229187940496) (lf 138001058709546) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3326211) (lf 1044925280483328036) (lf 3326211) (lf 3326211))) (node (node (lf 117108257235091) (lf 8265042148516679974936) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416639129) (lf 125358688534614) (lf 12416639129) (lf 12416639129)) (node (lf 9224362949183415074970) (lf 720657306387382280) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391803) (lf 1071961172301365310) (lf 3391803) (lf 3391803))) (node (node (lf 990895282853150860) (lf 1117010366875762774) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 9445602264933595545760) (lf 1117019166726881382) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1099005867796758692) (lf 104458302767112) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 864774700399067160))) (node (node (node (lf 1597575) (lf 126453166161978) (lf 1597575) (lf 1597575)) (node (lf 12282355879) (lf 119858981978166) (lf 12282355879) (lf 12282355879)) (node (lf 927853687049044106) (lf 1130500273828397082) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523800663) (lf 1071961172301299734) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187979) (lf 1867911) (lf 1187979) (lf 1187979)) (node (lf 1369129474381430800) (lf 954868682575216704) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1098999269653364884) (lf 1130534360165761072) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3211535) (lf 8781505954281794551846) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279848181766) (lf 8265105198911463276568) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1414164371814629418) (lf 1671294) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701903) (lf 104457765568520) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260743) (lf 1071984262045827142) (lf 3260743) (lf 3260743))) (node (node (lf 14966579355) (lf 109963242962996) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342723) (lf 134701314785288) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108016365720846502) (lf 999913472794427400) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 83572212875288))) (node (node (node (lf 4630683653) (lf 12886040640) (lf 4630683653) (lf 4630683653)) (node (lf 127555161342116) (lf 981890277923356730) (lf 127555161342116) (lf 127555161342116)) (node (lf 5436465223) (lf 1103486373048336416) (lf 5436465223) (lf 5436465223)) (node (lf 141303956185273) (lf 882806692369694746) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1140957193) (lf 900814493675225112) (lf 1140957193) (lf 1140957193)) (node (lf 819754100241744018) (lf 125358017413192) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6510272597) (lf 134703328313412) (lf 6510272597) (lf 6510272597)) (node (lf 3244315) (lf 1071957878195994672) (lf 3244315) (lf 3244315))) (node (node (lf 101165808427156) (lf 1035953268822163480) (lf 101165808427156) (lf 101165808427156)) (node (lf 96111964126363120197550110) (lf 1026940576169934934) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1004422578034032798) (lf 936836688792256520) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3490145)) (node (node (lf 10805780625) (lf 15302295604) (lf 10805780625) (lf 10805780625)) (node (lf 8412670172896167502018) (lf 138003608223752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117020816129425608) (lf 909804095509413900) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 1409163))) (node (node (node (lf 79791760533807327459983364) (lf 1671179) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 13691240506) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 1130514568150859812) (lf 1712209) (lf 1712209)) (node (lf 1720444884563640382) (lf 999900283084193824) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 936845490254913676) (lf 100065759117336) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11437512784544503578662) (lf 981894678385999944) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120967241) (lf 1130525566220091472) (lf 8120967241) (lf 8120967241)) (node (lf 3195179) (lf 999906881764573252) (lf 3195179) (lf 3195179))) (node (node (lf 10805797005) (lf 900825490133680192) (lf 10805797005) (lf 10805797005)) (node (lf 106115691421881) (lf 123159932829786) (lf 106115691421881) (lf 106115691421881)) (node (lf 9445746397716005126304) (lf 93463186325512) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3383707)) (node (node (lf 15235063971) (lf 7379562420672666271798) (lf 15235063971) (lf 15235063971)) (node (lf 4899528773) (lf 1130534357749841932) (lf 4899528773) (lf 4899528773)) (node (lf 7449747505) (lf 999900282278887444) (lf 7449747505) (lf 7449747505)) (lf 1035926879402246196)))) (node (node (node (node (lf 286739) (lf 12214255627) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 13691699254) (lf 125906229502117) (lf 125906229502117)) (node (lf 15570903236) (lf 16442245142) (lf 15570903236) (lf 15570903236)) (node (lf 1728691) (lf 96761721258006) (lf 1728691) (lf 1728691))) (node (node (lf 112711552868493) (lf 1008926172627337306) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 1032250) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 1130514568553513002) (lf 14295916739) (lf 14295916739)) (node (lf 3211529) (lf 8781415882289246978086) (lf 3211529) (lf 3211529))) (node (node (lf 12147957909) (lf 900803496814116888) (lf 12147957909) (lf 12147957909)) (node (lf 106115288703129) (lf 1008926176989413466) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832853197) (lf 101165002031112) (lf 14832853197) (lf 14832853197)) (node (lf 3375425) (lf 8781650082664010203198) (lf 3375425) (lf 3375425))) (node (node (lf 4228128799) (lf 15033794656) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 136354877866086) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 107756837699592) (lf 61029942616103) (lf 61029942616103)) (lf 954846692946640920))) (node (node (node (lf 1335443) (lf 9329164346) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1008906380545622070) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082885) (lf 137999044624410) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986667575) (lf 122052099489814) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695889) (lf 15301927038) (lf 1695889) (lf 1695889)) (node (lf 12953460909) (lf 981890280339488832) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 138002266783818) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 999890383050162214) (lf 3178773) (lf 3178773))) (node (node (lf 13745439023113) (lf 9150548914451132366872) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 117661971955796) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424664121374) (lf 122052099096584) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178833)) (node (node (lf 35736342700049) (lf 8043744285419708792884) (lf 35736342700049) (lf 35736342700049)) (node (lf 125907840311491) (lf 16443179016) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755017) (lf 8781343810401557757964) (lf 66527500755017) (lf 66527500755017)) (lf 11543863354))) (node (node (node (lf 13221601413) (lf 112163608911944) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 12885426234) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1130514567882424352) (lf 6375989323) (lf 6375989323)) (node (lf 1121531563521933496) (lf 882790194058133530) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214731785) (lf 125355869536280) (lf 2214731785) (lf 2214731785)) (node (lf 169328347742228) (lf 8265096218100487585864) (lf 169328347742228) (lf 169328347742228)) (node (lf 6510272585) (lf 1130534361507938372) (lf 6510272585) (lf 6510272585)) (node (lf 3244321) (lf 1044931877553094704) (lf 3244321) (lf 3244321))) (node (node (lf 1269787) (lf 126454038577176) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 1026943874704867414) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332689952801) (lf 882795691481792520) (lf 53332689952801) (lf 53332689952801)) (lf 3309935)) (node (node (lf 15100813457) (lf 864791188308705334) (lf 15100813457) (lf 15100813457)) (node (lf 8412670172895966150788) (lf 137998104707084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523735119) (lf 720657306387398676) (lf 8523735119) (lf 8523735119)) (lf 819754097288069172))) (node (node (node (lf 106507) (lf 1008922873824018516) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 1008923970718318650) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858317001) (lf 1130500274633703462) (lf 114912858317001) (lf 114912858317001)) (node (lf 17249018049) (lf 8191210140623480274976) (lf 17249018049) (lf 17249018049))) (node (node (lf 1812127763) (lf 125354526588952) (lf 1812127763) (lf 1812127763)) (node (lf 855785096552530086) (lf 1008916276150272072) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 12691900407449786155080) (lf 1130534363252768862) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 3211569) (lf 114361557975110) (lf 3211569) (lf 3211569))) (node (node (lf 14832328845) (lf 125357748748360) (lf 14832328845) (lf 14832328845)) (node (lf 106115691323553) (lf 126458467762266) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023779) (lf 909823886718533640) (lf 15504023779) (lf 15504023779)) (lf 3539327)) (node (node (lf 12013887651) (lf 8043645207327418089526) (lf 12013887651) (lf 12013887651)) (node (lf 7047028807) (lf 1130500273425743892) (lf 7047028807) (lf 7047028807)) (node (lf 811091) (lf 936830091722801172) (lf 811091) (lf 811091)) (lf 98965107228724)))) (node (node (node (node (lf 1106053) (lf 100064887291958) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 8486457137089800208438) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 138002668584982) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007253) (lf 114361557975062) (lf 2007253) (lf 2007253))) (node (node (lf 7527046280383705464964) (lf 119856096591962) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 109964048269376) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 1130534359763107882) (lf 14430134419) (lf 14430134419)) (node (lf 3326217) (lf 101166210400294) (lf 3326217) (lf 3326217))) (node (node (lf 12147925125) (lf 7896161310237346398232) (lf 12147925125) (lf 12147925125)) (node (lf 136901614280857) (lf 15034056800) (lf 136901614280857) (lf 136901614280857)) (node (lf 1843421) (lf 909808493555515400) (lf 1843421) (lf 1843421)) (node (lf 3522881) (lf 1044942872669372484) (lf 3522881) (lf 3522881))) (node (node (lf 6375596059) (lf 16644407416) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 137998104625160) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 1044942872669356040) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 1008889888475185176))) (node (node (node (lf 872488965) (lf 963875882433953856) (lf 872488965) (lf 872488965)) (node (lf 12416589991) (lf 126456051843126) (lf 12416589991) (lf 12416589991)) (node (lf 114912724033677) (lf 1130531060154433562) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781975) (lf 1071984262045827094) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302663) (lf 1117019160485757030) (lf 1302663) (lf 1302663)) (node (lf 3691421747) (lf 1035953271506518080) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 138004682702958) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 8560289140584953397286) (lf 3162391) (lf 3162391))) (node (node (lf 1677910025) (lf 119856968712216) (lf 1677910025) (lf 1677910025)) (node (lf 1548461) (lf 123159530176596) (lf 1548461) (lf 1548461)) (node (lf 123710025195679) (lf 84667093172232) (lf 123710025195679) (lf 123710025195679)) (lf 3178841)) (node (node (lf 10625756967207516225552) (lf 117659824472116) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 112713432342661) (lf 134703328296968) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257893) (lf 747674508655378444) (lf 15638257893) (lf 15638257893)) (lf 13691617419))) (node (node (node (lf 882795696851353733) (lf 1008916276754251848) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1342104577880973322) (lf 954873077803057210) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 7449862223) (lf 1130534359092019232) (lf 7449862223) (lf 7449862223)) (node (lf 2056413) (lf 8781650062872800903194) (lf 2056413) (lf 2056413))) (node (node (lf 5436088337) (lf 1026919681287946264) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424759956) (lf 954873080621727816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839069209) (lf 134705073340486) (lf 5839069209) (lf 5839069209)) (node (lf 3227941) (lf 104465953243198) (lf 3227941) (lf 3227941))) (node (node (lf 10404224882845061103626) (lf 12081004596) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105565935485086) (lf 1035953272982913110) (lf 105565935485086) (lf 105565935485086)) (node (lf 141302345490641) (lf 792724797103849480) (lf 141302345490641) (lf 141302345490641)) (lf 3408249)) (node (node (lf 8265006124671624741008) (lf 963870381587251254) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 56630687899719) (lf 1130496974353940492) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407076245678) (lf 828750302298767380) (lf 131407076245678) (lf 131407076245678)) (lf 900818890580885556))) (node (node (node (lf 1155211) (lf 1117009265149542484) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 1008926169741606970) (lf 1433647) (lf 1433647)) (node (lf 114912724066449) (lf 1130511269750145062) (lf 114912724066449) (lf 114912724066449)) (node (lf 3187075) (lf 909815090625691680) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 1026926278357811224) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287311014) (lf 125357748371528) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1794139) (lf 720652908340805640) (lf 1794139) (lf 1794139)) (node (lf 3391797) (lf 999913478834339920) (lf 3391797) (lf 3391797))) (node (node (lf 12684894349) (lf 15302492332) (lf 12684894349) (lf 12684894349)) (node (lf 106115557171361) (lf 1035953273654001760) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007331) (lf 107764488110088) (lf 15504007331) (lf 15504007331)) (lf 117656804573195)) (node (node (lf 160531180961796) (lf 105565330604086) (lf 160531180961796) (lf 160531180961796)) (node (lf 44535120437257) (lf 137999044263958) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056437) (lf 855771894291628054) (lf 2056437) (lf 2056437)) (lf 864791193341919286)))) (node (node (node (node (lf 1597573) (lf 117657073008698) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109417990) (lf 1026938374999162934) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410416455883) (lf 1130491477735243802) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147495) (lf 104458302767126) (lf 8121147495) (lf 8121147495))) (node (node (lf 385055) (lf 1117015862219309152) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 13691781184) (lf 16040583343) (lf 16040583343)) (node (lf 5704818709) (lf 1130514568956166192) (lf 5704818709) (lf 5704818709)) (node (lf 3260685) (lf 1044936279760633894) (lf 3260685) (lf 3260685))) (node (node (lf 47832447000599) (lf 116558433779736) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622809) (lf 136354744336504) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 87963077885960) (lf 1826911) (lf 1826911)) (node (lf 3227973) (lf 999913472794427462) (lf 3227973) (lf 3227973))) (node (node (lf 10805829787) (lf 100067638165556) (lf 10805829787) (lf 10805829787)) (node (lf 1017928978064244931) (lf 16844505096) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 9076870068535266394278) (lf 122052099489800) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 10201686040))) (node (node (node (lf 1409392645) (lf 1008911878976176192) (lf 1409392645) (lf 1409392645)) (node (lf 15637815461) (lf 900825483422728250) (lf 15637815461) (lf 15637815461)) (node (lf 990904631520952460) (lf 1130494776672829472) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 206716307161192) (lf 8191102050933888303130) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1695903) (lf 1138814) (lf 1695903) (lf 1695903)) (node (lf 12148170915) (lf 1035933475868033088) (lf 12148170915) (lf 12148170915)) (node (lf 135254830145746) (lf 1130517868430622782) (lf 135254830145746) (lf 135254830145746)) (node (lf 3293463) (lf 1071950177185087530) (lf 3293463) (lf 3293463))) (node (node (lf 2214797321) (lf 8486511163792654336024) (lf 2214797321) (lf 2214797321)) (node (lf 69823350956087) (lf 15302557780) (lf 69823350956087) (lf 69823350956087)) (node (lf 8265145767599913156766) (lf 101165807435784) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211615)) (node (node (lf 15100813471) (lf 981883683269722164) (lf 15100813471) (lf 15100813471)) (node (lf 125908377247941) (lf 138002265882632) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835899593) (lf 101164465569804) (lf 136904835899593) (lf 136904835899593)) (lf 117659288035414))) (node (node (node (lf 319495) (lf 1117002667811340360) (lf 319495) (lf 319495)) (node (lf 95669055742090) (lf 109959619084346) (lf 95669055742090) (lf 95669055742090)) (node (lf 14966972619) (lf 1130500274499485732) (lf 14966972619) (lf 14966972619)) (node (lf 1810621) (lf 747685503771656224) (lf 1810621) (lf 1810621))) (node (node (lf 14026940557) (lf 7896026202248525037592) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 117661166649416) (lf 1499191) (lf 1499191)) (node (lf 6510256153) (lf 138004682096710) (lf 6510256153) (lf 6510256153)) (node (lf 3227943) (lf 1071961177267748926) (lf 3227943) (lf 3227943))) (node (node (lf 14698143899) (lf 12215222326) (lf 14698143899) (lf 14698143899)) (node (lf 35738356162593) (lf 1035945570495938646) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345375905) (lf 936839987327189000) (lf 141302345375905) (lf 141302345375905)) (lf 3187075)) (node (node (lf 2886000675) (lf 1035927976698921014) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 137998105100300) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909417) (lf 792714902975676436) (lf 909417) (lf 909417)) (lf 963869285632622644))) (node (node (node (lf 1155085) (lf 125358687969366) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 125359358738490) (lf 7449485359) (lf 7449485359)) (node (lf 8265082710607389065360) (lf 1130525563401519142) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3252619) (lf 747687702794911780) (lf 3252619) (lf 3252619))) (node (node (lf 46732801155093) (lf 918844285347495960) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107974297) (lf 13422805064) (lf 101717107974297) (lf 101717107974297)) (node (lf 120410684874907) (lf 76970511663112) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359031) (lf 7674728344649111994430) (lf 3359031) (lf 3359031))) (node (node (lf 990879889287708812) (lf 14228488276) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 141300197695649) (lf 1035951068054077536) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099005867797004484) (lf 122058139484168) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 810731505138958360)) (node (node (lf 125905692565667) (lf 7822320307239519846454) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047094345) (lf 134701314785302) (lf 7047094345) (lf 7047094345)) (node (lf 2023651) (lf 101166075904022) (lf 2023651) (lf 2023651)) (lf 963870384875814966))))) (node (node (node (node (node (lf 155653) (lf 1035927978913873974) (lf 155653) (lf 155653)) (node (lf 12148056197) (lf 963882482657837110) (lf 12148056197) (lf 12148056197)) (node (lf 127557309112516) (lf 134702925594646) (lf 127557309112516) (lf 127557309112516)) (node (lf 2056371) (lf 999890383049900054) (lf 2056371) (lf 2056371))) (node (node (lf 147335430619140) (lf 1117010364392734806) (lf 147335430619140) (lf 147335430619140)) (node (lf 7449468967) (lf 15435874362) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 1130507971483648042) (lf 6107619411) (lf 6107619411)) (node (lf 3449251) (lf 828755801064947750) (lf 3449251) (lf 3449251))) (node (node (lf 12147925139) (lf 1026930676404387864) (lf 12147925139) (lf 12147925139)) (node (lf 16711622839) (lf 1035945575730430038) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 738671705165299720) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244351) (lf 8560199081786545356862) (lf 3244351) (lf 3244351))) (node (node (lf 1302559) (lf 117659287928918) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595480224) (lf 126459139047526) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1892455) (lf 936853181466918920) (lf 1892455) (lf 1892455)) (lf 864774700667502616))) (node (node (node (lf 1204363) (lf 1138746) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 981884782781349942) (lf 15503581351) (lf 15503581351)) (node (lf 981897982156300426) (lf 138001058578458) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8523800631) (lf 107756837699606) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187975) (lf 1867787) (lf 1187975) (lf 1187975)) (node (lf 11879702701) (lf 117660629778496) (lf 11879702701) (lf 11879702701)) (node (lf 1098995421161226388) (lf 138001461477438) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244303) (lf 882796791127900198) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279781031942) (lf 1026938372985896984) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629402) (lf 8265105231896812109908) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364451415) (lf 107756703105032) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293511) (lf 8560289163674697580624) (lf 3293511) (lf 3293511))) (node (node (lf 14966841503) (lf 125358017249332) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853827) (lf 137999849668616) (lf 117111478853827) (lf 117111478853827)) (node (lf 1908841) (lf 1044949469739221000) (lf 1908841) (lf 1908841)) (lf 98967590330420))) (node (node (node (lf 4630814725) (lf 1116998269764829248) (lf 4630814725) (lf 4630814725)) (node (lf 127555698213028) (lf 1008911876090232890) (lf 127555698213028) (lf 127555698213028)) (node (lf 6376005711) (lf 1130507970812559392) (lf 6376005711) (lf 6376005711)) (node (lf 1153058410315284712) (lf 101165405093914) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2214731789) (lf 954857689203769368) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 13691846728) (lf 1482805) (lf 1482805)) (node (lf 5839167561) (lf 138001863196740) (lf 5839167561) (lf 5839167561)) (node (lf 3293467) (lf 882802288686039088) (lf 3293467) (lf 3293467))) (node (node (lf 12349284500) (lf 15302066200) (lf 12349284500) (lf 12349284500)) (node (lf 96114251527134608588390430) (lf 119861129461846) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843297) (lf 999887084514967560) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 12953329817) (lf 126455917625396) (lf 12953329817) (lf 12953329817)) (node (lf 7822338331541218279556) (lf 134705744510984) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1957999) (lf 936825693676290060) (lf 1957999) (lf 1957999)) (lf 136350985674872))) (node (node (node (lf 9740205138888510980100) (lf 1671307) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 1008922871206674490) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465225) (lf 1130525563267301412) (lf 5436465225) (lf 5436465225)) (node (lf 1720444884563509310) (lf 1044936279357980704) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1204243) (lf 819738703521300504) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 1026943873765343304) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510157849) (lf 1130531063778312272) (lf 6510157849) (lf 6510157849)) (node (lf 3244331) (lf 1044942878038360132) (lf 3244331) (lf 3244331))) (node (node (lf 12684894363) (lf 1008911881190768704) (lf 12684894363) (lf 12684894363)) (node (lf 106115691421857) (lf 9150593986731289870426) (lf 106115691421857) (lf 106115691421857)) (node (lf 1153045214564843680) (lf 855780690384781320) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3408255)) (node (node (lf 11476983971) (lf 918839889314185270) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 134700106694676) (lf 40136939708425) (lf 40136939708425)) (node (lf 860209) (lf 855765297758978068) (lf 860209) (lf 860209)) (lf 1035926879670681652)))) (node (node (node (node (lf 548883) (lf 12214951990) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 112162400878646) (lf 125905692565637) (lf 125905692565637)) (node (lf 15570960585) (lf 16844898326) (lf 15570960585) (lf 15570960585)) (node (lf 9224480056518695862450) (lf 1071953475719790614) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11610988677) (lf 1035947770391609434) (lf 11610988677) (lf 11610988677)) (node (lf 12819243183) (lf 136347898544186) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 1130517867088445482) (lf 14295916691) (lf 14295916691)) (node (lf 3227913) (lf 828759099599880230) (lf 3227913) (lf 3227913))) (node (node (lf 14295441557) (lf 963882480644571160) (lf 14295441557) (lf 14295441557)) (node (lf 136902151184565) (lf 14631403610) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810651) (lf 855765297221763080) (lf 1810651) (lf 1810651)) (node (lf 3408193) (lf 8781695118660283990078) (lf 3408193) (lf 3408193))) (node (node (lf 6375612447) (lf 123156846067808) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 15436071014) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 909834881834975240) (lf 57731273252903) (lf 57731273252903)) (lf 963853892201398296))) (node (node (node (lf 1597587) (lf 900825487650652224) (lf 1597587) (lf 1597587)) (node (lf 11879637157) (lf 1035953270835429430) (lf 11879637157) (lf 11879637157)) (node (lf 114912724082829) (lf 1130514567479771162) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130791) (lf 127550328717334) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302667) (lf 15301959806) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 1026943873228472384) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376054855) (lf 138002669437008) (lf 6376054855) (lf 6376054855)) (node (lf 3195157) (lf 1044926379994955814) (lf 3195157) (lf 3195157))) (node (node (lf 1677910037) (lf 963853891597418520) (lf 1677910037) (lf 1677910037)) (node (lf 1581245) (lf 9150548947436481200212) (lf 1581245) (lf 1581245)) (node (lf 105785658223678075989245982) (lf 127550328324104) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211601)) (node (node (lf 53330676293657) (lf 8265105214304626065460) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182403) (lf 16845832200) (lf 125908377182403) (lf 125908377182403)) (node (lf 8121032777) (lf 720652910891106316) (lf 8121032777) (lf 8121032777)) (lf 105564660097088))) (node (node (node (lf 11074183301) (lf 954873081225707592) (lf 11074183301) (lf 11074183301)) (node (lf 32438747488291) (lf 1116998268757737530) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449731147) (lf 1130517866417356832) (lf 7449731147) (lf 7449731147)) (node (lf 1153058410180968632) (lf 1044919782925189146) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3288473609) (lf 11543969816) (lf 3288473609) (lf 3288473609)) (node (lf 99517816152213) (lf 1026937276695478344) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120967255) (lf 138002265882694) (lf 8120967255) (lf 8120967255)) (node (lf 3277089) (lf 1071953475719970864) (lf 3277089) (lf 3277089))) (node (node (lf 50029859659795) (lf 1035911485635477528) (lf 50029859659795) (lf 50029859659795)) (node (lf 864796144030826654) (lf 123159664394326) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510223393) (lf 90164651393032) (lf 6510223393) (lf 6510223393)) (lf 3359091)) (node (node (lf 15101075617) (lf 900819985864540214) (lf 15101075617) (lf 15101075617)) (node (lf 8412670172896167501956) (lf 1130491476795719692) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13503584176538181550126) (lf 101165002047508) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 819754097556504628))) (node (node (node (lf 221195) (lf 125358553751636) (lf 221195) (lf 221195)) (node (lf 846773498580123788) (lf 125358687567930) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 123709085573325) (lf 134702523793446) (lf 123709085573325) (lf 123709085573325)) (node (lf 17248821441) (lf 8560145022098342395936) (lf 17248821441) (lf 17248821441))) (node (node (lf 10403094675) (lf 10201022488) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 1035953272043389000) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792315561036808216) (lf 1130534363923857512) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3260721) (lf 122058139484230) (lf 3260721) (lf 3260721))) (node (node (lf 10805747853) (lf 13423181896) (lf 10805747853) (lf 10805747853)) (node (lf 141300197744817) (lf 1035947769519194202) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789635) (lf 936845484885409800) (lf 15369789635) (lf 15369789635)) (lf 11543830539)) (node (node (lf 15235113123) (lf 8265006136212335362102) (lf 15235113123) (lf 15235113123)) (node (lf 4899528713) (lf 1103486372243030036) (lf 4899528713) (lf 4899528713)) (node (lf 811059) (lf 999880487445512212) (lf 811059) (lf 811059)) (lf 98965375664180)))) (node (node (node (node (lf 1138821) (lf 105562444922938) (lf 1138821) (lf 1138821)) (node (lf 10846928735012479320070) (lf 116560447045686) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1486237360290619402) (lf 138003608223766) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2007221) (lf 122058139484182) (lf 2007221) (lf 2007221))) (node (node (lf 253969) (lf 125359359058016) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 900825487046672448) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 138001058758704) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 909828290939273254) (lf 3178765) (lf 3178765))) (node (node (lf 14295408773) (lf 8265096191712208519192) (lf 14295408773) (lf 14295408773)) (node (lf 12953526425) (lf 123158993551456) (lf 12953526425) (lf 12953526425)) (node (lf 14832804045) (lf 936830091722391560) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 8560226106682844512324) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 1409150) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 134700106678280) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118569510) (lf 1071964470836232200) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 125354527219736))) (node (node (node (lf 1409359877) (lf 963875882702389312) (lf 1409359877) (lf 1409359877)) (node (lf 15637815463) (lf 1035927978309894198) (lf 15637815463) (lf 15637815463)) (node (lf 990906280989769924) (lf 1130534358689366042) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16577781943) (lf 828752501724708890) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433735) (lf 126452897923174) (lf 1433735) (lf 1433735)) (node (lf 3959857203) (lf 15302393920) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038389123694614) (lf 1130511271360757822) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3211543) (lf 8781650069469870669862) (lf 3211543) (lf 3211543))) (node (node (lf 18143619751945) (lf 9150566928849641881624) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 9150593983432754987092) (lf 1564735) (lf 1564735)) (node (lf 123710025162959) (lf 1044919782924828680) (lf 123710025162959) (lf 123710025162959)) (lf 3227993)) (node (node (lf 87046201075363972919787536) (lf 963869284760207412) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377215173) (lf 138001863180296) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835915977) (lf 8781397853597086302220) (lf 136904835915977) (lf 136904835915977)) (lf 116559776374868))) (node (node (node (lf 1105927) (lf 125357748445256) (lf 1105927) (lf 1105927)) (node (lf 10994520702000933650442) (lf 981894675969933370) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027448523) (lf 1103473179177041956) (lf 14027448523) (lf 14027448523)) (node (lf 2056381) (lf 828752502127362080) (lf 2056381) (lf 2056381))) (node (node (lf 5436219409) (lf 98966247473176) (lf 5436219409) (lf 5436219409)) (node (lf 9002839869819446395028) (lf 8043744296414825070664) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120885273) (lf 138003608223814) (lf 8120885273) (lf 8120885273)) (node (lf 3309861) (lf 909831590682116158) (lf 3309861) (lf 3309861))) (node (node (lf 10404368998033136959498) (lf 900819992575541302) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 864796144030826654) (lf 15302574166) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025113761) (lf 101166210138120) (lf 123710025113761) (lf 123710025113761)) (lf 3424633)) (node (node (lf 1335331) (lf 981884780365168694) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 1130500272888872972) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040706222) (lf 720657308937617428) (lf 16040706222) (lf 16040706222)) (lf 112162266734644))) (node (node (node (lf 1269899) (lf 116557293273172) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 1035947767908483130) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 137999849930790) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195139) (lf 936836688792567840) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 8486367048604578218008) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220161190) (lf 126457259802696) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909840411) (lf 792710503452475400) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424565) (lf 1044957171689521246) (lf 3424565) (lf 3424565))) (node (node (lf 14832377997) (lf 1671340) (lf 14832377997) (lf 14832377997)) (node (lf 106115557105825) (lf 15302656096) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108474425541) (lf 12348604424) (lf 128108474425541) (lf 128108474425541)) (lf 94568201642008)) (node (node (lf 11611185315) (lf 9150449851752004452406) (lf 11611185315) (lf 11611185315)) (node (lf 7047028805) (lf 134700912082966) (lf 7047028805) (lf 7047028805)) (node (lf 2007267) (lf 87965628104726) (lf 2007267) (lf 2007267)) (lf 900819990092513334)))) (node (node (node (node (lf 1138823) (lf 119855827861562) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 117659958689846) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 1130493676758532122) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147479) (lf 936853181466918934) (lf 8121147479) (lf 8121147479))) (node (node (lf 647199) (lf 123154363039840) (lf 647199) (lf 647199)) (node (lf 8781505959783715651750) (lf 112163071967296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 117112149942421) (lf 1130517867491098672) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293453) (lf 855775193363628070) (lf 3293453) (lf 3293453))) (node (node (lf 84022336846697872777953286) (lf 9150539907251877609496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9150449853405433594008) (lf 15302492286) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 53332690034775) (lf 90162369576968) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162439) (lf 1044949469739221062) (lf 3162439) (lf 3162439))) (node (node (lf 12819112095) (lf 12080070708) (lf 12819112095) (lf 12819112095)) (node (lf 46734143692867) (lf 137999044263944) (lf 46734143692867) (lf 46734143692867)) (node (lf 1071984270166999206) (lf 127550328717320) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 1116976279532273688))) (node (node (node (lf 2483134469) (lf 125357211574336) (lf 2483134469) (lf 2483134469)) (node (lf 15637880997) (lf 112163071459386) (lf 15637880997) (lf 15637880997)) (node (lf 990906280989720716) (lf 1130496975696117792) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 141303956300009) (lf 8781397861293667696666) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1695919) (lf 136348502573176) (lf 1695919) (lf 1695919)) (node (lf 12148170899) (lf 12885934144) (lf 12148170899) (lf 12148170899)) (node (lf 16510542034) (lf 1130525565012131902) (lf 16510542034) (lf 16510542034)) (node (lf 3326231) (lf 101166881488944) (lf 3326231) (lf 3326231))) (node (node (lf 101715631349909) (lf 123155503644696) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823350956063) (lf 125358553677908) (lf 69823350956063) (lf 69823350956063)) (node (lf 1008928926708973726) (lf 855771894291628040) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3277151)) (node (node (lf 106113677910169) (lf 123157382692916) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111747289221) (lf 134704133701640) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016101) (lf 1044936278015803404) (lf 16712016101) (lf 16712016101)) (lf 123156846174304))) (node (node (node (lf 581639) (lf 109960223506504) (lf 581639) (lf 581639)) (node (lf 94569476931722) (lf 119860458373178) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714443) (lf 138001058660388) (lf 16040714443) (lf 16040714443)) (node (lf 1153058959936684220) (lf 792721500045443104) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 11879587985) (lf 8264961083723387158552) (lf 11879587985) (lf 11879587985)) (node (lf 30239992635415) (lf 9150548940839411433544) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120868937) (lf 1130517869235929162) (lf 8120868937) (lf 8120868937)) (node (lf 3260711) (lf 107764488126532) (lf 3260711) (lf 3260711))) (node (node (lf 14698111123) (lf 119858310889530) (lf 14698111123) (lf 14698111123)) (node (lf 175926223028272) (lf 14362329174) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564942032) (lf 999890383049900040) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3219847)) (node (node (lf 11208532131) (lf 12214288438) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 1130514566540247052) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 909393) (lf 855785094202769428) (lf 909393) (lf 909393)) (lf 981883684142137396))) (node (node (node (lf 1206973497100812292) (lf 1035945571099918422) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3154468903) (lf 15033172026) (lf 3154468903) (lf 3154468903)) (node (lf 941365585509941392) (lf 1130531060959739942) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3285391) (lf 828755800930730020) (lf 3285391) (lf 3285391))) (node (node (lf 10182981044251920580612) (lf 7822320290746845429784) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953526455) (lf 14228750420) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675210) (lf 909804095508938760) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408183) (lf 936853181466984510) (lf 3408183) (lf 3408183))) (node (node (lf 990895282853200020) (lf 1117009267364134996) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 141300197630113) (lf 15033417824) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099005867797004452) (lf 127555697704968) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 819738704125280280)) (node (node (lf 125906229436579) (lf 1026930678417653814) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416009) (lf 137999849668630) (lf 5436416009) (lf 5436416009)) (node (lf 2023635) (lf 90164651393046) (lf 2023635) (lf 2023635)) (lf 963870385144250422))))) (node (node (node (node (node (lf 286725) (lf 1035927979182309430) (lf 286725) (lf 286725)) (node (lf 15369412773) (lf 981896881167351862) (lf 15369412773) (lf 15369412773)) (node (lf 13960290500) (lf 138001460477974) (lf 13960290500) (lf 13960290500)) (node (lf 1859795) (lf 1071947978161569814) (lf 1859795) (lf 1859795))) (node (node (lf 11611021453) (lf 117656804900950) (lf 11611021453) (lf 11611021453)) (node (lf 7449600047) (lf 126452293746746) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 1130511270018580522) (lf 14430150867) (lf 14430150867)) (node (lf 3383707) (lf 765703200816054310) (lf 3383707) (lf 3383707))) (node (node (lf 14295408787) (lf 109961363914776) (lf 14295408787) (lf 14295408787)) (node (lf 136901614297241) (lf 14362968150) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101305051) (lf 747678904554258440) (lf 15101305051) (lf 15101305051)) (node (lf 3277119) (lf 8191291221909447508030) (lf 3277119) (lf 3277119))) (node (node (lf 2214846491) (lf 14631141466) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933327044768) (lf 16644866168) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731273482279) (lf 999903577189629960) (lf 57731273482279) (lf 57731273482279)) (lf 900803497418096664))) (node (node (node (lf 1335435) (lf 136348502523962) (lf 1335435) (lf 1335435)) (node (lf 15503646887) (lf 1026943872557383734) (lf 15503646887) (lf 15503646887)) (node (lf 981896882577490058) (lf 1130507970409906202) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7986798679) (lf 111055641034774) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 1867915) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 963875881829974080) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002017000365523092) (lf 16443179078) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260687) (lf 909818389160575014) (lf 3260687) (lf 3260687))) (node (node (lf 1253401) (lf 8486466127796380549144) (lf 1253401) (lf 1253401)) (node (lf 1414162721943142426) (lf 1026938377012428884) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364451359) (lf 4697800712) (lf 69825364451359) (lf 69825364451359)) (node (lf 3342663) (lf 8781695136252470034526) (lf 3342663) (lf 3342663))) (node (node (lf 999903581619609754) (lf 13691682868) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125907571876035) (lf 138000118136840) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121032807) (lf 1044957166320730120) (lf 8121032807) (lf 8121032807)) (lf 100067101958198))) (node (node (node (lf 10000375941) (lf 105562176995392) (lf 10000375941) (lf 10000375941)) (node (lf 127555698294950) (lf 125357210992698) (lf 127555698294950) (lf 127555698294950)) (node (lf 7449747535) (lf 1130511269347491872) (lf 7449747535) (lf 7449747535)) (node (lf 9445854497302812360888) (lf 999900282681540634) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3288473613) (lf 963864888458526744) (lf 3288473613) (lf 3288473613)) (node (lf 169328347856932) (lf 112163608838216) (lf 169328347856932) (lf 169328347856932)) (node (lf 8120885333) (lf 1130517868833275972) (lf 8120885333) (lf 8120885333)) (node (lf 3178785) (lf 936845484885590064) (lf 3178785) (lf 3178785))) (node (node (lf 12349341849) (lf 1117018062114979864) (lf 12349341849) (lf 12349341849)) (node (lf 96114251522628260181950494) (lf 9150566962934502342742) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6510338129) (lf 1044923081459761160) (lf 6510338129) (lf 6510338129)) (lf 3424615)) (node (node (lf 15100813465) (lf 136351522422836) (lf 15100813465) (lf 15100813465)) (node (lf 8412634141899923931268) (lf 138004279394312) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523735143) (lf 999876089399001100) (lf 8523735143) (lf 8523735143)) (lf 136350985707640))) (node (node (node (lf 9740205143287027277830) (lf 136353133158520) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318390243469) (lf 125358553333818) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223433) (lf 1130534359360454692) (lf 6510223433) (lf 6510223433)) (node (lf 1720444884026638398) (lf 1071957877122252832) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1543675923) (lf 864774695634288664) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 123158724870216) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120967193) (lf 1130534362313244752) (lf 8120967193) (lf 8120967193)) (node (lf 3309867) (lf 1071964475802632260) (lf 3309867) (lf 3309867))) (node (node (lf 10403094669) (lf 12886310976) (lf 10403094669) (lf 10403094669)) (node (lf 106115691389105) (lf 15302606938) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214430625952) (lf 882802288551657480) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3441023)) (node (node (lf 12013854883) (lf 7822284278442500816950) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 137998641578004) (lf 5436416071) (lf 5436416071)) (node (lf 663601) (lf 7674701299961603538964) (lf 663601) (lf 663601)) (lf 12080701492)))) (node (node (node (node (lf 548899) (lf 1116992772206690358) (lf 548899) (lf 548899)) (node (lf 125906229436549) (lf 7896161326730020814902) (lf 125906229436549) (lf 125906229436549)) (node (lf 127557309112516) (lf 134703730999318) (lf 127557309112516) (lf 127557309112516)) (node (lf 2040053) (lf 104465953177622) (lf 2040053) (lf 2040053))) (node (node (lf 13758472325) (lf 14630871130) (lf 13758472325) (lf 13758472325)) (node (lf 16040468655) (lf 918844288031850560) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 1130525563669954602) (lf 14698602707) (lf 14698602707)) (node (lf 3260681) (lf 855785095410728998) (lf 3260681) (lf 3260681))) (node (node (lf 117108257235077) (lf 1008918476918358040) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416622745) (lf 119860458668122) (lf 12416622745) (lf 12416622745)) (node (lf 15101305045) (lf 882786895388639240) (lf 15101305045) (lf 15101305045)) (node (lf 3440961) (lf 936856480001867844) (lf 3440961) (lf 3440961))) (node (node (lf 2080595991) (lf 1867948) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1117019159881777254) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 936856480001851400) (lf 61029808136231) (lf 61029808136231)) (lf 963853892469833752))) (node (node (node (lf 1597603) (lf 112163072041024) (lf 1597603) (lf 1597603)) (node (lf 12416508069) (lf 15302311990) (lf 12416508069) (lf 12416508069)) (node (lf 112713566560397) (lf 1130517866014703642) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130775) (lf 130849266253846) (lf 16712130775) (lf 16712130775))) (node (node (lf 1433739) (lf 15435874315) (lf 1433739) (lf 1433739)) (node (lf 12953460881) (lf 123158187999296) (lf 12953460881) (lf 12953460881)) (node (lf 6376054807) (lf 138003608961118) (lf 6376054807) (lf 6376054807)) (node (lf 3227925) (lf 1071947978161831974) (lf 3227925) (lf 3227925))) (node (node (lf 18143619768329) (lf 8265123213309972791320) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685058221) (lf 963886876946251860) (lf 12685058221) (lf 12685058221)) (node (lf 123710025195735) (lf 792718200033984520) (lf 123710025195735) (lf 123710025195735)) (lf 3244369)) (node (node (lf 10625612834976808763408) (lf 1026938374864945204) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 117111747322053) (lf 134702925594632) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835916005) (lf 6272640659568023879692) (lf 136904835916005) (lf 136904835916005)) (lf 109962706608200))) (node (node (node (lf 13221666949) (lf 963880280480464968) (lf 13221666949) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 105561572507706) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989319) (lf 1130525562998865952) (lf 6375989319) (lf 6375989319)) (node (lf 2056411) (lf 1071941381092065306) (lf 2056411) (lf 2056411))) (node (node (lf 5435957257) (lf 1116987275789402136) (lf 5435957257) (lf 5435957257)) (node (lf 103916265447573) (lf 116561655005256) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510272537) (lf 134704133701702) (lf 6510272537) (lf 6510272537)) (node (lf 3178789) (lf 8560226095687728234544) (lf 3178789) (lf 3178789))) (node (node (lf 50031738740763) (lf 10201579544) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935550638) (lf 9150593984532266614870) (lf 105565935550638) (lf 105565935550638)) (node (lf 1585320401457250336) (lf 909817289648668680) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3252619)) (node (node (lf 123708011454617) (lf 112162400321590) (lf 123708011454617) (lf 123708011454617)) (node (lf 47834058006599) (lf 1130493675819008012) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040902862) (lf 855765297221779476) (lf 16040902862) (lf 16040902862)) (lf 98965375107124))) (node (node (node (lf 352267) (lf 1035944471588290644) (lf 352267) (lf 352267)) (node (lf 846771849111306380) (lf 14362001466) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709085573321) (lf 138001058676774) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303889002688) (lf 882793492593016864) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12013707411) (lf 83571339903000) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287311026) (lf 15302459464) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 12691900407449786155032) (lf 666609712007053320) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 3309873) (lf 127555697705030) (lf 3309873) (lf 3309873))) (node (node (lf 12684894357) (lf 1117002670294368328) (lf 12684894357) (lf 12684894357)) (node (lf 141300197744801) (lf 14630764634) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789603) (lf 1044931877552914440) (lf 15369789603) (lf 15369789603)) (lf 105562176487435)) (node (node (lf 8338730055520019054755) (lf 1026926280371077174) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259986953) (lf 1130507970007253012) (lf 57729259986953) (lf 57729259986953)) (node (lf 1666396739890462770) (lf 1044916484390305812) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 100064618299446)))) (node (node (node (node (lf 1204357) (lf 116557292929082) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 954863185017077814) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175256455500754599946) (lf 138004279394326) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023543) (lf 127555697704982) (lf 2023543) (lf 2023543))) (node (node (lf 385041) (lf 1035951068658057312) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 1008918479602712640) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 1130507971886301232) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 936849888703545382) (lf 3195149) (lf 3195149))) (node (node (lf 14295670933) (lf 1026937273474252824) (lf 14295670933) (lf 14295670933)) (node (lf 16711688377) (lf 126459139686502) (lf 16711688377) (lf 16711688377)) (node (lf 1810645) (lf 999880487445102600) (lf 1810645) (lf 1810645)) (node (lf 3178821) (lf 1044946171204288582) (lf 3178821) (lf 3178821))) (node (node (lf 6375596055) (lf 1026920782678638644) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 137998641561608) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777063) (lf 111055641034760) (lf 131407277777063) (lf 131407277777063)) (lf 1035911486239457304))) (node (node (node (lf 2483101701) (lf 981890281211904064) (lf 2483101701) (lf 2483101701)) (node (lf 15637880999) (lf 12214845494) (lf 15637880999) (lf 15637880999)) (node (lf 936861435992506508) (lf 1130493677161185312) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577650871) (lf 828753601236353050) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695879) (lf 126453166358630) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 125357211500608) (lf 3959873587) (lf 3959873587)) (node (lf 135254830145746) (lf 138001460543550) (lf 135254830145746) (lf 135254830145746)) (node (lf 3227927) (lf 855785095679164458) (lf 3227927) (lf 3227927))) (node (node (lf 2214797333) (lf 981868290106933272) (lf 2214797333) (lf 2214797333)) (node (lf 35738356244535) (lf 1008922873220038740) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025162911) (lf 738678302235164680) (lf 123710025162911) (lf 123710025162911)) (lf 3277145)) (node (node (lf 10805829785) (lf 8265123228703135580212) (lf 10805829785) (lf 10805829785)) (node (lf 117111478853765) (lf 16442245128) (lf 117111478853765) (lf 117111478853765)) (node (lf 16712016103) (lf 792710504929165324) (lf 16712016103) (lf 16712016103)) (lf 116559776407636))) (node (node (node (lf 73735) (lf 1035937874518523976) (lf 73735) (lf 73735)) (node (lf 96218878664867) (lf 1008916274136809530) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966989007) (lf 1130494776941264932) (lf 14966989007) (lf 14966989007)) (node (lf 2105565) (lf 738678304516898848) (lf 2105565) (lf 2105565))) (node (node (lf 10805715085) (lf 819738698957897752) (lf 10805715085) (lf 10805715085)) (node (lf 9002857884217955877012) (lf 8265105225299742343240) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510256201) (lf 134705744511046) (lf 6510256201) (lf 6510256201)) (node (lf 3162407) (lf 999903583229689918) (lf 3162407) (lf 3162407))) (node (node (lf 10404369013426501148682) (lf 954863188104085558) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 105015575691422) (lf 125358687895638) (lf 105015575691422) (lf 105015575691422)) (node (lf 141302345490593) (lf 882796790993436680) (lf 141302345490593) (lf 141302345490593)) (lf 3449251)) (node (node (lf 2617548835) (lf 1008906378532044854) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 138001058463756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407076245678) (lf 828753600833699860) (lf 131407076245678) (lf 131407076245678)) (lf 954862086109429812))) (node (node (node (lf 1400971) (lf 981902375571374166) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 14630469690) (lf 3288719399) (lf 3288719399)) (node (lf 123709085524113) (lf 1130514568285077542) (lf 123709085524113) (lf 123709085524113)) (node (lf 3219847) (lf 1044923081460072480) (lf 3219847) (lf 3219847))) (node (node (lf 945853788618653843) (lf 105563317338136) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 106115288719541) (lf 1035937873914544200) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245066907) (lf 101164465094664) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506485) (lf 1071978769453793374) (lf 3506485) (lf 3506485))) (node (node (lf 12684796045) (lf 963886880033259604) (lf 12684796045) (lf 12684796045)) (node (lf 106115288670369) (lf 125359358984288) (lf 106115288670369) (lf 106115288670369)) (node (lf 125909316706469) (lf 111063023042568) (lf 125909316706469) (lf 125909316706469)) (lf 94568201674776)) (node (node (lf 12148056227) (lf 864791192469504054) (lf 12148056227) (lf 12148056227)) (node (lf 4899512329) (lf 137999446966294) (lf 4899512329) (lf 4899512329)) (node (lf 2007251) (lf 999887084514967574) (lf 2007251) (lf 2007251)) (lf 112162400952374)))) (node (node (node (node (lf 1204359) (lf 119856096297018) (lf 1204359) (lf 1204359)) (node (lf 12282290339) (lf 963870384271835190) (lf 12282290339) (lf 12282290339)) (node (lf 120410416439491) (lf 1130494776270176282) (lf 120410416439491) (lf 120410416439491)) (node (lf 8121147447) (lf 999903577189629974) (lf 8121147447) (lf 8121147447))) (node (node (lf 647215) (lf 123154631475296) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 1026937276158607424) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 1130525564072607792) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326221) (lf 8191210143922015158310) (lf 3326221) (lf 3326221))) (node (node (lf 84023517438318590189256710) (lf 954846692342661144) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576050203) (lf 15436709990) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 96760244649992) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211591) (lf 1044957166320730182) (lf 3211591) (lf 3211591))) (node (node (lf 14966595743) (lf 105565196386356) (lf 14966595743) (lf 14966595743)) (node (lf 11953868501719538221060) (lf 137999446966280) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108013067185963174) (lf 130849266253832) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 1116976279800709144))) (node (node (node (lf 4630618117) (lf 1035933476740448320) (lf 4630618117) (lf 4630618117)) (node (lf 15637881009) (lf 954868679756480570) (lf 15637881009) (lf 15637881009)) (node (lf 1695823) (lf 1130500274231050272) (lf 1695823) (lf 1695823)) (node (lf 141303956299961) (lf 8781415875692177211418) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 7600842271574581133446) (lf 810742501127651352) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 1116998269160849472) (lf 12282388643) (lf 12282388643)) (node (lf 16510599383) (lf 1130531062570352702) (lf 16510599383) (lf 16510599383)) (node (lf 3162395) (lf 999900284157935664) (lf 3162395) (lf 3162395))) (node (node (lf 101165808427156) (lf 9150593950447406153752) (lf 101165808427156) (lf 101165808427156)) (node (lf 34638576148527) (lf 1035944470984310868) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008928926708908190) (lf 882793492458504200) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3318163)) (node (node (lf 123705863954585) (lf 1008905281033994292) (lf 123705863954585) (lf 123705863954585)) (node (lf 125907840311429) (lf 138002668584968) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241481) (lf 1071957875780075532) (lf 15638241481) (lf 15638241481)) (lf 1409159))) (node (node (node (lf 1368199) (lf 117661435486294) (lf 1368199) (lf 1368199)) (node (lf 95668988559498) (lf 123158993305658) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040845519) (lf 1130507971080994852) (lf 16040845519) (lf 16040845519)) (node (lf 69826438225983) (lf 855785095008075808) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14027071633) (lf 1026920780799590424) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 963880279876485192) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704851481) (lf 1130525565817438282) (lf 5704851481) (lf 5704851481)) (node (lf 3309863) (lf 909834889216999492) (lf 3309863) (lf 3309863))) (node (node (lf 981871590588432522) (lf 123156845822010) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926223028256) (lf 1117010363788755030) (lf 175926223028256) (lf 175926223028256)) (node (lf 1013431976714698912) (lf 1044926379994693640) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3416479)) (node (node (lf 11476967587) (lf 1116992771199549494) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 1130517865075179532) (lf 1646665) (lf 1646665)) (node (lf 909361) (lf 101165002440724) (lf 909361) (lf 909361)) (lf 1008905281637974068))) (node (node (node (lf 1206973497100812292) (lf 1035945571368353878) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4228243499) (lf 123153758814266) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 1130534359494672422) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293443) (lf 855785095276511268) (lf 3293443) (lf 3293443))) (node (node (lf 10268876947) (lf 7896107267041817853976) (lf 10268876947) (lf 10268876947)) (node (lf 106115288719513) (lf 981902380201885782) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956933029675162) (lf 81365337014280) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3424567) (lf 999903577189695550) (lf 3424567) (lf 3424567))) (node (node (lf 990895282853200012) (lf 1035945573582946390) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 7121298999747529801888) (lf 1117015861346893920) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9003056068993060733092) (lf 130854232637448) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 819738704393715736)) (node (node (lf 12148121765) (lf 109963377180726) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874249) (lf 138000118136854) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023603) (lf 101166210138134) (lf 2023603) (lf 2023603)) (lf 981884783653765174))))) (node (node (node (node (node (lf 548869) (lf 12214919222) (lf 548869) (lf 548869)) (node (lf 15369281669) (lf 125358017265718) (lf 15369281669) (lf 15369281669)) (node (lf 127557309112516) (lf 138001863180310) (lf 127557309112516) (lf 127557309112516)) (node (lf 1859763) (lf 999892582073188374) (lf 1859763) (lf 1859763))) (node (node (lf 13758505101) (lf 117657073336406) (lf 13758505101) (lf 13758505101)) (node (lf 11879702699) (lf 16643981370) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 138000118366250) (lf 14698586323) (lf 14698586323)) (node (lf 3178761) (lf 8191120071929467584550) (lf 3178761) (lf 3178761))) (node (node (lf 10268876933) (lf 9150485864056349065240) (lf 10268876933) (lf 10268876933)) (node (lf 12953526453) (lf 117661435412566) (lf 12953526453) (lf 12953526453)) (node (lf 14832853205) (lf 792714901499052040) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 8560289153779092930622) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 125359359361120) (lf 2214846487) (lf 2214846487)) (node (lf 9445602263833815416992) (lf 1867902) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029942616135) (lf 1044939574134423560) (lf 61029942616135) (lf 61029942616135)) (lf 112160387686424))) (node (node (node (lf 1597579) (lf 9060728890) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 123157516910646) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982089117834) (lf 1130511268944838682) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986798647) (lf 114354578571286) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433745) (lf 136354743771256) (lf 1433745) (lf 1433745)) (node (lf 12953460911) (lf 119859653066816) (lf 12953460911) (lf 12953460911)) (node (lf 1098999269653250196) (lf 16845832262) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3293455) (lf 936839987327451174) (lf 3293455) (lf 3293455))) (node (node (lf 18143619768341) (lf 117657945423896) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559221) (lf 8486466160781729382484) (lf 12953559221) (lf 12953559221)) (node (lf 105784551419033653416149022) (lf 114354578178056) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195211)) (node (node (lf 1318945) (lf 116560312827956) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 138000520839176) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047274569) (lf 76970511745036) (lf 7047274569) (lf 7047274569)) (lf 100067101990966))) (node (node (node (lf 11074117765) (lf 105562445430848) (lf 11074117765) (lf 11074117765)) (node (lf 127555698294948) (lf 1035933474257109050) (lf 127555698294948) (lf 127555698294948)) (node (lf 5302214727) (lf 137999447277600) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315284664) (lf 8781505947684724785178) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5435957261) (lf 1008900884732313624) (lf 5435957261) (lf 5435957261)) (node (lf 169328347856916) (lf 7896161336625625464904) (lf 169328347856916) (lf 169328347856916)) (node (lf 5839167513) (lf 1130525565414785092) (lf 5839167513) (lf 5839167513)) (node (lf 3211553) (lf 999895880608301104) (lf 3211553) (lf 3211553))) (node (node (lf 101165808427156) (lf 125354527146008) (lf 101165808427156) (lf 101165808427156)) (node (lf 106115691372719) (lf 981902374967394390) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510338081) (lf 101166075904008) (lf 6510338081) (lf 6510338081)) (lf 3285391)) (node (node (lf 12953329809) (lf 12080627764) (lf 12953329809) (lf 12953329809)) (node (lf 8412670170696942895236) (lf 138004682096648) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927759) (lf 1044912086343794700) (lf 7449927759) (lf 7449927759)) (lf 11543830654))) (node (node (node (lf 1138699) (lf 963886877550231636) (lf 1138699) (lf 1138699)) (node (lf 846773498580123812) (lf 116556688949306) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12396644407632502259728) (lf 1130496976098770982) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17249018081) (lf 7674701306558673305632) (lf 17249018081) (lf 17249018081))) (node (node (lf 1812111379) (lf 112160387055640) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 9150593976835685220424) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120770585) (lf 1130531064717836382) (lf 8120770585) (lf 8120770585)) (node (lf 3178801) (lf 111063023042630) (lf 3178801) (lf 3178801))) (node (node (lf 12684845205) (lf 112163609215048) (lf 12684845205) (lf 12684845205)) (node (lf 106115691389089) (lf 125358956331098) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913024067) (lf 96761721257992) (lf 6913024067) (lf 6913024067)) (lf 3506559)) (node (node (lf 15235080355) (lf 7896071254737473241142) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 1130496974890811412) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047094321) (lf 882786895523250196) (lf 7047094321) (lf 7047094321)) (lf 1116991672695062580)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618856502) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 1026937275487518774) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 138002265882646) (lf 1663051) (lf 1663051)) (node (lf 2007269) (lf 12348604438) (lf 2007269) (lf 2007269))) (node (node (lf 13758734477) (lf 119855828156506) (lf 13758734477) (lf 13758734477)) (node (lf 11745452199) (lf 1026930679088742464) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 1130531061228175402) (lf 14430134467) (lf 14430134467)) (node (lf 3293449) (lf 882806693175001126) (lf 3293449) (lf 3293449))) (node (node (lf 117110136316053) (lf 13691453464) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622837) (lf 125359359623264) (lf 16711622837) (lf 16711622837)) (node (lf 15101305037) (lf 81368558239752) (lf 15101305037) (lf 15101305037)) (node (lf 3506497) (lf 999906875724578884) (lf 3506497) (lf 3506497))) (node (node (lf 4228112411) (lf 15436447846) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 16644030584) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798918) (lf 999906875724562440) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 981868290979348504))) (node (node (node (lf 7158066364012550996100) (lf 954868683179196480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637733541) (lf 125356540411958) (lf 15637733541) (lf 15637733541)) (node (lf 121510062301381) (lf 1130525562596212762) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712130743) (lf 999913472794427414) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695883) (lf 15436177510) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 1008911878103760960) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839052823) (lf 138004280049768) (lf 5839052823) (lf 5839052823)) (node (lf 3277077) (lf 8781559997477323096102) (lf 3277077) (lf 3277077))) (node (node (lf 2214797335) (lf 1026940572009185304) (lf 2214797335) (lf 2214797335)) (node (lf 1548469) (lf 1026943874570649684) (lf 1548469) (lf 1548469)) (node (lf 123710025195727) (lf 101165404733448) (lf 123710025195727) (lf 123710025195727)) (lf 3424599)) (node (node (lf 10625756950164884619280) (lf 8486466143189543338036) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907840344261) (lf 138001460477960) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608659657) (lf 828753600296828940) (lf 128108608659657) (lf 128108608659657)) (lf 13691617415))) (node (node (node (lf 13221798021) (lf 981894678989979720) (lf 13221798021) (lf 13221798021)) (node (lf 1342097980609806346) (lf 112163608395834) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 7449731143) (lf 1130531060557086752) (lf 7449731143) (lf 7449731143)) (node (lf 2105595) (lf 8781559990880253329434) (lf 2105595) (lf 2105595))) (node (node (lf 3288604689) (lf 918833290231054360) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424759972) (lf 9150539933640156676168) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120885321) (lf 138002668585030) (lf 8120885321) (lf 8120885321)) (node (lf 3195173) (lf 882809992917844030) (lf 3195173) (lf 3195173))) (node (node (lf 50031738707987) (lf 900818893063913524) (lf 50031738707987) (lf 50031738707987)) (node (lf 105565935550622) (lf 1008923972731666518) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025212113) (lf 765703198936973320) (lf 123710025212113) (lf 123710025212113)) (lf 3375481)) (node (node (lf 123708011454609) (lf 954863182198292534) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630151028807) (lf 1130494775330652172) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040902830) (lf 81368558256148) (lf 16040902830) (lf 16040902830)) (lf 864790093830291508))) (node (node (node (lf 614411) (lf 1117009264881107028) (lf 614411) (lf 614411)) (node (lf 846773498580074636) (lf 117656200593466) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 123709085556937) (lf 1130507971215212582) (lf 123709085556937) (lf 123709085556937)) (node (lf 3162371) (lf 7674728328156437577760) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 8043645190834743672856) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675685277862) (lf 1117018065336205384) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12691900401952093700120) (lf 76967290437640) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3375413) (lf 130854232637510) (lf 3375413) (lf 3375413))) (node (node (lf 14832378005) (lf 123158993928288) (lf 14832378005) (lf 14832378005)) (node (lf 106115557171377) (lf 1117012562812010586) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007363) (lf 104465953177608) (lf 15504007363) (lf 15504007363)) (lf 13691314187)) (node (node (lf 1351717) (lf 8486367065097252634678) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 1130534358286712852) (lf 5436416069) (lf 5436416069)) (node (lf 2023669) (lf 101165807435798) (lf 2023669) (lf 2023669)) (lf 100064886734902)))) (node (node (node (node (lf 1335429) (lf 117656804573242) (lf 1335429) (lf 1335429)) (node (lf 10847144912192639614982) (lf 8043744286519220420662) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113813212455107) (lf 138004682096662) (lf 113813212455107) (lf 113813212455107)) (node (lf 8523817079) (lf 130854232637462) (lf 8523817079) (lf 8523817079))) (node (node (lf 647185) (lf 1117015861950873696) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 125358017347648) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 138000521019440) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 999900283486847014) (lf 3244301) (lf 3244301))) (node (node (lf 7822230218758660702340) (lf 8486457120597125791768) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 136902151184537) (lf 1867980) (lf 136902151184537) (lf 136902151184537)) (node (lf 1810637) (lf 1044916484389896200) (lf 1810637) (lf 1810637)) (node (lf 3195205) (lf 1071967769371164742) (lf 3195205) (lf 3195205))) (node (node (lf 6375858207) (lf 8486322028001467220020) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 16441851912) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365787996386) (lf 114354578571272) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 10201653272))) (node (node (node (lf 4630585349) (lf 1008911878707740736) (lf 4630585349) (lf 4630585349)) (node (lf 12416589989) (lf 1116992771602710582) (lf 12416589989) (lf 12416589989)) (node (lf 990906280989769868) (lf 1103473178908606496) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2039929) (lf 747682205236772890) (lf 2039929) (lf 2039929))) (node (node (lf 1433759) (lf 16644137080) (lf 1433759) (lf 1433759)) (node (lf 12282405043) (lf 126456722931776) (lf 12282405043) (lf 12282405043)) (node (lf 14899929298) (lf 1130514569895690302) (lf 14899929298) (lf 14899929298)) (node (lf 3277079) (lf 1044936280029069354) (lf 3277079) (lf 3277079))) (node (node (lf 1677893641) (lf 1026943870544117784) (lf 1677893641) (lf 1677893641)) (node (lf 69823350956091) (lf 1035953272848695380) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926708973774) (lf 792721498568917000) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3342681)) (node (node (lf 12953329823) (lf 119858847760436) (lf 12953329823) (lf 12953329823)) (node (lf 125907571875973) (lf 16844898312) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257865) (lf 855785093665898508) (lf 15638257865) (lf 15638257865)) (lf 117659288002646))) (node (node (node (lf 188423) (lf 13422878792) (lf 188423) (lf 188423)) (node (lf 783720904639398026) (lf 125357747929146) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040730831) (lf 1130496975964553252) (lf 16040730831) (lf 16040730831)) (node (lf 2105533) (lf 828753601639006240) (lf 2105533) (lf 2105533))) (node (node (lf 11879456909) (lf 7084369463003828371480) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424645268) (lf 1026938376207122504) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120967253) (lf 138004279394374) (lf 8120967253) (lf 8120967253)) (node (lf 3211559) (lf 1044939579503476798) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897410068490) (lf 963870387358842934) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 126458199326806) (lf 1581121) (lf 1581121)) (node (lf 123709890896033) (lf 91264163037192) (lf 123709890896033) (lf 123709890896033)) (lf 3539321)) (node (node (lf 2885984291) (lf 125356539854902) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 1130507969470382092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407076245678) (lf 747678906701889556) (lf 131407076245678) (lf 131407076245678)) (lf 963869285364187188))) (node (node (node (lf 1663115) (lf 1008923973335646294) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 119855223881786) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322191048) (lf 1130517866820010022) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3227907) (lf 828753601907441700) (lf 3227907) (lf 3227907))) (node (node (lf 1220629) (lf 864774699795087384) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 136352864600136) (lf 12416639157) (lf 12416639157)) (node (lf 122610245001371) (lf 882782497342062600) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522869) (lf 882809985267433534) (lf 3522869) (lf 3522869))) (node (node (lf 846764701211852940) (lf 125358554054740) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 141300197695665) (lf 126458870415456) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108474179749) (lf 114361557975048) (lf 128108474179749) (lf 128108474179749)) (lf 810731504870522904)) (node (node (lf 15369281699) (lf 918844287360761910) (lf 15369281699) (lf 15369281699)) (node (lf 57729259970569) (lf 137999715434518) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056439) (lf 1044923081459761174) (lf 2056439) (lf 2056439)) (lf 954863185621057590)))) (node (node (node (node (lf 1335431) (lf 123154362794042) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 8265123229802647207990) (lf 15503515811) (lf 15503515811)) (node (lf 8043708269824413548682) (lf 1130496975293464602) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523800679) (lf 1044939574134423574) (lf 8523800679) (lf 8523800679))) (node (node (lf 81605370723245044590002182) (lf 126459139121254) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477585) (lf 116561118134336) (lf 4362477585) (lf 4362477585)) (node (lf 1098999269653364932) (lf 1130531061630828592) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162383) (lf 8560145025396877279270) (lf 3162383) (lf 3162383))) (node (node (lf 84023517546404981246148614) (lf 8043744270026546003992) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 32439015923739) (lf 16644669560) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701911) (lf 12348211208) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227975) (lf 1071978764487606342) (lf 3227975) (lf 3227975))) (node (node (lf 12819095707) (lf 1026930678283436084) (lf 12819095707) (lf 12819095707)) (node (lf 11953868501719538221060) (lf 137999715434504) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108016365787996326) (lf 1044946171204288520) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 83571944439832))) (node (node (node (lf 2483200005) (lf 12885426187) (lf 2483200005) (lf 2483200005)) (node (lf 101166882275492) (lf 963875879145439290) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436465227) (lf 138001058627616) (lf 5436465227) (lf 5436465227)) (node (lf 136905775456441) (lf 855785094605422618) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1187857) (lf 94568201011224) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 963882483865796680) (lf 12282388627) (lf 12282388627)) (node (lf 135254830145746) (lf 1130534361105285182) (lf 135254830145746) (lf 135254830145746)) (node (lf 3195163) (lf 1044936280431722544) (lf 3195163) (lf 3195163))) (node (node (lf 10738671764) (lf 1008889887871205400) (lf 10738671764) (lf 10738671764)) (node (lf 69823216705591) (lf 14228111444) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926440472734) (lf 87965628104712) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3440993)) (node (node (lf 123708011454623) (lf 1035953270701211700) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182341) (lf 134705073340424) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712016073) (lf 8560145011103226118156) (lf 16712016073) (lf 16712016073)) (lf 1409035))) (node (node (node (lf 9739988966106397196292) (lf 15302492295) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292645) (lf 1671226) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978771065200842) (lf 137999715713060) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1720444884563640414) (lf 101165807747104) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14027202705) (lf 8486322012608304431128) (lf 14027202705) (lf 14027202705)) (node (lf 65424633159703) (lf 8265123239698251857992) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120868889) (lf 1130534361910591562) (lf 8120868889) (lf 8120868889)) (node (lf 3162411) (lf 936856486981271620) (lf 3162411) (lf 3162411))) (node (node (lf 10805797013) (lf 1409082) (lf 10805797013) (lf 10805797013)) (node (lf 175926222913568) (lf 1026943874973302874) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564941984) (lf 1071947978161569800) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359103)) (node (node (lf 12013838499) (lf 100064014319670) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 1130525561656688652) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944113) (lf 936849887495585812) (lf 7449944113) (lf 7449944113)) (lf 125356406267956))) (node (node (node (lf 1206973497100812292) (lf 14362402902) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449468971) (lf 1867834) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322158224) (lf 1130500274902138922) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3318163) (lf 936838887815823396) (lf 3318163) (lf 3318163))) (node (node (lf 99516071190675) (lf 8043681219631762702360) (lf 99516071190675) (lf 99516071190675)) (node (lf 136902151184567) (lf 1008923977966157910) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029609626) (lf 693635708220506120) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359035) (lf 1044939574134489150) (lf 3359035) (lf 3359035))) (node (node (lf 990895282450497676) (lf 14362706006) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 9445602264933595545776) (lf 15436906598) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1099004218327990436) (lf 882809985133166600) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 83572212318232)) (node (node (lf 11611185285) (lf 900819989488533558) (lf 11611185285) (lf 11611185285)) (node (lf 7047028745) (lf 138000520839190) (lf 7047028745) (lf 7047028745)) (node (lf 2056419) (lf 855775192826560534) (lf 2056419) (lf 2056419)) (lf 1008906381149601846))))))
set_option maxRecDepth 524288 in
private def p31250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e8c35180bd087a027a7dcc5791fce0984648827b00da01640d18ce91f4a027c35186790db225b416c8fb89f933f146508fd718a203245e34fb99f720d327e2c34f18ca31f40ea8fe700e215e4329829d04ce0a4412e80291f9630cc0358fc517de033c6288fd119613f161488fe700e2097400f8089087a3e9405e81a319d12fbe13a8059013e3ebc35183570cf20d3436c82d904250d3e7f3857904c609946488ca100da09cc5f781830346066c6748c1718a23e9402b80cf013e1a8c33c86d9069e31f47d78fbd92da3eae1ab82d906990d3e5f781831fce15e41318c9100da09946508273034633a47d28c1700ae066c62880cf013e1a7c33886e705420d5c1a7834c9f4f19347d58faf19ca3e947d34fbb831a046a5f7cfbb05b23f9c2bc826519422f1c06580551f8a31441318c9104e63ef41a8829502d631f45f7896d00661b54338868700be04a460b4fbd9f8a3ef27ddcfc518a23eec1a64fc5978e3f9c2bc826319223fac14a8c7d03b20994650827300da3f141a683571f913f167f3857904ca32841318c9103b209cc16c8fc5182d3d8e1508f6304253fae0d38fe70af20994329864f06aa0d4417d83869fcf3f9c0558fea9fcf2f842bc8fe51fae314406180690ca63f9c648826d1fd6068c0cf8ce9182e30cc7f6812d178d3fb602b8fa51f663f3404f827b045631f27f5c5791fca0a2c7dc83509fd31d6c35f4fe797c215e47f28fd718a2030c7d9828b00d2193412f825d18ca00a4016803b1f9630cc03d86930ce21af47f383510172068c2138ce9182e337c07484f302a53f9e2bc8fb91fcb194c7f1c26b04de01d41488fe0811315e432980a1014a029c1a882ab011209ac1378fe183ba0972044c579014a029c1a882ab19420d5c7d080a90142194c327864d0112036406a842319ca31441c38bc719be3ecc173805500de31f413a8faa9fbf066c32685410a6e02ec0e5835094db1934216842b19b23324672805b08820e2c1ef8fdb19d2116429e85410a8612a45364fdd8eb21c6a7edc44100b6064404f869f0d4619c433c87290e3e119c28d83d49fb31afc3ad86a09faf066c145836906a13f3607480571f993f5604f8fad0d893f4e1aa828b070d3e8e30185f700ba0bbc7d14fd183360d9c1a84fcf81d2027c7e6c69f0d421a8c33886750cf21b1435f86b5035e054c28d811c9f97067c7ce4fc99f8e04b460b4fc7819e3ecc02c81ad0d8a1b2433886790d3e1b54345809f042a01941e78cd89f8b016410986d50ce21a1c0658fb31f8a04b4001805e9f8b0164096811b04261adc3a386da9f87046c02f86b10eb21a1a7e0c6c71f7f1d6c3554fbd98a23eee1b38cb09f730d946584fb180ea3ec27dbc42b08453d5e03b8f568af315e44c64fb58dba027c33f86a69f630a4412c4fa79e7e33a24b6c1d90425047e095811e8af319344b6834d0af202dc05d8271052a0a2c1488c7d1942324402c806d1f4e3ec4674853d039631447d9c187182d3ec60ca8c169f4f0d5c3268fa718a23eac6728f3f19d23e947d780cb178d3ebe150809f0dce3eb63ac869e9f57034c15086e70ce21a7c04f844119b13e9e32680cf05421b9c37586710cf61a7c365809f1f4a33a429e8543036115e64b6834d0ca6193c32685ff0be20d5405580b90346067c0cd8ce91f4e337c21383910af215fc11d8fa984720e1a7d3cc330c9a13cc4c24fa5889a33627d1c0b101660d527d0c0a5014e0d52797c38706a125b632785f70be23cbc7d08fa30c8633ac4b683e919b13e8e79785bb13213e867d085b913213e8632785f70be2190c4c84f9f840a3da27cec64d1f3701cc0ae4f2f869e18042ff85f70666305c7978ceb0b3212ec7cd84af19b13e6e2d2897c9e5f168c4c986171e5d0d3e1738cb0869b0d3c05b834c9f330a642eb80b906a13e5e30883ad0a26127a7bdcf7b0dfd079e308864683cb07940f3860a8b6718342d986429f2b021c21d4f938c2e198a7c8c2c71f1f1d447c6c75d0de13e2e30982b705a13e260d18351017614fa7c3c62f0c1a19a417f86468d0b1d7c34286ef058d3e1634287089f07188c3314f8183560d727bfc35d05c61c2437cc7610df11bce30884850a2a042c25046838de60d74341870c9efb1d7c7bdc7610ddd3de615882c69eef04641714f75839615927b9c6830dfa0b8a7b8c7550de53cde2ff85f31e6d3dbe195865a8e7f0a3c12b44818ea61d5439f447788ee02a42404f6d8c1e15e27b5c62306720b827b4c613060e0c9c1674f679632169458a464b8cce192a7b2cf5d1b460fa46cb4f638daa3d863ac86e69ebf0ca432d4f5d87f20f946cd4f5b8e423d663a386b683c302bc05a802e83bf077c0f0860a9eaf11642134f5588aa067429c4f538cd2192a7a8c62b0c913d3e28e854c9e9b143c21d4f4b8c1a192a7a4c5531e8f115423f4f4581b60aba536c3d508ce1c6c3ac8728897b17dc25c8a6c896f12f42fd84b69e8715642ab865a9e8315442a7865a9e7b2ee42798bc08a7701dc1c88f3c8a6f14ec05c85369e7f06742a984550a793cf62148453083d07ee10681fb005d3cee30085f51e73145c198865a9e6f0cac79ac5170cb53cce287865a9e6318242fd819f05d911d6236847501793cbe31c86610e9e3cb63b0875e9e571224245802e9e530ad419a83209e133c2477e858d1d393c9e0f1828f0451) (ReplayFast.packedGroup 6 0x61c0c68c18a03b2f5481e834f089601bc08f8579203a2ff403a829104ba40ec01481d317ea3f2c0678bf1030a2fba80ec2790ca6092460a823b04ce40bc7fcc5c5132530562ef8c1497ab30042bc9017207602ec0cd85f70c060bbc1a68bd5032a193480e8cac97ab15e480b903b052217dc30182ef069a0d5c1a7844b023e19343008c811ff22f540b08c2320863cfc65684f3208b12e42568b42a0870d3c08f85e1195540f62bc903d18d94106019805ea07b0d3c2bc811f207a2fec329904118720d9c1a6830106060bdc63d85a304762e8c13389931322257c46589510c2e04a41598f919f2218e2820c34f0af2047c5fd844b00de09e481f8c7b8bbe31ea81fc18704762e8c7e48c54a07b2fec225806f04f201d4148825904ba00a40f98fcb18aa30740c6903b18723f245d1503b8c0617dc0cd8fd105de0d5281ccc750b1a332a806d00d00fd40de3ad8694a06715e408f9033069d40d663b867b179d40ce2f085c518ee19ec7f28992a06317145b6502f80da01640ec8be9205b093c36b875b0dc13fee7fd86d8a057072c1c35029830a409e04f807d204b1a7c3ac86928cf7114c33d4ffd8896113c665467f8daa1b74338867f0d0e1c8c7fe50238cf21a8c04f5021813e1a7c35186710cf21a1c38f8ffd9ffa018a80fc74d0e3d406e1488c80a033098c12c4fed80b2016c6394fdf842a3ede0e9825c97d3076410a467b80e219347db411f9fbe024c08f834f0af231a4141805917fe406480d8c7f03b22e9c0648c3d02c23fb4610821301d21b6c33d86b7023604a40b58be8a0333f7c0cd8c3d01922e9a80bc6530c9e180c2fb82ef070e0d327f9c38f09620f6a7efc11f00e20d3c374857918d20a0c02c8fdf016e060c0cf819b184201ac04f86a30cf21b646498ff3193e162410a81d303b2097463f4fdf823e01c42bc8c69069e40647ef9016a037180c2fb829106a20d5417d82eea03301ac0368c2118fe3e74148802904b9405e374828300b2027c35186790db23fbc16c8fed06aa324c1488c7f03b208542c48c9f1fe708ec80c4fef80b2084c4b681d318fe0a4412e4fed85b23fb41a64fdfa0363fcc0b08c3c823f0d3c374857918d20a0c02c864d1fca2f4c7d8806918fe047c1a68fef202e3f7c04f83550176406c61e8bff032a327480ec1cb0a79406e0c38bfea02f076414180590d4619e436c82150b1a325a7f7c11f069a2f4c0618c3d1fdb0d9c649411f8af2047c1a74fdf80d2060c0cd809f018630f208fcc691fca3ec463f81d90506016416c82130db619ec35b86d90cf21a8c5e980690dd2047c04f80c1174d1ba62278c96823f060c16c8c6900b22ffc7f98187032a3e7461e8c9d01c603ac7ef8be90952047a2bcc34f052a15e47f68fef03060d441aa82fb19260d5c049827f00da2f5415086e70dd219c433a86df0d2a01ec002824e9fdf0d3c7f685791fca0a5402e8fef03363f441a88c9317aa0d5c3268ff9087a111422887c1017a03740e7853d19c13fbe14a86530c9e405c1c3834d06a20b640d1819f192601b47f78c00a02f09fc0368295045a0b9c1a6835506ae068c80b90191ff22f2c5e48bcd1f922e4280ccc3d18b22e9c7e48bfe9ff301b40628ff8a02f11442278cd29fdb15e47f28fb11fda0d3a80ac64d088a11446458f3f1919404e07180e91f96307a808c05f0006046a807c2a1201b1a543ad86e8a01301dc5fbc453017915e65fb822d052a01c47f5834f0ca6193c2bc81830346067c0cd8387069a0b6460090091925402e800809ea0133fdc7f750078e9a1ad2802c4b11801400635a8ffb8e9a1a8a7f7cbab00ae09e40658c3f18463fbc09680e90d4a3d6408d4579852a15e45fb80711fd601741a786530c9e0d4405e8357070e05847fd46ed8cfe1bb27fdc64d1ff63fcc8008f3f200606342f08c10a007178461650019ffe30bc0ca8bf09fff06340c88c129ff73fec6494ffd800e0f5a7fdcff7087a3fe4065822f0bbe2f127fcc2791f5e015c02d8c0a9fef01ac0368c1e9feb034c0658bbc97ef0a540388feb00ba0d3c329864f17ee0d441aa835705ce15e41c380bd02c232046008c93184609fc0c6806b087a015c7d780cb17553fce610818d17fd3f3e60f818d17f93cbe3ac86b097ef0a540388feb069e060c0d1819f03363fb4036827f1e5e31645fb8c1b186a318c06784511f9e04b45cf4f2f869e0a540388feb1fda09fc036819b0346060c7978c3d17fe32742288fc9174d3f3e02b8fce9f93015c01a80c9025a3eb602f809f1f5a1a1a797c34f052a01c47f58f2f1fda075c0cd819f0346060c05c865304ce01742ff85f71f920b9c11482350b2d3fc625881229fdf3004656805708a2027a7e4c0710c9a17846008cab00ae3f247db8ca89fdb31fc64082351fcf177c6474fc984fe01b4326844b130a093c37086750d42027c0678c1909e63132797c653052a01c47f58267069e087c4c985c5131d15e6329864f014a0354797434f8ca615e47f38071069e022414a8fc904ce3fae0f1825c9f9302247dc8cb09f8b160c1ed4fb986ca3ece173834c81130d3c6328c7d03aa01642bc86530112024c04c81831f6631447eb8ca104ce0a441aa835105b20d5c7b14089869e319463e81d500b23f9c03880890af23f14650828b04c23244036827b1f923ee41aa835105b20d9410986d90e9a)) (q (ReplayFast.packedGroup 6 0x30b64f88a4894433e144af45258ce2202460d86530c9e0844618835706fe0e0c17d85249013194c03a807104d61f02403c64d033a06fc5f88c2f05ba28d4510851d144d149602c86711842306c61282770c9a3ec48098807146a20245108f990daa1d6437382a1017e034c05e8c2d0a4a3cfc619865d185d404e60d905318493ec660d8c2520a6276a7ccc05912da084c7db8c1e9863306c60e8c250c0617dc5f882f305ba27c44ed4c1b8ce2404c7e78c20956708b413346718c0617dc559905120c2306c82c819f0ce20d4417782a9044a173c826898e98372acc60d834d06ca308a60dd061156641442f885f70c9e306c15483651f62307c7cc8233044a1914618898f0b4a26427cccc1d04f640bc2c185c50b9e022260dcab31fae30642f886030bfe17dc5f88c1b05de3fe411b823d173615ec0968942983741441a881a3185e2fc40c180ab1fae30641158f991fd6306c5cd834f183e3fdc228827f1f91418655985f10c0617fc2fb899305520d3483582ef045608cc830506b8be217fc11b823d20c315ec5c34ab3a0c2180c2fb906b04620bcc55989f105523e164c9833f12b127c64f88335067e2aea4f8ca35066e27c2559c5ff0be241ac11b823d0af6180c2fb823105e62acc5169061053a0ad47c28322956717fc2f88237047a15ec8388ab29f0b0d6c7c286fea0e30aa44c6506ba0c2180c2fb82ed20d60aa44c9907112b141ae30185f705da418483589f1157641c619f8ca2a0d7180c2fb82ed20c2328c19b83351469418630185f71512257c15482a31492418483882ed20d541c62f885ff046e08f42bd8a7ea0c30d440cf8c231fae30647fc906111d541be19c89daa0db08ac175506b93b60ce4651506983960e0a833c2530dc61d3436c906597d2418e2c185cca0c32fc40968b9aa02741440cf90130ce2324a82fc6210a3e198a82ec2b30589416e65b844b197d41560399054a0b3414482bc19f06a9415612d8259005202dc7ce505385ba2fc25bdc6530c9e08dc18a831307062e3c4a681cb09ca2dea828c299209f0a2c08f504d8b8a0d3a809c19f0c0617dc14e811f053219c41aa901305dd412e15a833f0645412614c8f9388ae174a3afc7610ebe3e4a355c6ab0eb61a22821c2b306461bfc3b0874f0c713cf679e8b9a8a4b10f422d845708ba14947d780d319c2336c2798c2c8a4b05342928c2ea05b11742e94fcf9f9e0a74329864f023e0a64816834d06aa066c1c3502d9f9e40b4820c6030bee0bba81fc457017940f6139827518cd40ce2c185cea05b0a7408f82990ca6193c7cc838703360d54809c2250b9d3fc602b8c8d190e404c0ca8ff0a03b0e3c0074f99869a08947cc501b889a31ca80bc0eb1f953f3e7e782990ce23f9e05c85d29f9f0a7408f4fbda0862fc40c28bf497df01d4148825d03a62fba63dcbe7189f00c403e4c2b813e30567fd896c97ab1b245abc74d0d152ade02c90409293015c04f90010245038e07180e916ad19e63b086fe8ce30d4417d8354823f2f541a7811f04f215e43388679129230545fd49498af2047c5ea86710cf209242fb8603069a0bbc16c834f0ca617fc02b89490b422adc63d823b04ce40cc4c74b579f96307255bc579069e047c5ea8671069a0b6433c805700da09e4456494980da09e463a88ad83b2407233cc34f129219e46448c7500ea0a4412e903b06a2074c62481830346067c0678cdd185611440358bee8cf3015c1a682d9069e09e432685ff0bee01dc2d08b5701760a442138c67190e00ac227858d1f962adc45682191f9e1b6433c86a3053e027a5abc64d00ee18042fb83510172068c21384bf005a09745ab8c66929319346078bfd00ee0a4412e8351005a02e4213467197aa15e432686711292303c5fe80771f7925263388bd5023e15e41a7864d0bfe17dc62780770b4225246338fbd8522097481d802d202e109c17d8cd781720d524a4c6030bee2524177901b19ad2526326807700ae09e47fc82fb06ce335c05d8291084e321c61d802b0712113c2c680cf030e3f2c518894902320f6c38f8ff72045335e32680770c0217dc1aa80b90346109c25f802d04ba2d5e6438c8d0b1a12c45ab4c4f991231d403a829104ba40ec01481d3202e31247e582fb019e061c615835500d6068c5f7845119b919c62bc8671069e047c6278c6c982b30546054c4f84f2329c60ac58d205d19c6036811f0af20d3c1b3867118f630542ef8c4f030e033c7f3844f19ad2f9e326807708462f642158cce8ce301b41a7811f04f215e43388bfb187240fc2278c728ce3047c823806d0ce20d3a5eac11f17aa3ef406780cb17ce0d9c5ce4be7a07a2f9c0ec834f00b201bc08f8279069a0b6480ed02d12d919d633a86e1049d3ef61a78be7207a01bc08f867184f219c236bc5c5157519c60ec8059049e1b7c37086710cea1b9c36b8fbd05413fe618983010699313e2ef8c4e9fcf07645f74c579f1e18e25f3c34f023e01bc225903d17aa40747f38be71f62032c5d24be79f62315c0c38fcf17ce30ea62bcbef03aa177c62b823b191d2f9e7d8819f1f3a03ac5f3805904f20d9c0b0834d17a20b6401c807b0d2619c436a8ff904313f9e5ea834f023e194c824826704763f9a824cfe500e2407481e834f089601bc08f85790522097481d802903a63f2c8218bef208f033c0658b9ca087) (ReplayFast.packedGroup 6 0x41fc611806b025a03240c180b900aa097c64081ad1f9a09ec365809f0e8e110c224844d0d3231ec65446eb80aa427a1e6d095025a41fc1e690a70dd63092853c183079a429c09680c905023f0a853c3cd20fe42540968c1d0dd703a460d4341863a0d021e6c1a720fe069484a83cd18de429c5e7907f183a425409680c9030602dc02a81ad21421b2c19e831d0e8e319c3759053054231a2853d07f183a01ac84a812d0192060c0d686cb0e8e1a6462750a181d201ac8538150879b069c83f812d0192060c05b80550ca6194432782dd184a328c03580e902fa42ac0d683830d921b2c829874d0e8e320c34586b50d4a09ec08e809f214201841e68cb4a14300d411b8c5ca12b0d5c84a90ab214120fe05b80ab03a6076441f50aba0fe0b641a682dd184a03a409680c90306015485581af0d921d3435a811d095e32d2855c6530ca2069c83f817d05b20d3416e8c2501d20694096818300aa19342a185370952047435887590d0e42ac1ee8543017202942a58cb907ea11e42188cb2a15704b4854c0c900aa0192853c64d0d821afc3a6875b0d6a1b1c08e90a5835e428e25485430a6d42861ab909505b20d3409680c9034e41fc0c180550ca6194460e8c6f00d603a419a833911da05ec0a8810b0d821afc533874d0eb61ad4363811d098206ba84fc03500bd427609680c904ea3f0a84dc5830bad4266648825f18c9425e2eb8ca0a12b425410bc6530ca2069c83f817d00aa04b40c190971f921ac43ac86870d6e1d1c36d812d0192060c05c80b700aa3f0c02f827504f60a0c002803518b2085c82985830bae324284bc12d019241fc0c180b71f8609d413d8c2120a6307a84ac6530ca2069c83f817d025a03240c180b9015601543268c1d00d603a47e486b10d6a1d643a686870d82054c84a8c75084619ec2168c7318ee31c41f3803700c1425630185f709e631e40d182f3100e31ba849c07b179d42460189026a11f09f41398c94a11b0a146484fc5817202dc05880ab0c9a32dc2138cb5005a0e242588fc50451422e2588a6ea1130f8c1eb5087817202dc2ca85d6a02302dc055896d04263edc61d4fc380aa404439e86dd042600240028fc2a023015434786b9202142162288fa49ff73fec10c50838ba63142511c64d14460cdc4e95081813e0d0c35287470e0941fe0a4815ca0fb174c60b507ba0a62f2283cc44d181541de64a82dd17fd41d61459056a0e703a40c6806d063a0b740a88fc9200e1b027f0c8071491316662c8c7f00ea3f82838d0711865097e0ee825ea0e30c74648506f884e326238cc74d0e3141ae0ee826aa0c30a1c63350558e0e1c92829c07104c20962826c28d0ba54096812809e9fb3027c7ec8150a05f31fc18e8c94a02701d4147425f80ea097c12d500397aa06b27f5c055018201ec0308fe596ae1a5a7e4c0e902353ec628d8b749f0b067c14583509ec33e74075818098630cdc1ad47018eba1c0260dc0550192061c0d6811b200e1b2234ec7070d392fb639e869a96f71d4c386428f83c60a3c12e46e58dca003c39e867c9567304c32e8c1693e327c45fa8139173127c6098812f173922b61b2834c9013185c31c47538eaa1d4a36fcfd71fc919c609382c68be30acc163415d8c9a19c460d88090a4a17c464a8c0500ae1b7c621818702ba02dc05c81a1197627c4641825d1fd600b40ee8c6f084e317413a8cb700de112445649f193e228d62e98cbe93e311445bd415d8be2301436f8c43030e015c64a88090ca61944326815d005200ac075818113e2320c51a8ab3197e2dec21e844b084e32da5bdc27300da033c04f86a11946177c3ad8cbd0dc208d412781d918dd2ace6218c050ca217dc32786010ba6115c22e8cb91976158465a84bf0a9212c45a54a35992a320c13980bb146a0a5c6379063205d28d664a8cbf0536288665185df046a32f24f8cc05030e193482a825d04c6023c05d8271052631742118cbf196e01bc22588ad9f922eba36fc8090be2301402b8c950c9a06640ae8161005200ac0758bd717da01a4062803900f61a54349875b0eb21a8436f88ad04ba02ec1388293084e32fc65b85e1089632e404f8f3f032a32ea456cbd700d232546418273049e07640eb8c6f18ba08b4651483f84ba320a2f8c6530c9e17c441f8a21185a0dfc1c1816104de08045bd8a7f067e28b241fc8090ca6180c2fb82f305da08847f5822d05f6099c45645f19012194c30185f706ae22b440382f305da08847f58ab28a4b306c61285f10a4a201e1ab89f120de2a22292cc1b184a17c43388c2104ee149460f8ff71f6230740ec8b9b049e032c36f86ff9ec20a82292c64f0ca619c460d8c250be230b41c1852518420a3c1498c1d18661bfc8298a348dff193437f45f18a4a19c46108c1b184a09dc30185f705b2088460e82eb00b20bec17b8301100e09241498c330be230640c48359019e20fc7d7844f185117c66198c210c9a30c42f886ff157530c66198c210c9a2a2437fc65d185e3cfc80145f18ca217c43008337138e253415983250dfe1d8437782c701ee03e42508b3e915b257c4c9833712c9201e02c8c1f1fee22b2292cc1b184a19c4329864f1f0a3074618852506fe0e0c17d88069f0b309440486530c9e3fac7d88f8512be264c19b896505f60dfa7c2c6531f093ec6612865314423e16133822d1845))) (q (q (ReplayFast.packedGroup 6 0x3fdc2288c7f04fa060c02a809f0d461d3438f80b90156193450f8c9f07da28841eb8389071e41ba510c0b9016e160c2c39096943f1144000823519252726258865d14dd114605c80b70ba6114237fc3ed0b93015481044519392000480985790db6172450f845120fe00048098ff70af21b6c0c18055013e272437f4a1fa0fe00048098ff703060154628819d19d23e947d746ff8dfe1a7a4e4c001202615e436d85c920fe3fdc0c180b9015601543268a1f139230cc6289071033a305c67480e91f4a027c35086a30eb61d3435f871f02ae13cc66f842719b20e241c884b107aa0f8c66449c980aa41fc00085c90af2404c36d8a23143d11464e484511441288e7fb818302ba201c16c8a23187640540ce8bfd191a03a44a484b1190d288e0c1831d1512197412886e10eb61a8404f89c91443113c0ce8cd2943f404c7fb8183155230946418cbb0d62301404f80e90d421d6c3708727143e13cc20a800d049d287e0c186b1013e1a8c3a6871f1f8a0b6465a89f5896225222e4c001017202dc2e985790b920d645108cbe8b93000405c80b70ba615e43278653034e0e0c80986db20fe27d42e490711491172683f800120263fdc0c180550b9127d683f800120263fdc0c18055197e17267d785c9157527c60968fc893d33ff466c844719bd277e34f809e907f19ec65b46dba11e09dc64146d783b21a6235cc31d14e11ac62268cb48d371a6c141828518dd1a6e63e8281197d19d63268c83191219742798b6a8b8f16345f443438b1a4222071c65d063a2a22000c0e3000241fc0c180b700aa2fc45fd8c1300d60d0c83c867517fa293460b82830b8e1a6406580c120f62ffa34ccfb5042919d600080b9016e41f40008bfb04f6038c6099079068641fc5f8806b030602dc02a864d0d32303c2798b6d0cba301481d8bf50192027c33a86a08d330d0c83f8bf100d6060c05c80ab00aa19342138c0b07120e442c68c07006e0f8c1eb871d0e3e1d6c3a686730d46003c04f80e7019203045f28bf502d62f22071c0010346301430185f705e6201c0008bfb0686068c6028281017202dc02a80e3042a160c2eb8c170b8f16346054343816e02ac0e981d904ba2ff2071c001034630140ce86030bee0bcc329864f01c60e0c61640e3800241fc5f8806b17f6068c60282810dba1cf436c874d0dc61a6c0718bfd037f076418e825281c741fc5f8806b033a2fd406480b720a6313c5e440018c0617dc00080e313e21b5c19982dd05e61a6435886db05ba0ccc83f81a5107e03a416e8281017202dc05580550b8e0c740df82190426160c0e985d704ba324432e81b713e906fe0c1864d0dba1b6439e874d0d721c0c09183430a3e148c10b81bf143d27262278c46907f0ccc83f81a5195a32741ba89df13911ac600080e313e21b5c16e86030bee0ccc179869900aa032c52686b10db620fc67446db85ba1b6c34c483f80d60a0441f8c8d063a276a41fc183017202dc055864d04ba00b42138faf08963372358c05505020b740658a4d0d3201ac0c186b11f4e197422890808d330a0483f8183017202dc05586991f321b643a68703068619742e98c328b8f19342e389d28daf41fc51a8c250002310c07180b71552288c4f889e9036e1b5c5268cbe8daf328c83f8c2500d620fc0c180550c9a0a0c22886d720ee2fb410a86dd0e7a1c8c60d8cb709e62a9a5f6c589047a32f236bc28300aa032c04f86a30e9a1b6436b8214949b02e405b85d2946b02dc000907f2076306452680b9016e30fc1b290830b86047a4f8c00120fe02dc4f88aa9146a309481d8c18955306740d18c42946b02dc00089f114460d5c07180b9149a28d441f80e900aa2fb410a86dd0e7a1c8c60d8cb709e62aa260dc0b9015619342138cb5071212c422683da97db02e405b85830bae32fc2c68cb4955301ac0c186c302a527a641f818300aa2aa410986dd0e7a27a2554c0b9016e28d61418a34949b038c00080b9016e40ec1a682d90d620a0c84146b180aa060c3584a23997640ec62649f18c0617dc19982f3100d27a635c81311f91277e0358281016e02ac02a831d191a097482981d317be084c060803100f62fb436e46db85ba0a040c18055033a1ac64f88fc90d6e1d1c36d90108d3330bc0ce8c188b8f14642fb860113be148c25c89d081c7000483f80b9016e02ac32686030bee180460e8c39207606741798c6f18f2038c1e684f318ea109c63984bf005a12c412e8c67063a274419c8a6e879b19345118335067229da071c0b70172038c2e342178c9a27a4554833f1481038e0008c39033a31e405b903b18de180c2fb82f320fe3074300865d01c6319c18e89df149a06ec4768119097e29ba071c0011872067463c80b7207631bc32e8285203641fc60e806b030602e405580550c9a0974016842718ea13cc5548c6d06ea31a40658fae800342541e68001042e038c16c88ad18d9038e84a83cd0002038c345c12d1835171e2e98c7c842f0f3405c80b70ba6047a000c1a3025a032402a82170d321b24365874d0e8e1a2c35a86d90d4a017c096818300aa000c08e812d000232742588c968003001400080c9030602e405b805504ea027c10a85c70ba63f1a34cc12d0192060c0d64217842e0b640d1812d019241fc0c18055115a308c65680e90d32316c37586870eb21ac4256811c8d33) (ReplayFast.packedGroup 6 0x30d622d85d298670a642e94abb89e60c7455d8c8717ea332a60dc0d904dd2fd603a829304ba00b4326845b084d2d1e2c1869895770c74279814d00d6000402a844d037a094c23080dd08ae29ec64486e500ee030401880bd00fa09c48124253889a13cc03580010ca219340dd807708b6108c213802d07120e4421d825301aa12f405e8293191506ee02a8c8919b601d41478293019a06ea0dec44d00d601540de846108ae29ec61d86e5019200c48148a8784e2174a53dc45711d70a4c2e941bd889a13cc03580010ca219340de807708b6108c213802d07120e4421d807904a612f4372829304b912f6035838d819a0f9c7ed425384e209dc05e825d01ae31fa0dec0551892322466d80c900ea0a3c14981bb84ba0f9c63a81dd050231840c1c09f006a32ba000c15d0c9a0e340cd819d030600040dd8c19197506ee0c1864d14ea00040c1838d033a066c32685f70c020c748228c04800302dc05c80010ba6060c1c6819d0336404c3268c8317fa3234648865d037612b45a341bb871a06742fb86010971060e129838d033a00040c180c1019a404c643819b196a0c7455d86030bee180425e813111d606ec0de8a4914f6201c26582ed060a2a1a129c38d033a066c00090130c9a293412989c917ea306618e8a74980f33a42588c1697eb18042fb84bf0c9a32ec60f8c04939318042fb84bf0c9a320c5fe8c8d192212c432e8b4684a72934300838d033a17dc25f819b0306033406080cb0002404c3728abb107e0c744e48bc909e6094c64e49c997a227245f6cbdf0cf633825e8cbe10cf633925e4ccdf19ba197463d42538002404c0c180c1019a0e340ce86e5033620fc18e8abb01d2025483f8ff7071e13cc129822b18c520fe65d8cb917ae13cc41f4abb943e2f2433d8c108dcb32345e88c8b09e619ec644438d8306032c0648001187a0e347dc8c3e871b060c06480c117960334625867b189200048098c3b18861b9418e838d188a10c452f46e58306032400090131876032c61e809520fe3fdc621831d17ea03a4129822b1869094e02a803503ae1b941294677863a055a228d0131901060e0c184510cee0002554c31d04a1287e60984f3181d19de1188ca6835b1d3433b41a5984e3e9a0c1c15d0c9a2aec50f8a751576287c60d818300aa06940d18aa917da30120d2cabb1832293483f800120263fdc0c18055034a0d3c0d6809f04fe3e940748bfc835b06b455dcc1b0c9a17dc30081a70336067455d8f99180a12fc2588cb709e62d0a50fcc1b1832293483f800120263fdc0c18055180e287c04f8fab0c9a17dc30084bf034a30cc1a74a1f9836114483f800120263fdc0c186a10eb61afc0a980e9143e3012603cc1b1832293483f800120263fdc0c18055029e301c04f8fa51f57068c7d3cc8304fe32fa7d2c001202641fc0c180b90156015432681a5069e09fc61d8bfd191a12c42798c9f19121adc213874707120e4439083d507c63212603cc1b0306193434f86a30eb21d3436286b5035a068c5548c05025a429464f41ad8d461d3435a869f0eb21b14228800120fe060c02a81a51f7230fc603812d035a3eac7e44c07817202ac3268c1309e6303c2138c230722301a7ccd07f0002404c7fb8c190306015460d8a4d197e320c13f809f017202ac3268c93884e308c1c88cb2986709fc5fe8c8d183f12c45a14c1b9832293483f800120263fdc0c18055184e027c35086a30d4a1d6c3a687470d7e1b8438f873b1836057460f819d186605446498009049930ce0ce8001202641fc05c80ab00aa1934838831d1866322c5fe8c8d19120f9c258842707120f52559cff70c9a3e6453b815701d22aca7ccd071063a2ff4646865d096214aa7adc09f195f1a7c3ac868700c5324e30085f7097e32445fe89c91919307e6498c1b20fe00048098ff71832060c02a8a4d184e027c351874d0d6a1a7c3ac87290d8a322c61d83e7183e32342a48466993f0154096811c983741fc00090131fee30640c18055149a309c04f86a50e8e1cec351874d0d6a1a843ad87270d3e1d643628c1b02ba327c6488c89071e30cc61d8c1f191a13cc20a4c9f82ba324e18e800108a2324c1f68231046632ba649d07f0002404c7fb8c19030601545268c27013e1a843ad86bf0d3e1d6434380630006054263dc6010a3217dc25f864d14ee29bc2798c5b8962303a60fd07f0002404c60f818300aa2ff40968fc921420cd40d64c33830606745fe8c8d09621974279852a984f09f48464c1b9832293483f800120263fdc0c180b9015601543268423085219ec60d8c91190a0a14611809e98373064526907f0002404c7fb818300aa09f404f8c1b18463324613865d063a14642fb8601097e422c6034c238d3e1d6434380551841306e83f800120263fdc60c818300aa09f404f869f0eb21a1c60d819d198e308601b83e300c5306e83f86530ca205f260cca4d0002404c83f818300aa113c2268c3319220d3c6748cbf033a0c746288c1717db04b48504be5884e322255dcaa91976066c6264a359f7232b250fcfb918011146000907f030602e405b805508a2308450f8c950336068c2bc8c3d17fe32742eb9087025a03a42c18c9f192e0fb422684b1023a3d6c1ec4a1f88a202e405b8a1f0dd2174c6504a1f88a2287c64b4a2384fa0c74510c00d04a5287e83f80012026)) (q (ReplayFast.packedGroup 6 0x154126c09f0d421d6c370824c8daf114c06f8abb084d052e1f3814a8d172a142c58ceb047a32c20a5c51d08cd020600d80010102052c8098c83052a0d541a8857905b20d5c7eb838d97fa30ec074868a8297006c040825b01c601dc842819100d619340a5838d017609c41488287084e32d46378c950722163406586d719650e360a5801b0102096c07180010dca0e3434d827905060d4463484bd86ca31b21c6c64d00ee09740168425084e114c12c9085032201ac5e4425b869e32fa0a5c08101c6006c842819100d601546488c6719060a0c12d86e52046052a12dc01b1922319c1418c8701c601dc32680bb084e0e241c884bd14d1052e35a800106aa0b647f88bfc8103038c03b801b210a064403580550c9a052c05d8271084e0e4404090130512321c6428c7f006e0f8c0658f5a8103038c03b864d029602ec213802d04e20e34143825b01023e6606580cd17a7306c33d8c9a8103006c32680e300ee109c1c88423210a06440358055013e1a7c3ac868718423e6433d806b00aa027c34f87590d2602042ee8bd29f331944611c08f0875308602a8cd9184233221c6c01b071a32420a5c0e3003642140c8806b00aa1934372814b2026321c613809f195e14ec6118c84995f404c645908500d6064402a8c27013e1a9c39e8749192219742e58587191e08cc63dc5e118fd1b9603b8001017e032c06080cd0dca097400f80bd08a6326c8298bdc8297006c199869b0c9a038c03b9085032201ac02a809f0d3e1d64349814b071a096412e802d084e10942298bc980aa027c34f87590d2602040478bdd179e2f641f38b8b8b1a17221c6c65d003617dc2ff85a1190e319c2c68b8a829701dc03580010c9a324412e802d03ba10946328a6d006a01fc5f040e389e6038c63d84f3071a322400d814a871b006c07184f3050e32642ee8cde81c7006c2798cdf071a322413f9085032201ac02a8bc9013e03240658c4919323f5c0718cb698c319745444bc9803613cc66f838d191209fc0c8800100aa1a8c3a686b50db22f2465b835505b2053463a8c610af12f26665831d17910e3600d84f319be42140c8806b071a032c0608c9920a62f6a63dd051196d31867eb8a1f13e231221c6c05500ea0a3c12e8c7503a60a0c81c8698829b01544b6414b81c6337a00dc06b00aa193400d814d029601dc22d8bf5084e334c6468391198e00dc1f1838d19c219ec5ef80c1186a09c414b8c7903b23116126806316ae1b8a1c6c06b00aa033422085d304e20a6465d818f1eb5052e0a6801b00d601540a58457188a09c414b829318f20e34646425380aa094a622cf930297053466e806b00aa3384066843f029602ec138829705320a4c63c8cbb191a07640c782528297052c2e946b1887e01541c786b097cb0154358c3e707ad052e0a68cdd19c202bc669838f07ce2f9465d814b191a3ffc35846b792da40cc33f46b180020d541f3814d19ba0e3c21f80550d6e1ac2615c36519591ade16c8cdd087e033403580550e3e1c843a687470d461adc04f8273193a3f5c62689f1143d052e000835505b20d4467080cd00d60154147825d18f2074c0ee8c63006a018c34387590cde003c0a58c2a97cb053466983e7071e02bc21f80cd00d601540c7814f191a09f404f86a30e9a1c7c358d03307ad053e02a828f04ba31e40ee82810306318a0a6c14d08c2053c1498297051a09c405d80ad09e6064400d806b0c9a1ac4211867b0852109c1c48a69183601542e6858317ca0e346394be580aa11348118be49837032c0608bd297cb015438f86d907ae0f8c5f48c7094d3064403580550dca321c64280c10062113453446b185260a5c13880bb00aa322463a838d83b2419a0a6c14f053209c405d80ad09e619340a68cb5196e32e42138389097905360a78297051a09c405d80ad09e60644035864d029a0e3421383890722418c3584a6987c63d6a358c19100d61ac464d8ccf198a032c22686d787c61722358c19100d601540668443097a1b5c639438d80aa336c63a80cd08860764129d0630d31053e7c985d30036053c12984f3032201ac00086510bee193c300843d08b6332c65b8cdb06aa12fc50f8c7b019a0b6407484b10a3a252453482730ac23f5c64c425389e606442e9806b000202bc21e845b196e336c6448351019a0a3c12c8c7517de0aa464c414f9f26053a0dec07504ba007c0de414f986a053413e84f30322006c0358055143e336c07480cd08863f620a6c4f3032201ac326814d029e01dc22d8021084d06f6329807504b2097405e81dd1835053e279819100d605345fa8c8704a606f20a6ccdb088606ec665401b829a053c00d838d0532311465d438d982600046228cbb06aa0d4416c83570d1631347e88cac80370534035805500360e342308be504e20a6441f86b10182424255dc02101790e3600d806b0ca2193455d807708b6108c2138389072210ec03c8be504e20a6441f838d19692f9661a8abb803613cc0a78001143e32dc14c835506a20b641ab868b18923f44654401b89e6193418e8abb003e006c01080b3016a09745f24c2b99c201ac21f8c61191a09ec6154c6199c210fc035807504b22fbc1548c9c988b01ac18e8c8d00ea0a3c1498bf504ba31e466e81d303ba0a046318035188a3e4c6704c4580aa033421f809f0d421d6c339901d19a5) (q (ReplayFast.packedGroup 6 0x322c615c67b184f3cfc0be47058c9a000422c8541095201dc2138391071200b419980550e0a0a3c5fa825d0d360a1c04f869f0d461d643a686870e3e3084659805507aa0f6c1f1858d18e11c16326845900ee109c1c48055190e1b5438f874d0d46027c1388c35184d086600d870513d230ac142818f003601ac02a809f0d461d3438f8219202632246438bcda0260e3c36a8455179a313663d8c8a8dab000402a864d0da92f36809845519161ac42c38233191d08666158285031e006c6268bcd0432006c0c7806b050a015404f8cb38d3e1d643738c9719630a1432682a106b21784632cc471e7e333a10cc28500d6063c02a809f0d461d3436c8c5f18ea40e410c82dd181d317e0358055013e1a8c3a6871f000219341c78c5f18c202ec36ac54109521b52630c0750d3e1d64343805504ba077462a803507d6018a62fc38f00ea015404f86a30e9a1c7c000864d0b1a0f6c2548541017609740e98698979b01d40358055013e0a1c12f834304ba074c5e6869f0eb21a4c0358c5f17b200d403d4bcd80d6015404f869f0eb21a4c5e6803521261b9602a86e4979b1a7c3ac869300d6313c5e64c4d850a01ac0c78055013e1a8c3a6871f1912319c643800100aa19341c7858d07b61ac42548c8b08aa1502615c01b0e0a337c4f48c9100ea0a3c199869b031e01ac02a809f0d3e1a8c3ac874d0d0e1c7c5e98cd897db12a44a44bd3871e0fac03a800100aa19341ea8063095200c401a854117c2319405d901897931a8c3a686d9192201d41478c7d06661a6c02a909903aa084c16e8c168e0b11743828aa9852e174a382c14b107e28d43824a6985ba3f0a51aca211996321c21f8a7b199d28862238441191229ec66d483f84ee0a04634470588ba063c0358055013e1a8c3a6871f0db21c1464387490526426a3a4c05518e6321c03a82931fbd1c16326800108ba15042548055037e0e3c36ac3eb07a906fe6448a7b0375052e22e904c810303a416e89488037006c040814b19a606fc36a80e319763ffc1a2cce9068a09fc227806b00aa0764372c58d0d31038e36a806b031e0c7407146d5818203345f640e399d209fc669844f00aa027c34f87590d261b5464e85e119c219ec07146d599d2334c227827f00aa027c351874d0e3e1b6436a86a10eb61b8400082890dae33843728be50b0e08cc67346e584fe288236acce904fe334c02a8c7903b2163410d85c985ba304a0dfc01b010233a40a58cd3089e01dc0358c8d051e31e4141858d0daa06fc65d818f0b911b560408c8d0296032c37282871939172636a85c919a51b563268cd307c60f9c663853b19c1052e00d808119d217fc2fb814b0192032c0608c4d193a2f7c7eb8cbb0686323418e8cd30daa165c673858715051b5611e8cac8d1716842e5c58d15050d0e14390528297020466e814b068632ea1a2cc79146a15e21a1c01b0102047c14dc001051630ac1a841bf80d6000402a8075051e0a4463c825d06aa0d4414181d305b20d5c10986dd0daa1cf43ac86a70dce027c1508185193a3f5c626414b80360204674844b00d601540c78285013e1a843ad86e10296404c5548c8c8297006c0408ce9089601ac0c78055050a027c350875b0dc231e40a581bf1919052e040801b19d2112c035818f00aa0a1404f814b0bba32720a5c69f0eb21a4c040806b050e414c071cc4f17bd020600d800101c6020414d814b0686032406080cd107e0a542e585788687020400d80e30536052c12d827f210a06440358055013e1a7c3ac8693068615e464a85e1189e20fa1a1c01b0102038c14d814b04b6000414486d70bb632e47dc8caa82970644035831d02960a247cc814b05120d0a0a5c05d00ee00040a580bf0196030406680bd17a2114c32e8c9b068a0334000807700ba02fc05e8453199e032c64d85e78b0e12f61198ce2868b17fc2fb8a850466165a0a5c27d02960d0e630908504fa015404f869f0eb21a4c65083430bce32c411a8cea8687313c5e8414b98c2000436b908500aa027c35287470e0a1a7c3ac87290d0e017466c8ce502960f9c1a282d90686160c11481db18ca00d4031434387ce172214dc08101c6006c25e829b0686032c06080cd107e0a2c5e943438036038c04084bd053601dc32680bb084e0e441c48271210a06440358055013e1a8c3a6871f209e006c12d8055196a31bc1a18cb2853701dc32680bb084e0e441c482710bee17fc2d08249210a0644035805506660c7414d868b013e03040668be717a21974542858d20691a2e63086a30e9a1c7c2fb85ff0b42421402a8c7d19b2332434583e30a460f5225ec0e3000229a425e80c901960304066883f17a6172e36b8fd7189512f6040801b14d212f42e5908500d6064412d827f00aa027c351874d0db2171c08f8c6e8b97047c65a44bd803642140358191010229a412d827f00aa027c351874d0db21a7c3ac872901c6000436b8749179201ac0c8827f00aa027c2e584bc979300040a58cb515770d441b28ca68e932f2466745cb8d3e1d6436280010b9632d455d8fd70a92311a25ec00118de12f41a845cb8d4e1cf43a4827f0b1a172a36bc0770c9a1b5a5e4c27f0002015463b8cb903b216341aa82d904352aee65a83511fae0d5c0d88c4694d3006c0718081032201ac18e8c6114d203040668bd094d331f40ec827d210a) (ReplayFast.packedGroup 6 0xe3c140809f0d461d3438f903307d60f5a0a7c729082631bc0a7801b1962413412d8cb519cf19342ff85f71f4d32c600d806b08ba116465a825b196e16341c78bfb0d61305e3ad87268827104c394c43d088211148268cd88827053c209904d0d361ca25c5c075050e02f2394c64d000201ac0c78055013e1a7c3ac87290a7a150c673470580ee108a20ac05507ce0f62209c18f029e01ac02a845d08b21a6c04f869f0d461d643a687290e3e104c6398c75071e1c12209c06b031e015404f86a10eb61c9c22c801b082a0f9c2098cca882b01ac0c78055013e1a843ad87270d3e1d6434385f708ba17fc2d08459003610546658cb108211056035818f00aa027c350875b0d7e006c3268415063a055c53980e90b1a305a20ac06b031e015404f8b8b1791053e0a784151969110e2218cd2882b10540a7801b209a1c927e2c055013e1a7c3ac868700c6001434c4415829e32d40a78055003610545114f998d421d6c35f818f003601ac5e48bd9863a0552295c65d0a55288e00d87258c9a334c66c86e18cba2db220ac18f087a01ac22d8ccb18e60a0404f869f0d421d643ad86930dc21c9c20880071446321c1a1807f17b1053e00d864d0bfe17dc0a7904d0b421054213cc6f1f4a096a20ac14f209a1a6c1f38441003601ac0a4800100aa19340c7809f0d421a8c352875b0e9a1d1c35f871f0e760f6439280db082a01dc2138021017a0a1c55944158d461d3438f86a10eb61c9c2fb85ff0b42110400d806b1f322f9420a8c06979f319c1a18bce9f3319341c783d319ba337c32e8b6a8e4b110482686a30e9a1c7c350875b0e4e1afc0c7801b0c9a1ae43928077084e0e248188be48e4b110400d806b0e4a2f9420ac41520711ae6230864f0ca2158400d864d19d231445e485490d711c9600d806b0e490f661ea83d907120e3c5f0903919bd053e00d864d0bfe17dc0a78c6f1f323eae12d8fa78b423e962c68b689f3302ec220801b00d6116c65b838f17f6338e81986b097f71c743ad872708211a765eb83431905053e1f3844100d601540c7869d0d36027c671806b031e015404f86a50e8e1cec350875b0d7e02ec057801b02922acc603814f04ba12c40e986e517f5338e351874d0e3e1a843ad86bf031e0f9c220801b00d601541ea87258016054a34ec18f088201ac02a869d19c6027c14084ab18f11a7622d818f07ce110403580551f32027c13e8281037e319c1c7834307aa2f3c392869d189d3e6602a86a10d461d6c3a686bf0e3e331c1ea4ce388b602ec22086a10d461d6c3a686bf0e3e331c8198be4998f063c00d806b00160e3c0ab831d037d330e05e807102f931ee326853d0ca2193c7eb856498cb027c800811c8e4719343914c43985632da391ccb91e7e310a03cc3e7088201542e9827105320a4c6418c6f03b201e41ea8389071e2f8465b40798e461cf436e90630429006e00d800100f2311262fc1491f79311632685410bee180425d4c278c9a3cfc7eb8cb88dab113c32680010a8212a402a86d507120e3c5f0903907d60f625f0c64d17bb01dc2134bcb9f4602f236ac44f0da901e603c801b08ba11545e58cb9023e000405d8079003611545e58cb906a20d946554a898bc23252541ca830b8a2a224edc6a30e9a1c7c4ed86b0979701e400d845d0bb6096a4edc58d0bc231a2395c27918be178464c427984f20a0c6344695a0722a0a10cc031071e01f434b86950e9a1d6c38f872b0e0901e600d864d00f20324066821918c9172e16e89da84a311546674219803601e406480c1019a172c03880cb14da1a2c18e80bf0002094410c805d051202f2128c01b08b209422e5c64d17ba3cfc5e542198c9a17fc2fb904d0b42086479f8c510b9630e210cc21919c929b63268c3d1e7e326a345c64d0bce3cfc61d83431795179e5ee8343191512f6648834317c1094603c80cd0182032c04b801b00aa115422e8bd119b6326c5ee838f0686322c18e821904a21d6c38e84bd0bce0f5a25ec0cb019a326c1f684bc843317fc2fb868b18ed01e600d80010c9a086413e831d19c6116429e8c7b14da01e46758cc717cf11145548cd880f301dc326801b08b2109c1c88cc300d60524329865118e601e40ec803700aa0fc4622407997ce333c03c8c2694db31ec00d8ce308b2086413e844f088229b45548cc580ee193422c842707220e24662867b1e7e194c328814902f93316035805518ee33140ec803707c6018c34387590cde003c0748c1094db01dc326801b08b20004211806b0292194c3288a6d184e3392675c0770c9a109c1c8802108460a2436b80bd01ae3d32673c3fb08cd338e00d8c7b17aa332c00d821918f62f5418e843f087a331c664d04d13d1331e19986530c9a193c6678c971e7e311c1c18cbf86b229225eac64d000210f429e8543031e0154223844113d20fac66d8f3f1f263124146813919320d640328bd5036532ce14485d2968f01545a34081831e01ac0404cb180aa001c0314c7b843209f4035818f00aa027c350875b04a31b8418e827d00d60942638c45d15512f4622a845d19c91c1602a864d07ce0f5485184668433063c00d806b0c9a086403b8459084e00b41c88705186a2fd412e828717a2336464b8cc3088a00dc5f3900d19612f46227844119922f4461080371fca01fa61ac64d0292194c3288c870882))))) (q (q (q (ReplayFast.packedGroup 6 0x37c661434580d60154643834504fe027c351874d0d6a2d82294c055189627c4608441381c608640a782892026017400d800104a214a465c80df082602f2362c64d1922320c645865d01be224405e425184a2321c1a28cb519a61146326831d0cba29da1a2ccd90537115c66740e3829e404c00d800101c60a6c826834f0d8a114462283448537038c0a782192026006c035805505360d3c3628451068a115422c8c8b19b609fc33b44518bee180428c84bf08a11b160a7800105120864809801b00d601546088bfd0dae09fc6078677813e32c460b86a088a3193460f429b8c9a17dc300845d08ae1ae425f8c1f1821038e10c814f0512404c00d806b0002015407185d3034a027c350875b0e4e1b1414d83eb0ced0a6e0358055029e404c144821901c6174c0d2809f00ba006c000864d08a20c7453b881d0cba02f406f8ce481c708640a7901300d6015414d86b9034a027c0718cb908aa32ea071c6a10eb61c9c10c86b9029e404c00d806b01c6115422c8cb119b51ae622e845719c10a6e10c814f0512404c00d806b0002015414d81a5013e1a843ad87270d721b1665c86d719cd1ae60358055013e006c3268c1908a3006c32686e117910a6e3268457197230646454219829e0a2402e806b00020a6c228818f18be3f5c06d8bd1017a01c403b8cb517ae086465b445188a2053c000828906aa0b647dc8fd706660a6c80986c5157511460a78451196a14a68098be488a30a6c0a79013003601ac00080550c9a0f9c2948451034a027c350875b0e4e19dc65d8cb10a7a33ac65b46778d461d3438f86a10eb61c9c35f814f2026006c035800100aa193407185410a7a12a467583d5179a002c33b40e3803601ac64680e319623372294c29b029e404c00d806b00aa19345b681a5013e1a843ad87270a5232c465b8077192514a614d814f0512404c02e801b02920004326852901b602f440e88910cba41c2294c6a50e8e1cec28c814f2026006c32686b90cba29dc294831d0a9230ea5b6c29b08a332cc0a7429b829e0a6c7dc8451194d2d8660589f1188d1b160358055190209fc04f86a30e9a1ad46008fc9025a30fa228c29b029e0004144835505b20d441ab8fd718be3ee4809801b00d6015432683e716c20d3c5b6834508b2114413f809f0d3e1a8435187590eb61d3436287270e3e1ad409184a90a6e150c6588c49181e04b40d9412387aa002c1c78123181d11460a78fb908a10d161a28c8c96db006c2fb86010a3212fc802864d16852d8614d814f1f7211746568601053617dc22e84bf08c23f5c32786510ac2006c3268b6d16c2147c5a14c7b831e32d214dc29b196a053c809829b17cb006c3268be48537053c14d818f19450a6e0a790130536069400d806b00aa027c63d86a10eb61c9c6548cbb08b2339e65b8cb1871e1042654c14f20260a6c0d2806b00aa027c350875b0d7e1a7c3ac868718f60f9c00d8ca9063a32be0ab800300c532a68098c8d08b22f36351874d0e3e404c5e48bcd191131ee14d814f18f6328e1188ca298f701ac02a809f0d421d6c35f801b17b21184657814e8537053c809801b0c9a11745e8829b185732d45f2cc19190d2f460c7819119750a6e035805517a2027c14d8be504fa328a5f2c14f20260a6c6404bd188b6053c14486b1a066086a14dc231029d086e351874d0e3e1a843ad86bf0d622f946638cb6829f00040a7821b087a0a6c826828b069e113c66786d713d10a6e21e8461088231ec221421b829e0a2c000835106ca3e8c00d864d04360a6c5e88c7701be223405e4bd1829e0a2c000835106ca329c14d821b029e0a2c000835106ca3e8c00d864d0bfe17dc826834f0b421634655888b01be02f214dc21b029e00042308c7b05352aee2e9825a8437086c0a7828b00022aea14dcbfb08c23f5c328864f0ac22f4414d4bfb80020a2c1a883651fae30fa5e8c01b0c9a15245b0421b829e0004145835106ca3f5c10d8185187d086e10d814f069e0a2c000835106ca31b4000814f05160d5416c806b00aa0a0c2c68724843700040a7828b06a20d9422b821b19551c967fd809e8437053c145800106a20d94653814f08b60a2c000835106ca40cc654838f0d62006c0358bfa829f086c00d814f209a0f661ec8cb48827193444643d984b6339c637414f829e086c65c8c6f003619342ff85f708ae3eac65a421b829e006c10d843d07b2413420984238c9a0524329865113d230ac66744138c9a10f4000853d0036052422789e919ca01dc21186d708de0a1c1f5907114a50f661ec908519d2113c39243d9887a413210dc21b029e104c0c7806b00aa0004826869b013e1a8c3a6871f07b21b5434f87590d8a193429e8543199e3cfc6238729827206ba1ecc64d00021504254805519b20fac1ec4413803619342ff85f708aa11745e882511f4e31da10dc14f00360004326821b209a104c63c8c7718fa197406f8a77111e224405e831d20c1104e0c7806b00aa086c826869b013e006c32685ff0bee16843928fa51f31086e209869b1446063c0358055013e1a943a3873b003617fc2fb85a1043631e463e852b895614aa10dc18f00d6015404f86a30e9a1b6405d80af00361934394858d14e62dac18e833f0cba32347db821a8e53063c03580551f32027a209c0bb031e053c035805508b6115c66d8c77199e) (ReplayFast.packedGroup 6 0x96a0abc01b00d605520a6c5f7011217fc2d0801b0c9a109c00d80090112053c03580550d36027c35287470e761a8c3a6871f029a31f463381570daa14ac63c4157817631820a6c0090112053c34d85f70bfe168400d864d1f4a006c004814d00d6015404f86a10eb61c9c34f87590d0e1934610853b1962337a0a6c5f70bfe16843268c771f4a3392044c009029e038c035814d0536055c84781bb011231ba0ddc06b00aa069604f86a10eb61afc00d8bd882af00240a7814d053623ac643414f831e06143918bd0829b05340a780e3211e006c0358055013e1a843ad86bf02ae2f6463741578d461d3436c845700aa41920a7c0e3211e01940048c77197207640c7814e829b006c03580550c9a053422b8a7b150e320c0c7809f034a1a841f1875b190a1afc393853b198e10440df414d80ca002463b8c8b19720a0403a829304ba063c0e9814e80cb038c032811f00ca00240719049193501960718c9701c632540c7806b00aa05346508285013e1a8c3a6871f0012006c0ab901300c9055e6508c9b0246115436a414d81c632540c78009193629ec032c1bb18fd0026004843d0882111466c8be71866019204cc31d05ba274a032c441088a336421e85d30526321c2e6801b0c9a17fc2fb8cb50b3a0c7423185b714a5002604c800900ca05320a7c06b00aa027c351874d0db2006c7d7821305b20f320a6c5e119b102660718065192d0026032800100120a641aa809905ce329a04cc0e3192e30cc000829906aa0b64035805508ba31cc669827503222fbc04f8c15190d0026032801b0c9a00248098c2a8013019463d806501320534035800918de23ac13a808919050026035805500ca026413b809f0d421d6c35f814d003617340a7831d02ae00245a38c72829f01940a685cd0b0601ac02a809f0d461d3436c8748829b01ac02a80bb08ba2f446398cb50502027c351874d0db240cc639805517d21d2204cc0e3192d02260ec825280cb038c00d864d0bfe17dc03280990af202242d085e11f4a31a204cc0e300ca006c04c9013029e09e403280992026006c071814c8133038c0328099003601ac02a869b0432027c0c78a8904b50866000864d0d461d3438f84150952150409185e1180d048e2fb85ff0b42193464a8c691942327403cc65d0b1a2daa032c0991866026455480010c9a01940c78bd10a8212a403c406587ce038c03580550246423c04f869f0d421a8c3ac875b0e9a1a1c35f871f0db2086418e8c6f12da018c032800707aa046460241bb80d60154071908f013e1a843ad86bf0492006c817815701d22ffa091c0e3024606ec41f827518dd06ee04c83e700d6015404f81a517ea0a4c84d821a834b01ac63390631f89048e0718c9518fe2fd40dd409981c6006c04c9013024615e40a781a504f3063c13c41a58036038c04c9013024615e40a6c14f034a0f9c0358055013e1a7c35087590eb61a1c35f814d04320c7413cc5e104b5086600d806b00aa32ba0a7c64d205e29d20a6cc7f0bc23242091c45d1ffe116c22e8099202602ec1f380e30036000402a864d0bee18040a6835505b20b9c25f814f024609cc10c8b4282470f9c0358055013e1a8c3a6871f0d6a048c656841318b5086664e84b117fd053e6468c8917fa0e3c7f884b10d7641541ea414d88b602ec071806b00aa0d3c22d8099202602ec071806b00aa320c63f827704fd02661f380e30132053c0a6818f04b6178464a805518d208642c6867e829b038c04c811f01c602640a7814d049201ac02a809f0bee17fc2d083e704f609e463c8c6f18fa116418e89db0d2909ee12480e3029e006c13c8c6f08a231f213cc06b00aa027c350875b0d7e1a7c3ac8687003605247e280630b1a000c12d907102ad060e64a84511941053e34d82790111053632980e3017602bc2308099029e096412e81dd04de00b40358055013e1a7c35187590e9a1a1c38f814d0306117c3958bd319bd060e3268425085a1784610414f989a32420a6cc6918b232840ea86e4813302ec1f380e30002015422e814d013206445e88c79193a0d441aa835705b2053c35b8c8c829f02ec057825d03a63d8a0a6c45d01c601ac0c1814d18f2327413a838c829b038c0a78249029a40f413d8c68829b053c00080bb03060d5416c845b00d6015404f86a30e9a1b64209814d18e9104e0358055013e1a8c3a6871f19c5053e05d818308b602bc1f380e300d601540a7825d03ba0e34209827518ea315401a80630d0e1d6438d8ce2882702ec0718055193231641c7803500c61a1c3ac871b09560f521c6c0bb00020d441ab8055013e1a8c3a686d91f5e086600080bb06aa0b640578fef18d1053e63f8c6704ea053a0c1c45b017602bc1f380e300d601541c6821904ba07740dd8c6f192a317413a818283771184071801b00d6015441f867703750e3622d80bb01c601ac02a834fa11e09fe358809e843302ec071806b18fe320c6338277029f40cc7e240e38002053c14480e3087a086413f85d3210a0d162118cd284ff086421e8289088e113413f86d7199109fe3268ce119b633ac29e4219887a1934220843f088614f46758cca81c70864071818f18be3f5c6138bd081c708640a7828920260174035814900020154329865101c6104c7eb835106aa0d5c16c83450ba60d3c1c6827f013e1a8c3a686b50a52)) (q (ReplayFast.packedGroup 6 0x194c3288bc71e7a2f0422881231749031e32786510ac200043268f3d17822ef45ce854914e10026004808980022eba004c0090bee194c328860305e6031c0ce81230111052e0008bc682470d0c0be40c7801202e48268078811300040918ba480131494044824902961a7412f8c5d007631bc02c800920b6096c65b806b0d3601d4143825d03a632d41c7858d180a03a40c6800f0ce61d6c350871d013e3fcc06380c30e4632ea0a5c08900ea0a1c12e801f04be0d0c004806b031e27a47f6814f00f201fe06f8455017901e62fb85ff0b4200043268ba3178e2edc79e80791781002604483430ca2180c2fb8601003610dc03f845d001230bc6148c25183a0bcc5f884bf05ba12c45014009811201fc22e86510686006c21b864d0bee18040048cb7197632d42798c05097e12c457e407f850e174a004c06b0012006c04483430492052c51a807f18ea303c6658cdb17b6337414082dd01d212c4063894880ff052c2fb860305e63fb40358343003601d4143825d03a6096412f815501d201fc27982a9037901fe6708cd318c62f7c1c7803b018e01fc00781ad0d2d055632884370c9a287c52d8b0d067e28120a7c00117462ef45cf8b91050200ec06390268013053c612814b0011053e0a58bd0811300045d7808902ba180c2fb82f302470c740008ba30b962e62044c1230c0617dc1798c8318ce2ff416e85ff0bee321c2d080891461048e0ae81230296026630185f705e600043268ba317322ebc79e80988247180c2fb82f3190632246338bfd05ba2ff432685f70c02052c64384bf191a12c42798a1681c71d1c35740959f0a41d41b282ee800300040ae40899922163463340659fba1a1a00dc457209900260c98197182500060008009017e032406580cd0036019460d8c3d193601c408f829908ae3f445e54065803600240648bfa8037002406680cb0192006c0328089012a29b40c18c9c812b006c032864d0bfe17dc071809504b632d41198cbd0b2e161c5b440e3803601941ec80958c9a006c60c80898012032c0448065019a0324536801b183601c463f828f0246325a044c0010036002406580c1019a019404480c90bfe17dc25e868b0d3a025402e90130512323436b86c504a208cc64785970b0e19d204ac00901822f3c06480cd0d16019425e801b00ca17fc2fb85a1144616343268b688113193464d8cb91832179a032c009019a032c05f801b000219340328457209a022460d8c9500e20c7440d80bd052e31a404a907713a50256000806508ae413400480cd0196022464a831d0036193405f8c1b00e2206c05e829718d2024c04a815480cb002406680c10196006c64d8cb90bce0c74032823119550196146864d0bfe17dc8198a730b3a08f4655400981c6002408f800900ca10f46194009803619340a78c19001102761ac8a408013019404e90850012096c0dd8cba813b019404e8297087a174a04ec217196a085c0df81a5029e038c00d86530c9a193c18e809d1e7e0e0c5208359188d027610c864d0036053c18e806518f202742e489d2813b0c7400d809d18f108660a7831d0036193453b80650a4229c480d80e30ca6193c10c90690379086600d809d813602740aac06b00aa0b644b686dd0e7a1b0c0aa4217837e053c03281490ca619443268447089a085c6218cba842f019422684470012038c00d831d042e33145ea42178492194c3268cdd0cf609ac4ad41bf829e00246678065087a2aa40048447089a336c6628ce0834b019421e8aa901c6053c0d28c96837b0f3410b41a580ca00240718447089a32646628c9c829f019400480e30036053c84281a5037a06fc2278344837f194c32686030bee193c12d8c9119d201d41478f3f070631441ac8139042e23bc18082ea837b0194842800919ca33840ddc44f084506963748ca0829f01940a68c87089a288461a8c8c829b10f44754089993631fc14981bc80cb038c044811f01120a64004800106aa01940a68273029e3e4c16c806b18ee2aa4608829b0d7203a40c689f4829f01940a682730002022414c835505b20024035805512da1b7439e86a7013e064435c85d2829b0194004808905324124000835505b20d441ab8055191601d4147825d18ee074c13a8f628113019400480e3003601ac02a814f0112404c36d809f0d421d6c35f814d034a32d40a781ba834b00240a7806b00aa0194071808920261b6c04f86a10eb61c9c34f87590d26006c0d28cb9196232dc33d8c4f17ad06960a68009029e01ac02a806501c6022480986db034905360449013190e06fc04490130012322c641814d029e01ac02a806501c61b6c04f86a50e8e1cec350875b0d7e006c0a480010ca619343278219079a085c1c18f3f15650866809806b0c9a0b644e48bfd0a8203a45f641bf8112404c0048c8b029e01ac02a806501c61b6c04f86a10eb61c9c00d8453196232220a6c009029e01ac02a806501c6022480986db013e1a843ad86bf052e05340df8cb908ae175c2c18595196a1bfc65e41bf803606ee0358bd8829b0a5c8098c8b08ae175c2c18595190e1bfc6474089829a32d40a68c73029a00240a7806b00aa022434d8065003619340ab903119b1055e04f869f0eb21b9c39282d9079a0a820a6c009029e01ac02a80890d36027c351874d0db21a843ad86bf029a055c18e8c6f0b8e) (ReplayFast.packedGroup 6 0x2f2374c11505a91b9e08583428dcb04541a146e38522415a370c07101aa02f236ec50905cd1b6e3828bdd07223d321ebc3d700ca018a36cc51103011b5e03280608dab0fac1fa8ec28ba3115c2e846d38152029c2e945638ac619542ae469d80fa1a740d746d186b206240df411b83260b7408d46cf83360742365c61106e51b1628a865a8d870cbc13c437386f60dcc32d46bf822e14540be46bd890a0a2235cc4ad02391ade2fc82768d6b0adc13c46b18aa60742357c36f0cb51ab67f2807c851b0a3415746a7818200c402f46a58a26196a351c0d704ca0aba253c33104d901fe14581a300fd093e0eb824f094e07c2350c4851f2d119e2a584668d3f0e2c1ea469da06e1b1a325c45d0c95129625286968bdb2d5c25290070bda0182190c2b306411a6e28983428d330b147c6870b06b51a562a581ae8d1703541784681814e02941a8467f834e04fa33ec02d078919ee3468443035d19de08e8f2f0d5119d624c80fa8ce70b644a4467181961482337c1df041d192e14c85d48c930ebc79b8f6c8c8f15dc1e3464596ae017a321c0d9086202422f6c0fb098604721cac4a106b90e4e1ca83930c15179e2aa865a8bc31be437744a7894e1b8a2e5c0dd08f10bc67a1847e85d30ba42fe82f08b9301a481345c780b21a622cac61d2085160606190288aff016c33f4081850202022bec0691fd515ee2d18f64813b061c04e452b830e327a294c187213914860348c4e8a07000479e450187f63d72031c05500c5017e02a805e80c30154030415180d60542109c0590425020e0348082849f01b4127415380d6054a1ebc05b07ad0f5602d83d487b7016c1ed411d80ae0472090c0570241046e02b811a80fb01a403e41a98c1a06a227fc7550e8913f63aa872e89f71d5437e44bd8e9a1cca253c74d0da112963a686ac89471d644ef441f8eb2107a250c7130e21127e38986f688b71d0c3a044258ec21092228c7070e6d112e39e86d2888b1d1c39a44438e8e1b2a210c75b084110f63ad8716884f1d6c36744258e9617b2007c681001d108e33e800e884319cc007441f8cde003a0dfc0c900aa06fa20ac0e900ae3eea0f3c62d03cd104e03a873e88231834325440f8c1a3d421ecc60d1ea50f3606e8f48871b01dc20f409180e202421c2c60f0af50b4e30982d285ab184c16a437d80ee10821a7c077084908a602e822884bb01d412e425780ea095a1a2c60d0c850d0e30884a08683193427e431f8c9a13fa173c64d0a010b5e32684fa85a3183c2c042cf8c1e15f214dc60f0afd0a5e30884a6851f184425142898c22127a142c611094909fe30982d084f7184c16b42798c260b3a13bc60d0c89097e306864884b7183432342598c9a140a03dc40f00f5094e02e8f2684a300045e0424d80022ef210dc001177108660008bb6842f00045d9421580022e8a0ecc0011729074e0008bc4837f400c02f41bd886211ea0bcc0cb156d05de0bc865902ed06ee196826683630de432d41a98c5a190a0d2c5531ea9060e29e853f091a14020aec0dd08f5048e1408059031e0d04091896c82af195432c837e82471b643a68702812b0e1432b837c80f7002430185f7012a002403d88ad00f101ee82080091fae0a2c037836506a23ef40d1809f00f6057404f800905160d941a881a31fae0a7419980010c9a2e7479e8ba5154e29d418f835b0e161d743788ff905ee24c433889b680f7097c1a1800117362e7479e8b9f172203a401d80c300f6054c34980c78eb21af204fc0011731027607281270235026603981a100fd01e60008baa801341fc0008b9b00022ebc04e831d013201e400490130002027c0638123045a2eaa091c6530c9a099c4ad40c7800231c479e409f80022e9c3268bc703063cfc0d2409d8012404c0d44099801200041188baa80f30224329800900f2193c1c19013000202745d3407980022ebc03c800900022f1c0009013174a0c74329864f150608c41128381036101e60048289205a00045d781230012404c00d8001174a0c7406340098a4a02240008bb900022e8c035818f001220fc04c815700f2052c0d680590896193479f8ff5013e1a8c3a6871f0002193479f8bbd00b2112c5db838f0b1a0f941eb41b1863a3f820d2c0010bc22ef20c1c001174a3cf42288bc080f3026403c41578c9e194c00483830c0617dc17988071859053602c8214813b00045d281a51739026604e809905263f9a04ec6530012026403a829304b209740ee826f013a035400f883f031e01ac0a680bd08ae11747f681ad052600045d18f3d1fea40cc0ab409d801202640a6883f031e01ac0d6800117462e74823805906b23eba04cca4d00022ee40c1809d0352193479f8098835b00045d341a980022e9204ec0090ca6193c1c1809d18ce31a461c81a5863a32fa04ec64f0ca600241c1818300b202740d2831d0352000465f8b9c835300240c18059013a20fc32786530706115c3268541034a0c742548c3d036206b452481a920e62ffa0d8c447192d06b60408bfe834b193422b853d0a8620fc63f8c3b06b2033c0c7806b03621b2c3a386a5146a027a0cbc6a5013d0276327865300120e0c000864d174a2e9c5ce8f3d063a02720c1c009107e063c035800117462ef45d28ba700b2034c21f831d03b20932004c0090a4905562568a1c829f016483941238002))) (q (q (ReplayFast.packedGroup 6 0x27a2600c0b1003a3e6a5ffc0b301622ff61b0835297f702c4051812503a22f32252c07d094a03ea5efc8891ae50f5e2df85bb10a500361818bb8800b003400283d691130f9c1f88eda85ff18bc17f888886cf0d9c2308bdf06322fd45ea8143096e2fb45fd810b178e0fec4254bfb909a0f947754bdf97ea2f7c3168be897eb16fc205469985621a625f8c62d17c92fbe02e83e507f6355a5f6cbed098213544264bed90a2130c43b436797aa0d9a5efcbed17d22f945ef4bed8f222fa43c28be509aa1e225e9c0b5016214fc5e9853c974b02d40518ba497d32fa45f6887709c621325f6c4cd09a221425f4c7910f0a13243c54be5890a12ea5efcbdf09ba13644284bdf90d2138c4254bd9816a02c4316853e974b16e423f436786ce2f645ef8e2f17ca0c645e38e2907d602c405181d11bea04e45d2879109821e2405a80a30b7e2f9e20483ad08f92f9618a8bd897bf2f6418a8367095e2f1c0988bd917b60c0c058805d1d5202cc3bd82dd06a63bf25edc31917b12f1e69484af1b310d9e25b8bd9016602c443b8bdb17be0d9c4188be50f160c141a98bc70ff12f9605880a3024a06ac0e88d4286cf34a418b82ff0f161fe40978bc706ce350a5efcbd9062a12dc442887717b202cc058883117be2f943c5830506a61fe419c8e1c97cb02c40518125035607446fa4bdf896e2f6418c81310f152f6e25b8885016602c402e8d5b1c0604c43c58317060a20c41a987f906723a725eccbd51af22f5425b805d1dd6384c74b83eb095e21345eb862b10f6162c2df8ef297af16fc12f4bd5816a02c429f853d0c5a2f4e24684ba97a334e45e7c12f1a3d2f365e68bcf1a12049c68f4bcf9a722f365e6812d0266372a5e6cdd1025237ba5e5c12d1cc12f2619581d0978f34a416e8d84978b35e470981291bc12f065e08eb11d52161c7594bc197823c742c48f1e9783162c2c68f24977b3bac2c68ef4977302cc058805d05d218bc4448350976f0ce47c18bb386b62ebe25087688ecf0cc43b34bab9f1a0b1a5d3c29d04812e964288785035620aa5d1c32f1e692e7e285865a973b383c6b9812d1cbd2e6e02e82b705dd2e6602e85690b392e562dd83c6972302d4051847e8b8f1a3439083e707aa001c030457f84ea171a0a6c57f02992db6302860903d92dae1c583e107a92da6383811696c302a405385d6968f10b41c8838c89eb13d47cd4b43814602841c8804d005d2c36026840b07892bf60e6813e957719ac7af4ab78c5e0c0c12d45618a22158217cc2f911592ace18a88888b5f15a42d74aa98662023c1354aa7874a0edc017489d86720d72448c62b111319a413b47a98f5206c23dcc07100ea082413647a980e201d415481fd04d11e761d9840883631ea453a81b08b5f16bc7b641b18f3a06c43e247a7864e09e20d8c1b10cd228843dc87a70a32222403b80730a160c7a3d3c7a7065612a40d88669015e02b405583550a7e0e040e1807500e6391476a833f063a1e8408c8e0691132274444851f1121227628d852311392a2608c8e12948302bc050807700e2290253bc66914db16fc13b4259815e02ac03b80730bf614fc12c47bb88de15923dac517086d1e763ce87b514ea135c3dd479d8f3a1dd453a84e50f751e763ce807100e60cac085817e8f3b144c3d841b194ee0c543ce8a6d062606c428a8a890ee906c6189877503622a2626f87b483630c1c1898611065606c435f4a87840209a253ac32b00e201cc53a4a838c6212ea53dc50d0e4d29de05680ab00ee0d540044a758a22072c0be489980ee01cc2838a7490e318a47bb479d865601dc0388023002601cc18983070f3a1afc1b383790396002444c887102fe045c308865a90e3145426c88708d7f01c4011801300e61afc0bb4a75890e0b9a539c07100ea09b2538c23704d5294e1968a5294db0ca4038807514b70aa41354a5383fa09b2526cf730ec91c8e309872294930ee41074a4188fe10da51ac5e105c528c603880730a2207140be4a238c3a0ad419a8f7e944318b412d475586521d5250fc62d0cd2096a50bc8130fde0ce44144a05809202420f4c1e903d6182a501c3310e7527d629f80a508f927c606f847c883f01640ea841e93d303a402b49df80de112425149db818a033c67849d38a8e152c6d0426181ae098404849c98c3e19824b6c0db033602f24adc19d01791d7e3af874e8dcb121437246d78dae0f52228c4510d2125267158e2d0b123802498c27304ea36b2477c6670cb505460c680e902a123ae81b807c8a4303042904675808219d2355c3f50932018435580fa88431084344405780ae3192090c18720160482456c2b7065e09fa41fc0d70121206e7b8870c900f0e040b7865a8ecf145c04781808ec30a2c1aa475d870e01fc2b2475b88b61d9a3acc5110abd1d5615483868e9b0c541ec474b821209fa3a4c1fd04f11d1e28682888e8b0ebc7b6474385121d063028f6c8e7f121c7cb473d890e0a221e5c08f04dd0f061e0801907951cee06c80908e6f0124216839107851cd6283848706851cce24382848e5f0ecc14b472b85620ce41714727890a0d0a392c3b9052d1c8e193865a8e3f0c9c13f471b87720a6a38bc1cb07011c4e1d98f6c8e2315b401747078a2a0a22148c29106a11c0e08982848dff15b42b5802e8dfb183c32d46f796f60d72378c1c90372) (ReplayFast.packedGroup 6 0x39d466a836f0cb61bac5ff8efe8dd738ac0c3812d0192017460f8eaa86df38ac66a805d1d56000405980a305b214a4764865b06de316a32fc08107ea16a42c081930aa6153c090865f1cda1bac11e86d48dd7388c660805d1d46000429482d905ba3bdc37583610cb51bae05980b10695197e05183dd016a11ec2d485810102064c2a7812100022f1c32d83310cbe1ef41dc8c510f6e13443b9465f82161ecc18c84db0f85118e065805d1cf2118c6d8455182620324231c0310d5a1baa0c9c12100020f7466883f507f63c3c78c8c4b1891048609083eb0326084c2a88ec707fe08f478e4213985e08f41fd8ec482430fac02e819302423aa42a88bee83273bac1fd85511dd1048613a821301960ffc09883fb0242064c53441218cce19ac05980b102420d4c231875f06021e6a231c3010f3d084e71483fb0aa2389a090cefb0aa23bf2040c5a90b020f745df8c45010215ec166812117de365c6928d9b07de362411d8d4b03aa197c33586670aaa08f469f8d67025e034452489e908c6084a4f4c0b301621db66c0830106a5197e3d58bb513b5084e13a818700a60b741ac82130eda3ed2090c2cd0af62efc62283dd016602c402e83e507c235646938da31b1a12bc4f4866b0cce155411e8d411ad604bc5248ba70242197c4214ba7816602c4422865f86b20c041a98d828243033c029861710121d3c796865f0cc6113c1ac876d024129263c0879f0f360d643afc75f101127a63d58bbb13b7311c2b247bd8042004461d47ab8042004424e87a58a1e0f0a166cd7307ca35da040c5810b522efc02e85510aa602046b98d531a3e34e40a28bd107d230cc510879f0f36185c40484db0e9e1e247968c1d0cbe16343ca408187ba02d4051808108f5053e6cd83e11b21020660d85810b522efc04081b3029e154c2a8854f188a0b346928d3f1a963624097804307e6196c6cd823d1ace033c692818702ea1a7467c42cd8aa60f846918d3d025e3d04198877306260c045ff87c70f561e9419c8d7e83672ed41f08bb0829f08ec0a78bc307d22ed20a7cc450f7902062d48581177e154c2a88c4507ba10a42188bc701023d041668c4f174e08dc0d989db0166007c198816704ae053a4edc011003e2924612414f93b602cc058812506020d2c4f4814e974f16042d48bbf07ba2f1c0408c4f188a3d0405980a3174e06cc62dc331055d053e02e8d251aae34c46b0814f1b012e9e040805d174d27a602e83e91a5635746a28d9f1a6612bc13a818700de111c4f44c4f9262311605a80b1188924c61958f40836735b41f48d6681030f745e38431085216a42c08bbf0aa6306c02e823b189e06cc3b58f4106c20dbc0b38d631ace354469b8d1d1ad233cc69684af088e030c040476b987e06b20d9c357053a06cc194826e8367276c0598053003e095c3b5893118b631746a58d1b1a6a35340c381b3088e3f5262ec03b201e01f20d9c12f030e06ca62dc05d04ea09cc6a7493193b601740298cf919e233ec6778931030e111c7d74c598c3a315662b8f78989f16041ee8bc70b522efc2148c4f0f7b1ef47a04c51983a2fc42e047bd86621ef2627c0b301620d440044bc780420044308860f078d2efe1ee80b5014635e46cc84b7178e0f941f483e11b4236946c7823b18962efc32b823d08f63136218826f0f6d312e0108011085e12741e14bbf84a22efc624c55f188f05b432d4c43803a00443098611022d30fe05a805d00422f8403dc07b043530f673683e71cdd30ee61283c28b5330f460d8367112e30fc44a85a9187530fe1b38897183a133c43b4c3d98360d9c44b84db10d130ee60d8367112e160427384cf0f2221dc0878be50fba226c31a88090ffe1d447c68f7897df01745f78ea698730fec73f4c2f87f60ffc78d45818b02343c6178c3587f637a2617c5811a1e37ac6e783dd016a028c6088553027e04c41fa8de7185e1e2c26187890e6a30040de8176985f154c010801114f614b41e18c01086205da2c0c3eb0b0130ae05a80a308f516066848d15185630bc1b3862d0cce0d141f283e1186a344c2c08d0c985f306c68a8c2b187230bc1ee8b91185930be617813e987334241f283e907c2344c68b8d0d186a16043c884e7112d16061ee8053004200442968a7b185e14ec32383c31a0234446818431180201bc2238ced0b0233fa615cd1507ba30ac5f48cfd185e30cc6804c3580ba341413a823d1a0d30ce09784af0f1530be2a98c2d87ca344a615cd1519fa306c33f8d0107ca12bc689855310ed306e1ee80b50146150c6038c1b185611fc6894c2b8a860d9c27084d509c621bc085879a94930cc45244c298ad20e122c0c03b0b01309e30285f90975309600e8011022e2e8e3098ba2983f0a045344c1b98360d9c60f84e109aa138c26488b110de1e6c441810f17ca1f9c45d86150c6a20347bc86ef1e5a30862e2865e983f0d9c27084d50992220c4378c1d8c622f922cfcf8d0591166e2cf85f90b35306e60383dd016a028c1f5847f1bd130662898726982f0ffc60ac3eb1dd9304e1f18ede98230f745c84647804200443234c0787ca301c1fd8d72980f0fec6034c0f9be604a46e94c0b8c2e197a090c2dd05020482603c3e506ce138426a84e30a961324432888310de1e6c69f851302761c9a2bfc5c1047a08ec2c18d651a9207542bf4c05831a)) (q (ReplayFast.packedGroup 6 0x5a40c381891c1e38640b8836106a105c60b48187031638a460482191e8230420b4c3dd016a028c23f8057007604cc064803302d2191436441698a86015c01d8133019206ba08dc4ad0f15015e01d8d730236015a069c549180d0276061807c810712dc441405787ba05a424b8021002212646c483c309b61354692812b01ca145c02b8cf9007202740698d31031a047435990370105027667c80f71a7e0604061809c81a72ed410c81630cb60de40698519096e1e2c0e28bec81a702c40518d990aaa07445ed889680af0f740108011078601746ab8d250e6e10c46ca8d9700de140421f823d1ace09d40698057030e063469f81611a6105a6692812b01ee12742528cf902e234c40b48161027e1e24393878a82e303dc24e83dd1a4a04ac072818d023a1acc7df8fe9094a33e407b80b501f6054c0208d89168e36542798d9902e204fc3c4878b0a2a1c9a0b8cbb5043202d40588021002205cc0b8865b0aaa14e439383c3011e1eca252cd2501ca3004698818d0cee172224ec73510ce12dc28c852d06ce0dc643484e110dd046e01d8d2501ca01746ab8d7301ee0f7424e84a51b2e04ac28084ad099e130c1f78d991b1215642ae85650aa20dc46c0811b0d663efc2bf45c9807203ea2bfcd2501ca05c407d803919f10dc61b880b301620d422a8c5590aa115763208555027e1e6a2acc021002214343d24551976a086432d409d9a4a061c072805d1aae02cc0588053035e1b24803809d02360b645fe8d80894b00ec692849d0aa234fc09380e501ee0f7405a80a308f6143c09f84c30f120a5c2188cf90072030c25245519a4a154c2568d988a9f1814142449d9a4a0dde25684c9099e0d9c44b435980ba18c42ce42df8a3202d40588021003a18042fb864d013e2f847ce84bf0962140c43a42db825a064a14fc3770d5d07662e2858e839b171419c89c8836702046b983f51db502061f583e11ae100ee01d8511010200ec1ee80b50146145c23c40818076020428c84b713d214440b781b30a9e0f745f683f507f63c34713849d095a219a0d9c5190a2212dc1ee8bed07d60f9425583e110ce12746c6403b810200ec16689e9036607642c08519096e0f741f284ab039a2fa443b813b1491073625b81cc83b315ec28c84b71b2e34946cd8545095a21dc0e6c55b0aba190409d888309ce1e2a0d9c2cd0a3212dc1f583fb1c4e04c4256878b063204ec441856309c221da01dc03b07d602042a8803b0366304428c84b707ba02d4051805d039a375c70083f507fe12b40ec8ea3053e3aaa0e6c0810aa200ec0d98c11000214641ee80b50146014c0e68c091b9e38241fa83ff03b2032c13a8e231c5608ec7a1847b1bf637cc21480350272062c712805f13be1a1a0e6c0810aa200ec0d98c110a3212dc1ee80b5014607346ec86d503b20ffc2568ec9053f172423d41cd807604c413a803b019602040ca81b30a3212dc7e182df05b60ffc256878b06320c344418f910fad06ce1ee80b5014611fc01d85510102146425b80b3016201741f58ebb1c1e3a440658195026212b413a8fc314d21e2c16c8ed1028a07341a5403b8102146425b803b036601e46b98d1f175230444ed821782da3d0a0d9cc110102146401d81d90aa212dc1ee81b3029e2f1c10b83e903a6196c7a186670dd5085e1ee814f178e08646928d9b0cb612b4333867a829f053c1f483f31b1106ce28c81d9096e06cc10c8bb51ace3494256865b016602c4320866b0ab2220c4188d3f09ce0d643b6878a8367028c1ee80b508f614640ec84b700ba113425583e10ee217240d98d65042e19043358559110620c469e84db053e219c11d87471a4635540c3857f0c0a0a6a10bc2170cb5172611d8c4c83b3195c3de403b8aa2020428c84b707ba02d4051805d00a607646838d0f1a122e4c67e8d05089a0654258827507d20f8468b8d0d173a20c423d8431053e33b42e4823b0076340a5cec0b5014611fc335865b06e2157a2a8c551173a343c68483e9047a345a5cec55107d637741ff823d1bd927a64f483eb186927a66168d0e8aa302042a889e902420b32524c5471a8127a632b851907ba02d4051847f0f7b05b42af4551987e020428c84b707ba02d40518551059a1ef46b98d1f175211fc7a189db828a274e6198d388f7b0b3461f8519096e0f7405a80a308fe0fac7078ca5095a04c43c58f4302890b3616687ab87d60fec77445518aa204822c0c3eb0af60f946d14551810216041ee80b5014608f423f82370cce15642a883eb0102146425b86eb810212ac1f48883110a3514695880918661d4418683011f1a1f5c7bc87f88aa3028c1ee80b508f6146425b85511a4a366c256867b8b56220a2a8c5a908620ffc73a8e811c5615446e345a987ea0ffc78845818a320f7405a80a30b02310c5e3813b0366157c23f85a88cbf0fd466045a987d633341f88cc08b0330fc32d454f8a3212dc69f89d31a4a084e256887682430a7411e85010242084c6cb412187d20fac6d1408181020fac090436f825a061c0c9c67b00bd04862c085a90102048400083dd03260fd41fd8f0d199a1eac4ed41938b52160404081930aa6048400083dd016a02cc1fa836f182e3b6c0a28b9d0f7a30ac1dc8c510f16133c3cd825b0c5617543ca879f0b8a3bba1b7c08107fe16a42c081930aa6153c09080010cbe) (q (ReplayFast.packedGroup 6 0x1dbe248802e8b5f0ebc2d7476d867226623b5c0dd08fd1a0e3418f788e9b0aa42bd474b8c3e308225ac62d09691ca631585968a73136429c46eb89961384563459f8b3e1d421cdc4910c150de61bc839a8dab2b9c2618b4c8d773de440d835e8d733cb410a46af8a463b5234ec35f16f618e2345c01f01660972155c2ab04dd19ee05b81d08cef16c41c2467389aa130456c465f877a082c14d46458ea620222f5c5c51391173e0cc80bc8b9b0ef421d45c984020a6a2e3c03b0fa116a610082d08b23135426b8aee8b03135c26080828aff08041c2457b840209ba2b0c03b109515762db859a8ab32c942648aca8aaf132459445518b7a0b422a4c4d509ae130456d453989aa130447e452d89962442292c0c30d39076630f81d88a4303342e3450181921ca227ac45513e90d561f585a885bf0a2c4b642db806215f213ac1a105b50966197874a81a729ec06942518a2e308a10dc62d04b1085619c8f82813f007c059825d003a02c47ce8ff7013e149407482190042193405a8bdd0436111c3b5805d042a09d416f82510a8212a40c680092076411c339835481e7068407944a5865a1ee224ec66714410be608482f8862f0c5c50f40058b1a001222ec45d052602f2231c02d0451112e0e58560887f16fc3a644278c660bbc20fc6070b39053630482ee800b00140a644138b4a2dfa1fec50d06850fde312861b0c422e321edc5a70b562e021e7c5c515e50de61bc857a87370de42808da286f30fac617437795de169457540f381e613d21b8c48706810d862b8802e83c7078c20942f181e613e47cd42db88b213dc29e41bf8b9a02ec2e741bd8b8a19843b284fb09fe0b842f585908327131c26684d316650206040886902d3132c433408189ae131443b40578f22130426b878b0f362f5425b403b8076015c04083eb013e03dc1ee8b9707ca0f846938d23182215640b484b71a5212ac0c988830cce196c19887b68327139c0c94169972e027c07b85531e8204fc68c813506621dca0b1c5170301020602b83eb0101034e25b80b5016206f2040c057007603dc1f283e1095e034c6c6816302d221dc270808082d30f7405a80b10042004425b8169078606f639a853c810302041ee817917d1058e02b83e107ca034c6c68581007604ac257808101ee0f740de8163037e0c643c541bf8042004453d8b9482c703dc0b1879a837b015c01d812b095e03dc26d81bd14f6058c3c441bd81ee064e3c58163838a04fa069c03b0256015c1f484af010203dc02e80d3034e058c0c985570aa62bf425b88310632220c26d8867068617ec30481bd06ba0ccc17987f9067222120dec70d0ea62024442419387ba02d4051847902d221dc27081798632220a0b4c4b7183214641b3837109aa136c44b41638f1612dc28c85530325034e09584af07c2039407b83dd027e1e2c25b8519032614b40b18d3d030e047435986bb200e40dc82a86c901a605a20b1c163180205e20c9c79106ce13843cd417981ee05da0b4c3e107ba02d4059805d1aaa05a43ca858d0baa364a0b4c0b50146160c1ed847b000e0e3c04e8d8b085633da069c097079e1e5460e878909aa06ba040c03b010204ac02b83eb1a3d0206166805701020f7405a80a308fe00ec06983dd02c633d401c8d1f01ca05e469c8169030e02742548697200e04720bcc0d300ae00ec07b8553028612dc6bc84ab0f1505a60698d1f00ae00ec07b813d13a5058e05a80a30379048622581f082370654258811c81a70fac02bc05700760484707812901a603dc1ee87ab02862e442a984b702363baa090c0d300ae00ec1ee816902c6048409b83fb1d8a08640df8db5018200cc0bc868900bd05e6060803311d504861ee8163178e034c01d80570066086416d812905e2064c0df8bef02f21a24213823b024230e20c9c21907ba02d40518011032630bc23c8a031e850bc616d812900ba0bc41b083ff1d5605e41b7c689206e14821b0c3ff1b8d0bc616d8129019600cc1ee82f117de05e4344903700fa0fec6e142f1816a028c23d84290252032c019805f0d0e1a2481b823b08c609d403e83cd00a637146e0819513bd0b6e065803304320f741fd81371c4e017c3449037037e01f46d341bf978e02d4008868b0862280a0b1c0d300ae00ec16d81690daa197c1ee80b50146017409b83f51c463a8c07281790d0e3cbc23f8e2304323d0c2a981631e1e39240c886b882d306fc11e816885b70fec1fa8f0c837f08f410c83dd185e0b6c19881be85b702d405182f0837f0dd405980a3055d064e61784310b5105a61ee8bc719aa0fdc66040d380ae034c72f81691cb60ffc11e8e7482d300ec0698e5f00ae37cc07280f7181e017472c81790d0e1a242138fbf206e032c01983dd01f6125c0b48e73032639b41fb839b1cea01f46d5823b1caa107c037876f085639c20c9c02100220f0c218807d1b5505a602e8e5907ba11841f883fd187a39d43238e55024307540f840d380ae05a409080d3030e0fec71340d380ae00ec09980c9006601740698ea71c4e3b1407281790d0e0b6c797854306ee14aa069c057007604cc064803301a6064a090c057019200ec019812101a606fc1b78e0e837f0484069805707fa00ec064803306de06fa069c54301a506fe11e8e2a82e704cc0198171830e06fa090c16902423ba20b4c0b30162) (ReplayFast.packedGroup 6 0x42c0e2855f02ee03cc1a14d058ac200ec26b8850835b3f3c0d64d0382161cd267fc3ab09120a1267dc19b0d02074267cc657030133de083805099eb3b3c770865d1dc930ae05080ab1855295603b8a5499e706b47e7800899e3115429f4c0b82b6302a677c65b1ec205f263cc0a518f133b60278f6c99d7067c7cd4a63813e05f40c0807319ca03ac80b804d001229561c8802e94a3294452a84db14c5294626b8a5099d30d3c2b583910535339e072811c99cb00b4014864d1f363f2c05c8ce397c20022651c0a51945338608481428dd71bac1734c058c461caa545c4b1180928de5458335146d330625b854898f70cdc1ae4c398a1612540ad8c39189331841734c398a16330c1a0837d02b607824f9c2c50bc21caa0acc159068127764ee89f293970cdc4e54c33987230ca528c4e114a10e6e31a839a988b0e14303856b0ada0b545a2c103005d2cce15c82bb005d0afe15e82be949701740598cc08c87012432142bf857e00ba23cc45508f1240648088fb09ca2b22480c4df09ae2402294ce971af23af470985291cc127ce525833f13e5223e28f8b44903f31246228c7b1665205e44d888f0a36221240ac815103e130440b4cdf90e613044424cdd90e622ec26b889a99b71454795802f020a0d0a66cc63505dd335604787b4990b042413d49d1866e0ce44e848ed866a23b2633cc85125a148c49045398a72319a49ac935147b146c49549e5947a0cfc4f249dd86720cdc4ee4cd382b20b9a668c4fb0ec9333e28888ee999b03b4077860a999702a405c81d09993067429f4cc783360d42662c5170871330e28582d6998302c41a882e8981712541a04b598c322d62322c645181532fe6608cbf09ba130c4954cc1965a24742688ad0997f2b742638908997b004401083c9081132ee0e28cb3860205124c0ccb3098a137c493497b930225ec26e84c715b532de21b86db082e3d5a482ccb709b6137c4824cb7959a139c48c491189b6139c4884cb5996a131426f88c4996b25d426988c299672ca42698918959f2b3c26d84c515b12b3e56684cf165110ce39f843293032cac48d84d1159d25ee48384c3125123364bd8981098e2332219c511075a11bc7cb8297091210ec219816b1eae158a658c0a7014a0d4a657c519042932b619c835a995703240314ca98026045c6164c838cce320a653cbaf0cc1329619c83950fa116ce31586670b65328e0548540993b11cc23580bc94d332745a486f30d4229a264ec4cf09a63272650c5150685327e49b84d3169132765718c7f126d326e26584e5124532662658b24992f18c430583618ade0d8262fc57118bd32560fa8203005d324e3198225053315bc2ce429586a60a6414a859a98bb18d462e4c9189be13144904c8f8a462bfa646c3151121322e28a86bc99130c645eb4c87842a3df41624c858a3a147c48f4c838b7e0d12640c2b11f02206e40d82c698ff0eb46084c7d802e00a408b49c988d22722633cc67158e133447d4c6998d22b54263890098f7138c5674c79817211e263bc0dd03a231d605c847c98e708141674c71891e182a637cfbf0e3931a626184dd1241319e26484e312210836088820d05a93196024817e98c70c0c12f4c6188b20df262fc21f0b39317618082ee98b718cc2ce4c51802e00b41e14c4f840e0b42626c3a9053531266248c448b9b135c26d84df1201023628b808d0b99312e28b8019011a0ef457e4c4989b213745734b35966a139448e41bd8c4606f2622c93d120e135448d46eb88b214fa36ac03b0f09152636a85490dd6311236acc4b18921b52625cb231666133c5644c49898a136c56a462781ba189a623c3130289311659584c9159d26e62b681f7053526ce2ce85970446174a4d4c9a91372146c4d949a98a3e14744d44c3d814602d461e4c3f870208dc1c14c3d88fa101a61dc515052d30e627284cb09c223f261ac0a10156074435f4c339866134c2738ad4986724042678920985f30bc782854b1cd130be2a385451ccd30b6039807102fd30ae0e8817c95fb2bf421c4c258872036423f4c23850e095a07dc0fb1f8206ba610c39106f9304628a8c1097672ecc33042778b6a09da448c5b51121307e2da840e8e7b141c39e4c1b87220d3a60bc51d0e9512d624284b49823042c14b49f58a3a27d2607c33920bd301e31985710c153006291851d16992ffe3798ad687e70fe41f983e91e192ff62918b4897df133c5a44be987222f6e02683c497ab15b40fb838497a30ce434c4bbf853a2efa313c5171f291096158862708491c461688385077a1c425e3c569178718cc5d84bbf834e0d7a5ddc30304ed0b1615882c4976b131426b8b48976308942ce468386721a0a5d4c45306f91db63b689c6872b0e543b44ba78402099a5cec4c516952e5601d88509727144c2148453051212242438bdc971b114c23f4b7b8c6216825a0c105005d2bf65ee845308752bae5248a6995c6139c49b4a4989c213944814a1f81720d4a4fac51f16811c0e28983bb0e0527a617d82e890b300ec42c482b807620aa42bc03b10ad277e0cf835093b700ac00c811693a70ebc12849c988e202f23a6c331011e1d324b6c1a706b923be30688ee90d3123c01747d18c460ce433047bd88fe1ee606e817c8f573dec19047a58be23e3c40441eb83d607741c247718b4a1d2c322c6450ec9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3745fb400fa0aa003a418c0551eb506560ca84ad19cd20be2268b6a902f11042578b6a902b111c1c783d48f23151c0c585008d5700cc355436386da0d8c32d478191261c2a1b8c50706e11b1619586110d8915761d68a0489030eb43c3442780ba1572040c1ef0b46090a02bc0830426109c02b814301021204266879b093f21441b344818286220c3c5825b0cd22fea040c143099613943c54057893e015c30b82130076109c265808109ca213439a878b102e04fc0d38877081210142d184610c7212042a640578426127c02b851f099a13041b3879b10de21642c0cc11075a219202bc213084e220c1b388170e6a219c26c831900ad127e24f8581063222ea2c0c8751109127e4428213099a1e7a213c49f084e221410984cd02161e7a24fc42719be084a213c213084e127c28f83671a6d127e00e8011084e045c109808310ce127c26b879119122fb224fc213016a02c429f83670b01109e1098427102e0d9c24f888309ca042c3c5449f884e205c43a83670426042c266879a884f109c24f84870426132c1b388591f2e219224fc4870076217442644278426147c243803b10ba1ffa041c2130bf6109c041863706ce18bc3168831102e1bec24f86e70e6a214407b84cd110a1f5c44b8c80893f020c3168367102e17ec5ec850b06820524109862f0df6151c21386371062337c40a904b0e021c2c63d40838426020c27284d7084e17ec421849f105e1bcc3c048438426139426580810dce1e2a24fc2130106139426b8635096e14644218b99108a127c3ea4b998fee1bcc3bd484580ba0ce45db8c870ebe0a740f785a30481210e66e86f30f3d020e21385fb042620c43f38083034e151c0d5879b108604fc45d888301ee18d44068825042a3df42f84083884e20c42fd88bb1086020c44185190c6a20344128215175e31ea421c2131a6e1334373879a9063084c42183670c5a20c428f884493e712dc3fc489b86020ba244bc83106721fe244ace13179635e23eec03b1099109e21388950fb9224e3808892912b084c265803b109a17ec040885d9f2e2172449c2b3064521de1d6885c90eb132c10948178426205c28f851d10e921463cf851f0f151f76213821300761f741b3843f0fff213428f885a8fbb109c3ee83130ffe1e6a424c05d1c4237fc2c68e188fff220c26682128fbb109c4418213016a02c429f87911dd612bc70947919176147c44146fb8ff2147c40744278bf6109c3c886fb0fa7144c14446fb884e00ec37d88488f2300ec37d884900760ee442946fb816a02c435084b70a7a1cf41d9885e893f171c35087d2884f084c213849f0f221f740a286fa8fbb0c4c37d479183861bee26b8788893f084c27284278c5a084c4378427093e13643cd449f838604fa213c01d0022045c14ac1c3188d000e001811c8427084c44b829510ee109c44a85a5113617143228519096d109e14a88770c6200ec42885b71732224a14ac05d093e2f9c44a82950fba00ec42885b7084e1ffc08c8d3f0f21109e31982f717350a565f38895052a1ffc1098897007621442db84270df520de093835c852b2f9c44a849f095202d4058805d056200ec42885b70b36170c44d853f052a0b7441b429597ce225401d88510b6e0b6424f84a9016a02c429f84ad095e3bac77e89f3052920de24f8d4113e620dc3e88cd11ed5350602e8e9109623a5a69fc30d048608144494be7893e12a405a80b1113614fc2c180b5016617142ea84ad095e3c7a5cacd530b1a35ca4f9c49f06260bec3c881190ffd109e02e8301084d127e109889713e6134c2548081099e186c24f80f71a7d127e3c88e0f061a1f7418087ff0562084c4288897058e127c3ab86390b4610241d9889293e7084c44b861b095202d40518b95007621444f98301061a1ffc3ee82b1010234fc07b82c7093e1d5c31c85a317ce102a69fc03b10a214543978892975716dc2ce4b95895202d405884ab0a7e384a4f9c213112e1bee269879088431084031421380ba0d9c28c86fb096e21dc10984ab1c011bee37d821386ce146425b82128df70d9c28c86fb096e12ac43b46fb8df61e4418c8e0e8df71bec2df8b948df7017437d87dd061e090c0fe805d048a02cc0518e151c1e162c44a8c8d055d1bee00687ff13e60c5441b8125014602c40e887ff056202cc44d83530c460ce43958d211be21bec0998baa93e701741218e151c1e07bc44d858b0c4622544f98c8d106d34f62a7829a9a6f12a4040886f0982225a290c4410a4134d60938d34998b023c6624c85865e3212373c5150dcd324e2db8c92841b0cbc106444b8cd6112a605c50b181517b609585ec900f0cac4034d35830e339a698c3f1006e018236bc12d0a420f9c7ac852b0016000c36b4d2d8a1a1592694c5b506891d2619687489a4f3db45ea8aa6878701341e14d2381ba40fa37bc6f70c71206e40d8c7a9a3b09bc13682a504b90aae04282aa985701cc0388c2a9a3701c403b843887370afc1cd4d178bfa12ea68ac3b91ed9344e7eb80088db30cac0e586d891ab0cdc46a4d1183460d42148c48709163e6a0cdc2910336067c0be4c358a2a30b40858c349a1f15b40fc838483d707ac12e4d0d814e19ea600c1991f352d8e0268116957b056c07e817e911f30044478b62946f28dc55e4c71891e0e625acc63518e10fde1fb8b589a0f) (ReplayFast.packedGroup 6 0x1e0e3c189ed067e29123c1c339066e275a3bfc44f06720cdc4ec477d8d5e23b447b46af8d5e238a3bccd39026237ba3adc9dd146d1cae4f5833f14851afe0988137027237220acc50b02b11ae600583d48d5f235446b4699866e0ce44ea45e18672272a2ebca1514ce0cd455044b594de287419a8aa4894f005c01683c688931d6c7a7440f822a103a000c8a500021f02210c22504890006100867700021694457440f865e145461643ed821230b219dc2050ced0c76038807514a50b8e28983b91a3509f61d986bc84971434397421b913a085210bc07700e210da0d8c6550cae30aa055c07100ea195c13640018002168c05586b71149060e2fe86070b2d02ae000807100ea294c3e240018362000445b40679cba04b470640138252376a000c0010632004a000c001042e168c44680ad015601cc1a980671026211c3f8833f1c7d019e2d1840f0002168c44680ad004a08a4122829d048607bc0c180ab06a6085c05785d500cd060e3f1824b1169000610b85a3111a000405780ad015601dc039862f17760c0c43e8d910caa199c2e98183063e086c45780678b4e22e403b807100ce01d403985c51c7a391c7268da91c9e09f419d84470182353a10dc073108e20f441c88350b8a147472842178b4622340098319042e222c4238813015a02ac1a880af0fe2097c19f862d0436150441986af1069085e05680ab0b46004c446831906a202bc10b82e30f9a0cdc12f862d043615043ec86af0fb50b8e10b85a30026222c05680ab0b46223418c8351015e01dc03a802504be18ac316821b0452175c2a0824504860a740f7824b094e352c50b86991e1213cc3fe424b9042201419b8698842f004c18c85a3111a02b40558351111620a402a807700e2019c03a8811066a3b4c7688e0d1d6a36dc1f68447071e063407480c10062108412588308027168c44680ad015601c4011801300e6085c35f81770cae03dc08b8bbb069622646c984b505c60c7440887eb0f42221c41482b5066a17c4314811914690c7618e877f0fde206440e83391b350c7618e87790f1e1df43c685f10a461ae4377431d866e0c743e587fd0ff61dd4291812d1c390c7619b831d0fb6366c3ec431d8c4617c43ba86ef025a1be439542e38f9e1e0c3f88813108e0acc2f885e11132188c19f8d9305c612d408c8832842f168c446860d000202bc05680ab014200940e88be70cce14445dd8a5b068a17ec30a862b043608a42a0855b063a112410b83fc8eeb0acc40d4449804632a419887751046202c45c88af10820cd42244a5b815a02ac1a9488d85fe296a445c62f18c521f605680ab06a111262c4858b176204bc70c431d815e02b403a80730c5618b42eb84491d523a1c74e8eb31c720c742c38820889302b405785d7089222d4445852310f9112603b807100ce01d403984a71a9611244468db31d5a38ec7028ea1018209f40988a8a911b01cc2c38e3709e622320d8c1b1150d355e52083af1a35129e25385890b0e3a12253cd571d7106c60d885a3094e0bfc45b4d578b163a22253c8a5015a02840388075055e08042534bc78b462f1a0d8c8a50b462a1c6ab85691abe15fc0d84d5f8ad215fc05680a1055d355e6ab88ae950f229454387c09aaf02b405785d7004a08a46ab858b1abd366e08c85231c392a1e0388075150d107e2fe841e843701dc03985fb043614141734d5f815a02bc2ea8d5e942f0c7450b4d5f815a00941148d5f0b0e22ba6cac5a310b9364e05780ab0a7a2f9c2a04a5b80e201d40d8832914b53646112859d0c0e0baa6abcd9d0b12355a6c7c1fd1909153e28983b90a9e1c6a5c5c26d04de1a2e3458b8a9b17106429782d69ad315b40fc871a994f0ee41288b9319892ec619b8ca718f517ce2d085c08bdf17cc2f78bb098af187462b82c49acf3f74398406580ca2052668c42b01b233426b2c1cb0abd358e2a1847c8e2b3f7438a4d6184ea05fa698c0cd1a611bde30e86f69abb2b8c2c88aca9ab7137c4814d598602050a633c5ef0bea12ea49acc67126a24fa6aace991c2a0b7476b467d802e19f25a0c0451681354628983b905110e6e1cd802e977718bc5dd4d4f806220c20cbc055019609cc0cb4d23890a2e6e31a84ba81f703940c380fa957314545cd4a4799c60e4400449ef809a0a2235ac2f70d690a4e03a82931a450a663188c5f053200ba227cab9148e0cfc4f74005889e00126a6c513052d22765d7889c9a97352c75285871d5d352e2c585891e2d352601a8060979f04e45e7411d81d204726a1c32b199d350607481529a7f0cac0be4cdf8a1a157a150c273054133762bb804e99a3114c23d4cb580620182644c0a5017211ea643c4af11f930862298c20872700541c94323856a0c8a1c9c02b07890b06016802b05820e4a640c42908f5318674882dd1da1311e317830317ad2fee33385648d2b034434a4bf78ad216b41c24b8196e22cdc26b8b8088cf0f942334bed8722318233bc5690ced013e027820e97cf199c0d44bd98c5a097a466c5e3176d1ade1878205119a09e432b86b7070923363038384915b0454456438d88b20e3239cccb51199149e29381531fd21ce25e5c29d04892e6e795828891270c9c4494b99864e08144494a4d892212ea44bc2f51f15224e17a86b490ef013c52a485d8cce0d12422c623149a3e0a421c19900e6)) (q (ReplayFast.packedGroup 6 0x28ce256811c800b030400249bd814a02e423f49ab937a148c4d54a2f97fa2dd250bc51d0a362b72352c6110d4927b607e817681bf037c23f4907895230cc57384cd120d235e46b8b8e904717f441149eb8c1212242458c950dd10e561ca85ea93cf30cc4948adb09c62d324eec4ab095a38624ecc08f15f91e060a4878093af187c28e866293ab178452c47818f020d724e5cf2f1a69086e32c86570ab6159428c821a8d071a0c7bc81a70dde157c7968cae8437069c10d49c79a1604c46e649c5825e33f20f9c1f303fe00ba47bc4850e8d0c8e19a83228f1f1e3c59d478d8b7615fa139c08317c9093e139824e8f071e0c3c645ef911e2dba086c46516110406080810d005d0a860c288f6832f16dc2f740c5818a0a82036c06d032d1ac60ce86b0933b00a44ce42ab86560aaa4e1c40f186923ee33588fa8d3f110434f48058c6220124ddc5051b1526de1868d8e9363030465a419582560652417c4ab105d0fde31b83f68d6f16ec35b49a78bee17fc2ce81be934b0cbc62245ed81ca17b24d0c3291a39267600a8c389333194c531497b8a22341a1fbc61707ed22d645a897a8f77143c3dd495b857a301a4a8cad315c2147c56f48f7818606ba08ec18d023923962298c8091a713dc7ab48978bf605323fdc7fb07d60f941f08d8c8ff71fec1fa83ef1b2d1fee78683fb1b111fc65ef8ee88edb1434333855a8af7044c0828360860b19a444b4099813226ec18289c50af6135c4d3457b8ff626c44d287f113810b8627d82e0860b15ec18288d28af71fec4d880991376138c26c895113410c163fd89b10af618b41828bd68af71fec4d8862d013226ec4d084e311a60c1447b825e860b1db44ce83050af51fee04c89bb099a234c26089a7099226844ad8c108edb02644dd876d1362132c4e2876d1362239421f89a08edb1fec4d0876d12a3269c35089a48edb02644dd84d709b21db20e3c32b055a071c1c347fb813226ec27084e30edb1fec4e2457b93321db44db876d138e266410a8769138212841ad8951134a0a74198808f0af526de4e380991376146428f851d136226dc24689cb0e123cb40e689c30c6212e24e5c0991376151c1ae499b9e8e1154052853e92b70ecc4e048e5813213244dd481d8b8619123fdc31711a5026604c89c50ff6268440e8c828ff702644e2895b11ca0c643fd88d291cb026447289c492b7207404c89c51237199c12d481d8132271431689b1103a02644e289c70c56270c2e281bf0c5a26c43178999123616fc718841102320c64469491b8b46246c2fc89c10afe254248dc0991b2a2712472c8f717cd20764d08099138a18ac4e381bf138617142d383d111ee3c823fdc4d113611f96310833718622ebc331475d8cd61444195875d0e2d1d662de881c8133271c3fd8098854b14447ba40998eb214643af833313360cdc4ce866b03960e0c19581cb0a221d643f288e512a2269432682a5011e32dc04c817c8eb31d644d24911875e16a62de85a88eb31d644e0895104022444489c5bd1081244633389c51342244426d89a69223254465389c092031c6c3028d5091fb11bc4e947598eb223ec4ce48e59382183c4a888e5157523ee2888d648eb3271c3ac88fb0b461fec4e283450c5e18ac4cc89c30b8a32923fdc7fb13821f8c4a848fb8eb2271c47d89c50c2e18e43ab84a118f6266a47dc8fb0c5634a247dc759138e270c2e2861f1762266a3acc1a70eb123de2dd89c091db0c6420848e58a1e2692167c1f7059d238e19482a9174d235e2e28b8880cf019c6b748d59cca385c0968d7c9173142420d83a9087122de2b8825c916b22d42678910916b22d426984df158d22d647d84c511f914e629c8c691592244c2688b22915f036c0e848a58c9a2e7a172c11905c922762dd82fe9133395c6fe812d1aa5225e193830b04f217f412d488d852205da443ce771cfa0b746fc487d8cd6196a434c2ad070d1b5e22086d6908f061c0d74171825a05c2420c3af05a120f602689db078d20e6014802d18a21c441e344bd89d61cc425e8fdd0d920f5404d8097035d20d6226854709560f546b384ea90670cd419f8a928d57039c355483182fa01140bd40ef81de21a2414c3010c62089417788238c1212ea298c9d113cd0f6e4478b7c86ef0f6c1bb41598a620562410c5b7048d207e1868c84859f1bfc167481d9a4e2f5437f8aa7189d206e1628f7d0fa10cb61968b3305a9206619388930096225a409c33102f520162b785968d6b0cb40fe86b485eb0c9c15b889305ea41b41bf41938326201426f84e516452046229842b0e09202e03b845912b520160c98b4d0326136459541299c22377c0948d768a5b14b449e891b098224a23fec7fd1b9604dc68f47fd826204ac684452d8a5a3244489452d89ae14b2176c5fb0c120bb22c9c3d10b251c5e335832b0e2d1fee2d289c28ef32f3c3bc47f1890a35421a8d05106a11fbe1d68d4c8e2717e438946e9865e1ba23f5c1a30a7d1f8e10086768efb10b460d46af8d5e1df419c833f11c90e0e19583828fb7195467c47d9864e225a371c04914a9025637180948f9f11ec287847e8f9b13c45ee47cb97ba0df428483408d3f0f7c34f47c5885231e23e0c42918411e8613286428b9b207c48085cd09ce1384489478f953a0cdc532444f889e2a1419a8a328f1b28bc55a83351501) (ReplayFast.packedGroup 6 0x2f9c41583b30102019c059805d061e15fc157824103de109c3d984c70f3e1dec30d8776884f1f5c442861b0ff10d7e7858ea10b163c021acc85706b216f40bcc5a50b0602d405988a90baa1dc42e281790a3212dc43c435988120d641af84270b030eb442f442789be21aa1afc35908120ebc3d78409076615fc61386ba86b302043cb417782f6280c0bb408180ce0c0404041798c8a12ac2568e2c8103020442b4169948a3872040c08102f205a41ac806706320c340f7835f084e170c41587df103622a21afc8a7113e169462b87de86b3019c11d82010f3a1eca10ac5a5113d05a6033831902f205a42c0886e82d308540bc8081105602d4051861d06b205a41af810b18fe04fc0d381c508fa102c2d1869c86bf18743ea835f0c72169443587e310d90d7e41587510eae3e342508f7906be03dc33f435982f21ecc63f87ae842b05e410a87b302161bcc09f87b7038a084c1ac84cb0f850d660bc82150f661454085872f0c6e019c18c88a6842b0a741e5805d048216f442f4179810220ac02e8179053a0d6430e821502d209042d185b70c721d443a78f8d1e5a1bea1e5c33107951bee26b8213038a04fc07b8f790fc207343f4421580ce0c340f782150f4608043ef421590560d640bc829d092e02041628c570dde168c26b84c51e5a084c0e887b7096e146410a87c686b3019c18c83590deb16f4453435982f2019c18c829d00ba1f0c1208201114d0c46041805717a612da0bcc1790622019c18c84971a6d0c4603383190622131445885b7081611bc1ac44818b6e1022188c06706320d64237840b047a13142c1831111750d66262886482f30d640bc8481010220ac25b8519176e22ea0bcc17900cd186e2e2881a86b3020443f861d105612dc61385190c36071409f80f702121bd431c85a306b216944158bb711651bd63a8874f1f1a3cb47bc82150fd1186e26b821283a30174205824108de080465e4093812601820b4c30d00cd020603381d102d214644f9861b010105a604081690ff21204406861b8c3611bc3fa461b880a13143fb83ad0fe9120618c8066862302d405985c50baa1bea0b4c067101e0744613881d0ee2200a040c081027e05a408587f682d305a4260821283a30c6440641698102084c3fc89f30a3204fc1b3880d021e135c3fb410f821e09ca040c21300ce04ec04087f913e6034c28c87f706ce135c406408180ce084c25484cb101a0c4402b4067810207440b48067090210142378786890307440b480810c3612043c4406783a2186c0b4878900ce034c08a827280cf05a410981d100ce1f243cd41698eea1d4c109861b105a05a43a9882d04261dd430d808100ba12dc0a281430a32069c07b81090faa020c25d88970fee18741588f791f221bd42d1845b081611842a647758c36019c416886e8c37019c3ba861b0fce0744670879a8eeb0744415805d0eea135c3a982128f93132c3c5461b83a2019c415861b01ee01740a1879b0eeb13143c584b7184e14643cf881d0f2a16943af833306720ba43bd461b83a2186c3ba84d704261d4c262878a8eeb186c03381d1092e220c3cd8145038a34da30dc82b00ce0744161805d096e146430d879b028a069c0e28213010612ec44b880d1ef21bd47c6845b0e1615342f2835e8c3712dc28c8c270586125c26b82130c361d4e0e281448c37017400e8011022e1e7c6ee8dd5103a1e542c6858b0c8907460e880671056186c3f388bb0ffa2f3c07b87751049186e3bc80b301621d4c16c8353034e20ac02e861b026235bc16e8d528ea71ff407b81a71056074452587c9101e1dd43f645e7824a007400881170ff907463bc8613024a019c04f80b10146074419785110ea61fcc2f388828fe7019c2e38753098e21ba3a9c0b1014604940e88511065e184c04f87530bcf179c25b47538b8e1aee26f84d310cd186e5118e0d0672209a2e3c1150ff90b2608a832f051e182413f40819056019c42c803b00ba1aec174889706661fcc52c8a4f1a46213430d8875034e01741fe80f7021e171c1ae870b0e1a3e343a982c9010218e2527ca5900ce1fcc527885894b3019c35d88590daa296401d84d31a46213252dc4d3109920b608581428d771aec3f9c1450ef21b5235dc06710b200ec3f9882b034e1aec36a87fd01ee296c08a85c71ef23e34385882d06b9296e36a8a5989be158235dc1a700761fcc033885902861aec527c1c51a091aee07b806710b21874415805d021e171c1588f910d76168c5e54851827a2f3436a482d8672216a1ebc3d709b6133c43343d7909a1314425406780ce2ee401d83d680cf019c2dd882d107700ec429482d8b7e019a37dce0b095e3b2a033c82b016602c4051805d06a610445ec821306ce1bec416885103a206ac44c806705ba37ba416cce108222f6402b482b905620ec2de8409075e20b240ec05d06b22dec2d1881c936b013463245f3845e17ca4d5c465149d1d0e2dc83b3068a19543a141db8ada076c1c245cf80e6173a4d4c9a9135626d2529c50b14a515e62bc800894a73e6c0bb439b8c6a12ec61386010c120e6a296cf2b05090e6e5ac839a8327064c2964a45895a12bc77e4a43893201041cf426ba02609aa249c49509251dbe541848f0edd28de0e285111025124e249802e8ab715940ce855a946b16ec5dd4013802635ba22ec07508b9))) (q (q (ReplayFast.packedGroup 6 0x3437040b5801a1bc203fc00d00fd02ce00681fa8163003405e40a3801a11d2017c00d005d027e0068f2a81070cd430e82b31f22165437b80f70292069c409896880df04243b3405d8b222b8a02bc08f04d9014e1ad8249053a2aa2027c4f315a500ee48389e6806b003416740219802060200fc3a70fa500760068111168900460148c00801b004400e800d013e350a008c00d003a19a41b38519096e007c01a801d06ce146401084b7003e00440068669064e09e42fe8a6c80430074008800d060a20ec041801d0b760074559800c8023003400e8315003a00440298021093a1f72010c03b003a0d9c28c821300a60044426862d097e1234427851d10b50046008804f0b8e12a4010801d00ae127c1094057801a007433480110cfe013a008c4a9001a015c0e58010809f013c029c01d087e0032027c01d009e00ec35b8852809f008401d85e70f0900d6041825a804300743a983670426003418b83d9006a008428f88a8806b00741b38213174a16e42bb87fb0ffd0086006801d062e21e200fc01d001a0c2c02b4011801a007433484110022007c01082390b760e1c194820e8043003400e8669064e3ea200ec0350022034c010805d0792145c0068179003a014c08b83071886013c04f824106e61de202ec00d002205e4069801d00a6045c18381d100ba08142de824280a70034195804f055202c4051801d002201bc029809114a60602029c0b300a60034027809f0a2e0a7a059c06f001a013c1548179179a1dca037c00d0396013c029803503a202d403785bd075e27c4205406f801a013c01a80d3013e008400883c90a2e0dca029c60f114100d606981d1001a0cac027817906ae027c02e801d002202cc183823d06ea0d9417d8237022e101c0918c3d0a2e0b440b1880108560a7c029806f05ba30dc5d08c53006a05c2037c00d009e02cc1ba8365002205e4069801d060e045c0e8823d080e048c61e832b02c610ac28b809f053e014c1ab8c4117d605cc5d6405380ba014c6068bf317c630245cb8c0300de111c0648033026606247d6828117f1048e0e8804f016608f4203801102f2034c00e800d060e045c15480a308de0d62059c1d1009e09cc1418241016608e420440b3801a0cac02782a906ae02cc02e801f04f637e473b8d4704ae04b473d8e5306d2057c73e8887024638ca141c00d04e607bc120832b04f6184c027809f0ef20da41bd880684e700440bc80d3003a045c027800d05521ff43b940d383a20034195809f0c22145406986bd04e60b2402b84051e8223ea139c0d303a2013c11e840881a71454308800d009e027c14f81d1075a0ecc28a804f001a0aa402e8011003e034c1078243080219142e140d3809e003415480110146024428a832b00ba04543ec827b0e3e060411c841f06d21fd4432804f047201740698d54848305e4027800d05521dca002c283000908561c5839c83a3013c006803b05521eb20bcc2950019034e1028214809f0c44027800d00ba0c4c122404f862209cc0bc80d303a2028c02b8c670812017412080b508fa007c1d7842f009d074600680a3003a00442378333022e07441acc0910db10cce204805d0482007c30883b30a1a013e323804e84e70c440bc80d3001a027c02e824510b21584308859b04e624c425b4311801a0a542d1817901a60f5c34e84010622003405a80b10cd6072c47d83830a320ccc3af8359084e1cf42a04359801a23ec28c88f706b21e7a34ec3d7001a0cac069809f0d3a1584308851510fa2e4234ec00d016a028c087847e87af1bd442c417981a605e40068327060e19ac1c3809f0c263d0a0bcc179001a0c1c06983d71722100416443d7801a0c1c02e823f040a229c109800d060e017411f820507ad19fe04f850d0e450f5e26b886a82f3003402e83070489034e1eb80d3081616f420585b702f2227a323c00d013e2aec18843d7914e034c2de8407075e2192069c3d701a6143400686458cd63dd22cdc59b09ce133c3c5459b94b61e12069c00d0426034c42c831309ca1b52069c3d700ba166c32280d3090a191c04184bf048a08fc42880b101460084008801f179214541478cdd0aee0f140478d6119a9191e006832704f6081441d46458b360f5c00680210022050c02b87fd064e09ec13f87850c1208143fd83430a260f122cdc85907ae166c01d80d3042613943c2459b87ae045402b43d790b20f5c42c8561001a043c42c82130b36135c425459b801a21642b0859b0c8a0c9c3fd83790c8e208c13c46458ac2003400e8011022e186e0e181448ac300342b0831309be1b522cdc14300ba1ff43c28245047e191c3fd410f8cd60cac81540d3821e034a2c0c1150dd218241a1435989be21cc3b8835910d9109e35d878b098a1e22040c5070e65019e42e85fb07f9003601d800d00ce0204429803b001a019c04085b7113d0d6625b8c270a322072040c5b10b7a2152033c067016601742cd80b50ba5019e006803b10aa1024040879500ce21b426f84d9098e22c41098be710f5019e01d885507661602006c42706b2019c2c18081105602d405980b10baa1e4c454800d10020d4c19c8395025e21221acc06706b2229a2e1c27300ad109e0338359114e16fc41d806786b2019c2de85bb10b1019e1ac885708120ebc4328857081610241d780a3016a11f442e862f0bf2) (ReplayFast.packedGroup 6 0x1a8e09b86aa850701c414144678882119a186c4e7099e249a0ddc30d03fa0aa40dd867fa02608fa151c26f054609b22efc05707960a8e151825c879301341e445a589b6139c48e4581882e26ca25fc2010552091a1a8c1cb0a221b640758d3e8667042c28a88128447088c81684be827f0ccc09f858106a231fc58b446d9936327a1a8c351066604fc2368a6909ca250a236c13f162d104e28a86e486a3168c2c08333027e19fa199c13f08260d442c085a50c6e2e041998b16882704fc59c813f0b0213142098b530b4618c4205846d05a7309c4d942bb9286137c59c413f8b4a16042d1813f0b5e30a41008972827f177c58e4123821604fa07fc20502460c3416980ff0425068e0d187608247181c15c82bb024631ca34ec11918091a16132883e8cff2c5c23783ad08050ec615a8324866718c400085a30812317c1d883328c8f0ecc2d44645928e237419c88f0888f27d4223461189ae132c594444f8efe113a1a8cbb506a105e618381788bcf2cec26f894682f3045419782c904fe0ed41d1817882232a6c19a8a60803b044410181f50039044619786c304f604440bc401d865e00740bc827e841f0c4c410420d841e0e14303820c8b0316ac2d28af30c221f8c2f340b38a2a045467f85810686122c059461192e6168c308898d0ad2345230bc205103d18462f387e312f2136c4b545e78b562bb22f1c4e709b624522f0c3310df912462488b9a8bb31d1c16884890b23122c2c8427d8a2a09f22e1c24911c5020e2e185a5163a17642d280830bbf24444c745d98b4a16ac57945cf8a2219ac7b745c786b20b5a2e1cbc70105166e17d82a9021d165661383848b23081c0fb802e8af70ebc23784028ac3029c05d847c80f701ec004453f87663042296c3b90e823542282c3a91ed904ce16883a90265127e28d8b7889270e8c0e844758a0a196a22ec0150121111e5178b5e884320c40488d3e836f06dc1c0440d96c61032024c049030101ee03d81ac86a3326459741018a260cb41a18289074e0402196c5130912027c08083bb052d0abe29f81a105cd051e28a8146851727bc1a1424386a2338a0a3c605062e0d0a041c2430b4a020c0a3863706ee32ec4a084df0a59090e0a385a3184e2f0a0a3c243010616945a885a5055e0714180814702160a2a157c4d312810a2e2628b368487020c1fe80830b56090c31b832d01060abc121828b0842134c2198b008843134c592428b8b56000448a89471206248c4788c93051624bc47485230bc61f92145c6110c9a121c145895b083b044c0e842af89be0aba1fec2fb06210bf629782d71376112c20e8ba8855f0abc2628922855f020c121c301038a089400085a3028e041c07e82bf18b5020e2d180830b4a2dc411282af1786090c3038b2f18ba137c49b42af81062ed45978a69161d0a2e308864d090e256c14783b5075a0e8c4ce802e8487145400085a307f9020e04185a508ea124c041c0830b4a18dc265845d044a18cc17e82430c0e0bba121c5a31785020e2d2808308ea169422386f309ae2cda041c49f0926089417485ab0c6e090c0418d5c8487089400085a319261084121868105163f5c7c282af0d4627b40f9452d966e1a847b3449f8602124e00085a309ae13942658915124614541fec3fd178511d6272894088bb2e043798b50888f132c5a8442f8bbe0d6a1fec3170e4d0ace24782b2839f073c43443d786260c42093cf79013103ee09380fa86d3254428e852315a9087e19880f3811e145c0be405d80ba2bba041cae309962b5c3798a4880bb020c1bb80010b46017407983d706d22b8a079c42f021607141fe80f3187617ec30284890fb601242ce821f03a110be60e832c81070174217808314ae0cac28a8af113f6267c19f85950f4a052407b817b0396070c1eb408380ba1454041842f80ba05de2078176884f0aa411f437386e6023c1cd43838cd6072c1c1405d95de2b2c4fd8a57084e2bc44cf833f056a185c26f8903085e01740e28ac112d217643b3866101ee1a12217c42714ae2bc44cf84df120627ec19f87a50b2a03dc0a48969146e0172184c1c302120c240a34311839629d418888fa827b042409e4427885e2bbc565842709ae042409e8ae2885f0c3457784279ab62b2a09ec1c50279107e20f89e1083e20cc51c441f93aa0cd42f089fe880f027c1a143d795de2924571439b8a2a1cd41a1848b004300840bf43738a2a1cd41a18297091612241e28373009200821bdcf9b1a7d0cb6577890309a62b5a162c2c51ef207bc07b832c86eb134c55f4373936a0f121b4c4cb17fd0cb63b38bbf0795015e19880568107295c5778a8f13f6020c4cf41778a2a0454196834281e714544bd86e70216071461d85650abe012421880f302ed0036006852c86cf003422e4365801a173a1b0c00d07350d660068492866700343b7432d801a27aa0f9c00d03e504060068100862f00342bd4311801a1d7216fc00d06590b76006880a859f003441c40ef801a03ba15fc00d06c10ace0068c96853f00348044299801a1b8a14ac00d10ed0a4e00686fe850700345a04281801a2ae2139c00d0531095e0068292848300344214213801a1d62107c00d134907ee0068a5483a3003466d4179801a2cca0b9c00d193905c600682be82c700344e44133801a1c42091c00d154d034e00682de817b)) (q (ReplayFast.packedGroup 6 0x4e00e80ad00261d2413f8115004e096439c4013803a04f4044827b040a00740568012811302240c1801d015a0ae416580ff00de1b4c123828d02ee2c7a056c66704ed022600e813d0b6a16c4044801381fe01bc3ad834d00262512044c5b70b6a009c08a88b4804f208c361827f03ea080c0818089004e078431882d2804f009c0774089904609fc08186c304060cec318801d093a03fc2db8089015a02bc24e84bb0c0a174c2f94089869a0acc037875b0111017605d8a1e803b03fc02e801d02f2145c18e405d805a0fb40bb805d0a0a263202ec3ed005a05dc02e86d5131901761f6802d02ee017437880b282ef07f42ef405d87da05dc164805d07420f641cc405d82ee0b24402833b01fe01bc184805d030609642ab43098ade0cd2164c0ff07da01bc2da875b067616dc02e866d069a0b241c8800917450b262db85b50ade0b241848c710a910c262db8517082e0c22209c5890b0e3a6a1ccc56f0732165a059c5c10166185c2e643ed87da1adc58b43ed81fe01bc58f43d98722120219ac5b50e510c7618e87b082f30fb4615417782f203fc1a68335001205dc3368ba2866b05dc07f8077003a01bc0df83350b6a18ac1ec433581fe0d343ad866d01122e8a13cca7d155e0cd4514417782ee05e660f81be82ef104c0bb817908761d220bcc17902ee09e421dc6090bfa12ec0c94413936e185c4b843f387e612d2170c6230cc20b843b243f38a620cfc4e88a3e87e30fcc1f88f1307ca3c421f8c3ef07c23c6a1efc5d713ca0f6e19b8339139d0f662b78580870f01bc4c843638b5625121aac50f11dd0c9e326847483c71d6c46b8ed88377308c0f1824482df235c77a40ff81fe2e6435a898c81ff05bc0dd80d702de1ea407f898c84e73ec45b3416f84e605bc3098f690c06173a183c6070bfa2eaa17fc5bf05fd0c1626f893e85eb05ac21c416f82de09ce0fe82051319088e375834081df03bc1398631044620120bcc20512e105ce44783db0bde146c5ae416f81ae05e418387a70bfa29dc0c9830710461e9a06bc305064e184c18383d9112620640b781cb14ea1444335810f0e2e0d241a38cef01ae1a1405881730a66112a0b7c30507b20c1c17c889302de0d5417f82390c9e0c9c339416f87b20c1431a8307115a184c3ec889305f2173433482ff05ea08e41c3816f06c50f663d483d9060e0c1400e8749091e345a1ecc98d060a208c7cf42b38c261704159801c8027004c706437f8ca219340048a4708750afe31882bf0b410d5620985cc861713cc6cf414f86aa053a184c30907be0f8c1f88efa86133be46bf83e71ded0c1618486690616096c2fb83d9060a08e41c383270bfa09fc0b7861306c60dfa184c30706120c4401d4417937a11dc015841b19a2105c7cd87bc86cf145428b83c083db07b41b385a087bf36041ef8d828def1194486403b8dee00ea37dc7d305c6027a37bcc330aad04360868465191d0e662fd83988deb04c46fe4387864e0c2c3348386878f01341e346f18d6e263221dc43b0e090da61b48951142e2ba2339c1ad06fd197e22a855e8bb330546bd422d845a16720e7c66b039d0f3e3f883cf182635da2abc55709c613244944557927a13445a644a5877211da1e7c88907be35c21adc0bb19ad0c8e06e847c86370c6c56c8acd09822b9218dc31b0ce6130c5a5431b8aae2cc216fc6a512e50b561e78af8858b16fc20842778c560c3c13b424f8c9a142c37e42098b7a0ecc2ec4127940a1cec65185628247139c26789228213121c37a839105cd01be037831b024e04240918a130412256447e84db13f908260378a08824f01bc513831b024e286c37984d71425049e03784cb144d0426516806f80de1bdc093406f80de026409f89650212257a093c06f1319042630e86390eae12843a8870118ae0ac47c8803f066a3ca4127835a80df187418d813f066201bc31c87510eae3e3438084a10212049c28b808f058a05fc04c814904120c8c53f4127863601bc30e813f0c721d447c681090e02049c51b81490646297a093c31b05aa1bcc58884d715f5042607b8109024d0b56037861d027e18e43a78f2d16222c846078b0480df187418d813f05aa07140378a9885ab0c6c16a86f3153e135c556406f80de1bc43b342d59546132c556831b0246131454f420984120b5416f860718990b7e10484a505aa0b7c303865e890712143e9406f838a01ba212c48308490cb61718d69065a3542091c1c502451bde30b831a8deb121c624837086370c6c47084d309ce137c50d89fd14261a84504431b8c3a04fc18d88f50c721d5c250874f1e5a25343e885dd19590c6e27284df09ce04fc18d8a9f159a2cc459f83390ebe146437b81a70ac611bc57d431b8636187409f84850a2a05dc1a186f1813203dc62a431b89be134c30e813f0c6e2ca431c87511f1a05dc18d80991ef203dc3fe46e99216133c47c424b8766092c3a381130c0a0a04372c1f905351b8e2a7871b0dc3044c08282928daf09440fd8cd4841b129410646d58b7a0814420441d8a2a0a6c69e89b90ad610722bdc253047d103e2de857a81ff16f407f4179881e05e2167c025059d119e06884668d7b032436b42a58cd60a92059c40f016516e62dc87128d63037435846bb80562672355c651133114162b585048a4f064429345ed806617b2167c017059d) (q (ReplayFast.packedGroup 6 0x8cc11780c501461de4198816b04dd031629c873508ee14dc0518129178a0da40868258815b00ec4458233045e0f2a040c0810a71028e29b8477022a24d4778408192e20874031c513052d003617d812d001a225c05680630b360202038c91300e1020617d80a280c702041d98706801b04b400680ad00c60bec44e82b480c70bec2de84bf07ba089410e8357092e0ecc0dd816f0106058c6bd8eb71dc608ac01b8ebf0196018c344868f087a1bb41cf80c507120a0c6dd416f913a2642056c12d113a22d4096889d0c1e0bec01d866b05160cac79a80ac82c701c40abc3b905a1003609682fb02ae16f425f800d05f6028c040c89d0325003609682fb02ae16f425f8225043a0ecc0408173040e003432a865905bd02061d982090102089444e82fb02dd055e096889d116a089410e812d02ae14340b18173040e101a0b9c54f00e1058e09682fb02ae0a2c13f4157913a00ea096c2fb06220af417d812d0c66089418382ee825b0af417f819302ae04b44f4836b0d89055e15e82ff0326055c10e82cb0579055e15e82ff032604b415482ad057a0bec19581570a2a05ec0c081830aba0a120abc5150d9504b615e82ff03260af417f82fb05a609142d1823f03de055c1a48897194203dc195851502c605cc0ff812d02ca3f8c4b8417385b214dc0b9852907ee18e42cf89a885a70af417f8193043a0af416582d282e714dc0b9889512890b4e17d82d3065614540bd8183068505be0df853702e605ba169c15702c70db4362415785f60ba415e82ff03260af417d815705da08740b142cb82260a0215ec2fb057a19ac165875513190b2e0e582bc85933a442268e96857b3e1c01d42b98a6e06fc16a83691de90ade2dd888a856b0c440c942b39a1e00bc1058132854f15b437241e78cd2079a148c199115d0a2e10088e32026109a0e3c51102161c920dbc62f1235028e2de866b021e1c5c0e38649036e0a9c051427f8cd628d44c8401f803e24042c88d50849f13542ac40b18ae602c2111c3a9077a05c20fec5c5170d060e798829082c70a2c140401d803a11da096c3ad0d42121c096821d05d20d1c1a48163044609fc0b2824f030506de1958349036d02b6335810f0e2e071c1538349015a07f20a6c62f029904b604084870e060414096802e855716fc5ec4297803e07441dd8113052d08560a6828a83ff141c243822281171c5410a4051811607fc1da811300a10a9615e821d05dd0a06249828084ef023c19885170ece09dc0be41778c2205da102c20516690a3e7e9838084f30a9421886ab0b9d09de0758b6284cf276c5b18afc849f021c156847101c102b624380ac83fb0a340fe8f9a84273bfc2c68e9e841f0c4c154832904ce083c2bd41a18026268a0bcc3b90df504262838108806b005c01a401f8912007a0acc5b90e8505267d9807882830cc41b94127802619ba01ac025006902b653a851105fa02b2081c1590996139449340f580e21f8c4b940b78662093a055c1fb0b8d01c613c8071016e25cc19880ab0766270c20e40ab92e602dc2d48973066202dc03880ab0c6e0e941db8a7302e216f410983851a1e181415180f50922064a07ac30101fa03d40b08140816f01c413b40b5811633da038c0b7020602ac05b80711a460522038c1bf038a14fc3798d0302161b9c0bc848b18760d3c1df81a100e2049c05a83328343144444687db1912156a05bc0b7034226042de8594834332ec0554107960a131457d40b785560a3a05acf9b016e32240d080b48093041c02442ab815625cc4828c2705363144198860f14620a8c04583608527197c2b2428f960a133c561427f890e02040af822281631814370828e814702c414680a3089614bc149427984fe09e214ccb1109c2259a149cceb03fb11740fe428d83961444195842084ff0aa44b9427981560cac4b9826705f619fa0fec1cb0a220d441bd41498dd2139c1ba40ab941204fc0fe89730156187431c874f1e5a1f8c5888b0b163a305c59040ab92e61aec0378331049e02ac13c829b0a1609fc0848149027e187431c87510e02238c12483b114bd09fe4b986bb00de0cc412780ab04f20e142de89730d7601bc198824f015607f413c829b027e187431c87510e02142c62889a10532022c1ac82e70292294415a85c3064907f6307851103fa01bc55d82ab11f60a942ff845505360e14200847a84f70aa408f41fd83fa01ba13cc56d0526022c4d041fd83960cac30785cf03fa17fc674829b00121aac7d08a0484ef2b0c2708b1084b31194589424786de1a9a106c3f3083e0f44227420589ae0c1205ac56308be02d2101c5a515a2137c48441fd8cd60c9a0fac0a518e9021604287b883c7261c26b8976830710d420c80b082f3143467f4177973a2cc20accb4b09a624ea09ec51713b104b628b835908361b746618cd302ca33c43da410387661542009c1030d6a004a08ac6f711f1040e4c6820500260bdc15b86c281ff277c6888340816709e434c872a802703fc059820500260c3c0378387041a08f41e58b1e81df04bc1ae40b381fe004c187806f170902be0578139025e3482057cd3b026237c2056c159016102260968e1e80270cbc0094027804e0cfc19c8a3a804f273419b89e2803b2e3421c401380261adc00e87491319007600e80130c06333a009c013037e03fc037834d03c5) (ReplayFast.packedGroup 6 0x205438e8721206e3d6408e8e3502be059472b8daf007a027201bc149000e0f7408f8d531d2237f425780e91d2600dc40a8daf0e423d640b280bc81d3354c7488dfd095e03a407641499bfa3a5474884af02f5022e2578e908017034408f80310d5a26c2003c0071d1e02dc005808b1e8e3a541f78ad901e703f4748408b8016001c747811f016e12a47a3816f1d29002e74b84b7000e3a3c6a98dfd07ea12b456c40079d22001c0058e9709562b641f58d528017001c74880b71e8e3a541f28162800f12a4748811f1aa60fac0a480e91d2a110407980cd1cae001c82a86910115001e748800b023e20541ea8e93000e1cdc03086ad1b5d03ce22083eb08ce1cb480f8b5701e60f52074c11f086210a46d780e91d25052674883eb0016047c05b83c307223a4c07488151b5e1c840b581650886395c71a8791030a3a5c34a84791d29002e0058e90811726c40a4400b811612a40058e951bfa05ee6a9811f0a4205ec7ac8e57023a057c71a408b80163a541f2808b02c703f456c408b80163a5424b83dd02c63a3c74880fd011636bc74881631d1e0f740058e95092e047c34f8721088a13ac2a5816b1cad058e0c183dd00163a5424b811f075a126c1d18d531d22058c6d7816b1cae1b9c2a580fd1241058e07e811f13621a3422286871e5e03a42758e930a8a3a5c0b1818083070f740058e95092e047c2548e911aa614847ac844509d6152c72b815f030338d408e8dfc81171a7c01e808a81db02dc0c0400b801602dc076818188a611f2076c0ed1aa60f7400580b71d22125c74981811d2e115423e4181871e047c255883501d2395c0a4c16b1b5d03b6005847681d30fac01b40bd823a38d2032c3eb095e00de03289b08017042c24b80bd1cae002c1d684291aa63a4c748811f016e0fac1c788351e8e3a5a005ce8f0fa61cf42428dfd01d2354c1ee8497006e32ac34386891e5e10f41ce800b0a5612b429b8e9681d3047c74881b3190d02f605e86a1023e1cfc0d289351d2d02f6289811f017a10a474983cd09360b5c74b815f1c6a13cc49688ff09c21324499891f03ce00ea05ec76b08a60bd2007cdfd105e03a400740b79aa602f472b80b71d2a03b46fe8187029105ee25786bc81db226405ecd530dea02a405380a5017a36bc6a980ed05b505be6a98d310d0e3f7434f8e9082b7057c72b41498a9605246a980ed2151052634684430a0104ce2208e90823f1bd46a940fd895e37f2079c007195503b605b8e95017f0f9474840b781b236bc6a980b7017e1a9a075c3eb1d2102fe34490371aa603646d78031017e01f205bcd5301ba04e472b408d840203d2015c6ef1ef100863158344803317fc32686530fc608042bf81bf05360064004877d04de08f403c40198c0617dc13d811f069a052411e82ee80230cc400880f300e61d9c0758201079604cc3718013047a05140bd4011803206d40e08021005608041988517011e05fc3da805707961a2c20c8011054500ae00c81c1011e00843da82510752145c10b80fd0252015c04686d704aa0b741dc89d3038a056c66040218042023c19882010b7602da010c02b004102de68782a28057080402b83cb050e08f40f540218032071428b8d570056070404780ed016e00841e586e30466244400e822319b21522076c08f0662343c10082a280431d340378019038a145c6ab802b036a049404780b700ae0f2c11987e31712095c0108d7d048e36f2010cb95048e008205bc08f0a2e0cc42bb8129157a04f2015c3a90ad61722010cdb90b1a36ba00cc08f0a2e0cc400980b7005600641d488b9198a0e5c01040b7802602dc04783310c1e03b42358f430dbe338a076c20101da00a42ef40ed811e1ed405b808d0a2e085c076841904a20ee419881e104ce00440bf40ed839206e4198860f0db622942aa8c0b02522e2a05bc74d199605bc28b808f0662183c07680130cda3ce405b8f3b19f62f846258a47005600865b4802081db1d34665816f0b761414076416f99aa03740b740ed8a2e355c0ad874d19962f745f080ec82b716ec15940ed8e9a332c04785170662183c0ad8495181605fc66486b1033a03b43168251115e182c2ba83ca82f70cc40478277054e0a8a0b7ccd5198a0ebc23f405382de03dc2f886ef1f1a19e43858053064105be28b808f06621d9c0bf81a70f0105a6214853b11ca19f41e0839316861cd20b1c4f7071905362788536826f1eac2f84131823221c442284fb0a321c344b6855e825f19a42dd8f4a825b15a42d6862b045904a610581f9005d03c630581df01e20a5208dcd751af213cc6974105820a111c5aa4113825e04c46a240059d1a35bc7688db7000a3b62086c34d0011011e0238a031e8104267978fdd0962113435c811a820b111c13940ff99962d8433d85d481971afc065812b026a3462065c6bf138a3402062c9dd02d102b62a389208157332c2e540a3938e04dc0958d2081030604148817e8077332c3b5400d801a307c01d400d8102028c01d8081001a053431782a50a7218bc12d8655042a0a2414b8105015a02ac7c482e8815b11dc16682b8814700ec317814d04b619541a185388103020401d888b0a7200341108225015a08cc11780c5066211dc10e85150226027c05180ff04de05ac0b281bf02120f3c16a8d7d1d823b6473288d51dca00dc36840a3815a))))) (q (q (q (ReplayFast.packedGroup 6 0x28844488f4b062216fc5b88b5109922bb2021c0430cd2096c2fe80f70e3e224404b8f4b0b7626fa04bc61b012e010c44883110136027448b84c11271027607c84cd1661026e021866904b603dc2fd88911442026c593869b1605026e334825b0bfa03dc38f8a211122010c4d780f90c362492021c6691442010c04d825b01ee3d2c2fd8ca10b762c92021c0f70cd228840218f4b0b7e0c4430d85390e6a02741e885371dd6134449a409d8a6e02141b48a8881370c44334825b0bfa03dc38f809b013a19a47a58a210b7626b204ec09b0cd23d2c51080f90b76186c491409b8cd2096c2fe80f70e3e02643348f4b01f2186c2df85bb010a132449b4043812e19a45108f870622010c5068b31099210fc4fc40438622186c021866914423e1c07c88d90982236a04bc66904b617ec07b8ca0808703dc7c3866904b617f438f8f4b0b762652002c043000902563008a470e8d01fe04b807f012a026c5a981c71609026e267807f012e025404d8aed15860cb44b5409b88662c5c431824b12e5025e04d84c5012e2ce204dcb53012f2b3c03f840f020d01fe0bb8095021601fc5b984e109962b643f78b0480ff02543738c3b0a2a14fc1dc8299066230b42458489025201fa049caed09c2024a04ac103012e260418680950136134c3cc824b1195026e440824b12fd025e5a984d31285025604284d315b1024e5f78aec812317c4032408d80260262006c62f188e222c18185bb001a193c12d408991ce0224474408b810618e2044c011117d021657688f90022230203fc90101e900de28885e0802b189401b400b802a002a03ec331010900e606e803880e319dc038401f85c6007a01ac029006901de2b881ec80e72bb4034806b856e01aa036d05d0be207bc07b806c80d701ac57b406d8cee05ca035c04112d501a657689f70022254a029c33700a5019653c8a5d0022257202fc5bd0a59016e38d80f480ab0b045ed404f919e234400888bc808f3c0c70f8d871b7e019477f404599da0e12021ced107d635ba020c011011900f619481c30a2e023c0be831305520254554403787a6159c2c740339b0e0224735402386722eca005c02300520d82003cdfd1d22002c74980071baa047c6a9803301e600dc40a872120aa3d64348809319cd00e62a98478806f03ac6a94031855e14da005c03d1d2e00dc71a80311b5e02dc01c8e9508a610ac7488d63001500f60038dd5006236bc01e842d1d1e10ac74a80371c6a039c08f867501c61a346988d52807b2fb47478459000e375401b8e3501ce047c33a86a9018e1c142788153031a37f201bc0311b5e00f474b81611cae13dc22c8b471d1e00dc74a88d307de001c6ea849900820e241ce8e910e321cb4233403d806e3a540188daf000e375408f854502c2395c0c580d1035e1b2480380428073354c0668044806f00c46d780371d2e10ac22981611cae0df42a380071baa047c1c483911d1e3a4424c83e1095612f201bc4f7102100c60038dd5007200dc72b80c3008e00f474b80311c6a13dc29d8e8f093237f407d854304e900c601b8e57006200f201bc077000e375408f8d5301823a441f589b1009e38d43518037007a003c747404f9aa6047c74883eb13621a2421e80471d2e001c6ea84f7007a14ec747838b1485011e6a980c1008b001c6ea8d530066047c02f86871e5e010e0ca8dfc807b3a540038dd50072047c05f857d1aa500de0038dd501ce1a1c34480c7206e054c0c8818f1d2e3a3422c80d300a900c60c280071baa039c6fe8d53019217b435186c11d1e054c007c4f10a75002e0038dd501ce113408f84ab0a4e13c429d8e8f105e31bc33a4007800e002c6d7811f00623a3c0078e9502d6395c0b28e35030a150c06881af0d92407c74880fd0d3d003e0188e8f001636bc0b28e3502ea001c2888c6b18da3a441f0800f085611bc7498f411d2e0c7c25b84ab009d003e0188e8f0716016c0058daf02d6395c0b28e35030a01ac0ba8045000e02dc6358c6d012200dc13282611e8239dc7418e970086075c00740378a86047c6358c6d1d16033c0d786c9203e20bc01e4031801636bc0b58e5702ca38d40c280070292354c7488543023e03240d786c908862d5c0188e7707d63522018c643086231ac63687a104c6011c7458e83059201b2005cd53006e395c0188e9507f6002a018c0311c6a00dc72b8d53000e01cc0608543023e3a441f589b10d121a3481b8443035e1e440c48e971d1a01fc02ac6711d1500c601b8e571aa600c406080070a86047c15088eb0d8d00de01b8e8f000e057c0dc81cb1c6a37f408f818d00aa154c74b8a330d663fa46a084f109e614ec74940559aa6030402a80691d2a022c099807c81173a546a9811f0d0e0fec4d8407d831a047c79780c7094610540a88271067a0b641a58e8c806f00dc0608d52806f00dc6fe403d9e823a5a01bc08b000e00f439080371d2100f60038543023e3d64221811d108e056c71a403787160f8401e8543023e205c41783d51d2a3a5c04d85530a4a395a003c11f000e0f740a480371d1e0274074842b1b5e00f47488dfd095e025c03e86970d26401c084811d1d2e09d471a40978292047c074809d085636bc01b8e8f1d2237f4257809701862dac72b872102be3d6405e40e9829203b404ecdfd011637f474980371d1e001c1ee811f1d22) (ReplayFast.packedGroup 6 0x23ca0bbc55302eb057c0a841738b460ddc1d583bf00022f540e8406187ba018201bc3dd006d00be1ee802e80470f8c011416f87ce008a0b2c3eb0045058e1fc802282b71374011415788ca008a0a4c3fb004505062688022827f1324011412989aa008a091c4f10a810486278853c821f13c41a7410989e23e6a079c341021103ae18f810881a30b9c08440cf89f20422066c507021102f62468108813b1934084409388a60342041c24f15d901e62578e1e80eb12ac256894880df008c1f984c307bd016e20183f1004501061bc80228017002c58c4037801613a2017c00b09dd007e00584ec80330274005c0410032020c198808f00162aa4136823704720482005c04101060cc401b808f00f201bc1d383bb0032016c28a800b0c6e01d40b8801f005e404c0cd83cb05d608f4066401f810601e4020803700de0e9c1dd801f0032024c09881490281024e03a81d08107007c4c6407f9816042203cc0370032016c31a807e80e307f45bf406f806e0104241801f0032008c01b8c11024501b62438108803f010400f803680832c5c0208972805f00dc02d808300f208ec0e94019806e014400c8647162d006601e8036801701bc005801912e2261c01b805109c2008a005c02f00161d447c68019006e004c036406f87fa00ba01ec05112e500be01b805b005e01fc13e8036805f006401b815b12e1006601b803d00b600bc05e806f003211b2037c037062620b201ec157006f00f40208036807b0aec01b8041007a033c03f403d80de024c01b808d007a083c0f7813f01e500de075897900e225cc207803680e325dc038806f03c601c404981cb0cd61eec03881e3021e0e0c7d0828d20b204a2087c1e300e2024c0878637047a08c40668128821f072c335832b0e2e043c0e7828f0346067c225846f051901c626f88c91976078a017c071005d01b64af806d0131038e05480e2829f053c011415b80a2016a0abcd2300fd054e16b810882a30dc4084411185b2009c08840cf9966070c03781c30de6069c00587570942033c26b8a9f0f1e0d72067c1c505f2002c3a88f8d012203dc6ac40198032033c58b414b8986008a090c1210045052624d83c6827b3b8476e84f31c8101a63fd840500450156034805481e301a4078412780d2049a09cc0691e7104de0348ccc826701a40f2413180d207a2097c0691e6503d60348f4281d301a432d40d7998a2632058c34d016a0fcc059844f0a362f0202fc62905c9014602f80510e7e0422028c513075a346c278898d027a01440168280805f0804017405b812601044b98069012614b4017802300de016c2e7823b00f1016e00884e1131100be04980f5005e016c0ab82e3016100be0498023005e01a403780f50b9e072c2ff8279053502de2848108812701bc04980d70c6e008c27380e911ba03dc05b8c58825301a42e7409382521bcc1eb80928253008c1eb802e819f01a40e5866b0652033c79c808f043e339480b8c3f0545035e06b89c0824317641f483ff1ae5047e77684ab1de504762d380228227138c011410996ca26140088b0a820f1bbc7c68f2d0e1610bc330410587ca008a081c3ef004503f61fa802280e70ffc011406b87c2008a034c60d00d2183c5c2406998ce01fa01bc4db00472bb4035803700463234576806912c20044546406995f201a4011803700e625a45fb81ef01fa004c4a740fd903617745e8407380461f8c576402395e6008c16c807280472be430f896b0b0627f40098099006e0b5401180431521008e40d802303de0a741e58ac281f70ce4098403792d62bb40208af6803319ac00c803681e7315c50340ed8a2e021c313817c805f136c01740c38242030a075c98909ae25e2074c5e315d629ec09140e78892275a05ac0c5011601de03b835e81172d444be8011160501de209821280933c1c2a38e6a801701fc691800a805f1384598400b81ce022c30c80831012002c59e84db15ea01c45c1400b8106202400588290405002e649808301d6202407480e70016179c1988a730a22022c30a84b71736208c52685350bea180432d8555009200bc11380768093144402480b4801703ac041880901ce065c00588ab03e503ae3f180e681d3020c40488290409039e04188091325038e340837e8187030c211406593560192069c05d0fd501c6100807081a32e4c1be40cf811e1b62066c5f70bfe074c4d3813f0b32235c0a540c781f22cc2061c7bf10c20044451409181220262042c779059a0212060c08f003a094205fd06b04dd02f664586a107662c5a05bc3630109025e089809680ef18c400b80770da60afa04ecb85163e00444c8409b9be604e469240979a5604e46fb4043862a010a044c04f026e0222021c0130132026c3348f4b1442010c28c85bf0b762bb41b380970622041204bc6691e9616fc2dd825b0bf60b5c0b482cc808702dc04b809d0e961d8c7c680430cd23d2c51085bb0be229aa05bc097013a1d2c3b284ff09fa02dc2e286691e96168c12d8615112216fc2dd8aed0b260f4410881d90bd212cc6308eef0c963baa05bc6691e9628847c385bf0b760c440398a190992289204ec43f062219a412d85fb144202743348f4b062202dc2dd8b74816f19a47a58a21099216ec5aa409d95b22ba42608ad115da3544562409b887e04bc0d98aec812f19a47a585bb0cd2)) (q (ReplayFast.packedGroup 6 0x21c28a807d086d0296095814480fb0294083851519e200ac084807d1319029e0c480b9020e029405381bb0242304407640b98052129c03480bf017211da013c111004e282a071c1570325035e0bb8149020a366206ac51b0a46064a067c0dd005a02a4067810700d2005c0208189078a145406a80d703c210dc66480a90a2a00b43e6805f00da057c07940d781aa00b406780a9020e03740208069002e06241e281eb01ae145407181c9199204c40d7819d0bf60d0c0af816e8263145411d823516da0d0c093c16d01d1035e7d080a5020e091c0c480dd00d2035407180db0152094c0ee823f03be04ac098849b00da048c10a813901ae03b605980df841e133411140d781462322067c0dd006a129c03440bf806a129c05f81d103a6068412540bf83c206bc075812b006a129c0d081210416056c10740b981ae00d405c84a7137a11fc05380bf03d606ec09080cf03a201ba067c035017211fc25380d7137a029c05f81eb037604843b58017002606bc09581170196083a05fc47f01b200b44de821f01be145c32b81e303ae04f405f80ed019e05cc1788132819f00b400b81270f9a033a06bc035094e053a01ac18903ee00d205cc455017202ec25380d708ee07840f581bb096e092e037812081af114c25380d6848f073c0be8c5e82e7037c11f40fd834203f477c820b025202ca07ec1a1042603f46c14043808605ca02ec04300b901be021806e80330adc00c40e38086038a088c043022102c602180b0841b010c10640ab808602aa069c04301a509160218d0c8103010c040410d80860432006c00d0031090e3c6801884730d5400c4231808633ea117c04318ed00ee021803a825b04b400c422d97b2006207fc04301fd089e0218644836f06dc00c422585560062059c0430165088e02183f284430b1400c40278086009a10fc0430485086e0218f44842f010c663406780ce00620acc159003108563b680188427010c3c142118086113a107c0430d5d082e02183de8413222c00c41b1808606c2103c0430d6108165fd80188407217400c420197ce00620ffc0430d0107f60218cca83f3333c00c41ef8b6600620f6c49d003107ae55b801883d3104400c41e79e9600620f2c3450031078e320801883c3199c00c41df8c7e00620ecc63d0031075e31d801883a718bc00c41d18c5a00620e7c62b0031072e0218aa2838f010c54f41c380862a520e0c043155506ee02183528373010c47841b384be00620d7c25b003106a60218962834b2d5428e8b4882270044487407f8086006403f8b31153e0674181811317ce16ec507824d0351044e00c819d0606044c507807f16620c640d241138032067418181130086006454f8339033a0c0c03f8b31069a32e40d4c21b199d069648a8b250a2200640218a9f011a0ac403f8b310cce03ea095c319003101fe0ce807f00320c6448c407f8086069454f83db00fd04965078113940200444aa407f8086069404682c302262a7c0d58f810e1e116c7a7854d0a320d3400c81250b7e01fc2068e1b025637920d2c019060606720d1c0430d9d0686021834c82331454036811900bd01865fa8018805f0184228802e833f311c00c419d80322fd477481651aed066e60f8018832f056c0898b30830b02e405480bb08aa06120c9cb75131600445894191832224ac09f893e832305040898b4e831f246c00c40218032199c010418d8cca176c2a640eb86060062011c02301d5062e2df8018831316ec00c4035859e00d2063c0c70131061614f802a827b309423b4023804604f2021c043003106060c08a3d127d06062918180816f02dc0684121824201ac07e8d80824335fc0b28ef6823735bc0b28ed08047046c0118120830713342638b3083031474490417d8b6a00620bdc01902b211da0bbcf1902ca36820b9c0970d5e011a027c0190cce2fec644804e805701b4015416f81e61f2c08d816f02433bac72184f31dcd04760458523093d04665ed8288820f2fc400c409f833a0482027c55f0526048a00dcda5061634ca000c019009e027c2d1800b0002006c22b81070e51006e027809f0016000400d8107862e328200dc019009e027c2d1800b0c56217400085970b3a006c0e883a3074e11da00dc02d02662f8400d8cf2813f002c00c862b0002168c62f809e819b1f04281404f8b460064005862b10ba0ed41dd8476805703340a9400b809e00ac04d800b06ed0176658805d08fd026e1d984a4809f168c027809b00a20ecc4458a068137013c01585a3023a11dc1dc888b1455013e015804f023a11dc1dc8b71023a004c4df804317062ac43118339020e3de407b8c19027e022a027c02b0766013a03bc0f700bf01b40668342809f010c02881a1152e014458a80510b4615842e882d903ea010c1a982b11636171419c82e1042201da015c04f076605cc0158051034100ae00585a300ce03dc02186670a1a046401585a300ce010c33381a91e5a017c0e6874b15461464291817719bd017e37c82b10b46019c5aa88ed128e026c2c2805e82332ac43418b828137046415886f9084a017c0bb858b013505ce2d1804f076605cc445800b80a2002a0b9c051140d013e2d1817311da05cc02185a317ce004c033885d0c5e185408e808b02f6013c0a0894a809f03dc0be804f11be3de419c810682fb0504045417b8282) (q (ReplayFast.packedGroup 6 0x23c1288cd50722008c040817f07962aa40cc82f1116e03c2011c01303c206c4327804d0052008c02b402d839e07940f081b103fa091400c86570caa193c01d822f01ba0144047836502fe004c63e89db0052097402b40238c9e073c0118116805300140e7823703e62aa4011c8b7026d006600280eb0032073c0f281e1003a041c0fe8cc9004600960ba805e8047073c0f281e100320074043810703fa3324011803b0125008e01e8019839e07940f0801d03fa006403e8023118613344ba4023839e07940f0801d03fa01f400c84d90982231200cc1cf03ca078400c896f0b5e261a00ec12b0009006600281cf03ca078400c812b0075006600281cf03ca07840958245043600642f28005039e07940f0812b032e007409488c6803b01fc48e401980323b340398d6a803305240b18d6c802f03ac002400d9e2a3c742798e4a800f284407c8996800b001400680070442089400c8943092e060c26c8b48800b00140a2400d800e062c0d985fb03ce19541108225003a067400280190336003459280510512002c27a8e631de62f3c0a280ac801b001c0c5819f0442089400c800d1662005c0118ef301a6082c76b40239676071c4668a0e802f147c59d400d800e062c0d985fb03ce19541108225003a0674028828909ea000408f4007800e008c0db801902522dca003c023036e00640f58655003a067423b8a410026009400689bd19e200a40168101002e087423f800708ae06145de80d5034900b60128023036e00640418b30805300940cd808b004606dc09f8b76804b008c0db810700322dcc0948b38804706840028019028a1de4113811a803b1184030804a800b00940c5804b004a062c00281eb0caa195c01481b7017600b400e819d00ea10c40fe8217113608cc135401d8152010c0ce83cd08a600740b08022805b009400281b7008a062c00c84770782010c0ce4005805202ec0cd80050ba200b2002c00500520d6c012818b0032066c038821300d63c02016c19d004a062c0818005810a00a41ad8045004a062c0168005006a06741e6845719ea064c09484b716590016012818b00520d6c04f800500de0672002c0290176066c00c802503160114253822907820d6c22b84310009027e00c802503160114042809f032604a459d409f945a0ce40e3812903810216014835b038a021401481ed008a00940c58019197e027c025819c813f0f3422b846b078233d2042c1c503da00a41ad8045004a062c0358103197e06741e684571dd63bbc32e8ed0808b02140148025031602840f581b70cae07f404f8c11008a11dc218839a814302140838029004a062c0cd835b041a046a04fc10b03f90216012818b010a05246b94085804a062c0838029003206741e68457010a0b641ad8eeb1dde3b44707865d095a2d52042c029033a061422b802503160f340cd81071dd63bbc04281b701aa04742e28b5a810b041c1ad8ed11c1e19740aa407d83a212ec25b809f017900a60148025031601f40e2876a80fb0674012818b009705240828d72805300940c5802903da1dac0ce81070032065c0ab8936805300940c5804b0a72012c04280250316006400981b7034200a441e804f0ffa083a025c515010a00940c580190096078410a818f0ab6048c2fd85f700be0a240af816d01a204bc5f4404b8026012c0f581b10019012e1188cc9048a1454042819b004a062c00c80a5002e036c114823f00d201f4049804b0936054c0508063072607ea052c231199209141b281510127013c06b80d50445021e7d081a2810b00940c580dd0ed605743e781e1035e17ec2fb8085068605b411c4085804a062c3b581b703420064009807d107a092a03ec7fd041e046a012c19b0026079c0d981e9045a082432a86570bf601d401280ff048a07f4664808700fa03743b5822f06ca0144047817f18fa0212043c24502a603cc120807d88160102012c075036617ec0f38655041208b40f48019033601f403080dd105a009404384691992054c2148408810f15840fa84f5053e054a012c22d03d20534104819b0032079c32a81b30bf601d403e80610812021c2b085d10286009423183c8810f08240cd801903d208b40f38655036617ec03a807d00c2102406e8469086206d40cd81e7037e195c5c58087045609aa043c22d03d20534104819b016101f60208477137a33c406e876b00fa030405d84570dce129c042c229016101f64de8cf108fe114c0a9407580322632022c1050339006600c81a1031206cc2fc80451eda2f540f4807502b205e404d819d004e01ba03ac189036617e412181e9036617e4116831b0e8a25ca037c1051da100960d08024809f013c0a481051b01013e6c181651df5010e0818035820a3b6a016c14b027e2cc2014c06f00523bec0358ef88053040c0828ef6804b02d4108822300ea2f0200bc0cf014a091c014804f00820364009814f03fe033c0128017094e19f40b4800b08e600340214017808200b40a78017006a002c0498042802f00b4012801703a605c40ed82f2809f00a40a78107059e07dc25340298052005c016802502e2074c075821d03fe0baa014c02d019e005c0c480b9020e145401483c5023201a402784768053033c0c480b90a2a00a423982048053021c067818901720294014807d014e038411e8084814f06240b480a680fb) (ReplayFast.packedGroup 5 0xe0d0800b0006006c0048497006a154c00680a3003e1cc4797802302ca3bf470c81951bc5008e6c28d21032a342a006c00d0241006e00181a10056002401181210002006c6c381651dfd008e0118066805700a4004c10700162d2a001c10700160144001800900522bfa004c03d00d1000e00581a103161454002849703ca17ec1a18289001200040198e1f1b0e39ac01b80c9030e1cc40178f2f0005002e0d0800b005600ec021c051020e13d4062403b8072002a018c45519e21f140184039820e00ac0d0899b018900ae0d0802b0072000401d801b004700740c480cb1285006e2008013005a0684002850d0526025407b80af003a0624011801b01120154124843104d2232201dc0791dfd00e60d080050e8e17ec0f2818b024100ae2a980c480170684005802b006b010c033805b00720032015c00b034200ac01e804e80571454083828900da0534062400b811a00a40d0800b018900a60028d2c8017041c0a685190586064c31086630ec63e3403b8090800b00140288159162d001600b801d0076004c327802900160014025804700d200ac02a80ca805701a40f08107022a00d406b802b03022fa402f4035820e005c0f080d3041e013a015c03503c2041c01581811e4601cc6d0404783c21954520800b006a00a4023404b8016195401a81e1005211dc520804798be018a005c017003a00ec01a81e10082017423b852d029e002c2148431012e089c023403b806a078400e803b0081001601a80051851011615887630eca1da47c684fb09420b1c41b8c048087062c027403d803a00e4028822f00c100e60048515068617ec0c58202800b04b4002403583c60012016c1df000900a60ec8004804708f4002401b84760012004c00d00a20e8c004815903162c34002813b00a208bc0b681f88013027408780091a2606b2006c01900360ee41d5800d013a043c0df807b1a2615e2006c00502be006c1dc816d027614540118029008200e40078001001900a600281e301d1008e002851502a2081c07481e30081006e00280230082078c00d802902da1a92014c24d020a0862011c0050036126c09d851508520004103815f016e003428181e3024d006e002849b027614545f4816d02be03440118039019a03d4055400d8036059400640238082008c11a80048047001428a804103c605b45f4807b01d100660be80050256073c0f281e1003207f40d881471365006600280190026073c0f281e1048a195c011816b18fa097453882a28047073c0f281e10032005c043802d00461f8c0e781e503c2102c1e080fd022a019407180a3067e281a011c1e1048a195c32a864f039e)))) (q (q (ReplayFast.packedGroup 4 0x492004c001000600241008017142a136451440098002000c0048017142900262638003002e2872002c0bd0009000e0008003038e131c0ad84d9039608040e081c3122206a2001cf790dde3e3437c870b0012003426384d903260804001400d9ef21bbc37c8f8d0e160024005c001167d0026602833901dd00160e884b880072c1c5aa80111305000600b81070342000c2a18001001200740fe8cc9000a002c00c8107034e0094062851d01163bf408280e6800b014401e80048017000c2a1801d020e0642004c01d0006041c06f400583160c8c02d40018002001400180010342150c004804300c10026000810700a2068411180af003a242a002c051004d00060058041000a002c0f285150bf60a2400185430342041c018800100120122005c1070006150c0d0800d0016006c0a68c2f0072003c00e81070196026c491400f801a000c2a1800b0342041c00d814d185e003c086802d0072126c057801f07721b9c491401f802605ec02a401b8a2a000c2a181a1000a041c04e806d00be013c01880e902ce0542006c0030342041c0908009827e088a001c1070006002400180b3001a00a4002818b03ca17ec3a38001012e006a006c00301661434002800d007a0a242fd818b03c9006e00e820e801b000c005c107001300741118141041d) (ReplayFast.packedGroup 3 0x4001809901f2071c0078005001208041ca835d0e1a13ec010800101f2071c003869d01150016000800f0132000c07c81c70022031c7c081ab0e121c3c1ca8f2d08b6417c0c685190a3a0014006808b0fc625d2008c001001e026400180f9038e078410081ef00220ac402281cd0116144407d40118002071c00381350729003e0008099000603e4105400380060232006c001099a2c92004c001032d000e001800d0402072c00084c7038d000e0048019001e000c00b84c712ad0026004801b00a6004453f401b8032131c0078b048033000c00b80011425003e100800d801a000c00b8a26801b000c000801709b2)) (q (ReplayFast.packedGroup 2 0x89c46e8395000a206a005c001000e2cec00081c7000e005c00e8915141e0ce402281cc8013062c00140078312000a002c3390b8a06f42f5805903aa1d8c3b28f8d09f613fc7bc8c05007e03940f880c30d9a00544e54003803a000c46580050006044a002c9430007004c00b8003013203e40058003026a) (q (ReplayFast.packedGroup 1 0x14000801d000a056c4a0400180022cda001c17d00050016001818b0132002c0ad8005000e00744a340058316002c0ad85a3000e005c00e85c50372) (ReplayFast.packedGroup 0 0x2400980070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31250 : (runProg 6 (evenMask 217) (s31250,get4 s31250 0) p31250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h68 h75 h78 h84 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s31250 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4346 u50 50),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z903 84),(R Z5454 u38 38),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1856,(R (R Z6196 u28 28) u75 75),Z1856,Z1856⟩,⟨(R u121 Z2959 121),(R (R Z7220 u75 75) u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R (R Z271 u14 14) u22 22) u38 38),(R (R Z4608 u53 53) u117 117),(R (R (R Z271 u14 14) u22 22) u38 38),(R (R (R Z271 u14 14) u22 22) u38 38)⟩,⟨(R u7 Z1146 7),(R (R (R Z5576 u50 50) u93 93) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2082 u120 120),(R Z6456 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3327,(R Z7550 u99 99),Z3327,Z3327⟩⟩,⟨⟨Z470,Z4842,Z470,Z470⟩,⟨(R u84 Z1428 84),(R (R Z5719 u38 38) u50 50),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2346,(R Z6733 u68 68),Z2346,Z2346⟩,⟨Z3591,(R Z7781 u99 99),Z3591,Z3591⟩⟩,⟨⟨(R u78 Z704 78),(R Z5283 u22 22),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1655,(R Z5855 u50 50),Z1655,Z1655⟩,⟨(R Z2612 u118 118),(R (R Z6849 u68 68) u99 99),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4404 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z948 84),(R (R Z5484 u53 53) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1920 u117 117),Z6252,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3030 57),(R Z7264 u75 75),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4678 u50 50) u53 53) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5616 u127 127),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R Z2185 u108 108),Z6532,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3384,Z7604,Z3384,Z3384⟩⟩,⟨⟨Z518,Z4869,Z518,Z518⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R (R Z5749 u38 38) u53 53) u117 117) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2409,(R (R Z6755 u68 68) u75 75),Z2409,Z2409⟩,⟨Z3647,(R Z7832 u99 99),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5359 u53 53) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1739,(R Z5978 u68 68),Z1739,Z1739⟩,⟨(R Z2665 u99 99),(R Z6875 u68 68),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R Z4048 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4456 u53 53) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 (R Z1019 u68 68) 84),(R Z5513 u93 93),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨(R u7 Z1984 7),Z6314,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3115,(R Z7354 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z335 7),(R Z4772 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1282 u93 93),(R (R Z5657 u38 38) u50 50),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u44 Z2243 44),(R Z6602 u99 99),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3445,(R Z7696 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R Z4889 u50 50),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1574,(R Z5790 u50 50),Z1574,Z1574⟩,⟨(R Z2453 u127 127),(R Z6788 u68 68),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3762⟩,⟨⟨(R u78 Z795 78),(R (R (R Z5404 u50 50) u53 53) u117 117),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1759,(R Z6020 u68 68),Z1759,Z1759⟩,⟨(R Z2713 u120 120),(R Z7016 u99 99),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4539 u38 38) u53 53) u117 117),Z163,Z163⟩,⟨Z1105,(R (R (R Z5541 u38 38) u93 93) u127 127),Z1105,Z1105⟩,⟨Z2030,Z6380,Z2030,Z2030⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7450 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4809 u53 53) u117 117),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1363 u28 28),(R Z5686 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2259 44),Z6680,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3519,(R Z7745 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u78 Z680 78),(R Z5235 u22 22),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1633,(R (R Z5819 u53 53) u117 117),Z1633,Z1633⟩,⟨Z2504,(R (R Z6822 u68 68) u99 99),Z2504,Z2504⟩,Z3881⟩,⟨⟨(R u65 Z847 65),Z5431,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u44 Z1820 44),Z6100,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 Z2888 56),(R Z7134 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4355 u53 53) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z908,(R (R (R Z5460 u38 38) u53 53) u117 117),Z908,Z908⟩,⟨(R (R (R Z1868 u68 68) u99 99) u108 108),(R (R Z6206 u75 75) u99 99),(R (R (R Z1868 u68 68) u99 99) u108 108),(R (R (R Z1868 u68 68) u99 99) u108 108)⟩,⟨(R u121 Z2963 121),(R (R Z7241 u75 75) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z289,Z4624,Z289,Z289⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5583 u53 53) u93 93) u117 117) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z6472,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3352,Z7577,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z478 78),(R Z4848 u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1432,(R Z5725 u38 38),Z1432,Z1432⟩,⟨(R u126 Z2382 126),(R (R Z6738 u28 28) u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3614,Z7795,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R (R Z5864 u53 53) u117 117),Z1659,Z1659⟩,⟨Z2620,(R (R Z6856 u68 68) u99 99),Z2620,Z2620⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4420 u93 93) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R Z5493 u127 127),Z969,Z969⟩,⟨Z1951,(R Z6268 u99 99),Z1951,Z1951⟩,⟨(R u57 Z3034 57),(R (R Z7275 u75 75) u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4690 u50 50) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1219 84),(R Z5631 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2189,(R Z6548 u28 28),Z2189,Z2189⟩,⟨Z3412,(R Z7615 u99 99),Z3412,Z3412⟩⟩,⟨⟨Z548,Z4874,Z548,Z548⟩,⟨(R u126 Z1541 126),(R (R Z5757 u53 53) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2425,(R (R Z6761 u68 68) u75 75),Z2425,Z2425⟩,Z3689⟩,⟨⟨Z775,Z5382,Z775,Z775⟩,⟨Z1744,(R (R Z5990 u28 28) u68 68),Z1744,Z1744⟩,⟨Z2674,Z6931,Z2674,Z2674⟩,(R (R Z4200 u22 22) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4470 u38 38),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R (R (R Z5517 u53 53) u93 93) u117 117),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z6328,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3121 u108 108),(R Z7370 u99 99),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4778 u22 22) u50 50),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5665,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2247 44),Z6628,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3471,(R Z7716 u99 99),Z3471,Z3471⟩⟩,⟨⟨Z599,(R (R Z4894 u53 53) u117 117),Z599,Z599⟩,⟨Z1585,(R Z5796 u50 50),Z1585,Z1585⟩,⟨Z2463,(R Z6798 u68 68),Z2463,Z2463⟩,Z3824⟩,⟨⟨(R u78 Z799 78),(R Z5418 u93 93),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1763,(R Z6036 u75 75),Z1763,Z1763⟩,⟨(R u56 Z2833 56),(R Z7038 u75 75),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z4254⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4562,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1125 u118 118),(R Z5552 u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2057,Z6408,Z2057,Z2057⟩,⟨(R u126 Z3303 126),Z7458,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4820 u50 50) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1388 u75 75),(R Z5692 u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u44 Z2263 44),Z6708,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3546,(R (R Z7749 u28 28) u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z5252 u22 22) u50 50),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1640,(R (R Z5828 u53 53) u117 117),Z1640,Z1640⟩,⟨(R u121 Z2535 121),(R Z6833 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3886⟩,⟨⟨(R u65 Z854 65),Z5435,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u44 Z1826 44),Z6128,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u57 Z2945 57),(R Z7153 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4310 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4368 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z5468,Z917,Z917⟩,⟨(R Z1893 u38 38),(R Z6216 u75 75),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7252 u28 28) u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z296,(R Z4648 u127 127),Z296,Z296⟩,⟨(R u71 Z1169 71),(R (R Z5594 u53 53) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),Z6492,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3359,(R (R Z7590 u28 28) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z483 78),Z4859,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1436,(R (R (R Z5734 u38 38) u53 53) u117 117),Z1436,Z1436⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6742 u68 68),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3619,(R Z7801 u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R Z5956 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R Z6861 u68 68),Z2635,Z2635⟩,Z4022⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4434,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1001 84),(R (R Z5499 u53 53) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1963,Z6288,Z1963,Z1963⟩,⟨(R u121 Z3058 121),(R Z7292 u75 75),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4702,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),(R Z5638 u50 50),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,(R Z6568 u28 28),Z2207,Z2207⟩,⟨Z3422,Z7630,Z3422,Z3422⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4879 u53 53) u117 117),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5770 u53 53) u117 117),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2431,(R (R Z6772 u68 68) u99 99),Z2431,Z2431⟩,Z3725⟩,⟨⟨(R Z782 u14 14),(R (R Z5386 u53 53) u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1751,(R Z5998 u68 68),Z1751,Z1751⟩,⟨(R u84 Z2696 84),(R Z6964 u99 99),(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R (R Z4212 u22 22) u38 38)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4486,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z5522 u93 93),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u7 Z1997 7),Z6348,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3198 126),Z7396,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4793 u50 50),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1337,(R Z5671 u127 127),Z1337,Z1337⟩,⟨(R u44 Z2251 44),(R Z6642 u99 99),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3491,(R (R Z7734 u28 28) u99 99),Z3491,Z3491⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z5204 u22 22) u53 53) u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5802 u50 50),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2488,(R Z6807 u68 68),Z2488,Z2488⟩,Z3859⟩,⟨⟨Z809,(R Z5422 u93 93),Z809,Z809⟩,⟨Z1773,Z6056,Z1773,Z1773⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7072 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z4266⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4584,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R Z5559 u93 93),Z1129,Z1129⟩,⟨Z2069,Z6420,Z2069,Z2069⟩,⟨Z3318,(R Z7468 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z430 65),(R Z4832 u50 50),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1392 u75 75),(R (R Z5697 u50 50) u127 127),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2295,(R Z6716 u68 68),Z2295,Z2295⟩,⟨Z3564,(R Z7760 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5262 u22 22) u38 38) u50 50),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1644,(R Z5838 u50 50),Z1644,Z1644⟩,⟨(R u121 Z2548 121),(R (R Z6840 u28 28) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3939⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z5439 u53 53) u117 117),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1831,(R Z6172 u75 75),Z1831,Z1831⟩,⟨(R u121 Z2950 121),(R Z7193 u75 75),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4388 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u20 20),(R Z5475 u50 50),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1899,Z6236,Z1899,Z1899⟩,⟨(R u57 Z3020 57),(R (R Z7258 u75 75) u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4668,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2151 44),Z6512,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3376,(R Z7595 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z503,(R (R Z4864 u53 53) u117 117),Z503,Z503⟩,⟨(R u84 Z1440 84),(R (R Z5741 u38 38) u50 50),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2401,(R (R Z6749 u68 68) u75 75),Z2401,Z2401⟩,⟨Z3635,(R Z7824 u99 99),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5323 u53 53) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1706 u99 99),(R (R Z5964 u68 68) u75 75),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2661,(R (R Z6866 u68 68) u99 99),Z2661,Z2661⟩,(R (R Z4036 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4444,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1009 84),(R Z5509 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1975 u118 118),Z6300,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7329,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4720 u53 53) u117 117) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1270 121),(R Z5646 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2238 u75 75) u108 108),Z6584,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3428,(R Z7672 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u44 Z564 44),Z4884,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1560,(R (R (R Z5775 u50 50) u53 53) u117 117),Z1560,Z1560⟩,⟨Z2449,(R (R Z6783 u28 28) u68 68),Z2449,Z2449⟩,Z3752⟩,⟨⟨(R u78 Z788 78),(R Z5396 u127 127),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1755,(R Z6008 u68 68),Z1755,Z1755⟩,⟨Z2706,(R (R Z6994 u28 28) u99 99),Z2706,Z2706⟩,(R Z4220 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4506,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5531 u93 93) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2018 71),Z6360,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3209 126),(R Z7416 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4804,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,(R (R Z5676 u53 53) u117 117),Z1341,Z1341⟩,⟨(R u44 Z2255 44),(R Z6652 u99 99),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3501,(R Z7740 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u78 Z629 78),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1614,(R Z5810 u127 127),Z1614,Z1614⟩,⟨Z2500,(R Z6813 u68 68),Z2500,Z2500⟩,Z3866⟩,⟨⟨(R u1 Z823 1),(R Z5426 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,(R Z6076 u99 99),Z1790,Z1790⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z7121 u99 99),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,Z4280⟩⟩,⟨⟨⟨Z247,(R Z4598 u50 50),Z247,Z247⟩,⟨(R u7 Z1139 7),(R (R Z5566 u50 50) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2078,Z6440,Z2078,Z2078⟩,⟨Z3322,(R Z7494 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z456,(R Z4838 u38 38),Z456,Z456⟩,⟨Z1423,(R (R (R Z5704 u53 53) u117 117) u127 127),Z1423,Z1423⟩,⟨Z2339,(R (R Z6724 u68 68) u99 99),Z2339,Z2339⟩,⟨Z3572,Z7771,Z3572,Z3572⟩⟩,⟨⟨(R u78 Z700 78),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1651,(R Z5846 u127 127),Z1651,Z1651⟩,⟨(R Z2607 u118 118),(R (R Z6845 u28 28) u68 68),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3988⟩,⟨⟨Z897,Z5444,Z897,Z897⟩,⟨(R u44 Z1835 44),(R Z6182 u75 75),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u121 Z2955 121),(R (R Z7205 u28 28) u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4350,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z904 84),(R Z5455 u38 38),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z6198 u75 75),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u121 Z2960 121),(R Z7224 u75 75),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),Z4614,(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨(R u7 Z1148 7),(R (R (R Z5577 u53 53) u93 93) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z6460,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3333,(R Z7568 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z472 78),(R Z4843 u50 50),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u84 Z1429 84),(R Z5720 u38 38),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2347,(R Z6734 u68 68),Z2347,Z2347⟩,⟨Z3609,Z7785,Z3609,Z3609⟩⟩,⟨⟨Z705,(R (R Z5284 u22 22) u127 127),Z705,Z705⟩,⟨Z1656,(R (R Z5856 u50 50) u127 127),Z1656,Z1656⟩,⟨Z2613,(R Z6851 u68 68),Z2613,Z2613⟩,Z4000⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4408 u53 53) u93 93) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z950 84),(R Z5487 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1921 u117 117),(R Z6256 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3031 57),(R (R Z7265 u75 75) u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1209 84),(R (R Z5621 u53 53) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2186 u108 108),(R Z6536 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3385,(R Z7605 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z519,(R Z4870 u50 50),Z519,Z519⟩,⟨(R (R Z1470 u30 30) u61 61),Z5754,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2413,(R (R Z6756 u68 68) u75 75),Z2413,Z2413⟩,⟨Z3649,Z7846,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5367 u38 38) u50 50),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1740,(R Z5980 u68 68),Z1740,Z1740⟩,⟨Z2666,(R Z6876 u68 68),Z2666,Z2666⟩,(R Z4190 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4462,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z5514 u93 93),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R u7 Z1986 7),Z6316,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3118 u108 108),(R (R Z7355 u28 28) u99 99),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4774 u22 22),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1288,(R (R (R Z5659 u38 38) u53 53) u117 117),Z1288,Z1288⟩,⟨(R u44 Z2244 44),(R Z6604 u99 99),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3447,(R Z7705 u99 99),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z596 u68 68) u75 75) u108 108),(R (R (R Z4890 u50 50) u53 53) u117 117),(R (R (R Z596 u68 68) u75 75) u108 108),(R (R (R Z596 u68 68) u75 75) u108 108)⟩,⟨Z1578,(R (R Z5792 u53 53) u117 117),Z1578,Z1578⟩,⟨Z2454,(R Z6790 u68 68),Z2454,Z2454⟩,Z3763⟩,⟨⟨(R u78 Z796 78),(R (R Z5408 u53 53) u117 117),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1760,(R Z6022 u68 68),Z1760,Z1760⟩,⟨Z2825,(R Z7017 u99 99),Z2825,Z2825⟩,(R Z4246 u22 22)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4540 u38 38) u53 53) u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1108,(R Z5544 u93 93),Z1108,Z1108⟩,⟨(R u56 Z2036 56),Z6392,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7451 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z387,(R Z4812 u127 127),Z387,Z387⟩,⟨(R Z1364 u28 28),(R Z5687 u50 50),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2260 44),Z6684,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3521,(R Z7746 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z681 78),(R Z5240 u22 22),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1635,Z5821,Z1635,Z1635⟩,⟨(R Z2505 u108 108),(R Z6830 u68 68),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3882⟩,⟨⟨(R u65 Z849 65),(R Z5432 u38 38),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R Z6102 u75 75),Z1822,Z1822⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z7138 u99 99),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4356 u53 53) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R (R Z5463 u38 38) u127 127),Z909,Z909⟩,⟨(R (R (R Z1869 u68 68) u99 99) u108 108),(R (R Z6208 u75 75) u99 99),(R (R (R Z1869 u68 68) u99 99) u108 108),(R (R (R Z1869 u68 68) u99 99) u108 108)⟩,⟨(R u121 Z2964 121),(R Z7247 u75 75),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u78 Z290 78),Z4632,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1163 71),(R (R Z5586 u93 93) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z6476,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3353,(R Z7578 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z479 78),(R Z4850 u38 38),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1433,(R (R (R Z5728 u38 38) u53 53) u117 117),Z1433,Z1433⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6739 u68 68),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3615,Z7796,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5297 u22 22) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z5865 u53 53) u117 117) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z6857 u68 68),Z2623,Z2623⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4422,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z997 84),(R Z5494 u50 50),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1954,Z6272,Z1954,Z1954⟩,⟨(R u121 Z3046 121),(R (R Z7276 u75 75) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4692 u50 50) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,(R Z5632 u50 50),Z1222,Z1222⟩,⟨(R u44 Z2194 44),(R Z6552 u28 28),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3413,(R Z7616 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u44 Z550 44),(R Z4875 u127 127),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5759,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2427,(R (R Z6762 u68 68) u75 75),Z2427,Z2427⟩,Z3690⟩,⟨⟨Z777,Z5383,Z777,Z777⟩,⟨Z1746,(R (R Z5992 u28 28) u68 68),Z1746,Z1746⟩,⟨(R u56 Z2683 56),(R Z6939 u99 99),(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R Z4202 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4474,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1034,(R Z5519 u93 93),Z1034,Z1034⟩,⟨(R u7 Z1993 7),Z6332,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3123 u108 108),(R Z7381 u99 99),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4780 u22 22) u53 53) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1322,(R Z5666 u50 50),Z1322,Z1322⟩,⟨(R u44 Z2248 44),(R Z6632 u99 99),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3472,(R Z7717 u99 99),Z3472,Z3472⟩⟩,⟨⟨Z612,(R Z4897 u127 127),Z612,Z612⟩,⟨(R Z1600 u93 93),(R (R Z5798 u53 53) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u44 Z2472 44),(R (R Z6799 u68 68) u99 99),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3833⟩,⟨⟨(R u78 Z800 78),(R Z5419 u93 93),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1764,Z6044,Z1764,Z1764⟩,⟨(R Z2851 u53 53),(R (R Z7043 u28 28) u75 75),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z4256⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4566 u50 50),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u118 118),(R (R Z5553 u50 50) u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2058,(R Z6410 u28 28),Z2058,Z2058⟩,⟨(R u126 Z3306 126),Z7459,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4822 u53 53) u93 93) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R Z5693 u50 50),Z1389,Z1389⟩,⟨(R u44 Z2264 44),Z6712,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3548,(R (R Z7751 u28 28) u99 99),Z3548,Z3548⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1641,(R Z5831 u127 127),Z1641,Z1641⟩,⟨(R u121 Z2541 121),(R Z6834 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z3907 u22 22)⟩,⟨⟨(R u65 Z856 65),Z5436,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u44 Z1827 44),Z6134,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u57 Z2946 57),(R Z7155 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4312 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4372 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z938 u20 20),(R (R Z5469 u53 53) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z6224 u75 75),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7254 u28 28) u75 75),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4650 u50 50),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R Z5597 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),(R Z6496 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,(R Z7591 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z484 78),Z4861,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u84 Z1437 84),(R (R Z5737 u38 38) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2391 126),(R Z6743 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3620,Z7810,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R Z5958 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2638,(R Z6862 u68 68),Z2638,Z2638⟩,(R Z4026 u50 50)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4436,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1003 84),(R Z5502 u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1971 u118 118),Z6292,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3059 121),(R Z7310 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4706 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2215,Z6572,Z2215,Z2215⟩,⟨Z3424,Z7631,Z3424,Z3424⟩⟩,⟨⟨Z557,Z4881,Z557,Z557⟩,⟨Z1553,Z5772,Z1553,Z1553⟩,⟨Z2432,(R Z6777 u68 68),Z2432,Z2432⟩,Z3727⟩,⟨⟨Z783,(R Z5389 u127 127),Z783,Z783⟩,⟨Z1752,(R Z6000 u68 68),Z1752,Z1752⟩,⟨Z2700,Z6970,Z2700,Z2700⟩,(R Z4214 u22 22)⟩⟩,⟨⟨⟨Z88,(R Z4490 u50 50),Z88,Z88⟩,⟨(R Z1049 u53 53),(R Z5524 u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2007 71),Z6350,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3199 126),(R Z7401 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4795 u53 53) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1338,Z5672,Z1338,Z1338⟩,⟨(R u44 Z2252 44),(R Z6644 u99 99),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3495,(R Z7735 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R Z621 u14 14),(R Z5210 u22 22),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1604 u127 127),(R (R (R Z5803 u50 50) u53 53) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2489,(R (R Z6808 u28 28) u68 68),Z2489,Z2489⟩,Z3860⟩,⟨⟨Z811,(R Z5423 u93 93),Z811,Z811⟩,⟨Z1779,Z6060,Z1779,Z1779⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7075 u99 99),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4270 u38 38)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4586 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5561 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,(R Z6424 u99 99),Z2071,Z2071⟩,⟨Z3319,(R Z7469 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z431 65),Z4833,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1393 u75 75),(R (R Z5698 u53 53) u117 117),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2310,(R Z6720 u68 68),Z2310,Z2310⟩,⟨Z3566,(R Z7766 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u78 Z693 78),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1646,(R (R (R Z5839 u50 50) u53 53) u117 117),Z1646,Z1646⟩,⟨Z2589,(R (R (R Z6841 u28 28) u68 68) u99 99),Z2589,Z2589⟩,(R Z3982 u22 22)⟩,⟨⟨(R u84 Z891 84),Z5441,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u44 Z1832 44),(R Z6174 u75 75),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u121 Z2951 121),(R (R Z7195 u75 75) u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4390 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z943,(R (R Z5477 u53 53) u117 117),Z943,Z943⟩,⟨Z1902,Z6240,Z1902,Z1902⟩,⟨(R u57 Z3021 57),(R Z7260 u75 75),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4670 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1177,(R (R Z5607 u38 38) u127 127),Z1177,Z1177⟩,⟨Z2171,Z6516,Z2171,Z2171⟩,⟨Z3378,(R Z7598 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z514,Z4866,Z514,Z514⟩,⟨Z1443,(R (R (R Z5742 u38 38) u50 50) u127 127),Z1443,Z1443⟩,⟨Z2402,(R (R Z6750 u68 68) u75 75),Z2402,Z2402⟩,⟨Z3642,(R Z7825 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5336 u53 53) u93 93) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1714,(R Z5968 u68 68),Z1714,Z1714⟩,⟨(R Z2662 u99 99),(R (R Z6867 u68 68) u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4446 u50 50),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1011 84),(R (R Z5510 u38 38) u93 93),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1976 u118 118),Z6304,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3102,Z7331,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z332 71),(R Z4730 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1271 121),(R (R (R Z5649 u53 53) u117 117) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2239 u75 75) u99 99) u108 108),Z6592,(R (R (R Z2239 u75 75) u99 99) u108 108),(R (R (R Z2239 u75 75) u99 99) u108 108)⟩,⟨Z3430,(R (R Z7690 u28 28) u99 99),Z3430,Z3430⟩⟩,⟨⟨Z584,(R (R Z4885 u53 53) u117 117),Z584,Z584⟩,⟨Z1563,(R (R Z5778 u50 50) u127 127),Z1563,Z1563⟩,⟨(R Z2450 u127 127),(R Z6784 u68 68),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3754⟩,⟨⟨Z790,(R (R Z5399 u53 53) u117 117),Z790,Z790⟩,⟨Z1756,(R Z6010 u68 68),Z1756,Z1756⟩,⟨(R u84 Z2707 84),(R Z6999 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩,(R Z4228 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4510 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5534 u38 38) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2019 71),(R Z6364 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7437 u99 99),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4806,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1355,Z5678,Z1355,Z1355⟩,⟨(R u44 Z2256 44),Z6656,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3503,(R (R Z7741 u28 28) u99 99),Z3503,Z3503⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5227 u22 22) u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5813 u53 53) u117 117) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u108 108),(R Z6815 u68 68),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3868⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5427 u53 53) u93 93) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,Z6080,Z1791,Z1791⟩,⟨(R u56 (R u54 Z2881 54) 56),(R Z7128 u28 28),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,Z4284⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),Z4602,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u7 Z1141 7),(R (R (R Z5568 u53 53) u93 93) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u120 120),Z6444,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3324,(R Z7502 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R Z462 u14 14),Z4839,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u84 Z1425 84),(R (R (R Z5713 u38 38) u53 53) u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2342,(R Z6725 u68 68),Z2342,Z2342⟩,⟨Z3574,(R Z7777 u99 99),Z3574,Z3574⟩⟩,⟨⟨(R u78 Z701 78),(R Z5275 u22 22),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1652,(R (R (R Z5849 u53 53) u117 117) u127 127),Z1652,Z1652⟩,⟨(R Z2608 u118 118),(R (R Z6846 u28 28) u68 68),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3990⟩,⟨⟨Z899,(R Z5448 u50 50),Z899,Z899⟩,⟨(R u44 Z1836 44),(R Z6184 u75 75),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u121 Z2956 121),(R (R Z7208 u75 75) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4336⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4352,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z905 84),(R Z5456 u38 38),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u108 108),(R Z6200 u75 75),(R (R (R Z1866 u68 68) u99 99) u108 108),(R (R (R Z1866 u68 68) u99 99) u108 108)⟩,⟨(R u121 Z2961 121),(R Z7226 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4618 u127 127),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1149 7),(R (R Z5580 u93 93) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),Z6464,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3341,(R Z7571 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4845 u53 53) u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1430,(R (R (R Z5721 u38 38) u53 53) u117 117),Z1430,Z1430⟩,⟨(R u126 Z2377 126),(R Z6735 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3610,Z7788,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1657,(R (R (R Z5858 u50 50) u53 53) u117 117),Z1657,Z1657⟩,⟨Z2617,(R Z6853 u68 68),Z2617,Z2617⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4414 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z952 84),(R Z5488 u50 50),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1922 u117 117),Z6260,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3032 57),(R (R Z7272 u75 75) u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4680 u50 50) u53 53) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,(R Z5624 u127 127),Z1210,Z1210⟩,⟨Z2187,(R (R Z6542 u28 28) u99 99),Z2187,Z2187⟩,⟨Z3386,(R Z7612 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z546,Z4871,Z546,Z546⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5755 u50 50),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2417,(R (R (R Z6757 u68 68) u75 75) u99 99),Z2417,Z2417⟩,⟨Z3651,Z7852,Z3651,Z3651⟩⟩,⟨⟨(R Z754 u75 75),(R (R (R Z5369 u38 38) u53 53) u117 117),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1741,(R Z5984 u68 68),Z1741,Z1741⟩,⟨(R u56 Z2671 56),(R Z6881 u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R Z4194 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4466 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R (R Z5515 u50 50) u93 93),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨(R u7 Z1987 7),Z6320,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3119,(R Z7359 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z337 7),(R Z4775 u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5662 u38 38) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2245 44),Z6612,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3469,(R Z7713 u99 99),Z3469,Z3469⟩⟩,⟨⟨(R (R (R Z597 u68 68) u75 75) u108 108),(R Z4892 u50 50),(R (R (R Z597 u68 68) u75 75) u108 108),(R (R (R Z597 u68 68) u75 75) u108 108)⟩,⟨Z1579,Z5794,Z1579,Z1579⟩,⟨(R u44 Z2459 44),(R Z6791 u68 68),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3787⟩,⟨⟨(R u78 Z797 78),(R (R Z5413 u53 53) u117 117),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1761,(R Z6024 u68 68),Z1761,Z1761⟩,⟨(R u56 Z2830 56),(R Z7019 u99 99),(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4546 u38 38),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1114,(R (R Z5545 u50 50) u93 93),Z1114,Z1114⟩,⟨(R u56 Z2047 56),Z6400,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7452 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4813 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),(R (R Z5689 u53 53) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2261 44),Z6688,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3524,(R Z7747 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1637,(R (R (R Z5824 u50 50) u53 53) u117 117),Z1637,Z1637⟩,⟨(R Z2506 u108 108),(R Z6831 u68 68),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3883⟩,⟨⟨(R u65 Z851 65),Z5433,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u44 Z1823 44),(R Z6104 u75 75),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u56 (R u54 Z2894 54) 56),Z7140,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,(R (R Z4298 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4362,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z910,Z5464,Z910,Z910⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z6210 u75 75),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7248 u28 28) u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4636 u53 53) u117 117),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1165 71),(R Z5587 u38 38),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),Z6484,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3355,(R Z7588 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z481,(R Z4852 u38 38),Z481,Z481⟩,⟨(R u84 Z1434 84),(R (R Z5731 u38 38) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2386 126),(R Z6740 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3616,(R Z7798 u99 99),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z5868 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,(R Z6858 u68 68),Z2632,Z2632⟩,Z4016⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4426 u38 38),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z998 84),(R (R (R Z5495 u50 50) u53 53) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1957,Z6276,Z1957,Z1957⟩,⟨(R u121 Z3047 121),(R (R Z7277 u75 75) u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4695 u53 53) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1225 84),(R (R Z5634 u53 53) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u44 Z2196 44),(R Z6560 u28 28),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3415,(R Z7617 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z551,Z4876,Z551,Z551⟩,⟨(R u126 Z1544 126),(R Z5760 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2428,(R Z6768 u68 68),Z2428,Z2428⟩,Z3691⟩,⟨⟨(R Z779 u14 14),(R Z5384 u50 50),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1749,(R Z5994 u68 68),Z1749,Z1749⟩,⟨Z2694,Z6959,Z2694,Z2694⟩,(R Z4206 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4478,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1044 u22 22),(R (R Z5520 u93 93) u127 127),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u7 Z1995 7),Z6340,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7382 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4782 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1326,(R (R Z5668 u53 53) u117 117),Z1326,Z1326⟩,⟨(R u44 Z2249 44),(R Z6634 u99 99),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3488,Z7725,Z3488,Z3488⟩⟩,⟨⟨Z615,(R (R (R Z4900 u53 53) u117 117) u127 127),Z615,Z615⟩,⟨(R (R Z1601 u93 93) u127 127),Z5800,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6800 u68 68),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3854⟩,⟨⟨Z803,(R (R Z5420 u38 38) u93 93),Z803,Z803⟩,⟨Z1770,Z6048,Z1770,Z1770⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7044 u75 75),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4570,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u118 118),(R (R (R Z5555 u53 53) u93 93) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2061,(R Z6412 u28 28),Z2061,Z2061⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7461 u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4825 u93 93) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1390 u75 75),(R (R (R Z5694 u50 50) u53 53) u117 117),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u44 Z2265 44),(R Z6713 u68 68),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3550,(R (R Z7752 u28 28) u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u78 Z690 78),(R Z5256 u22 22),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1642,(R (R (R Z5834 u53 53) u117 117) u127 127),Z1642,Z1642⟩,⟨(R u121 Z2542 121),(R Z6837 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3923⟩,⟨⟨Z859,(R Z5437 u50 50),Z859,Z859⟩,⟨Z1828,Z6136,Z1828,Z1828⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7156 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4314 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4382 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R Z5472 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1897 u53 53),(R Z6228 u75 75),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3018,(R (R Z7255 u28 28) u75 75),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z305 7),Z4654,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),(R Z5601 u38 38),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z6500,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,(R Z7592 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z485 78),(R Z4862 u50 50),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u84 Z1438 84),(R (R Z5738 u38 38) u50 50),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6745 u68 68),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3632,(R Z7821 u99 99),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z723 7),(R Z5321 u50 50),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R Z5960 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2646,(R (R Z6863 u68 68) u99 99),Z2646,Z2646⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4440,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1005 84),(R (R (R Z5505 u53 53) u117 117) u127 127),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1973 u118 118),Z6296,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3060 121),(R Z7322 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4708 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R (R Z5642 u50 50) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z6576 u99 99),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3425,(R Z7643 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u44 Z559 44),(R Z4882 u127 127),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1554,(R Z5773 u127 127),Z1554,Z1554⟩,⟨Z2434,(R Z6779 u68 68),Z2434,Z2434⟩,Z3729⟩,⟨⟨(R u78 Z785 78),Z5390,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1753,(R (R Z6002 u68 68) u99 99),Z1753,Z1753⟩,⟨(R u84 Z2701 84),(R Z6985 u99 99),(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z4216 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4494,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1050,(R Z5525 u93 93),Z1050,Z1050⟩,⟨(R u71 Z2012 71),Z6352,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3202 126),(R Z7404 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4799 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1339,Z5673,Z1339,Z1339⟩,⟨(R u44 Z2253 44),(R Z6646 u99 99),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3498,(R Z7738 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z623 u14 14),(R Z5212 u22 22),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5806 u50 50) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2490,(R Z6810 u68 68),Z2490,Z2490⟩,Z3861⟩,⟨⟨(R u1 Z814 1),(R Z5424 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R Z6064 u28 28),Z1787,Z1787⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7097 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4274⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4590,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5562 u53 53) u93 93) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2074,Z6428,Z2074,Z2074⟩,⟨Z3320,(R Z7472 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4834 u53 53) u117 117),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1421,(R Z5701 u127 127),Z1421,Z1421⟩,⟨Z2334,(R (R Z6721 u28 28) u68 68),Z2334,Z2334⟩,⟨Z3569,(R Z7767 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u78 Z695 78),(R Z5268 u22 22),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1649,(R (R Z5842 u50 50) u127 127),Z1649,Z1649⟩,⟨Z2596,(R (R Z6842 u28 28) u68 68),Z2596,Z2596⟩,(R Z3984 u22 22)⟩,⟨⟨(R u84 Z892 84),(R Z5442 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u44 Z1833 44),(R Z6176 u75 75),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u121 Z2952 121),(R Z7199 u75 75),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4326 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4392 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z945 84),(R Z5480 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1908,Z6244,Z1908,Z1908⟩,⟨(R u57 Z3022 57),(R Z7262 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4672 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R Z5611 u50 50),Z1182,Z1182⟩,⟨Z2180,Z6524,Z2180,Z2180⟩,⟨Z3380,Z7602,Z3380,Z3380⟩⟩,⟨⟨Z515,(R Z4867 u127 127),Z515,Z515⟩,⟨Z1461,(R (R (R Z5743 u38 38) u53 53) u117 117),Z1461,Z1461⟩,⟨Z2404,(R (R Z6753 u68 68) u75 75),Z2404,Z2404⟩,⟨Z3644,(R Z7830 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5348 u53 53) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1734 u38 38),(R Z5972 u68 68),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2663 u99 99),(R (R Z6868 u68 68) u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4452,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1014 84),(R Z5511 u93 93),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1977,Z6308,Z1977,Z1977⟩,⟨Z3104,Z7342,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z333 71),(R Z4768 u22 22),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),(R Z5652 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2240 u75 75) u99 99) u108 108),Z6596,(R (R (R Z2240 u75 75) u99 99) u108 108),(R (R (R Z2240 u75 75) u99 99) u108 108)⟩,⟨Z3441,(R Z7694 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R (R Z593 u68 68) u75 75),Z4887,(R (R Z593 u68 68) u75 75),(R (R Z593 u68 68) u75 75)⟩,⟨Z1564,(R Z5782 u127 127),Z1564,Z1564⟩,⟨(R Z2451 u127 127),(R Z6785 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3756⟩,⟨⟨Z791,(R Z5402 u127 127),Z791,Z791⟩,⟨Z1757,(R Z6012 u68 68),Z1757,Z1757⟩,⟨(R u84 Z2708 84),(R Z7000 u28 28),(R u84 Z2708 84),(R u84 Z2708 84)⟩,(R (R (R Z4238 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4518 u38 38),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5535 u38 38) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),Z6368,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3231,(R Z7444 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z369 71),(R Z4807 u50 50),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1358,(R Z5679 u127 127),Z1358,Z1358⟩,⟨(R u44 Z2257 44),Z6664,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3505,(R Z7742 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5228 u22 22) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5816 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2502 u108 108),(R Z6816 u68 68),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3875⟩,⟨⟨(R u65 Z843 65),(R Z5429 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z6084,Z1818,Z1818⟩,⟨(R u56 (R u54 Z2882 54) 56),(R (R Z7130 u28 28) u99 99),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,Z4286⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),Z4604,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1143 7),(R (R Z5571 u93 93) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2080 u120 120),Z6448,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3325,(R Z7522 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z467 78),Z4840,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1426,(R Z5717 u38 38),Z1426,Z1426⟩,⟨Z2344,(R (R Z6731 u68 68) u75 75),Z2344,Z2344⟩,⟨Z3575,(R Z7779 u99 99),Z3575,Z3575⟩⟩,⟨⟨(R u78 Z702 78),(R Z5280 u22 22),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1653,(R Z5852 u127 127),Z1653,Z1653⟩,⟨Z2610,(R (R Z6847 u28 28) u68 68),Z2610,Z2610⟩,Z3992⟩,⟨⟨(R u84 Z901 84),(R (R Z5450 u53 53) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1837,(R Z6188 u75 75),Z1837,Z1837⟩,⟨(R u121 Z2957 121),(R (R Z7217 u28 28) u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4340⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4354 u53 53) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z906 84),(R (R Z5458 u38 38) u50 50),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1867 u68 68) u99 99),(R Z6204 u75 75),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R u121 Z2962 121),(R Z7235 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4620 u127 127),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u71 Z1158 71),(R (R (R Z5582 u53 53) u93 93) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),(R Z6468 u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3351,Z7575,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z477 78),Z4847,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u84 Z1431 84),(R (R Z5724 u38 38) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2380 126),(R Z6737 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3613,Z7794,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5292 u22 22) u50 50),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1658,(R (R (R (R Z5859 u50 50) u53 53) u117 117) u127 127),Z1658,Z1658⟩,⟨Z2619,(R Z6854 u68 68),Z2619,Z2619⟩,(R Z4006 u38 38)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4418 u93 93) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,(R (R Z5490 u53 53) u117 117),Z958,Z958⟩,⟨(R Z1923 u117 117),Z6264,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3033 57),(R (R Z7273 u75 75) u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4686 u50 50),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1213 84),(R (R Z5628 u53 53) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2188 u108 108),(R (R Z6544 u28 28) u99 99),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3388,(R Z7613 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z547,(R (R Z4872 u53 53) u117 117),Z547,Z547⟩,⟨(R u126 Z1539 126),Z5756,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2423,(R (R Z6759 u68 68) u75 75),Z2423,Z2423⟩,Z3663⟩,⟨⟨Z758,(R (R Z5378 u53 53) u117 117),Z758,Z758⟩,⟨Z1743,(R Z5988 u68 68),Z1743,Z1743⟩,⟨(R u56 Z2672 56),(R (R Z6910 u75 75) u99 99),(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R Z4196 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4468 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z5516 u93 93),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨(R u7 Z1990 7),(R Z6324 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3120 u108 108),Z7369,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4777 u22 22),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5663,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2246 44),Z6620,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3470,(R Z7715 u99 99),Z3470,Z3470⟩⟩,⟨⟨(R (R Z598 u68 68) u108 108),(R (R Z4893 u50 50) u127 127),(R (R Z598 u68 68) u108 108),(R (R Z598 u68 68) u108 108)⟩,⟨Z1584,(R Z5795 u127 127),Z1584,Z1584⟩,⟨(R u44 Z2461 44),(R (R Z6796 u28 28) u68 68),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3823⟩,⟨⟨(R u78 Z798 78),(R (R (R Z5414 u53 53) u117 117) u127 127),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1762,(R Z6028 u68 68),Z1762,Z1762⟩,⟨(R u56 Z2831 56),(R Z7020 u99 99),(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R (R Z4250 u22 22) u127 127)⟩⟩,⟨⟨⟨Z194,Z4554,Z194,Z194⟩,⟨(R Z1124 u118 118),(R (R Z5550 u93 93) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2052 u38 38),Z6404,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3302 126),Z7456,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4815 u38 38) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,Z5691,Z1372,Z1372⟩,⟨(R u44 Z2262 44),Z6704,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3545,(R (R Z7748 u28 28) u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z5247 u22 22) u38 38),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1638,(R (R Z5827 u50 50) u127 127),Z1638,Z1638⟩,⟨(R u57 Z2521 57),(R (R Z6832 u68 68) u99 99),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3885⟩,⟨⟨(R u65 Z853 65),Z5434,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,Z6124,Z1825,Z1825⟩,⟨(R u56 Z2897 56),(R Z7145 u99 99),(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4366 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,(R Z5467 u50 50),Z915,Z915⟩,⟨Z1871,(R Z6212 u75 75),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z7250 u28 28) u75 75) u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4646 u127 127),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u71 Z1167 71),(R Z5592 u50 50),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z6488,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3357,(R Z7589 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z482,(R (R (R Z4855 u38 38) u53 53) u117 117),Z482,Z482⟩,⟨(R u84 Z1435 84),(R (R Z5732 u38 38) u50 50),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2388 126),(R (R Z6741 u68 68) u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3618,(R Z7800 u99 99),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z5871 u53 53) u117 117) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2634,(R Z6860 u68 68),Z2634,Z2634⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4430,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1000 84),(R (R Z5498 u50 50) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1961,Z6284,Z1961,Z1961⟩,⟨(R u121 Z3048 121),(R Z7284 u75 75),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4696 u53 53) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1232 u120 120),(R Z5637 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u44 Z2198 44),(R Z6564 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3417,Z7622,Z3417,Z3417⟩⟩,⟨⟨(R u44 Z553 44),(R Z4877 u50 50),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5768 u50 50),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2429,(R (R Z6769 u28 28) u68 68),Z2429,Z2429⟩,Z3719⟩,⟨⟨(R Z780 u14 14),Z5385,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1750,(R Z5996 u68 68),Z1750,Z1750⟩,⟨Z2695,(R Z6961 u28 28),Z2695,Z2695⟩,(R (R Z4210 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4482,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5521 u38 38) u93 93),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u7 Z1996 7),Z6344,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3195 126),Z7387,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4788 u38 38),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1336,Z5670,Z1336,Z1336⟩,⟨(R u44 Z2250 44),(R Z6636 u99 99),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3489,(R Z7733 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z618,(R Z5196 u22 22),Z618,Z618⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5801 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2482,(R Z6806 u68 68),Z2482,Z2482⟩,Z3858⟩,⟨⟨Z804,(R Z5421 u93 93),Z804,Z804⟩,⟨Z1771,Z6052,Z1771,Z1771⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z7046 u75 75) u99 99),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z4264⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4582,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u118 118),(R (R Z5558 u93 93) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2067,Z6416,Z2067,Z2067⟩,⟨Z3317,Z7463,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z422 65),Z4830,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1391 u75 75),(R Z5696 u50 50),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u44 Z2266 44),(R (R Z6714 u68 68) u75 75),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3563,(R (R Z7753 u28 28) u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z5261 u22 22) u38 38),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1643,(R Z5837 u127 127),Z1643,Z1643⟩,⟨(R u121 Z2547 121),(R (R Z6839 u28 28) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z3931 u38 38)⟩,⟨⟨Z864,Z5438,Z864,Z864⟩,⟨(R u44 Z1829 44),Z6168,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u121 Z2949 121),(R (R Z7192 u28 28) u75 75),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4386 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z941 u20 20),Z5473,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1898,(R Z6232 u75 75),Z1898,Z1898⟩,⟨(R u57 Z3019 57),(R (R Z7256 u28 28) u75 75),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4666,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R (R Z5602 u38 38) u50 50),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R Z6508 u99 99),Z2136,Z2136⟩,⟨Z3375,(R Z7594 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z490,Z4863,Z490,Z490⟩,⟨Z1439,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),Z1439,Z1439⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6746 u68 68),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3633,(R Z7822 u99 99),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z725 7),Z5322,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R (R Z5962 u68 68) u75 75),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2660 u99 99),(R (R Z6864 u68 68) u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,(R (R Z4034 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4442,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1007 84),(R Z5508 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1974 u118 118),Z6298,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3071,(R Z7325 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4716 u53 53) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1265 121),(R (R Z5643 u53 53) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2237 u75 75) u99 99) u108 108),Z6580,(R (R (R Z2237 u75 75) u99 99) u108 108),(R (R (R Z2237 u75 75) u99 99) u108 108)⟩,⟨Z3427,(R Z7650 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u44 Z561 44),(R Z4883 u50 50),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1557,(R Z5774 u50 50),Z1557,Z1557⟩,⟨(R Z2448 u127 127),(R Z6782 u68 68),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3732⟩,⟨⟨(R u78 Z787 78),(R (R Z5393 u53 53) u117 117),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1754,(R (R Z6004 u68 68) u99 99),Z1754,Z1754⟩,⟨(R u84 Z2702 84),(R Z6992 u28 28),(R u84 Z2702 84),(R u84 Z2702 84)⟩,(R Z4218 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4498 u53 53) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5526 u50 50) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2013 71),Z6356,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3203 126),(R Z7413 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4800,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1340,(R Z5674 u50 50),Z1340,Z1340⟩,⟨(R u44 Z2254 44),(R Z6648 u99 99),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3500,(R Z7739 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z625,(R Z5213 u22 22),Z625,Z625⟩,⟨Z1606,(R (R Z5807 u53 53) u117 117),Z1606,Z1606⟩,⟨Z2495,(R (R Z6811 u68 68) u99 99),Z2495,Z2495⟩,Z3864⟩,⟨⟨(R u1 Z817 1),(R (R Z5425 u50 50) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,Z6068,Z1788,Z1788⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7100 u99 99),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4278⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4594,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5565 u93 93) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2077 u120 120),Z6432,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3321,(R Z7491 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z440,(R Z4837 u127 127),Z440,Z440⟩,⟨(R u84 Z1422 84),(R (R Z5703 u53 53) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2336,(R Z6723 u68 68),Z2336,Z2336⟩,⟨Z3570,(R Z7769 u99 99),Z3570,Z3570⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z5271 u22 22) u50 50),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1650,(R (R Z5843 u53 53) u117 117),Z1650,Z1650⟩,⟨Z2602,(R (R Z6843 u28 28) u68 68),Z2602,Z2602⟩,Z3986⟩,⟨⟨(R u84 Z894 84),(R Z5443 u38 38),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1834,(R Z6180 u75 75),Z1834,Z1834⟩,⟨(R u121 Z2954 121),(R Z7200 u75 75),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4394 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z947 84),Z5481,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1919,Z6248,Z1919,Z1919⟩,⟨(R u57 Z3029 57),(R Z7263 u75 75),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4674 u50 50),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 Z1202 56),(R (R Z5613 u53 53) u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2183 u108 108),Z6528,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3382,Z7603,Z3382,Z3382⟩⟩,⟨⟨Z517,Z4868,Z517,Z517⟩,⟨Z1464,(R (R (R Z5748 u38 38) u53 53) u117 117),Z1464,Z1464⟩,⟨Z2407,(R (R (R Z6754 u28 28) u68 68) u75 75),Z2407,Z2407⟩,⟨Z3645,(R Z7831 u99 99),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z745 71),(R Z5357 u50 50),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1736 u50 50),(R Z5976 u68 68),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R Z2664 u99 99),(R Z6872 u68 68),(R Z2664 u99 99),(R Z2664 u99 99)⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4455 u53 53) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z5512 u93 93),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u7 Z1981 7),(R Z6312 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3106,(R Z7353 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z334,(R (R Z4770 u22 22) u93 93),Z334,Z334⟩,⟨(R u121 Z1277 121),(R Z5654 u38 38),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2241 u75 75) u99 99),Z6600,(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨Z3443,(R Z7695 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z594 u68 68) u75 75) u108 108),(R Z4888 u127 127),(R (R (R Z594 u68 68) u75 75) u108 108),(R (R (R Z594 u68 68) u75 75) u108 108)⟩,⟨Z1566,(R (R (R Z5785 u53 53) u117 117) u127 127),Z1566,Z1566⟩,⟨(R Z2452 u127 127),(R (R Z6786 u68 68) u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3760⟩,⟨⟨Z794,(R Z5403 u50 50),Z794,Z794⟩,⟨Z1758,(R Z6018 u68 68),Z1758,Z1758⟩,⟨(R u84 Z2712 84),Z7007,(R u84 Z2712 84),(R u84 Z2712 84)⟩,(R (R (R Z4239 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4530 u38 38) u50 50),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1103,(R (R (R (R Z5538 u38 38) u53 53) u93 93) u117 117),Z1103,Z1103⟩,⟨(R Z2024 u99 99),(R Z6376 u99 99),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7446 u28 28) u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4808,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1361,Z5680,Z1361,Z1361⟩,⟨(R u44 Z2258 44),Z6672,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3517,(R Z7743 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R (R Z5231 u22 22) u53 53) u93 93) u117 117),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5817 u50 50),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u108 108),(R Z6817 u68 68),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3880⟩,⟨⟨(R u65 Z845 65),(R (R Z5430 u93 93) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,Z6092,Z1819,Z1819⟩,⟨(R u56 Z2885 56),(R Z7132 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z4290 u50 50)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4606 u53 53) u117 117),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5573 u50 50) u53 53) u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u120 120),Z6452,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3326,(R Z7547 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z469,Z4841,Z469,Z469⟩,⟨Z1427,(R Z5718 u38 38),Z1427,Z1427⟩,⟨Z2345,(R Z6732 u68 68),Z2345,Z2345⟩,⟨Z3589,(R Z7780 u99 99),Z3589,Z3589⟩⟩,⟨⟨(R u78 Z703 78),(R (R (R Z5281 u22 22) u53 53) u117 117),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1654,(R (R (R Z5853 u50 50) u53 53) u117 117),Z1654,Z1654⟩,⟨(R Z2611 u118 118),(R Z6848 u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z3996 u93 93)⟩,⟨⟨(R u84 Z902 84),(R Z5453 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u44 Z1838 44),(R Z6192 u75 75),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u121 Z2958 121),(R Z7218 u75 75),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4342⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31250 ok31250)
