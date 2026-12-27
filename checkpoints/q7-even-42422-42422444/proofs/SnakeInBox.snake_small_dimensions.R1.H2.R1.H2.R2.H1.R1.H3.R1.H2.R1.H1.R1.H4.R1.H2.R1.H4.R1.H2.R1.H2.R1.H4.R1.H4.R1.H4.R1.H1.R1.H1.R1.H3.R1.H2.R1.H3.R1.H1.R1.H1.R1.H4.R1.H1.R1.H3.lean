import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s28914 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105558217064459) (lf 57349) (lf 57349)) (node (lf 125906229502117) (lf 9150548925446248644652) (lf 125906229502117) (lf 125906229502117)) (node (lf 1859779) (lf 8412670170690432434248) (lf 1859779) (lf 1859779)) (node (lf 8121147479) (lf 7010456379322219577356) (lf 8121147479) (lf 8121147479))) (node (node (lf 9664831620) (lf 7084369463003828371480) (lf 9664831620) (lf 9664831620)) (node (lf 846773498580074636) (lf 7896161325630509187124) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5839151171) (lf 9150593983432754987092) (lf 5839151171) (lf 5839151171)) (lf 3252619)) (node (node (lf 117110136316053) (lf 9150593950447406153752) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996881045) (lf 954863183674900534) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956933029675162) (lf 137997836943368) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522869)) (node (node (lf 10477894764999764770828) (lf 963886874261880860) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9224218816401005428890) (lf 9150593969139103825978) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13208400238713586335782) (lf 1130507971215212582) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3424627))) (node (node (node (lf 1597603) (lf 1144031961552699403) (lf 1597603) (lf 1597603)) (node (lf 11208532105) (lf 7084369478396991160372) (lf 11208532105) (lf 11208532105)) (node (lf 15503794371) (lf 8486511190180933402696) (lf 15503794371) (lf 15503794371)) (node (lf 16577781943) (lf 828752501322055700) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140957193) (lf 864774696439644184) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 8412724202890844700724) (lf 11745452199) (lf 11745452199)) (node (lf 121510330671253) (lf 1008923971389489238) (lf 121510330671253) (lf 121510330671253)) (lf 3211535)) (node (node (lf 118207768879251) (lf 900818886352863260) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091751) (lf 9371954895824997842998) (lf 105015777091751) (lf 105015777091751)) (node (lf 105784551419033653416149022) (lf 1130514567077117972) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3309887)) (node (node (lf 35736342732825) (lf 1117015860944044060) (lf 35736342732825) (lf 35736342732825)) (node (lf 69823350956063) (lf 9371846814931498893376) (lf 69823350956063) (lf 69823350956063)) (node (lf 7181459499) (lf 138000521297968) (lf 7181459499) (lf 7181459499)) (lf 3506559))) (node (node (node (lf 11074117765) (lf 900803493189877784) (lf 11074117765) (lf 11074117765)) (node (lf 58827831894059) (lf 8486340042399976734772) (lf 58827831894059) (lf 58827831894059)) (node (lf 1663051) (lf 1026938369496236108) (lf 1663051) (lf 1663051)) (node (lf 2056381) (lf 7453223280784909303834) (lf 2056381) (lf 2056381))) (node (node (lf 1204243) (lf 9150485864056349065240) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 8043618185729653817398) (lf 12953460909) (lf 12953460909)) (node (lf 5839167561) (lf 9371972930014716657754) (lf 5839167561) (lf 5839167561)) (lf 3277083)) (node (node (lf 88520954929301) (lf 1116992771199516700) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288719541) (lf 7822320309438543102010) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321437) (lf 1130494776270176282) (lf 15101321437) (lf 15101321437)) (lf 3342681)) (node (node (lf 123158188531856) (lf 819749697295401004) (lf 123158188531856) (lf 123158188531856)) (node (lf 864796144299327662) (lf 9371900858127027437632) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 13503584176538181550126) (lf 1130534361910591562) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 123151744991243))) (node (node (node (lf 10268844169) (lf 8264916047727113371672) (lf 10268844169) (lf 10268844169)) (node (lf 24741897609229) (lf 7896107282434980642868) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 1117019159478976588) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445881521099197104318) (lf 8191264200311683235902) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1220629) (lf 954846691000483864) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 7822320307239519846454) (lf 12148170915) (lf 12148170915)) (node (lf 6510157849) (lf 1117019159479009382) (lf 6510157849) (lf 6510157849)) (lf 3326247)) (node (node (lf 50031738724379) (lf 1026926274868150300) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622809) (lf 8412670162993851039802) (lf 16711622809) (lf 16711622809)) (node (lf 7047258211) (lf 1130511269347491872) (lf 7047258211) (lf 7047258211)) (lf 3359079)) (node (node (lf 1351717) (lf 900814490588217388) (lf 1351717) (lf 1351717)) (node (lf 106115557105825) (lf 1026926275271098432) (lf 106115557105825) (lf 106115557105825)) (node (lf 2023635) (lf 855785093397463048) (lf 2023635) (lf 2023635)) (lf 1026919677798285323)))) (node (node (node (node (lf 286727) (lf 105560230330379) (lf 286727) (lf 286727)) (node (lf 56628540137507) (lf 9371927868729675431980) (lf 56628540137507) (lf 56628540137507)) (node (lf 46734412161093) (lf 9371900862525073948744) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523800631) (lf 828752500785184780) (lf 8523800631) (lf 8523800631))) (node (node (lf 253969) (lf 819738702179123224) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 954862084163272756) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 9150611997831264501844) (lf 14295916739) (lf 14295916739)) (lf 3449251)) (node (node (lf 954862087250813074) (lf 9371981900930087698456) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9002857884217955877012) (lf 8265105215404137693238) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101305051) (lf 1130488178260787212) (lf 15101305051) (lf 15101305051)) (lf 3473719)) (node (node (lf 1279039888305586188) (lf 116555346771996) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685107373) (lf 9371981919621785370682) (lf 12685107373) (lf 12685107373)) (node (lf 16577847527) (lf 1130500274902138922) (lf 16577847527) (lf 16577847527)) (lf 3424633))) (node (node (node (lf 2483101701) (lf 1144034160575987723) (lf 2483101701) (lf 2483101701)) (node (lf 11879620745) (lf 8043600170231632674868) (lf 11879620745) (lf 11879620745)) (node (lf 15436677314) (lf 8486529204579442917448) (lf 15436677314) (lf 15436677314)) (node (lf 8121147497) (lf 882806691967041556) (lf 8121147497) (lf 8121147497))) (node (node (lf 3288473609) (lf 8265006119719660945432) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 9371954894725486215220) (lf 16040452263) (lf 16040452263)) (node (lf 9003002017000365523092) (lf 1026938369899003990) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326223)) (node (node (lf 117657945956498) (lf 1008905279020367900) (lf 117657945956498) (lf 117657945956498)) (node (lf 135802102669463) (lf 1144014369366818870) (lf 135802102669463) (lf 135802102669463)) (node (lf 105785658223678075989245982) (lf 1130491477466808342) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3440961)) (node (node (lf 53330676293657) (lf 136347495776284) (lf 53330676293657) (lf 53330676293657)) (node (lf 96114251527134608856825886) (lf 1026926274868248640) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 876645) (lf 138003608961118) (lf 876645) (lf 876645)) (lf 1026904284635267083))) (node (node (node (lf 13221798021) (lf 1026904284635299864) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 7379562419573154644020) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979639883) (lf 1008926169741606988) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007229) (lf 828755800259641370) (lf 2007229) (lf 2007229))) (node (node (lf 1812127763) (lf 981868287690899480) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 837769593363054646) (lf 12953460909) (lf 12953460909)) (node (lf 8120967255) (lf 9372063002007264231514) (lf 8120967255) (lf 8120967255)) (lf 3490077)) (node (node (lf 101715094462601) (lf 102259682131996) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526455) (lf 9150485882748046737466) (lf 12953526455) (lf 12953526455)) (node (lf 17248821409) (lf 1130507970409906202) (lf 17248821409) (lf 17248821409)) (lf 3473755)) (node (node (lf 2885984291) (lf 8043618180232095678508) (lf 2885984291) (lf 2885984291)) (node (lf 1144019321196298414) (lf 963875880487796800) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 140203773452463) (lf 5682227753418909384712) (lf 140203773452463) (lf 140203773452463)) (lf 810742494416699403))) (node (node (node (lf 106507) (lf 7084360455804573614104) (lf 106507) (lf 106507)) (node (lf 3288702989) (lf 8486403092794760036404) (lf 3288702989) (lf 3288702989)) (node (lf 7449731147) (lf 8265105231896812109908) (lf 7449731147) (lf 7449731147)) (lf 17249067233)) (node (node (lf 46731190542357) (lf 8265105198911463276568) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 900819988146356278) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 1130480481410842632) (lf 1794139) (lf 1794139)) (lf 3260715)) (node (node (lf 85232590957989897477251082) (lf 954873077803057180) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 32439015923739) (lf 9371900854828492554298) (lf 32439015923739) (lf 32439015923739)) (node (lf 6778560549) (lf 1130534359092019232) (lf 6778560549) (lf 6778560549)) (lf 3391851)) (node (node (lf 11611185315) (lf 1008900880974053420) (lf 11611185315) (lf 11611185315)) (node (lf 9445602264933595545760) (lf 1144019866924957760) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2056371) (lf 6051198665889813790732) (lf 2056371) (lf 2056371)) (lf 837769590141796363)))) (node (node (node (node (lf 548883) (lf 126450682920971) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 9371954890327439704108) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182403) (lf 8486466154184659615816) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114800375) (lf 5903633724897170210836) (lf 17114800375) (lf 17114800375))) (node (node (lf 385035) (lf 837753098675372056) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 8265105214304626065460) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 1117009263874359380) (lf 14430134419) (lf 14430134419)) (lf 3178761)) (node (node (lf 30238650343447) (lf 864785690750451740) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437260579116744491030) (lf 8265123229802647207990) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332690034767) (lf 1130496974353940492) (lf 53332690034767) (lf 53332690034767)) (lf 3440955)) (node (node (lf 6375612447) (lf 1026938369496236060) (lf 6375612447) (lf 6375612447)) (node (lf 864795044787683500) (lf 900825483691229248) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1108016365720846502) (lf 1130525563669954602) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539321))) (node (node (node (lf 2483200005) (lf 1144039658134208523) (lf 2483200005) (lf 2483200005)) (node (lf 101166882275492) (lf 9371765743541136310324) (lf 101166882275492) (lf 101166882275492)) (node (lf 1646665) (lf 1144024264971468872) (lf 1646665) (lf 1646665)) (node (lf 1153058410315284664) (lf 8781505944386189901844) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11879456909) (lf 9371810764144247308312) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 9371981916323250487348) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641470487) (lf 1117010363385987158) (lf 52232641470487) (lf 52232641470487)) (lf 3162391)) (node (node (lf 18143619768341) (lf 1144013269854748700) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505322647) (lf 7822284280641524072506) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202699612375) (lf 1130500273559961622) (lf 140202699612375) (lf 140202699612375)) (lf 3227973)) (node (node (lf 87046201075363972919787536) (lf 810742496027377708) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 140200686117051) (lf 1144019866924712000) (lf 140200686117051) (lf 140200686117051)) (node (lf 827437) (lf 1130514569895690302) (lf 827437) (lf 827437)) (lf 98959536390155))) (node (node (node (lf 1122313) (lf 1143997876691763224) (lf 1122313) (lf 1122313)) (node (lf 95669055742114) (lf 8265006135112823734324) (lf 95669055742114) (lf 95669055742114)) (node (lf 99740291233317385855918090) (lf 1035951066443415628) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438225983) (lf 7231979445490303877146) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013707411) (lf 83569997873176) (lf 12013707411) (lf 12013707411)) (node (lf 1450129) (lf 7822284278442500816950) (lf 1450129) (lf 1450129)) (node (lf 8120885273) (lf 9371972933313251541088) (lf 8120885273) (lf 8120885273)) (lf 3277089)) (node (node (lf 101715631349897) (lf 1026922976333217820) (lf 101715631349897) (lf 101715631349897)) (node (lf 136901614297241) (lf 1008908577555447866) (lf 136901614297241) (lf 136901614297241)) (node (lf 7181492323) (lf 137999044902938) (lf 7181492323) (lf 7181492323)) (lf 3211615)) (node (node (lf 11476967587) (lf 7822284272944942678060) (lf 11476967587) (lf 11476967587)) (node (lf 175926223028256) (lf 9150566950839874437184) (lf 175926223028256) (lf 175926223028256)) (node (lf 974931) (lf 828743704423596040) (lf 974931) (lf 974931)) (lf 1008900880973791243))) (node (node (node (lf 1155085) (lf 7896017195049270280216) (lf 1155085) (lf 1155085)) (node (lf 103915460059301) (lf 954862082686812212) (lf 103915460059301) (lf 103915460059301)) (node (lf 1646737) (lf 9371909876321398472788) (lf 1646737) (lf 1646737)) (lf 17249018049)) (node (node (lf 46732801187861) (lf 9371909843336049639448) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 1026920777310109750) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275482) (lf 1130493675550572552) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211569)) (node (node (lf 14631002258) (lf 1117002666804314140) (lf 14631002258) (lf 14631002258)) (node (lf 1414162721943142426) (lf 8265123232001670463546) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1099004218327990436) (lf 138001058660388) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3162479)) (node (node (lf 125905692565667) (lf 1116987273641558060) (lf 125905692565667) (lf 125905692565667)) (node (lf 5033730115) (lf 1008916274136842312) (lf 5033730115) (lf 5033730115)) (node (lf 9224480056518695862450) (lf 828743704692031500) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1144014369366392843)))) (node (node (node (node (lf 1335429) (lf 1008922871206674443) (lf 1335429) (lf 1335429)) (node (lf 15503646887) (lf 1035922479409578028) (lf 15503646887) (lf 15503646887)) (node (lf 125908377182341) (lf 8265123239698251857992) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114783975) (lf 7231817312605183361044) (lf 17114783975) (lf 17114783975))) (node (node (lf 81605370723245044590002182) (lf 837753100688637976) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 8412697181293080428596) (lf 11879702699) (lf 11879702699)) (node (lf 5704933397) (lf 8486484176279750525014) (lf 5704933397) (lf 5704933397)) (lf 3293449)) (node (node (lf 84023517546404981246148614) (lf 94565113888796) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512784544503480342) (lf 9371927874227233570870) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825364451415) (lf 1130525561656688652) (lf 69825364451415) (lf 69825364451415)) (lf 3162431)) (node (node (lf 4228112407) (lf 1144034160575987740) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244511) (lf 8265042170506912530496) (lf 35738356244511) (lf 35738356244511)) (node (lf 1621353597059760200) (lf 1130507971886301232) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3359103))) (node (node (node (lf 10000343173) (lf 774702701744455704) (lf 10000343173) (lf 10000343173)) (node (lf 101166882259080) (lf 7822257255745224917044) (lf 101166882259080) (lf 101166882259080)) (node (lf 7047028745) (lf 1026937269984591948) (lf 7047028745) (lf 7047028745)) (node (lf 2056411) (lf 693636812966674454) (lf 2056411) (lf 2056411))) (node (node (lf 1187977) (lf 8043681219631762702360) (lf 1187977) (lf 1187977)) (node (lf 11879702701) (lf 7084387493895012302902) (lf 11879702701) (lf 11879702701)) (node (lf 14967038103) (lf 1008926170412744794) (lf 14967038103) (lf 14967038103)) (lf 3293463)) (node (node (lf 1677910025) (lf 954863182198259740) (lf 1677910025) (lf 1677910025)) (node (lf 9076653869361651925142) (lf 864793390150582330) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139652943790294) (lf 1130525562327777302) (lf 139652943790294) (lf 139652943790294)) (lf 3391829)) (node (node (lf 123708011454609) (lf 6863008545114027376684) (lf 123708011454609) (lf 123708011454609)) (node (lf 105015911309487) (lf 8412670166292385923136) (lf 105015911309487) (lf 105015911309487)) (node (lf 69826438324303) (lf 1130514570298343492) (lf 69826438324303) (lf 69826438324303)) (lf 105557411463179))) (node (node (node (lf 9740205143286557491204) (lf 774702703892070424) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1417261) (lf 9150449850652492824628) (lf 1417261) (lf 1417261)) (node (lf 1786059) (lf 125351439925324) (lf 1786059) (lf 1786059)) (node (lf 140203773386943) (lf 101165808025632) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14161207443) (lf 8043735262827291246616) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 864791191127326774) (lf 3959857203) (lf 3959857203)) (node (lf 8120868937) (lf 1035953265735155812) (lf 8120868937) (lf 8120868937)) (lf 3211559)) (node (node (lf 828750302635278472) (lf 105558217064476) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622837) (lf 1144016568389828666) (lf 16711622837) (lf 16711622837)) (node (lf 15504007363) (lf 1130496975696117792) (lf 15504007363) (lf 15504007363)) (lf 3408225)) (node (node (lf 12013854883) (lf 9371810775139363586092) (lf 12013854883) (lf 12013854883)) (node (lf 106115691389089) (lf 1008911876761583680) (lf 106115691389089) (lf 106115691389089)) (node (lf 2056437) (lf 828744803935240200) (lf 2056437) (lf 2056437)) (lf 864790088797028363))) (node (node (node (lf 80999653353768227677749252) (lf 810731502924365848) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846773498580123812) (lf 1026919677798481972) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5839167571) (lf 9371927890719907987540) (lf 5839167571) (lf 5839167571)) (lf 3187075)) (node (node (lf 117108257235091) (lf 9371927857734559154200) (lf 117108257235091) (lf 117108257235091)) (node (lf 1387137825643986964) (lf 7896161326730020814902) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610379350171) (lf 138001058430984) (lf 122610379350171) (lf 122610379350171)) (lf 3375413)) (node (node (lf 18143888236565) (lf 123151745384476) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 9371927876426256826426) (lf 105015911276699) (lf 105015911276699)) (node (lf 57731273482279) (lf 1130534359360454692) (lf 57731273482279) (lf 57731273482279)) (lf 3342703)) (node (node (lf 12148056197) (lf 8043744281021662281772) (lf 12148056197) (lf 12148056197)) (node (lf 14161584323) (lf 1144024264971223112) (lf 14161584323) (lf 14161584323)) (node (lf 2007221) (lf 8191020978444014092300) (lf 2007221) (lf 2007221)) (lf 1026922976333217803))))) (node (node (node (node (node (lf 90117) (lf 954868679756480523) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 8412697176895033917484) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161633475) (lf 8486457146985404858440) (lf 14161633475) (lf 14161633475)) (node (lf 8121147447) (lf 7453178237092054122508) (lf 8121147447) (lf 8121147447))) (node (node (lf 94567664820356) (lf 819738700165857304) (lf 94567664820356) (lf 94567664820356)) (node (lf 1433647) (lf 8043735278220454035508) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 9371954912317672259668) (lf 6107586627) (lf 6107586627)) (lf 3260675)) (node (node (lf 117110136283269) (lf 9371954879332323426328) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759972) (lf 9150539923744552026166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956933029609626) (lf 1130534357481406472) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359031)) (node (node (lf 1279039888305635348) (lf 981901273039798300) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9224227823600260169882) (lf 1026922976736215098) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911075) (lf 1130514568285077542) (lf 16040911075) (lf 16040911075)) (lf 3252619))) (node (node (node (lf 106663500726404) (lf 1008926169741606919) (lf 106663500726404) (lf 106663500726404)) (node (lf 12416589991) (lf 7379517383576880857140) (lf 12416589991) (lf 12416589991)) (node (lf 15503909065) (lf 1008916274808094792) (lf 15503909065) (lf 15503909065)) (node (lf 16577650871) (lf 828755799856988180) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214731789) (lf 7822284261949826400280) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 8486511179185817124916) (lf 12819226795) (lf 12819226795)) (node (lf 1098999269653364932) (lf 9150593984532266614870) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3244303)) (node (node (lf 118209782161559) (lf 98961147199516) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091735) (lf 1026920777712959542) (lf 105015777091735) (lf 105015777091735)) (node (lf 105785658228184424664186910) (lf 1130525562193559572) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3350935)) (node (node (lf 53328528777241) (lf 1144037459110920220) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576148527) (lf 954868679756578880) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181262891) (lf 1130534360165761072) (lf 7181262891) (lf 7181262891)) (lf 3539327))) (node (node (node (lf 13221601413) (lf 954846689523630104) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 837768493851426868) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50033081294923) (lf 1035945568885194828) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105589) (lf 6272640667264605274138) (lf 2105589) (lf 2105589))) (node (node (lf 1543675923) (lf 9371846792941266337816) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 8264979114614571089974) (lf 11879686289) (lf 11879686289)) (node (lf 8120885333) (lf 9371981937213971415130) (lf 8120885333) (lf 8120885333)) (lf 3375389)) (node (node (lf 101715094462613) (lf 1144014369366392860) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639157) (lf 8265042167208377647162) (lf 12416639157) (lf 12416639157)) (node (lf 15101321377) (lf 1130496975293464602) (lf 15101321377) (lf 15101321377)) (lf 3359067)) (node (node (lf 1008911880453030032) (lf 9371765739143089799212) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1144019871287689398) (lf 8043744292016778559552) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 17114718439) (lf 138003608305758) (lf 17114718439) (lf 17114718439)) (lf 125351036682251))) (node (node (node (lf 13490069641) (lf 8412490000317058220056) (lf 13490069641) (lf 13490069641)) (node (lf 3020251173) (lf 8043681235024925491252) (lf 3020251173) (lf 3020251173)) (node (lf 5167996941) (lf 136347495776332) (lf 5167996941) (lf 5167996941)) (lf 9408965512754617893054)) (node (node (lf 29139004465171) (lf 9150539907251877609496) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170899) (lf 7896107283534492270646) (lf 12148170899) (lf 12148170899)) (node (lf 8120967193) (lf 1144040757645885542) (lf 8120967193) (lf 8120967193)) (lf 3162411)) (node (node (lf 50031738740763) (lf 105560230330396) (lf 50031738740763) (lf 50031738740763)) (node (lf 9150449853405433594008) (lf 8486457139288823463994) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 6778806309) (lf 1130514567882424352) (lf 6778806309) (lf 6778806309)) (lf 3457383)) (node (node (lf 29140078338053) (lf 9371846803936382615596) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115288670369) (lf 9150611986836148224064) (lf 106115288670369) (lf 106115288670369)) (node (lf 2023603) (lf 5534689831825006821388) (lf 2023603) (lf 2023603)) (lf 1116991671687872519)))) (node (node (node (node (lf 155659) (lf 1144019866924613643) (lf 155659) (lf 155659)) (node (lf 10846928735012479320070) (lf 8412724198492798189612) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681079912863791333380) (lf 8043744296414825070664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798679) (lf 765688909446594572) (lf 7986798679) (lf 7986798679))) (node (node (lf 385041) (lf 9371765728147973521432) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 9150539922645040398388) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 9371972926716181774420) (lf 14295916691) (lf 14295916691)) (lf 3514795)) (node (node (lf 954862087049461892) (lf 1143997876692402200) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424645268) (lf 8412679167994082541622) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832853205) (lf 1130491476795719692) (lf 14832853205) (lf 14832853205)) (lf 3522871)) (node (node (lf 2214846491) (lf 1117009263874179100) (lf 2214846491) (lf 2214846491)) (node (lf 12953559221) (lf 1116994970223198266) (lf 12953559221) (lf 12953559221)) (node (lf 135805726941351) (lf 138001058709546) (lf 135805726941351) (lf 135805726941351)) (lf 3449251))) (node (node (node (lf 4630585349) (lf 123152416636939) (lf 4630585349) (lf 4630585349)) (node (lf 12416491657) (lf 8264961099116549947444) (lf 12416491657) (lf 12416491657)) (node (lf 126458200129730) (lf 1026930673317609544) (lf 126458200129730) (lf 126458200129730)) (node (lf 206716307161192) (lf 909828289731313684) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3288604689) (lf 8412580072309605793816) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 1026919678201331764) (lf 16040583343) (lf 16040583343)) (node (lf 1098999269653250196) (lf 9371972927815693402198) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3178773)) (node (node (lf 117659959230615) (lf 1026919677798285340) (lf 117659959230615) (lf 117659959230615)) (node (lf 105015642841239) (lf 9372062982216054931510) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195735) (lf 1130493676490096662) (lf 123710025195735) (lf 123710025195735)) (lf 3506497)) (node (node (lf 87045020344130017658339344) (lf 139646433312796) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 96114251522628260181950494) (lf 1035933474257207360) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 876621) (lf 16845832296) (lf 876621) (lf 876621)) (lf 83569997447179))) (node (node (node (lf 73735) (lf 1035911484024258584) (lf 73735) (lf 73735)) (node (lf 102816082665643) (lf 864790089602433076) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979607107) (lf 1026940568519524428) (lf 58829979607107) (lf 58829979607107)) (node (lf 1810621) (lf 828759098794573850) (lf 1810621) (lf 1810621))) (node (node (lf 5570224147) (lf 1008889885857775640) (lf 5570224147) (lf 5570224147)) (node (lf 11879686289) (lf 9150422830154240180278) (lf 11879686289) (lf 11879686289)) (node (lf 6510272537) (lf 8486529217773582450784) (lf 6510272537) (lf 6510272537)) (lf 3522845)) (node (node (lf 88520954912905) (lf 954865381221548060) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288719513) (lf 9371846811632964010042) (lf 106115288719513) (lf 106115288719513)) (node (lf 1153045214564941984) (lf 1130511268944838682) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490139)) (node (node (lf 2886000675) (lf 837764095804915756) (lf 2886000675) (lf 2886000675)) (node (lf 1581121) (lf 8265123235300205346880) (lf 1581121) (lf 1581121)) (node (lf 139654017630382) (lf 5903588682303826657288) (lf 139654017630382) (lf 139654017630382)) (lf 819749693805658123))) (node (node (node (lf 221195) (lf 7379508360984463310872) (lf 221195) (lf 221195)) (node (lf 3020201997) (lf 900818888634728500) (lf 3020201997) (lf 3020201997)) (node (lf 7449862223) (lf 8412679184486756958292) (lf 7449862223) (lf 7449862223)) (lf 17249067201)) (node (node (lf 46732801155093) (lf 8412679151501408124952) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824099) (lf 9150485880549023481910) (lf 12550824099) (lf 12550824099)) (node (lf 52232909905947) (lf 1130485978969063432) (lf 52232909905947) (lf 52232909905947)) (lf 3309867)) (node (node (lf 85232590957989897410068490) (lf 963880277192015900) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629418) (lf 8043744288718243676218) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 125909316706469) (lf 1130494776941264932) (lf 125909316706469) (lf 125909316706469)) (lf 3441003)) (node (node (lf 12148056227) (lf 1026915279751970860) (lf 12148056227) (lf 12148056227)) (node (lf 9445602264933595480224) (lf 9372062987713613070400) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1859795) (lf 6124985642184786214924) (lf 1859795) (lf 1859795)) (lf 864791188308672523)))) (node (node (node (node (lf 548899) (lf 7114162187) (lf 548899) (lf 548899)) (node (lf 12282290339) (lf 1026915280154820652) (lf 12282290339) (lf 12282290339)) (node (lf 125908377215173) (lf 963880278534307912) (lf 125908377215173) (lf 125908377215173)) (node (lf 16712130791) (lf 828744804740546580) (lf 16712130791) (lf 16712130791))) (node (node (lf 385055) (lf 7822257240352062128152) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 8412679166894570913844) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 1144030862041235540) (lf 14698569923) (lf 14698569923)) (lf 3211529)) (node (node (lf 47832447000599) (lf 94563100622876) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503578662) (lf 8412697182392592056374) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701915) (lf 1130500272888872972) (lf 69825498701915) (lf 69825498701915)) (lf 3473723)) (node (node (lf 2080595991) (lf 117654858416156) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 7822320312737077985344) (lf 1564735) (lf 1564735)) (node (lf 66527500755045) (lf 138000118644778) (lf 66527500755045) (lf 66527500755045)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 126450951569419) (lf 4630683653) (lf 4630683653)) (node (lf 96768164659336) (lf 7084387492795500675124) (lf 96768164659336) (lf 96768164659336)) (node (lf 7047028805) (lf 9372062992111659581512) (lf 7047028805) (lf 7047028805)) (node (lf 136905708437688) (lf 6272586621870053474326) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1187981) (lf 900803493458673688) (lf 1187981) (lf 1187981)) (node (lf 1369121227842879504) (lf 1116991671688314932) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14967038163) (lf 1144031961552863318) (lf 14967038163) (lf 14967038163)) (lf 3211543)) (node (node (lf 1677910037) (lf 837769590141796380) (lf 1677910037) (lf 1677910037)) (node (lf 135801968320663) (lf 8043645209526441345082) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160269373654) (lf 138001058545686) (lf 123160269373654) (lf 123160269373654)) (lf 3195211)) (node (node (lf 106113677861009) (lf 7822230229749414133804) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691372719) (lf 7896161332227578953792) (lf 106115691372719) (lf 106115691372719)) (node (lf 630829) (lf 1130525565012131902) (lf 630829) (lf 630829)) (lf 100059182235655))) (node (node (node (lf 9739988966106397196292) (lf 6641602569237720039448) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102266259734699) (lf 8412580087702768582708) (lf 102266259734699) (lf 102266259734699)) (node (lf 99740291233317385788735498) (lf 123152416637004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1720444884563640414) (lf 7453340374375221149722) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14161191059) (lf 1116976278525280280) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 8043645207327418089526) (lf 12953460881) (lf 12953460881)) (node (lf 6510256201) (lf 9371981940512506298464) (lf 6510256201) (lf 6510256201)) (lf 3195173)) (node (node (lf 720660063086346376) (lf 1116994970222805020) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953526453) (lf 1026922976333365306) (lf 12953526453) (lf 12953526453)) (node (lf 15504023779) (lf 1130534358689366042) (lf 15504023779) (lf 15504023779)) (lf 3277151)) (node (node (lf 12013838499) (lf 8412580083304722071596) (lf 12013838499) (lf 12013838499)) (node (lf 1441187619047604256) (lf 9371927879724791709760) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 974899) (lf 7010429355525432049672) (lf 974899) (lf 974899)) (lf 1026915279751708679))) (node (node (node (lf 24740152582149) (lf 8043591147639215128600) (lf 24740152582149) (lf 24740152582149)) (node (lf 95119232770189) (lf 963869282075770932) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843345) (lf 8265123246295321624660) (lf 1843345) (lf 1843345)) (lf 2105569)) (node (node (lf 46732801122309) (lf 8265123213309972791320) (lf 46732801122309) (lf 46732801122309)) (node (lf 29140480991253) (lf 100062672289846) (lf 29140480991253) (lf 29140480991253)) (node (lf 1558297154224209946) (lf 1130494775062216712) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244337)) (node (node (lf 14631256219) (lf 1144024264971190300) (lf 14631256219) (lf 14631256219)) (node (lf 105016045559979) (lf 8412697184591615311930) (lf 105016045559979) (lf 105016045559979)) (node (lf 134155788124324) (lf 1130507971080994852) (lf 134155788124324) (lf 134155788124324)) (lf 3244399)) (node (node (lf 12148121765) (lf 1144008871808434220) (lf 12148121765) (lf 12148121765)) (node (lf 6644392003) (lf 1026930672914759752) (lf 6644392003) (lf 6644392003)) (node (lf 2040053) (lf 7010429357724455305228) (lf 2040053) (lf 2040053)) (lf 864793387331960843)))) (node (node (node (node (lf 1597573) (lf 116555346771979) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 1116987273641803820) (lf 127005875364007) (lf 127005875364007)) (node (lf 954873085387358340) (lf 981894677043822664) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 17114783959) (lf 7453178241490100633620) (lf 17114783959) (lf 17114783959))) (node (node (lf 1433745) (lf 9150422813661565763608) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 981883681927544884) (lf 11879702695) (lf 11879702695)) (node (lf 5704818709) (lf 9371927891819419615318) (lf 5704818709) (lf 5704818709)) (lf 3178765)) (node (node (lf 84023517546408279848181766) (lf 819754091852234780) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015777091763) (lf 8412724203990356328502) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825364451407) (lf 1130534357749841932) (lf 69825364451407) (lf 69825364451407)) (lf 3211583)) (node (node (lf 6375596055) (lf 1026943867054456860) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956091) (lf 8412616123096857378880) (lf 69823350956091) (lf 69823350956091)) (node (lf 7449960547) (lf 1130511270421233712) (lf 7449960547) (lf 7449960547)) (lf 3383707))) (node (node (node (lf 11074084997) (lf 810731499300290584) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 8043618184630142189620) (lf 1400875) (lf 1400875)) (node (lf 1646789) (lf 116555346772044) (lf 1646789) (lf 1646789)) (node (lf 2056379) (lf 6272613645666841002010) (lf 2056379) (lf 2056379))) (node (node (lf 11879587985) (lf 8265042148516679974936) (lf 11879587985) (lf 11879587985)) (node (lf 12953460911) (lf 7379535399074901999670) (lf 12953460911) (lf 12953460911)) (node (lf 16577650839) (lf 9150593986731289870426) (lf 16577650839) (lf 16577650839)) (lf 3326231)) (node (node (lf 2214797333) (lf 981884780365135900) (lf 2214797333) (lf 2214797333)) (node (lf 9076626847213796245654) (lf 9150449853951027707962) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 1130534358420930582) (lf 1843297) (lf 1843297)) (lf 3424597)) (node (node (lf 105563922038928) (lf 7084369473998944649260) (lf 105563922038928) (lf 105563922038928)) (node (lf 140200551866551) (lf 8486457142587358347328) (lf 140200551866551) (lf 140200551866551)) (node (lf 69826438291535) (lf 1130525565414785092) (lf 69826438291535) (lf 69826438291535)) (lf 116553869918219))) (node (node (node (lf 9740205143287027277830) (lf 7822194189957278826520) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055131685) (lf 9371810779537410097204) (lf 26941055131685) (lf 26941055131685)) (node (lf 14631395522) (lf 1117018059967332428) (lf 14631395522) (lf 14631395522)) (node (lf 9445881521099734106334) (lf 101166076461092) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12013756563) (lf 8265096191712208519192) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 9150449851752004452406) (lf 3959873587) (lf 3959873587)) (node (lf 5704851481) (lf 9371981942711529554020) (lf 5704851481) (lf 5704851481)) (lf 3227943)) (node (node (lf 828750302635262088) (lf 954868679756480540) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 136901614280857) (lf 7896161328929044070458) (lf 136901614280857) (lf 136901614280857)) (node (lf 15504007331) (lf 1130500274231050272) (lf 15504007331) (lf 15504007331)) (lf 3490145)) (node (node (lf 15235080355) (lf 900814488574951468) (lf 15235080355) (lf 15235080355)) (node (lf 141300197744825) (lf 9150593972437638709312) (lf 141300197744825) (lf 141300197744825)) (node (lf 2007219) (lf 5903651732698609958920) (lf 2007219) (lf 2007219)) (lf 900818886352863243))) (node (node (node (lf 81000834017446539126980612) (lf 9150395792063801491480) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 98963160662068) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 8412724220483030745172) (lf 6107603027) (lf 6107603027)) (lf 3195139)) (node (node (lf 117110136283283) (lf 8412724187497681911832) (lf 117110136283283) (lf 117110136283283)) (node (lf 169328347742228) (lf 8043735279319965663286) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245066907) (lf 1130507969201946632) (lf 122610245066907) (lf 122610245066907)) (lf 3391797)) (node (node (lf 18143888236557) (lf 125351037075484) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 8412724206189379584058) (lf 105015911211163) (lf 105015911211163)) (node (lf 61029942616103) (lf 1130496976098770982) (lf 61029942616103) (lf 61029942616103)) (lf 3482023)) (node (node (lf 15369412773) (lf 8265105209906579554348) (lf 15369412773) (lf 15369412773)) (node (lf 15235326147) (lf 7896161336625625464904) (lf 15235326147) (lf 15235326147)) (node (lf 2023543) (lf 666609717644263436) (lf 2023543) (lf 2023543)) (lf 102261695397895))))) (node (node (node (node (node (lf 155653) (lf 981890277923356683) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 981879283881033772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15235375299) (lf 954873079279550536) (lf 15235375299) (lf 15235375299)) (node (lf 8523800679) (lf 828750301761896460) (lf 8523800679) (lf 8523800679))) (node (node (lf 11543904397) (lf 7822239225953552613400) (lf 11543904397) (lf 11543904397)) (node (lf 3288719403) (lf 8265096207105371308084) (lf 3288719403) (lf 3288719403)) (node (lf 14430150867) (lf 8486529211176512684116) (lf 14430150867) (lf 14430150867)) (lf 3285391)) (node (node (lf 810731505810817156) (lf 1026904285038542872) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 9371900852629469298742) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224362949183415074970) (lf 1103463281961631756) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3408183)) (node (node (lf 1279039888305635340) (lf 1008922871206674460) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953559227) (lf 9150611983537613340730) (lf 12953559227) (lf 12953559227)) (node (lf 131407143526567) (lf 1130525563401519142) (lf 131407143526567) (lf 131407143526567)) (lf 3375481))) (node (node (node (lf 1089541) (lf 1026940568519524363) (lf 1089541) (lf 1089541)) (node (lf 12416508041) (lf 819754093328646196) (lf 12416508041) (lf 12416508041)) (node (lf 15503909059) (lf 9150593976835685220424) (lf 15503909059) (lf 15503909059)) (node (lf 9372063017957162926262) (lf 7010528441314304147476) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 3288473613) (lf 7896071238244798824472) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 1008905279691817012) (lf 16040452267) (lf 16040452267)) (node (lf 1098999269653364884) (lf 9371954913417183887446) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3260687)) (node (node (lf 118209782145171) (lf 954862082686615580) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 9371972910223507357750) (lf 101717107859607) (lf 101717107859607)) (node (lf 105785658228184424664121374) (lf 1130534358286712852) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3375425)) (node (node (lf 35736342732817) (lf 125351439925276) (lf 35736342732817) (lf 35736342732817)) (node (lf 69823216705591) (lf 963875879145537600) (lf 69823216705591) (lf 69823216705591)) (node (lf 61030076604459) (lf 138001461477438) (lf 61030076604459) (lf 61030076604459)) (lf 83564762955787))) (node (node (node (lf 11074183301) (lf 981868287690506264) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 9150422829054728552500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50032947060803) (lf 117654858416204) (lf 50032947060803) (lf 50032947060803)) (node (lf 2105565) (lf 7453232287984164061210) (lf 2105565) (lf 2105565))) (node (node (lf 1812111379) (lf 954846689524023320) (lf 1812111379) (lf 1812111379)) (node (lf 1450157) (lf 8412553067204515938358) (lf 1450157) (lf 1450157)) (node (lf 5839167513) (lf 1117012562409242714) (lf 5839167513) (lf 5839167513)) (lf 3391773)) (node (node (lf 88520954929289) (lf 864793387331960860) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107974297) (lf 8412616119798322495546) (lf 101717107974297) (lf 101717107974297)) (node (lf 141302345490593) (lf 1130500273828397082) (lf 141302345490593) (lf 141302345490593)) (lf 3391835)) (node (node (lf 1335331) (lf 7084387488397454164012) (lf 1335331) (lf 1335331)) (node (lf 1144019871287689390) (lf 8265105220901695832128) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 16040911023) (lf 1130534363252768862) (lf 16040911023) (lf 16040911023)) (lf 7113768971))) (node (node (node (lf 13490135177) (lf 9150359763266782461976) (lf 13490135177) (lf 13490135177)) (node (lf 26941055082509) (lf 8265042163909842763828) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167947789) (lf 139646433312844) (lf 5167947789) (lf 5167947789)) (lf 17249067257)) (node (node (lf 46732801122323) (lf 9371900836136794882072) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550856883) (lf 8043681236124437119030) (lf 12550856883) (lf 12550856883)) (node (lf 8120770585) (lf 9372063008604333998182) (lf 8120770585) (lf 8120770585)) (lf 3195179)) (node (node (lf 50031738707987) (lf 1116998268757737500) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 954865382698156090) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 1130525562998865952) (lf 7047258149) (lf 7047258149)) (lf 3309929)) (node (node (lf 55528894341157) (lf 954857684640301100) (lf 55528894341157) (lf 55528894341157)) (node (lf 7121298999747529801888) (lf 9371972915721065496640) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2056419) (lf 5682263784414951669772) (lf 2056419) (lf 2056419)) (lf 1144013269854748683)))) (node (node (node (node (lf 286731) (lf 123151745384459) (lf 286731) (lf 286731)) (node (lf 10847144907794593103878) (lf 1008900881645305900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111478853827) (lf 8265105225299742343240) (lf 117111478853827) (lf 117111478853827)) (node (lf 7986798647) (lf 8191210129628363997196) (lf 7986798647) (lf 7986798647))) (node (node (lf 647185) (lf 7084387477402337886232) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 9371900851529957670964) (lf 3154468903) (lf 3154468903)) (node (lf 14698602707) (lf 1035944469642133588) (lf 14698602707) (lf 14698602707)) (lf 3547567)) (node (node (lf 954862087250813060) (lf 810742494416699420) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1499191) (lf 963870382929657910) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 1130493675819008012) (lf 15101305045) (lf 15101305045)) (lf 3359035)) (node (node (lf 2214846487) (lf 1144030862041055260) (lf 2214846487) (lf 2214846487)) (node (lf 12953559213) (lf 1144016568390074426) (lf 12953559213) (lf 12953559213)) (node (lf 16040911015) (lf 1130507971483648042) (lf 16040911015) (lf 16040911015)) (lf 3473785))) (node (node (node (lf 2483134469) (lf 1144037459110920203) (lf 2483134469) (lf 2483134469)) (node (lf 12416589961) (lf 819754095341912116) (lf 12416589961) (lf 12416589961)) (node (lf 15436792008) (lf 9150611991234194735176) (lf 15436792008) (lf 15436792008)) (node (lf 140754200477940) (lf 101165002719252) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 9731940489) (lf 864774698452910104) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 9371972909123995729972) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1035945569153761366) (lf 1761367) (lf 1761367)) (lf 3195157)) (node (node (lf 117659959222418) (lf 98963160465436) (lf 117659959222418) (lf 117659959222418)) (node (lf 105015642742935) (lf 7379562422871689527354) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202833862875) (lf 1130494776001740822) (lf 140202833862875) (lf 140202833862875)) (lf 3522881)) (node (node (lf 87046200935750735069642768) (lf 1144050653250650140) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691405495) (lf 105560230428736) (lf 106115691405495) (lf 106115691405495)) (node (lf 876589) (lf 138004682702958) (lf 876589) (lf 876589)) (lf 1143997876691730443))) (node (node (node (lf 188423) (lf 83569997479960) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 7822284277342989189172) (lf 102815948431523) (lf 102815948431523)) (node (lf 99739700883462732043010058) (lf 119853881704524) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1153058959936684220) (lf 855785094605422618) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10134659219) (lf 1026904284635693080) (lf 10134659219) (lf 10134659219)) (node (lf 12953460881) (lf 9371783759039157452854) (lf 12953460881) (lf 12953460881)) (node (lf 8120885321) (lf 1026943867457142880) (lf 8120885321) (lf 8120885321)) (lf 3178785)) (node (node (lf 101715631349909) (lf 981886979388424220) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416639129) (lf 954865381221695546) (lf 12416639129) (lf 12416639129)) (node (lf 1859683) (lf 1130514567479771162) (lf 1859683) (lf 1859683)) (lf 3539291)) (node (node (lf 6644097059) (lf 9371783753541599313964) (lf 6644097059) (lf 6644097059)) (node (lf 35738356162593) (lf 8412697187890150195264) (lf 35738356162593) (lf 35738356162593)) (node (lf 1958065) (lf 5682263782215928414216) (lf 1958065) (lf 1958065)) (lf 837764092583575559))) (node (node (node (lf 352267) (lf 810731500911099928) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 9150485879449511854132) (lf 97318390292645) (lf 97318390292645)) (node (lf 1843401) (lf 963886875604074580) (lf 1843401) (lf 1843401)) (lf 2105593)) (node (node (lf 29139004465157) (lf 963853890255241240) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550824083) (lf 954863182198439990) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 1130488177992351752) (lf 52232909840411) (lf 52232909840411)) (lf 3326251)) (node (node (lf 120409073868947) (lf 1008916274136809500) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629402) (lf 8412679170193105797178) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 134155788370116) (lf 1130496975964553252) (lf 134155788370116) (lf 134155788370116)) (lf 3457387)) (node (node (lf 15369281699) (lf 1035922479140929580) (lf 15369281699) (lf 15369281699)) (node (lf 9445602264933327044768) (lf 954873077803089992) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1859763) (lf 6272559594774731063308) (lf 1859763) (lf 1859763)) (lf 1008906378532012043)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495530507) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282355879) (lf 9150611975841031946284) (lf 12282355879) (lf 12282355879)) (node (lf 117111478853765) (lf 9150548940839411433544) (lf 117111478853765) (lf 117111478853765)) (node (lf 16712130775) (lf 828747003763834900) (lf 16712130775) (lf 16712130775))) (node (node (lf 647199) (lf 8043618169236979400728) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 963869283418030132) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 9372062998708729348180) (lf 14698569875) (lf 14698569875)) (lf 3227913)) (node (node (lf 84022336846697872777953286) (lf 954857684640038940) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578646) (lf 981884781439172662) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701911) (lf 1130507969470382092) (lf 69825498701911) (lf 69825498701911)) (lf 3506491)) (node (node (lf 4228112411) (lf 1008926169741606940) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244535) (lf 7896107289032050409536) (lf 35738356244535) (lf 35738356244535)) (node (lf 66527500755017) (lf 1130534359763107882) (lf 66527500755017) (lf 66527500755017)) (lf 3219847))) (node (node (node (lf 4630814725) (lf 136347495776267) (lf 4630814725) (lf 4630814725)) (node (lf 101166211170440) (lf 7379535397975390371892) (lf 101166211170440) (lf 101166211170440)) (node (lf 4899512329) (lf 963886874261880908) (lf 4899512329) (lf 4899512329)) (node (lf 140754200461496) (lf 828747003898052630) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10805715081) (lf 7822320290746845429784) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 1144013269855191092) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134423) (lf 8412724223781565628506) (lf 14430134423) (lf 14430134423)) (lf 3227927)) (node (node (lf 18143619768329) (lf 900819985864507420) (lf 18143619768329) (lf 18143619768329)) (node (lf 7010591510958326464662) (lf 8265006138411358617658) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139653010940122) (lf 1130507970141470742) (lf 139653010940122) (lf 139653010940122)) (lf 3244363)) (node (node (lf 123705863905425) (lf 8412526040109193527340) (lf 123705863905425) (lf 123705863905425)) (node (lf 140200686117047) (lf 8043735284817523802176) (lf 140200686117047) (lf 140200686117047)) (node (lf 1957999) (lf 138001460822078) (lf 1957999) (lf 1957999)) (lf 100059182235659))) (node (node (node (lf 79791760533807327459983364) (lf 6862963498122637312024) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102266125508770) (lf 8486367063997741006900) (lf 102266125508770) (lf 102266125508770)) (node (lf 14631395522) (lf 1144037459110920268) (lf 14631395522) (lf 14631395522)) (node (lf 1720444884563640382) (lf 828752502127362080) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10403111059) (lf 1143997876692156440) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 8265006136212335362102) (lf 1466419) (lf 1466419)) (node (lf 8120967253) (lf 1144037459111002208) (lf 8120967253) (lf 8120967253)) (lf 3227941)) (node (node (lf 828750302635278484) (lf 1144016568389681180) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115288703129) (lf 102261695545402) (lf 106115288703129) (lf 106115288703129)) (node (lf 15369789635) (lf 1130493677161185312) (lf 15369789635) (lf 15369789635)) (lf 3318163)) (node (node (lf 15235063971) (lf 864785693569187884) (lf 15235063971) (lf 15235063971)) (node (lf 175926222913568) (lf 8412724209487914467392) (lf 175926222913568) (lf 175926222913568)) (node (lf 679987) (lf 7453151213295266594824) (lf 679987) (lf 679987)) (lf 1144008871808172043))) (node (node (node (lf 24740957921293) (lf 8264952076524132401176) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460059277) (lf 981883680853688372) (lf 103915460059277) (lf 103915460059277)) (node (lf 15034024080) (lf 8412697198885266473044) (lf 15034024080) (lf 15034024080)) (lf 2105537)) (node (node (lf 83418980732527781374738436) (lf 8412697165899917639704) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 169328347856932) (lf 1116992771199696950) (lf 169328347856932) (lf 169328347856932)) (node (lf 1558295504352788506) (lf 1130496974085505032) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260721)) (node (node (lf 119859250946194) (lf 116553870311452) (lf 119859250946194) (lf 119859250946194)) (node (lf 103916399648923) (lf 981886980462428218) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892455) (lf 1130514568150859812) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 11611185285) (lf 7896161321232462676012) (lf 11611185285) (lf 11611185285)) (node (lf 1614019) (lf 1035937872303718472) (lf 1614019) (lf 1614019)) (node (lf 2007269) (lf 7231790286609372577804) (lf 2007269) (lf 2007269)) (lf 102259682131979)))) (node (node (node (node (lf 1335443) (lf 1144030862041055243) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652258) (lf 1144008871808679980) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026930679425286276) (lf 9371927884122838220872) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17114783927) (lf 828750302298767380) (lf 17114783927) (lf 17114783927))) (node (node (lf 1425552) (lf 9371783742546483036184) (lf 1425552) (lf 1425552)) (node (lf 12819243183) (lf 9150566944242804670516) (lf 12819243183) (lf 12819243183)) (node (lf 1531270608053633044) (lf 8412724221582542372950) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244301)) (node (node (lf 84023517546408279781031942) (lf 837768490630152220) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 1008906379203444790) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451359) (lf 1130488178797658132) (lf 69825364451359) (lf 69825364451359)) (lf 3244351)) (node (node (lf 6375858207) (lf 1035951066443415580) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956087) (lf 900825485704495168) (lf 69823350956087) (lf 69823350956087)) (node (lf 7449960523) (lf 1130514568956166192) (lf 7449960523) (lf 7449960523)) (lf 3408255))) (node (node (node (lf 13221568645) (lf 837753097467166744) (lf 13221568645) (lf 13221568645)) (node (lf 32438747504683) (lf 8264979113515059462196) (lf 32438747504683) (lf 32438747504683)) (node (lf 1646729) (lf 1144030862041055308) (lf 1646729) (lf 1646729)) (node (lf 2105595) (lf 828750302701420570) (lf 2105595) (lf 2105595))) (node (node (lf 1319057) (lf 8412616101106624823320) (lf 1319057) (lf 1319057)) (node (lf 1450159) (lf 837769591349788726) (lf 1450159) (lf 1450159)) (node (lf 1108007568553951382) (lf 1026940568922259546) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195163)) (node (node (lf 1677893641) (lf 1008906378532012060) (lf 1677893641) (lf 1677893641)) (node (lf 9076653869361651826838) (lf 9371810782835944980538) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338081) (lf 1130491477735243802) (lf 6510338081) (lf 6510338081)) (lf 3490133)) (node (node (lf 123156108083344) (lf 819749695282135084) (lf 123156108083344) (lf 123156108083344)) (node (lf 140200551866543) (lf 954868681233039424) (lf 140200551866543) (lf 140200551866543)) (node (lf 69826438291503) (lf 1130525565817438282) (lf 69826438291503) (lf 69826438291503)) (lf 117653515763723))) (node (node (node (lf 9731907717) (lf 7895981166252251250712) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131661) (lf 900818886621462580) (lf 26941055131661) (lf 26941055131661)) (node (lf 14631395522) (lf 1144039658134208588) (lf 14631395522) (lf 14631395522)) (node (lf 9445881521099734106302) (lf 909820590197129258) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14161240211) (lf 8412670144302153367576) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 9371810780636921724982) (lf 12282405043) (lf 12282405043)) (node (lf 8120868889) (lf 1117018059967381604) (lf 8120868889) (lf 8120868889)) (lf 3260711)) (node (node (lf 1269787) (lf 981890277923356700) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 8043735281518988918842) (lf 12953526425) (lf 12953526425)) (node (lf 1035953273856082082) (lf 138001058627616) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3514795)) (node (node (lf 12013887651) (lf 7896107278036934131756) (lf 12013887651) (lf 12013887651)) (node (lf 106115691323553) (lf 9371954901322555981888) (lf 106115691323553) (lf 106115691323553)) (node (lf 2056439) (lf 6272586614173472079880) (lf 2056439) (lf 2056439)) (lf 963869282075574283))) (node (node (node (lf 95117487743109) (lf 9371756720948718764056) (lf 95117487743109) (lf 95117487743109)) (node (lf 846773498580123788) (lf 1116991671688069172) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5704933443) (lf 8486511196778003169364) (lf 5704933443) (lf 5704933443)) (lf 3219847)) (node (node (lf 99516071190661) (lf 8486511163792654336024) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 8265096208204882935862) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245001371) (lf 1130514566271811592) (lf 122610245001371) (lf 122610245001371)) (lf 3424565)) (node (node (lf 15944730714125) (lf 7114162204) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029098) (lf 8486511182484352008250) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 61029808365607) (lf 1130500274633703462) (lf 61029808365607) (lf 61029808365607)) (lf 3359091)) (node (node (lf 15369281669) (lf 8412679162496524402732) (lf 15369281669) (lf 15369281669)) (node (lf 1663171) (lf 8043735289215570313288) (lf 1663171) (lf 1663171)) (node (lf 8523817079) (lf 8781316788803793485836) (lf 8523817079) (lf 8523817079)) (lf 102261695397899))))) (node (node (node (node (node (lf 286725) (lf 1008911876090232839) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 9150566939844758159404) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 9150539933640156676168) (lf 1613893) (lf 1613893)) (node (lf 8523800663) (lf 7010483400919983849484) (lf 8523800663) (lf 8523800663))) (node (node (lf 139271) (lf 8412535036313332006936) (lf 139271) (lf 139271)) (node (lf 3288719399) (lf 8412670159695316156468) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 1026937270387376212) (lf 14698586323) (lf 14698586323)) (lf 3318163)) (node (node (lf 954846693886673028) (lf 9371972893730832941080) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002839869819446395028) (lf 8043744286519220420662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956382669815962) (lf 1130484879725854732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424567)) (node (node (lf 1279038238836817932) (lf 1026937269984591900) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685107381) (lf 9371972912422530613306) (lf 12685107381) (lf 12685107381)) (node (lf 15504007335) (lf 1130534359494672422) (lf 15504007335) (lf 15504007335)) (lf 3408249))) (node (node (node (lf 872488965) (lf 119853881704459) (lf 872488965) (lf 872488965)) (node (lf 12416589989) (lf 7822239241346715402292) (lf 12416589989) (lf 12416589989)) (node (lf 14362935490) (lf 9371954905720602493000) (lf 14362935490) (lf 14362935490)) (node (lf 2039929) (lf 855785094202769428) (lf 2039929) (lf 2039929))) (node (node (lf 2214731785) (lf 8043645190834743672856) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 9150593965840568942644) (lf 12819226791) (lf 12819226791)) (node (lf 1098995421161226388) (lf 8486529212276024311894) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293455)) (node (node (lf 100065759912082) (lf 981883680853491740) (lf 100065759912082) (lf 100065759912082)) (node (lf 135802102669479) (lf 1116992771199942710) (lf 135802102669479) (lf 135802102669479)) (node (lf 105785658228184424395685918) (lf 1130488178931875862) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3408193)) (node (node (lf 53330676293661) (lf 1117018059967332380) (lf 53330676293661) (lf 53330676293661)) (node (lf 96111964126363120197550110) (lf 1008911876090331200) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13355938164155175485482) (lf 138002266783818) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 774702701744422923))) (node (node (node (lf 13221666949) (lf 1008889885857382424) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 9371783757939645825076) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979623499) (lf 1144031961552699468) (lf 58829979623499) (lf 58829979623499)) (node (lf 2105533) (lf 6494019610548032061466) (lf 2105533) (lf 2105533))) (node (node (lf 5570207763) (lf 963853888912982040) (lf 5570207763) (lf 5570207763)) (node (lf 106114751766673) (lf 8486340043499488362550) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510272585) (lf 1144034160576118874) (lf 6510272585) (lf 6510272585)) (lf 3440925)) (node (node (lf 101715631349911) (lf 900822184887795740) (lf 101715631349911) (lf 101715631349911)) (node (lf 136901614297269) (lf 900822187169611834) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101304993) (lf 138001058578458) (lf 15101304993) (lf 15101304993)) (lf 3440987)) (node (node (lf 2617548835) (lf 837764093791649836) (lf 2617548835) (lf 2617548835)) (node (lf 1144019871287656622) (lf 8412679173491640680512) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 17114718383) (lf 5460866824533992112136) (lf 17114718383) (lf 17114718383)) (lf 139646432673803))) (node (node (node (lf 900803498022609028) (lf 6862999526919656341528) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3288703013) (lf 8412616116499787612212) (lf 3288703013) (lf 3288703013)) (node (lf 6375989323) (lf 8043744303011894837332) (lf 6375989323) (lf 6375989323)) (lf 2105599)) (node (node (lf 29139004497941) (lf 8043744270026546003992) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388643) (lf 8265042165009354391606) (lf 12282388643) (lf 12282388643)) (node (lf 12691792315561036808216) (lf 1144050653250650218) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3244331)) (node (node (lf 85232590831888008332066826) (lf 1144019866924613660) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 9150539925943575281722) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731139018789) (lf 137999447556128) (lf 57731139018789) (lf 57731139018789)) (lf 3342697)) (node (node (lf 10773348923200854310916) (lf 963864884029259820) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9445602264933595545776) (lf 1116998268758081600) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2056403) (lf 5903624713299868942348) (lf 2056403) (lf 2056403)) (lf 837769590141796359)))) (node (node (node (node (lf 286739) (lf 125351037075467) (lf 286739) (lf 286739)) (node (lf 10847144912193109417990) (lf 9150593961442522431532) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907571876035) (lf 8412679177889687191624) (lf 125907571876035) (lf 125907571876035)) (node (lf 7986667575) (lf 909804097522712588) (lf 7986667575) (lf 7986667575))) (node (node (lf 253963) (lf 7379535382582227583000) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 8043744285419708792884) (lf 4228243499) (lf 4228243499)) (node (lf 14430134467) (lf 9371981933915436531796) (lf 14430134467) (lf 14430134467)) (lf 3383707)) (node (node (lf 1237015) (lf 837764092583575580) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 9371909859828724056118) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 1130494775330652172) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 4228128799) (lf 1008923970718318620) (lf 4228128799) (lf 4228128799)) (node (lf 12685058221) (lf 9372062984415078187066) (lf 12685058221) (lf 12685058221)) (node (lf 16577781927) (lf 1130514568553513002) (lf 16577781927) (lf 16577781927)) (lf 3506553))) (node (node (node (lf 4630618117) (lf 125351439925259) (lf 4630618117) (lf 4630618117)) (node (lf 828759099600830600) (lf 9150404814656219037748) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15436792002) (lf 9371981927318366765128) (lf 15436792002) (lf 15436792002)) (node (lf 1153058410315284664) (lf 7453340371076686266388) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805715085) (lf 9150449835259330035736) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605713) (lf 1035926877456089140) (lf 35737416605713) (lf 35737416605713)) (node (lf 6376054807) (lf 9371981935014948159574) (lf 6376054807) (lf 6376054807)) (lf 3227925)) (node (node (lf 1253401) (lf 1116991671687872540) (lf 1253401) (lf 1253401)) (node (lf 135802505322663) (lf 864793388137316410) (lf 135802505322663) (lf 135802505322663)) (node (lf 140202833862871) (lf 1130496975025029142) (lf 140202833862871) (lf 140202833862871)) (lf 3547567)) (node (node (lf 87046201075363972919820304) (lf 7084360466799689891884) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691405487) (lf 1116998268757835840) (lf 106115691405487) (lf 106115691405487)) (node (lf 827469) (lf 1130511271360757822) (lf 827469) (lf 827469)) (lf 94560953008139))) (node (node (node (lf 319495) (lf 1116976278524887064) (lf 319495) (lf 319495)) (node (lf 837765199746654370) (lf 8043645206227906461748) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 99740291179273090748661770) (lf 1026943867054456908) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2089087) (lf 999900282681540634) (lf 2089087) (lf 2089087))) (node (node (lf 10403094675) (lf 1035911484024651800) (lf 10403094675) (lf 10403094675)) (node (lf 1581233) (lf 864791189114060854) (lf 1581233) (lf 1581233)) (node (lf 5839069209) (lf 9150612004428334268512) (lf 5839069209) (lf 5839069209)) (lf 3244321)) (node (node (lf 101715094446217) (lf 1008908577555300380) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622839) (lf 963872580610654266) (lf 16711622839) (lf 16711622839)) (node (lf 6913040483) (lf 1130525562596212762) (lf 6913040483) (lf 6913040483)) (lf 3162463)) (node (node (lf 11208532131) (lf 864785691555921964) (lf 11208532131) (lf 11208532131)) (node (lf 175926223028272) (lf 981890278997311552) (lf 175926223028272) (lf 175926223028272)) (node (lf 17181819056) (lf 5903624711100845686792) (lf 17181819056) (lf 17181819056)) (lf 981879282806915079))) (node (node (node (lf 614411) (lf 7822230218754297856024) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 9371846808334429126708) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101141137) (lf 9150548947436481200212) (lf 15101141137) (lf 15101141137)) (lf 17249018081)) (node (node (lf 46731190509573) (lf 9150548914451132366872) (lf 46731190509573) (lf 46731190509573)) (node (lf 6863008549520194945170) (lf 1008906378532192310) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1558297154224275530) (lf 1130491476527284232) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178801)) (node (node (lf 12483518610) (lf 109958276907036) (lf 12483518610) (lf 12483518610)) (node (lf 1414164371814563866) (lf 963872581952913466) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 134155788370084) (lf 1130500274499485732) (lf 134155788370084) (lf 134155788370084)) (lf 3506539)) (node (node (lf 99517413499043) (lf 94565114150956) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602263833815416992) (lf 963880277192048712) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1728691) (lf 6493920523659648335884) (lf 1728691) (lf 1728691)) (lf 1026920777309929483)))) (node (node (node (node (lf 1204357) (lf 1008922871206674439) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 9371972904725949218860) (lf 15503581351) (lf 15503581351)) (node (lf 125907571875973) (lf 9371909869724328706120) (lf 125907571875973) (lf 125907571875973)) (node (lf 16712130743) (lf 7010456383720266088468) (lf 16712130743) (lf 16712130743))) (node (node (lf 647215) (lf 8412553050711841521688) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 8265123228703135580212) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 8412697199984778100822) (lf 1744981) (lf 1744981)) (lf 3260681)) (node (node (lf 84023517438318590189256710) (lf 963864884028997660) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512780695877238806) (lf 9150566945342316298294) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701903) (lf 1130514566540247052) (lf 69825498701903) (lf 69825498701903)) (lf 3522875)) (node (node (lf 6375596059) (lf 1117012562409111580) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244527) (lf 8043681241621995257920) (lf 35738356244527) (lf 35738356244527)) (node (lf 66527500738633) (lf 138001058758704) (lf 66527500738633) (lf 66527500738633)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 139646433312779) (lf 9463472261) (lf 9463472261)) (node (lf 101166882275464) (lf 837768491838160948) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729259970569) (lf 1008922871206674508) (lf 57729259970569) (lf 57729259970569)) (node (lf 2089211) (lf 7453178242589612261398) (lf 2089211) (lf 2089211))) (node (node (lf 11879456905) (lf 7896107267041817853976) (lf 11879456905) (lf 11879456905)) (node (lf 1369129474381430800) (lf 9372062981116543303732) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16577716439) (lf 8486511200076538052698) (lf 16577716439) (lf 16577716439)) (lf 3277079)) (node (node (lf 2214797335) (lf 100060658843676) (lf 2214797335) (lf 2214797335)) (node (lf 9076653869361651925158) (lf 8412580091001303466042) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139653010940118) (lf 1130514567211335702) (lf 139653010940118) (lf 139653010940118)) (lf 3375445)) (node (node (lf 123708011454617) (lf 810742498040643628) (lf 123708011454617) (lf 123708011454617)) (node (lf 140200686117039) (lf 8265096213702441074752) (lf 140200686117039) (lf 140200686117039)) (node (lf 69826438324327) (lf 1130534361105285182) (lf 69826438324327) (lf 69826438324327)) (lf 102258473926667))) (node (node (node (lf 9740205138888510980100) (lf 7379472332187444281368) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102266259726498) (lf 864790091615698996) (lf 102266259726498) (lf 102266259726498)) (node (lf 1663170) (lf 1035953265466703948) (lf 1663170) (lf 1663170)) (node (lf 1720444884563509310) (lf 855785095008075808) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013723795) (lf 7896161310237346398232) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 8412580088802280210486) (lf 3691421747) (lf 3691421747)) (node (lf 6510256153) (lf 9372063005305799114848) (lf 6510256153) (lf 6510256153)) (lf 3162407)) (node (node (lf 828746454143238280) (lf 900825483422728220) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416622745) (lf 1116994970222952506) (lf 12416622745) (lf 12416622745)) (node (lf 15369789603) (lf 1130494776672829472) (lf 15369789603) (lf 15369789603)) (lf 3342687)) (node (node (lf 11476983971) (lf 9150449846254446313516) (lf 11476983971) (lf 11476983971)) (node (lf 106115691389105) (lf 8486511185782886891584) (lf 106115691389105) (lf 106115691389105)) (node (lf 1666396739890462770) (lf 5903633718300100444168) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 819754091852234763))) (node (node (node (lf 42334217805837) (lf 8412526029114077249560) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 1008905279020564532) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 9150566961834990714964) (lf 1728595) (lf 1728595)) (lf 17248821441)) (node (node (lf 99516071190675) (lf 9150566928849641881624) (lf 99516071190675) (lf 99516071190675)) (node (lf 169328347856916) (lf 1144014369366573110) (lf 169328347856916) (lf 169328347856916)) (node (lf 12765570287405265141786) (lf 1130500272620437512) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309873)) (node (node (lf 119859250946194) (lf 117653516156956) (lf 119859250946194) (lf 119859250946194)) (node (lf 105015911276715) (lf 9150566947541339553850) (lf 105015911276715) (lf 105015911276715)) (node (lf 61029942616163) (lf 1130525563267301412) (lf 61029942616163) (lf 61029942616163)) (lf 3309935)) (node (node (lf 15369347237) (lf 954857686116761644) (lf 15369347237) (lf 15369347237)) (node (lf 13624713411) (lf 109958276939848) (lf 13624713411) (lf 13624713411)) (node (lf 2007253) (lf 7453151215494289850380) (lf 2007253) (lf 2007253)) (lf 981886979388424203)))) (node (node (node (node (lf 1597587) (lf 117654858416139) (lf 1597587) (lf 1597587)) (node (lf 12416508069) (lf 6863008549512073887796) (lf 12416508069) (lf 12416508069)) (node (lf 14430052547) (lf 8412724213885960978504) (lf 14430052547) (lf 14430052547)) (node (lf 16577781975) (lf 7010483405318030360596) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187857) (lf 7379562404179991855128) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 9371927873127721943092) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 8486511197877514797142) (lf 117112149942421) (lf 117112149942421)) (lf 3162383)) (node (node (lf 100615582834835) (lf 864790088797028380) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 9150593966940080570422) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364418639) (lf 1130500273425743892) (lf 69825364418639) (lf 69825364418639)) (lf 3277119)) (node (node (lf 1318945) (lf 123152416636956) (lf 1318945) (lf 1318945)) (node (lf 69823350956079) (lf 9150485886046581620800) (lf 69823350956079) (lf 69823350956079)) (node (lf 7449960491) (lf 1130525564072607792) (lf 7449960491) (lf 7449960491)) (lf 3441023))) (node (node (node (lf 10000375941) (lf 864774695634042904) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 8412553066105004310580) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490495625) (lf 1008923970718318668) (lf 13490495625) (lf 13490495625)) (node (lf 2056413) (lf 7010483408616565243930) (lf 2056413) (lf 2056413))) (node (node (lf 1450129) (lf 900803495471939608) (lf 1450129) (lf 1450129)) (node (lf 12953460911) (lf 7822257256844736544822) (lf 12953460911) (lf 12953460911)) (node (lf 6510272597) (lf 9150612001129799385178) (lf 6510272597) (lf 6510272597)) (lf 3244315)) (node (node (lf 2214797321) (lf 100062672109596) (lf 2214797321) (lf 2214797321)) (node (lf 9076653868811560468630) (lf 900822185156345914) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556818464) (lf 1130493676758532122) (lf 193520556818464) (lf 193520556818464)) (lf 3293529)) (node (node (lf 123158188531864) (lf 8412535047308448284716) (lf 123158188531864) (lf 123158188531864)) (node (lf 140200551833775) (lf 9150539929242110165056) (lf 140200551833775) (lf 140200551833775)) (node (lf 13503516619794991923246) (lf 138002266128458) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 119852807454731))) (node (node (node (lf 10268778629) (lf 8043555118842196099096) (lf 10268778629) (lf 10268778629)) (node (lf 3288703019) (lf 7822320306140008218676) (lf 3288703019) (lf 3288703019)) (node (lf 5167996997) (lf 126450951569484) (lf 5167996997) (lf 5167996997)) (node (lf 9445881521099733975230) (lf 909831590682116158) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7748434236364146507923) (lf 8486457120597125791768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 900819986133090358) (lf 12550840499) (lf 12550840499)) (node (lf 8120967241) (lf 1144039658134257764) (lf 8120967241) (lf 8120967241)) (lf 3309863)) (node (node (lf 50029725442067) (lf 1008911876090232860) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711688377) (lf 8265096210403906191418) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 1130507970812559392) (lf 1876069) (lf 1876069)) (lf 3539297)) (node (node (lf 15235113123) (lf 8412616112101741101100) (lf 15235113123) (lf 15235113123)) (node (lf 106115557171361) (lf 8486529200181396406336) (lf 106115557171361) (lf 106115557171361)) (node (lf 2023651) (lf 7010483398720960593928) (lf 2023651) (lf 2023651)) (lf 1008905279020367883))) (node (node (node (lf 94567664820356) (lf 6863008534118911098904) (lf 94567664820356) (lf 94567664820356)) (node (lf 846771849111306380) (lf 1144013269854945332) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107619411) (lf 1008922871877861460) (lf 6107619411) (lf 6107619411)) (lf 3227907)) (node (node (lf 117108257235077) (lf 1008889886529028120) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973625493) (lf 8412670160794827784246) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675210) (lf 1130525561388253192) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3506485)) (node (node (lf 18143888187405) (lf 139646433067036) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150620029082) (lf 1008908578226700346) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13208400242012188368994) (lf 138001058676774) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3391859)) (node (node (lf 99517413499013) (lf 963864885371519020) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 8265096218100487585864) (lf 1728707) (lf 1728707)) (node (lf 8121147495) (lf 6272586616372495335436) (lf 8121147495) (lf 8121147495)) (lf 1144016568389681163))))))
set_option maxRecDepth 524288 in
private def p28914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x281237bc6f70db53dbe0278f649edb1a7c3c9869a9ed71a8c04c4f698d0e0aca7b3c1c504ad3d960e5820c9ec718e422c4f6187b206ea7aec6390c6e3d727afc01d04ad3d7625c85389eb715ec6d04f598c7211a47abcea91b393d5604c869f0cf23d4e37782b29ea33aa46a64f4f80a6001408a4f4d8f2a1bc27a5c7830d693d2635a86f78f061a8a343c6870ded3d1e7a28d4f0336349a7a2c193032e34e27a1c06b00da350a7a0c7930d61349602980991a4a1a4279fc7750d813cf631e85ce9e6f18ec0eb82569e3310ec20e4ea3861a0f2c79b46859d460ac2163c685058e368c14e863b0c6e0b041e242c79e321a1432082ad04f20a8c163809c9e770a1c027863b0c6e026478486a307961a041e186db061a082a78ccf1900820b1c040485f90be1b5a79cc19302293cde1588ea304153cd63c986d69e671e5435e4f198d0a3cc414e863b0c6e0f143428f191e63190431d827d05023cbe1518f2c858f1a14320863b0c6e026c1e282c7016609f41408f2d83a2095a795c0990d7a3c463ca86a09b5b18ec31b829d07ba0f12342c6851b593bfe320863d0c7618dc77f46859e2a365431d86371e563c146b486851b460f5c1e1830d06460c8469d8d87009a072c1468227045a082c6bc8d030dae00a405381350cf21a440294f058c7618dc1ec83c48d0b3c546ca868504b635e412e8d1b00820a1431d86391ad23c441158d0300fe3c0c0b9830d06460c846a98d3b1b0e03240e58f049e571a1478a8d9501360a746d1825b04ba35e468d8f27808201fa789c0cd024d3c160278135022a082c77ec6b70eea1b7277cc11500a6281e358885f8f261a42356c7950d591a1631d86370d0a0f0c77c86370c723c14342863b078a0a9c1e18f131e2a36542f485dd1a760cec77e834f069a281c268885e9e4b00dc0a28a05887a019a342c6410c7a18ec31b868507920d245028f21859e0fba502c6850f9f02f404e468587963c546ca86390c763c144e48a0504821f3c789806d01360a746d186851ad20f646d64f059e2a3c146ca4f1987ae36b278ac63b1e293c1678c83cb1e423c4c31c863700da3c146e28f2501360a0c153829d1b0e368c0278f269e4b0f2c31d863707920c341968d87009e072c146820b0dae19e43778f2b1b463c941584f2b859a0272782cf051e413ca604f809c9e4b027c6d180a50152346c6818f23806e020a782c6391e2e354c2768f049e333c64790cf130c7618e431b8d3b1e4a371479183c5054614e46ca84ad1dfb3c8406080c91df93c8e7928dc51a76013478986390c6e0f2c791809b05060a741518da31b2a01b4793c6851cfa35a2791c63b0c6e3c8a792cf1d09da3c346a94f2387920d246d64f21809a18ec31b83c3078a0c3414182a7023a361c35c81cb04163c7e34386de9e3b18e478247698f2e1da278dc6df01321a1c3534f198c7618dc77c83c29e2f18ec31c8f0a9e2b0a8c1294f139e2235a47868d53032634ec6d6863b0c6e0c8c1ec83c29e2318ec31c818b031a354c7858d3a9e1f072c1054f0d8c7618e40b94f0b81aa05da784c2b101321bbc692c7930d3d1a1631d86390c6e02ac15886ef0dea19e4342869f0da202647838dc50a6a14ec0d78d2502e6354a692c17902f6349468d803f00fd3c1e31c84671e0b3aa46e04f038c7618dc780c09b07913bfe04d80b707de0f1277ecd531df718ec31c81769df30c8c6d64ef78c7618dc15583c49d8b18f431b83b3059e172c2e7470b8cce170c32e468d8d1a1c2a0edcec50e1907660ec81db0be13b3e03081588e873b3c347870d0e863bd61b685d509e13bce091833a9de305840c14eef8bfa195a776c2f71dd71e1c37dc7970df53b9e2fc8ee69dd311c404e46898f121a2439483ce9dcf0b741824ee58cda3b8e30b8eb88c5f17cc336862e9dc317cc336862c9dbf175417b4edd83aa008a76dc68f0e493b6639583d09daf11ec2784ed58c12195a769c1a907a13b463478ecf8e4a0f42766c3d1062a3b2e39287038f361c0a764c1a707a11bf637e83d10d121ca2763c7991d8b1e6c37c468b8e561a2c3ad853e9d870b5c17b4ec182260c5275fc6150ce319c42f9835f0c611e063c085d68e771e2c39d4ebd8e861e6c3614ebb8f361d0a75cc5f30c593ade344870706293ad636382d38f161bf215fc2d3057e0272759c01d003e1572127c2a3049d3ac615082508adb17d42b64eaf8c120e741894ead802e007c20d427183a209c41274eab897212cc06f42fd85fa03440824ea987fa1172753c5f906a60e2c18146358cde18d2752c2b31d471b5c750c7930ddd0e0631d838907013a7e31d83809d3b12e429947198f261c6274dc38d0c993a6605a814b00cd3a5e3ba86b69d2b0e1c16f830283ab074c0ea85f09d27177c2f584bc9d2319c431a46338c2618ca747c5130a7d3a3627486371cfa33fa3a7c7930e9d275e4eb838916753a2e2f986349d1317cc30886309d0f18dc31d8b8c8a9315242a3864c99ff33f42768cfe9d0b17e40fd85729d0712f430f8e8088ab0fdc22a4e81887639fe1fa84289cfb150c29a4e7b887a10a273cc0b91cef10fc0334e75887a109a739c5ef0bc20d3410c833a9ce316347324e6f88de0272736c79b0f3139ae06e81709cd3122424580229ccf0b6c1ca836a9ccb075c150821c9cc7398c26484cd1731398e5ca84df1789) (ReplayFast.packedGroup 6 0x3524144823d0c8218ec5e78d3d1ece3a1c4e587fd16720e745648ec51a8e1b6c1a687830dce091c6a1825703a20a0405781ba9ecf2f3c69e82bb1a821fec6a28d49047a17a42ee8ad9066e0d347b3809f03753d9e56c830d05123a94762c04f0c763c3c1058f671a852f3e15d8ec51a82013c3fd8d451a920a2411e86390c6e063c1e680ab10122f3c5f48f090a363e067ae8d4e9d8b35046a485e90bba18ec693833f061e2b6456442bb8ff60aec77b8d4485773eac2f485dd1e2e0aec7c08ec506753b6e1eb8d468ff70b3c11e87fb1d4f3eac31b863b07891fee1628ea71a921fec31b8a1d07360b3c4ea4ea78ff617a42ee86371e2e3a9c111833f1db62b641608f27943a0e944e04ad98c6e2b641ca83a517d12b6631b8b2907362b6276dc5e50bb23a9c113856f1e2e17a42ee8223067e35cc6da8f271db615945914edb8ff60ab416d8edb06d93c9e16782c513a93b6e1e78edb0e193a9e78b87fb0bd2177431b83391d4e0b0450e8f2713813a9e2f485dd06721fec31b8ea715b22fa4793c3a51b493a9e2f485dd06721fec31b8da507360e5459447fb8c760b144e5423d8c6e18ec3fd823d1f563c9a11ec7fb047a3a1c2ec85e90bca18ec7868d491a8e089c69f856f170607945218ea706862ce47d9c39d15911fee78687fa9eff3bac17a47fb9a8e351411e8f7f1a9218ec12c8fb301361fec69f825b04ca350c68482550032020a3fdc23d1efe351431d8259043e08ac67680a91f5a35046a48d45051218ec3fe87fb1d0e3efc6a14fb3851218ec11e87fd0ff63a1c12c82531a86096c7d98d3f19da087c0548d411f7f072c378c2490dce1b943c187950db61bc47dacf0f073a0ada7bfc2590c763c547d58f0d1a86351c7bf8f051f3a3ecc44c8d3d1a4e04d4676423d9e1a08f27d7c6371e4f0b3c1e2423d847a351a77dc6070a2a195a11ec23d1f563e0211ecf27047a3ed4386879b0e4a3bec6cc8faf044e35cc1e78fc29f5f08f46d24efb9e4e08f46a482591df636347da870d0f361be412d8faf1f730b6417a4f279e1a3c9a7dbcdb108d236da77dc63b1df53eb60e88254857718dc31d82ba9e4f0c3411e86370c76352415dcfab079108f612c86410c6e18f431d8393047a0aec18683a5072a2fa47868d4304aa094c00e81d7053235041f3830f06ba049c6934efb84aa007477d42bb847a0e4c7da870d0f361be412c86410bd2177431e863b1f823edc1cd8fad1e4e3c5c19c8ad907ce0aec1298d8a9f6f08f41c98fb71e2e3c9a7d6c5d90bca3eb41a4834314ae0bd40f0856f1f7d3eb62ec85e515b23eb417a81e11f713f0611e83930bd217747e04fb58bd217747da8393047a0dc416d8fc185b23c9c78b8fb707363f047e2821f1f5a0cfc56c4fc59e2e19042ec86390bd2177431d8339145a05d41824fc18bd217747e08fad1d4e0ce45164fc18c8217642f48a5715b20d0c1814f2784b218ec6a1825504a600640e8809b053234fc6a282650106342211ec23d1e1a3f04793839b1f8a351c7d9821f044e33b46a08d45009602a47e4cf0f0cf319e436b4fc7886e00ac02b4fc59a7e351c7e1c5d90bca15bc7df8ad9164607947d64fbf86920d0c52b81e517c13c9e2ec85e50c6e2ca47938d3f1f860d0c7df4fc38c8217642f485e50c6e0c0c7df4f279a8e18dc12c8227069235145f4825d079a34247938d3c9f833c341c982590c8218dc31e83a5072a2fa47e08d47044e35141f5825d1a123c9e0578f269f8317642f485e50c6e34fc7538fbf956a07942b78cde9f7b0b3c1f54fbb859e0f9a7dcc1e50ade2c8a7dbc5d90bd217942ee863716520ce419f821f0ade16c466f4fb586da0b6c16c8fae9f6708b41158d4504b634fa7d7cfaf1f633c346a44175819e05d27d7c6370c763eac78683c51a8e3eb61a4835314593eae155829d1e793ea67c083ee9f4f0b6c1d2836c8f331e6c3cc8eee9f4b0b641b6870d0f361e143154fa39a8616946a64eff816a3bfa67fccff19d93e6631c86371cf93bde15686370c763cf415583c91f323bdc1568f3d055619042f485dd0c6e18f431d833b078a0fbc11b8231016a051401d8a049f430a141438d7a9f3f0ab411b4ef7855a3b1679e82ab0c6e18ec77b83c904323b127c6c4671f193e7631b863b06460f227cdc0ad1e453e667cc82ab1f0318dc31d8f809f330ab479e4f8585b23e12788c0991e221b927c9c7930dc534367c98d0d1a213e5e31c8ea91b1d3cee151863b04a6095c12c81c51e753e563c186da9f27099412e8d6c9f231e0c34a4f8f8c7211a47c6cea91b053e2e02680991e9204727c4c0991f0f1a7c33cc6790dde0ada7c2c2f503b60db27c1c79b0e193e061e2834907911a0636d86810ee616fa7bfc63b0c6e0d741a683c29efb3bac3154f7b8dca3d341594d0d84b6343274cc0391d313bb6776862a9ef318ec31b85e90bba3c1419d83c89e4b0c34787468f8d1e1e6432b4f0381663c9a33ec06f1e06013c7ae8d910c7618dc0cb867d01323c2435183cb0d020f0c36d830d041d3c0e04f80ab015202946ac8cf51e4a344233ecf5d1b2213b40cb806f009e096433e8099013e02a40528cf51e46344233ec25900de013c35086a30cfa1a0435e87330db6083c106830d001e004c7818167089a01dc0428d109eef01b402781cb1eca3dd612286d91ee71e543724f71806e)) (q (ReplayFast.packedGroup 6 0x36ee6dd8f3c9aeb05942768dc11e0e065c0358d75015202846ce826f1a2d3a1e7d58db09b770cb46d6901b1f9e358a378c2910c6e18ec6c18dbb1b620f2418686f09b77360c0e5829100d60d9c81282429aeb012c31d8fc104ae360c01081c503a20a546ba809900521a7c78d87930aea3fda378c04b1e1d1b8e7fd8dc082cb3d8c371816500d6012c6de8f4505060a7c15482ab054a367c6c28db31b2202a40e581951b7611243788e869b77012c04c8f1b0d3e15d43c98e810d2236ec7e38dc29e8b1b8c6de816500d6014431b863b0b9a367c7828d91202a06547a28db31f3a0f24813c32d046d405614280a90c6e172c2ba804b002636140e58f651e361b6c22487830dce09226dfc3d71b511b8e80a84ed02ca01ac31c8459054a0aa414f82830096363c6ce8d830152072c2e28dbf1d0236e4015843700ae1a443c986e304be090a812c5ad04914056276804b0c6e18ec80a85cb0b9a15d47828f631b62363c6ce83c501520a141e582b70de61e0c36d8f650026360a811cdad1b3940562768f630b9a3c1404e900d9b3a363c1c986410c7a18ec05e80b31ac60fac805cd1704fa3de612e900a9e0b190431d825304ae02740e890228cf3012c806416582c2059433c8f791e0a0aac8128db29e0b34e431b863b204a36cc1e483c5061a0f2c0d58d651e0a36a27bcd0271ef20aac80a4f798c72116431b902709da19e40b281610c76406c6d883c9078a0c341e581ab1ac6004c7bc46798cf240946d982ab1f3a36a2812c6410c760d9c8128d908cf3012c31c86370c7613b4813901505560f241e2830d065a0f2c2e58ea90b9a15d46c18d9d01520a1c33c50278c8218ec1b39013204b0a94129825703a202742e6902381660a02810c63908b9407e2ba8f1a9fd319447f446a98d52026280ec367048f16940088246a03734e42768d36a03334ec2348d36a02f3e5c2348d94a02b18e46d98ea909da36c2809cf9709da3642808c65107553fae0258135022d3e8e11e8fa31aa5114e2d28452848f091c2d9844e802718dc7f54011851e0d9c008801302d6112c12441ab826a06aa7e7c1351f9d403e34f8098a01b001c02b500b879a0d9c4e250099fda0a246c6500781323d5434f87930dde3f946c6825b1ae5401631c84671ea13e1e04c83cd1f0d400e31c84671d5236c2800d001052a0a5c6c050019b0e0a4c6db4fff9d5236f27fec25905653fde3488ff688a316942284ffb8c6e18ec32883670b3e2e3278dcf1b0419114612285b308a13f8631c84691fc119e633c820e9ff316d479e4ff7885210c402b477f8f2e1dfc2eb4fe38c7218dc31d8fe3072a0e745bc4ff58c7218dc31d8ad317a60e945994fef80963fba7f9c367074d3fc67c886f280b7012c02d4fef8052014a7e8c135014e0a1c77c4d799b2a3f446bc4fed851e0a146cc4feb8b1a172a7f4c5a51b793f9e025802b086e01527c6c6391f193f961e682b69df3012c7a787550dbe082c00780071df13d3e02586990d723d3a783c46b1e0d1bde37b820e9fc718e431b863b16320e6c5604fe19d52358a38fc7750e3d3f7e31c84671d5234da7eecd99061e34c27edcf4b0d7d3f6635382430dd71d543754fd183a23f42398c7830e613f5e14c8d7a84df18ec13782529edb3db404c4fd58d4202627e9cd8906ce36627e8c63b04da095234ecf910d393f3e06481149f9b0d9c1214fcb853a0f127e2c06d04853cde79b80989f870e6c1e74fc18c763dd27dfc79d0e1f1e5c38741ab8096029c0c681ab022a3d2c3674fb38eea1ba27c0cdad1a893dde3c487289eeb075c15082569ecf3d9c07380eb13113d9e47080f110993cde3ba86a49e4f3c9c694813f19d53c9e09c813719dd3b462fe862a9d8b1e743a2c7970e893a867a586e68e1b3b4438647898f161e226a8c6a70131347678b8d468e731e5c39c4bcf82620bda3fdc2d905ed08f6786823c8bcf0a942e742bb879618ec2f3423d857618ec6a48ec5047a0f2c2f3cad91f663a1a11ec23d057635247628bcf0ff6351414486410c7a35441f385e71a863d0c79382791a8208ac0e58ced048a02a436bc6e31d420ac22f3c63d0c821fec15d8d491d8a35441f583e706ba0d4c36b863f0bb218dc2f382a1054a35046a98f67156a242c594830f1a4e049c0668f371a393d9e31c86371ee9354631d8d509d8b1b5c3fd8d4505763524144823d0bd2177431b830d042a350419b833f06920d0c1a68ec504760a946a98f671a7a0f345f486511f013d9e6a986390c6e3ddc7b38f7517d13dde6a986390c6e3a1c7bac6511cfa353a7b3c63f0bb218dc2f3839b156a242c16c83710e1a1e6c37c82f701c23cde07584a519253b160278d431e86072c7ba8f0e8daf0aec3fd823d1d8a1b5c6a04ec59a92190431b863d0c763cdc7938ec5139628741cd89d506920f9a762c6411d893c9e6a48641179e3b1613c821f1a8d354656c8b38979f18dc31d8f2713951b5e3fd82bb0c8218f41038bcf07960f9c1a4835f06ba1fec6a282bb1a920a2411e8d511d8a1b5c3c986ef1e520ac26a8cf670ff6351415d8d49051208f432086370c760e941878a1d19ce349c093801d04ae350c13c8f7703ee35442c98cde9ecf1fec6a282bb1a920a2411e86410c76272c5648b8b061e349c093801d04ae350c13c8f7703ee35442c98b82979f35043fd8d450576) (ReplayFast.packedGroup 6 0x173480082c701321a843ca86e50e663aa46d8809d053236340e58450802301e431c85e90bba18dc0ca801100ee14d42e6853b1d523d7419f90191fc605a47c7830f163216e458a416980a218e431b8d2b1cfa1ac47938d690f26408a03bc6390b9a3c1c6e284691ffd00460ca806b009600442e6900101321a8c3c186b51e8a00440ca806b009601e42e6900101321a7c3c986cd0c7218dc29a853b0a7212b402885e90bba022c73e8f5d067e34a47938fe30361004603c86390c6e18ec2e680111b0a361c32880bf16f202741b38fd680230654035804b0b9a400404c86a50eea1d4c03c86390c6e18ec754801100ee0d9c5ba8fe916f101de7fc819500f219440d5852500f218e42ee86370c7a3ae42648cc880230654035804b01321a843ca87330dca1af403c8d791e3a02fc1b381cb002211340b4824300ee09640428d1a9ff33fe46c850298b462dd2812c7950e65402614c809c9ffb02ec04e4ff985323fe27fdc04b01321a7c3c9869100ae001c78d4ff98c763fde1298f99859602720d5c6510a5101e603c81ab1f32027c05380a904de3a1c7dbc29d01393e6603c86410c6e18f431d8ff91ff63edc15383c507920c847cc83ee9f6f3fec7fc8fc1035618e46cc8ea91b7640247db8ff69ff73eac7fccffd1ff63fe2811c6cd0361407e0648fea9ff73fec80ec29d1ae93fee7fe85b5035618e47fd90159d523eda7fec07903560b1c2e68ffd1f530b1c31b82ab0c760f1431c86410c7a39f47d44ffd80f206ac31c86370a7214d42e6853b095a01ac0288d811b3209bc7548f5d02ca39f47d08f27031636c469a8d8d1fee112406481cb1fd61ac435b87930eea1b3437481ad02c209227fdd0011fef01e431c86370a7212b40d5806b00963d7469a80c9032604e47a4c0991e92045a137c6390c6e39f46af41ab80f218e42f485dd0c6e18ec1c981ab013e029c05480a11d0e09bc1b384451ec639f46b18d571eba36fc19f8d291ad23f3e18785a515913a1e31c86371cfa356a137c6390c6e39f46ac826f1a15091e35e86e50e66091a698c5ad048506ae7b181ab032a01e402586390c6e14e429a84ad0a7634c47ae8d37019204e408b86b10f261b347438e7d1ac606c41e68d9d1f570a6c6ba4e879a6e0a3c3718d829a6306ac6988367088718ec221844916a934c60d5828f032a01e4035804b0c7218dc04c86a10d461e543c186bd0dca1ccc35a8d31048e3d747438d369a6306ac147806b032a012c04c86a30f061ad403c86390c6e14e42568d2b1b763d147d5808b1eba34da695c6390c6e14e4256804b1a5603246984fab8c7201e431b8539095a06ac147806b032a012c04c86a30f061b6c35a86a10f2a1b941b383930c8218f431d8f4503960924223808b1a5636fc73e83eb16b22cbc1ce8f0e9f3b012c80f4dbf853e35d2695cf5d1a75022e0ca806b0115091e1b3828f032a01ac12341ab8c7211640ca80790c7218dc6dc81ab1a5611a480b8f5d1f82406473e8f8f061e358c7e88dc31b3934ae0d58297032a01e4035804b0c7218dc04c86a30f061ad46958fc11eba3a1c6974d2b835601e46df8dc300f2065414b806b0096026435187830d6a34ac7a2c04b0c7218dc7ae8d2d1d0f14e406484ad1a6304e408b4d2b852e012c04c86a30f061ad434f87930dde0e4c31c86370c7614e42568f5d1a6234ac6dbcffd04a934ae35187830db61a7c3c98691009600840e281d1041a082c2ba830f085234ac2188db69a63012c7ee8d310272046a6e1c2991ae936fe14b806b032a18e431b8d7b1eba36fc69741ab80f236e41c986390bd2177431b863b1b2a37047e08d871b8611247ae833f1a7639f415d80c9061e35a456481610355370e6ca8fc11b0e0e4c800819500d618e431b8f5d1a7636fe29c80c9061e12b47c54d798d461e0c36d869f0f261a446ca8fc11b0e0e4c800804b0c7635e414c81c71fde095c105812f003a0c3418781271a7536e66dc8dbb8552004a6dcc1950b9a1a6c7ae81651af634bc09c86e3861e3be234dc289052635f20b2c2a51e09022e064830f1f1501e67b181650dc637140358dbd00f2027c05380a9014235946cf8d191b5a36cc1378d910b4a0d9c045844585360272045c0a91b3e028468c826f1b22022c6e28d850396092437387830db611142bd8dc2888b022c0258f6484df0a6413740798dc636f403c8db302ca1b8c79e86370c760a746df83c480f305943718dc508d201ac0258195052e026435087950d7a1b9439980791f8240746c8407982ca1b8c6e2846900d60654025829701321a843ca86e51b0a01e46c885a506ce072c12440798dc605946e2846900d606540258297013201e46cf82970c763d5412c825503a2099c6bb40798d421e5433d869f0f261a6c371806b009618ec14c826f04a6095c68c8259038a009c3788079088a057c00a4db78052015a371cf630dc535d605f809c858f0b1c6db46f1804e01ea371c4ed0de23a1c2768d751b1e05943714d7582ca3c1c03581970de20a0c02584ed0532367405480990d3e1e4c3488dc1054636c432886a70aea3a046dc802b086a015a353c0990d4e1d543bb85c08de305942768dc11e0e065c035804b0c6e18ec6ba8d8f05223d146d883c9061a3e7404c86a10d461e543c186e50d6a1b6c6dd86f09f3b029c05490231ac53d1604e80bf2019))) (q (q (ReplayFast.packedGroup 6 0x18e431b8cf51b1a35ec6978d95009e032418786a30a7212b408e86b70eea1b741148d6d038e082a351c6390c6e3644809865116311a7e1168da48cfb17a42ee833f002218e431d8cf319d633ec67f873287af0f5c2e68fa30cfa02dc028467d802218e431d8cfb19fa340c1b385a516ea3d7467f45178dca00446798cfb03960d9c2d1824887af004467a822d1b15095612a828f051a360212ac5171b19024e121800f039605ac6c184ed1b09004678682550d463d8c78683d70d3e022404982550022012c31b863b1a82351433e8f150546095c12c83c507920714751467d80221a7c044809304aa18dc31d867d1a1e350a34fcf631e1a095434f86a38c6e18ec15383c9064200446a3469f8d3e3c3405480a704aa00447c08d3c8d3f1a7c786863b04aa18dc14183c5002235041438edb1a891a7e78683d704aa0e4c0088d451a9a350434f846708d23ea46a7469f802235340378255009618dc31d80991e761a8c33e8d430f060aac36d8f2507910f5e12a80110bd2177431b863b053a0f141e483d71a3a0cea12ac0111f6218e47548b711a3e2dc480086b51e1a00446a9867d1a8a35346a0806f08d20954293c19900263d74693425581520044025863b01321a7c35186a50f261e0c3ba86910dde1b6c3a985271a4e0c3c12a820a8a4f02a4008863b1eba353c3288527003a36da293c0110096149c7f780531a7e009401581d100460fd46a5452780223d746a7804b025e049c094830d095a082c293800709c2015a68fcfc11e1a19f2292c5251a752dc635a8f0d0022353400881651a86168c11e46b58c723aa42e68f0d0c7619f414c8ff68cfb00447d145258b4a34ba28bc2931af50b1e7af8176802706640ce8d391e2e353a008c011013e004c1638f3d00f30aac04e4013802202a405380790026145c1638e870a4a367a28bc079002202a400980a70c7218dc1638e871b32368c6c48d9f1f8219446be85171eb6330a28bc01101520b1c0098d891f8217942ee8590858f004404f8051857a0272009c0110152027c03c86410c7218f431d85cd0d6a36641b3809d055235f40098b1515820f9c7ee835d112a049c066813d1a3d004e2e680110152027c04e82a9014e356c2f485dd067e0cdc1a48147037500460088f3d00a2004c00886370c7616d415583c50792172c1e5830d058e3d8c10c8393012e3ea428b867d1f1a361228bcd9d08ce367a163c5b5072605947b18d8f08ce3ea46c840518026004403c86410c7218dc31e863b058e01447838d290a2e0d9c5ba8b790b72371473e83eb1ad22dae1e68b328a2f004c0288639202901466dd82c70026025404b804b00a218e431b8517200636046d9853904de39f425c84ad1a6a3c9c0648feb0d621adc3c987750d221b740298f65005615d46954517802201e432086390bd2177431b863d1af2145a51dcb150def3d7419f45178a2e18ec31c8079058e0d9c37b80110c8218f46c28a3b15822c5418783e71a720d7444a8127019a04f46914a3b86ce18ec03c86390bd2177419b8349069a2ccc1e68d65017a06ea28bcf63058e0d9c31d80790c7218dc5bc80130a2e2dc428f8b6b08ce3e34287823b0022190431e900d1e3a2b0458a830f07ce0fac0db83531fbe253444a8a3b024e039c0668d209e3b18fc2f485dd0c7a0cfc19b812306923c160dd854a9b7309744e44d799cfa3d741f5833f162b3f8c7fa42c78026004403c86410c7217a42ee86370c7a2c547838d29058e11a480b8fc11af239f41f58fe11d523d7419f8db11b270f347fa4d798c723ffa163c6410c7217a42ee86370c7a0b1c6ca8dc51f8239f41f58d69079a04fc7fa88a71ad70d3419b4d299eb2368a58ac013002205946c68f9708ce36e46c846b582ca3622009c0111e7a1ad431b863b05560f242e582190c6e1ad415580110c762c5400982851a520f141e585b5072601ac0258fa91b0a065c7c44d29962a004c14286370d6a18ec687c2ab07920c341e283cb0cfb012c7e440138d6a0aac0098b1500221ad41558d290c6e172c2ba8f631b1e18ec1e4830d0b6a0e4c035815d009635ec7d48fa102d219f47a346b59a1e36ec35a4d2b9d0236ba35ac6b51a1f004479e4255838a095412c8f548d6b1144008806b00961ad47f680990d3e1e4c3488d0f1b02072c7ce8e811b5e3f1c6da4d0f80d6012c04c86a10f2a1b9435e8b1500f218e431b863b06ce2de40b5800f0486096412e825b1a1e012c04c86a30f061b6c34f87930dde3ed235ac0110d6a05946c646b588a22c54008828902ca1ad421c8d9288a306540c5826f08a1343e6878f031ad52c560088b151e7934a61518f04962b2c541c9801100d6012c31b863b0b6a0aac78283c90b9636241868575002635f47d4828d1b3e065c0b44b1580223cf437bc01100f218e431d86f702ca36247e990288e670d9c1878ac08def18e47ab46b580d6012c04c86a30f061b6c35087950d7a1a7c3c986ef0d2201e46bd8d8d00ae0014003816b04160e5415b45259b3214946d140119f560042292c6390c6e18ec1b3865116f111460ca81971b650046008844d8c760a747d741698dee026203bc28d1e1d004631c801100ee173480a4077802201ac02586390c6e01dc6d9826f0316173429c9001095a02643518f5d0f0634d435a901e80ef004405f8d8100f201ac0258639032e) (ReplayFast.packedGroup 6 0x13c31b8f1b1eaa15d412d82550b9508366a08d451a9e40146a48013002233b405a804f0d36190431e83cb07ce05441158d3f041a3dc46844255854a350a0b2c07f1a9a01cc6a4869b1a8a190431e83eb1a7a05946a48d41047a17a42ee825508921bdc6c9425580de02ac0c7804f1f0d0596039807f1a92350434d8d451a7a02ac6a6806f031e013c6a790051f0d01fe039807f1b62059479e819f04de36cc2768da5002233ec05a85d90bca18ec0a8822b048636bc2b88255054a095c21e801900cd09566b98d990c8218e46c6827904b6280c2b38db4848700f473c416580fe01cc6d88f3d1b4a36646af8d81050e013c0088cfb02ca02e41214247854a172a121c0ab0316004467d86390c6e14d429c8f5d0a7612b469a80c9026e045c35887930d9a1bbc0d682b302f609647918d1482cb357c0c5806b1b66119c0b2801119f63664055804f050e08ac803420d84ca029478441c384b6272203fc07300fe3cf2049c04f0419022e057809c80ff01cc0b280730d36065403580110c8201fc67e8d831b1e013c0e583670116024c1f182790456369a04cc0b500ce11b40e140939b1e367432086390c6e18ec13e8d1704ba02944e48243139a1b943ca86a10132146c73e8dbc8117363c1b38d830396004467e8d9d0d36065403586410c7218dc31e863b07d6358c1e680ab1672020c0568037011614d429d846d00ce04bc0d886d10eea1ba4698408b8c7218ec5998637167a18fc31e8dbd0a26152c59a40839b1e3674320863b201501fe03986410c7218dc0458e7d017a0aec1308255010600dc03f86a3048d01fe01b826106ce02f431c86371cfa1a6c0ca806b0c8218ec2768d85009e01fc3ca86a10db2110c04c809307ae0abc6d487331e1d0f5e1b38526812702f4320863d07ce0544502407f80d61af4372807f0125020e05e86390c6e39f4039869b00d60044679867d19fe013c0e582470a2e051c3ca86d90e36020c7928b1481070d9c0ca806b07963fcc1868127002e03040b586c10eea1ba41218259010509561b380730d36065403586410c7218ec13e83d704aa097405289c90f9a272c27684491b0a02640e58fd887af004431c863b19fe36e4674426186ce02f431c86371cfa0044320863b19ee367c2768247045609e46b789c904c23c8c68942bb817a18e431b8e7d0d360654008864119ea36246bd8d91009e119c2768247057600dc35142bb802233d40a886390c6e39f46c880bd00d6344405280990d4a1dd43a981bd0a76148425684af1a5e04a400f8e74811701cc32086390c7a18ec1f5808b1af635f46ab81af86ce1a7a045c63d0c8201cc1f5869b00d618e431b863b009e112c29a853b07ae02cc0d7836703961adc36f85250d6a0aec0458527055e357412186e70f061b6c1058733873a27341158278857717a42ee863b08920aea36fc0110c7218ec677869f879a2ce434f8b328d6f01cc225869b0c7a19041f586390c6e14d429d83d70166004467b80371b2e1a8e11582790105149e31d86a285772ce47ae833f0575022e0e58367009e0654035808a835f18e431b85350a7618f432083eb0d3618ec6c48d59079a02ac29281af0d4514962f485dd147506be0ca806b0bd217740b081af0da21dd4352809908921bdc56c43d7809e065403586410c7609f4292836703960f5c29386b71a16097405289cb0486112478846b786ce149c35ac63b079a1a8e59c869f888e2cba1ebc367002218ec67b8d5b1a2605ec487826107ae35ba292c19500d618e46c48d111ab205ec05283cd035e258c4ae86d108923cda228c6a50131112e027863d0c8201cc1f5869b032a01ac31d844b08a214941b386a30d3e13b46b283cd01562ce422480990d421e5435e86e50126096c6bb822b1b511a7e01b863d0c820fac2ec86390bd217942ee863b048e2c54599833f079a052473c822b0ae235846aa869f1acd1a8e01b85d90c7217a42f285dd0c76367c2768247162a0cfc0a48e790456366c2b88d6f1b421a7e2b38b728a4b00dc05c863d0c820fac2f485dd1b1235648098d93048e0cfc0a48a0488a3190431d827d08a20d9c292852709da35947bc8d188a4f18e431d8b3313920f3412e8d0a8a4b18e431d8d5b1a26367c0bd84ed1299114631c8d891a2235646c8817b079a13b44ae444b802218e431d8cf519ee33bc67f836716d50f8e05a8f2287af08ac6cb408b8116026212ac64104fa18e431d8d131a3213b44e48d0d0456091e32085e90bba18f419b83e71629022e35087950dca090c03fc2591e4501ce6e1807280f73db403d407380e611442938d4880e73d0c00883d70b9a3e8c351869f0bd2177419f82550c7218dc31d836700e6360c69b8dc1009e072c064830f159a2b2432885b71b7a084429c86df095a1d5435c811c80e70d9c2f485dd067e095431c863b0d6a02dc039807f16ea14942d2830f1b0d01fe1b386b5016e01cc31c86370c7601fc29c84ad0116361c6968f8f0b4a091c02680c905761e546bf8b390d660f8c08b81371aad022e187822d1a6501fe276901b061e3612039c3670c7218dc31d87e715822b2422484ed0a4a169422580c91b0e37140e58539095a022c08e86b70eea1a0c374801504860094039825900fe346a34fc69f19f51ad6008863b19e633ac7e78d028d4717347d185e90bba0f5c19f82550022)) (q (ReplayFast.packedGroup 6 0xdec15183c09b070dec1274d8185a61ca21bec3ad05ca0df2182c35b060935fe16083ee8cbf0d7c32f4d7d83e60c0a6bdc50d0c9935e628684a29aef185c317410d891a1402084c10d002e04226b9c4a31ae317ac2b64d6f85460f1a6b4c5f31ad135b61fe84289ad319b43264d679d7235962ef856e9ac717b42b84d618a16121c25244f78a3213da6afc487095135761cd836e9ab708041844d598552172a6abc6230671355633a82cf0b9d354e16781ae9a9f104c6a6c485094d352e20984aa9a930b5c1ce831487f317ac2b7856d00920fe420d4d478a1a351624284a49a870e2c3264d4185ba0c1a69fc71105a61fea69ec62302460ce269dc5550ad934e63118123097934de209856c9a6b144c2794d338baa0dc2698c6751e4134be2ab8555004534b624384fe9a5717d43264d2985723e62693c3890c99348e2e3809c9a433ddc1e8483381e2061a408c8330b56204268fcf830d85347616c83709a370a9468cc1d104a1345e16083e69a2b01ac0348d13834e0612688c4730139343e23d84f48cbb186c32e4d0d80de11a436f4d0b808602023b0c0bd0ec1342614483cd074d340e01580a9086e015a680c289079a354412a83a6805f1184017807a99ff00dc0404cfd81aa05ba27dc4fb1cd533ee094834d025933e60cc830f022933de24685090a5613fa67ac0cf02dd33ce1fa84b9084d33c67b486b899df0c340934ced8052015a2c4c5830b1217c2675c55d0be133a605d81ba96eb10041ff85f080e701b4147836700e52dce42f809296e312142514b6b9d42092259cc5df0a4d2cce16e8302962b186c334852f0bb1050e02280cd05fe050c0824ad99d960f3a340c6811edd28ee274816a940719ac31847238392091439181e6802b06b434180149393012420d495d86620cac2f8494d850e15ec2df490f897210b23e6cefd041d1e6e16c836a8f2f0bd437d8727079d1e5608b8e9700291e4e05980808f170fd420d4783804210723c0c43900b51df6143857b1d4a024a3bdc6590b9d1de624d80f48eef0d741e34775822e3f6c0b347638ec60f023b8c4ad0aea10ba3b6c1d504091d9e2eb86f88ecb0f0c1e0861b0ec70aac31647618a8607023aec65905560f1a3adc01d01ae0c14102475786ca0f2c1e043e380da096c0e483e28eab02f40de47538dae0f423a5c3fb07f217c23a0c6651d111cf6334861b0a5e18b2399c7030df11cbe142825b03923dec122472d8cda3a2a391c6d50dcd198e05e8474867b04d43314335866a178c19e4083809e020a1f1c28507c501ee034807a8e43013c78d4169809e05a238dc6031f49070e02781c28e2f01b47e6470b85123f92229c06f08a506ae23581aa8e0f06347f54701831a3f42378c0690de1015e025805680a7012c02940598096016202ac04b00a9082e027820a848b01b4122416780d6059a0b5c06b02d5113e037844e8423013c108420f809e083a08ec04d0239045e02681168233013408c411b809a046a08ac04d022909260368248856b17cc15a46f78f161e02372c78b0e0d1b163cb86c48cfb1e0c33e46d58f061b52357c7830d5d1b7e3c9900e8db71e4c3b846d78e5e1cb2369c72f0e2d1b4639787008d971cbc36546cd8eba1d6a364c75d0e951b063ae873c8d7b1d7436446b78ef61db235ac77b0ec5175e3cd85d68d631e6c3b046a58e461de2351c7230ecd1a8639187568d3f1c8c3a0469b8eaa1dda34ac7550ec91a163ba87528d071dd4368467b8f2a19ea33fc7950da5175e3be85d6802b1a0c00a467d8cfe005233dc67b002901de02780768cc703240268f388cc318dc38546358be618d2319c5f30c650bf602282fc8cbf17cc748456f8bea15ba183c5f9060d0c262fc83088cbb18dc331465b8c6e1982318c6370cb90dfe31d837e8c5b18dc32d45d98c6e197a252c5f70949140631c85008a0718e428145058c72141227fc63909fd15ce2fa85728ae317d42b844ab8bee12aa253c5f7094d128e2fb84a2895317dc25443058bf20c12185c5f906150c0e2fc83028a4f17cc31843838c760e0a1bec63b06f9141e31c85068a4b110404c45178c263b82226c5f91d29112e1fe84268023004467e4443802233da1f6c01119dd0f960088d0087c71b5c12243d7828e049a0a0c1411e250aee34a87830de60ada15ac6150c59098614480ab04c109be7a686e484c30f3415a425d9f661b0212ac7550e410836322864b07cd070e149819506ce3c3c1d586db0f061c720d7c3ed0c8e0f9204cc44d0025020e787823f0d09004e786801280ff004467c40138022004c03f8ced044a351a03fc0130022026404180131f82190431c863700fe06bc0e18225044209e46d38e7d06ce18e431d8d971b5213b44e4825b1ae1070e0d7836700fe020c0098fc1002208340e1821f19f1070e0088cf70c8218e431d8cf104f2070a106c0111d1906be0098fc1002233d41128d8a8107020c0098011013333ec1128da4810718f4320807f07d6004c7e08011013233f46b180831f8219047cd822104f1026603f8f3d002601fc31e864107d6026415481658172027204ccfc1002218e431d8cf519ee06bc677407f9f56004a039cf110491004e31c863702ca39f40b2807f1a9a01bc0398f3d1a9208346a38d411a8a353c8028013002233b434d8151045634fc12a80a51a1200dc04c4255838e) (ReplayFast.packedGroup 6 0x16bc62950a38b5616a462750a1a0f6337283cd079134941f683e8be098b716ac2d48c5aa13f09e413e81f50f2542762d585a91751426e2d58a70a13313544cf50978bbe15b284ac239212733fc140509182ba0432202c40508ad423e2c9862aa11b091c2e7508b8b5630e2844ca790b562aaa76fcedf0939421e26a8c52a10b135466650838b5242062d78c3aa0ff30e42d58c86a0fb16bc5d6507b8b5e318a83cc5af12f941168228ab4a0ef16bc53d507587fa115a839cca10b523272838c5a90b5625ea837c7530f45263e261898ea0db130c650506b80e2344a834c8331a3e3f72693c63b1a4d419e31b861b0be141963fd82f705ae2b12814c38d2051418e8318c1f09ca23ea831c4df09c622f2830c0f90045417e2e88656909b069c426505d899232a282dc0cf0209416626f84cd194140063329000a0af058468e4d9b833e0f422f9c5f31b3541562478022a0a716a466050518c120e7432a504f8c0618aa7b4c5510bfe3da2826c1db0f353bae3fd8eeb1da1101620283f70ad9406e80d879e8ecf0b5c3b38ec2a0973b1c32a5049880e15b2823c0d502e141161ce8a2ca0871bf476150418f0e18aa81fc23704da08d2633c5130a2a319a81ec0f101d621427fcc4d71ff140ee26484df17f540e601182ed206f12442f850359d8636041ea503387aa3ddc31550318b522ee2817cd1d03b63ee2816c5510b6e169a815c4d5193940a61608280a0471324636501f840615c280dc7891da140661698ec2a02f1654665501581d603c4423501383ee15c2808c39b1f09403e0fb8572a01b134c26a8970a017134c26a8c2ca00f07dc2b7500583ee0a02801c1a70305400630885d89fff134c26a84bf18293fe626984bf116d3fde26488d69feb2a842d48aa49fe7069c72b4fed89a613545364feb89aa135c43d4073832a01ca3adc0cd0eb53fa62468d389e4b065c7924ec58bee3b127f2c29d1ff937063348dc089ef11fc27b4717851e1c5a385c0ab0e15114e2348452835706740d54e878c363a1a6cec2a91b393f8e1ce8ed49ea301ac31c806f1ea13f5e3358fd684e30a8c1384fe18cde36e2765c6671d953f7e01f87928ff31fe47eec06b00da34727edc2a501393f6617283369faf0ed479b4a038c36280a130c25b04c13f4e32c85349e37072c78d4fd18a6204327e7c6690bb13f36022810a9f93210c42084d9109d339628684a48c17182c300860719c93f1e77e811a99ff02b467f4501890e14027e0c5f10e963ed62ad80229f670fd42134eb187920f1c1c28e9e83af075c7584fb183ba095a7d7c1cf04393ea67ed816a9f4b19fc36c4fa3898a132c2688c809f4306f474d81ba9ed33da4315437389fa05c2138c37304e13e760c680ab1b253e6e1868d849f3312b43834f9786ca05ba7c7c623067d3e3618787009f131a4402946a18a421a8435d4f8781520a1c36f8d930d2200140294f818bd615c27bdc6770c9a0f7c2a54f7983961c827b7c28d1edd1e663cc8ed084cb09947aa45259f2a024a008c52500213dc637d8ec29edb18543378eb89ed3175c3c24f658aa615ba6edc2930dc5372e2fe86529b93071c7a2417f87363bba0bec17f1b9605f46ed417f82fe05e46e44f5f86c21cb23cbc2d70f2d3d763b382f49eb718443328eb89eb3084477e811c9eaf0e7476a83cf1e9b1b5c3d14f49870a0faa684c18f1a113d1e3118b749e8b0a1c3904ecd832606547664f4384ae09441728f3d87120dfa1bcc37902dd3cee0e3829501253ce601b80ad00cd1cd600d80211cd2129a398c7310e693cde30e86309e4f19f437382449e4b13b40b54297833a0a5c8084f238326032408e4f21809a066c6a84f1d880a17c278dc28d04213c5e0eb82509e2b066408e4775832603240bc81310ee91a062d286809e27101422b4e878e7a2c5433486371a8e37047438141065612142fb84a31d02160c2f84f099e121c521bec38506f93c3e7878f11109203ac4c34f1181ce03c446e4f0f90ee24ac0748a869e131b242784f0789e23af675e81849db718ec1c2864c9d97170c30c862c9d8b1214760c6230be13a6e33b8e9a9c2f18741da8e169d6f12346b684fe9d4b154c2b64ea385c603ec184440f881e105c0114ea1873a0f4274ac1f306152dce5b980569d23143c29f4e8d80ca08e2744c3930cc318643304e87890a14bc30d84bc9cfb06dc1f74e7983f615ba71fc2d701ce0bda353c4690d4d387e3c386fb1f71183e3078ec09c2f19ac2ec4e078a1e13c26dbc3611b7136d66db8db51c3e05f47034dc59d6e1e7a6dbcdb71c7d350e2fc8d429b8314bc2a546f18a2613c234ec48d0a09009e01380550d3a1bc26dec60305b60bdc39983149b77180c16d83951d9936e630a85269aff0e346bf4db79c2e05fc7004db582f205ec6f94db38c3617626d8ca07022909ae37d826b05f507760ee81df0be136be03682851aa136a603784670dbd369e1bd816e86d30da43bf4da58076019a3ccc7990f09368e24784b7080217c26d0c1391bc50c6676284f086230c442e983189b3f14bc0df46ed8d4a1bb26cec58d0439366e337864c8ef3026c0dd403380661de26ccc2a30139365e06180c91bc91a4e33d86929b2b1c9c1e84d93809a3d226c8c0490045363e334862c9b1b14bc1e14d8b8ab2362631085f084df0a14158826f1f89361e06a812c9b0b)))) (q (q (q (ReplayFast.packedGroup 6 0x14ac0864a019402283a77bc5ab139d110e77b8442a36b096c1e751b38a56152a8d8c411091212a28d7c5b30b5a2d524e3c9cb0b56271a8d6c5b30b5a2eb28d5c6470b9d26e61ce839b137146a61cd836ca34f0e5451851a5809215b28c9d193168613645af519389aa464a061c0c3022d468e1518256a0434084009511982520cea570d11909be2b8237ec6fd05e94686387877f09d60db28cfc2ab0b9546763048d48a3370e6c1e84ec185ba3b028ccc49101bd465e090815295d7115c2824ae781923e72399cf1d0e663522570cae115ce135457551958c423fe42f84b3ba2fe2cea889c39b15750bb688982eca327137c5a0519181360f1281bc623206d44de17082e300453fe61738ff8a247026c2e54ff985d2008a45dc8bb116a138c5ff48bb89ba135445d4681852a1a027c3c04f1f0d2cee59d83a515b5319e6338ff8a077448c81d91371901463e751830905c2008a8c3c40f230b188c24882e90be144868c391852241463669c848f891e10a28c5c6231de546260918334a23f447c581511b89aa2afa5cfd11b173e2efc2698bdaa237446c26c84d51731461e6198c9509a6335a8c2c4d909aa309a826d051209a19528c1c39511393fe6634851918e53a7e7fc8e9ea3032cc41d28ad0a2ff0e74826c39b1595034606880d30be1406e7dc839b2099387e16c82d7158532be70f8ed0972717fc65748a5a036372a44fcb93113e136c26088a497272ecc5c984cf114545ee2d588c4913f227c2628b94a2ef45ec26184dd11d9301e603917709b6131460a4c05980a136426e88be980b301427288e0a2fb136427288d693bb45f44ee84e510b945f626684d110ad45ee63684d111c145e65c984cd17650bce179849c980f31bc47184cf180d45de46084c111dd0f1e04d83c6a2eb0fd42155173846e3694118517186a634c28b7c50f1fc545b68a98302a2d70e741e751698a5e3b2a8b3c79f20a145967a68654a0df0e748379050877b0ef42e38630a2c723ec2688c9ca2bf13248af516189c623728afc4e311d545762648c6aa2b716bc4f951598c3e17c47dac5591f69455e2ad8022a2ab0d247ddc6751f75454e0f581f90045454616b86090ded453e1ae8d30a263188c898514d8b5a2f8250aca150b5a33728a5c6670b8640742e74a1b8b6216a450d50c98b624322474c4dd098623a28a4c73305ed451e22886850a413d7616b8f5c8633181c23f85190632195a4dac9b50b5a2aaa8a2c3610c5d450e7f18ec71e3945061a88526a27f3b4c6c0cd8105ed44f61ac8740a2772dd421751398a6a12f274fce9f17f6132c45a5133a266303426288baa26f1384603513589b62992501c66b140614cc32d51338982136c4744e9f898e138446b4d6f881e15b21bfce9f1ade0dfa898c34d1de544be0e89110a25b13c428785d8a25706a41ea510f8c36443a894c5ad137942c685885b30b5627da858cc3b0b5a279262ccc5921613e3e0918f8ea21300f41194d898bea154c6c446f188f61bc287cd10921f1449e0fe8572a247448c81d512589aa136426e88baa247135c26d8c24a243320c26f8c08a23f2c7c2698aea9d070b5c301831282830504741511ba2362eda88eccbb08f632027f6cfed14da2a9c2698a8a9fdb44747f684df14bd447653284d91509446e26f8b92a2332bf426c8ae6a077240446084d311c53ffe88d8fff2076446288dd11f223a446a88fcc69190213345ff511d89861364606511b984a1304651511998de131c603511789922982438c87110ea134454843e987d2089c1f5487189c61324438511585d60dfa500c86509962802889c4e30992137c45b42ed85da13442728c0c85db22ec26688e885d70bac1768022a2230a64128510f8cd60ec42ec510d87ee115a859c5f50c760bac2ab85f0943b28742d585ad13e5287650e85b318c9318e8598c62a217188410c85530b2144262d685ab13d1441e2098ea4a20b0b941dd837ea207099c78e4fc18c323f0285bc665216d440659190ff8b5e2bca87ecc450b5e32a287dcbad0b66275287ccc530b66283287bc4c909be304a87ac5b113a943be31d90eea1e7039c0d090428ab718842ad85f0a1e33a7c1bf82a304a143be1728ec4a067069c81950ed899a3272875c047083943a62ab81ed0add439e243850b094543962ab81f10add438e30f85f094270d345094ed98d7a3b62870c3d11e9a3b5286fc0e11ac143762d58af0a1b718847e050d98b56310286bc4c918814356285848721a7012402284a88d131a2431550d185ca0e0a3cbc39d0f2d269e2d489a694fb16ac53e46538b6e18143294a138432284a867c1a7208543362d78aaaa19703a443e46b18d621e122bfc5510b6e15fa864c5a913ed431e78e8267079d431610a8334a1870b94860c621067542fe0f0856ea17b185477050bba17626dc2d88aaa80a30b4402850bb8b5216b44da50b992ea16ac4c450b78c2218b2847c5ff211d3c7616b82f48807100c78e50b38b5616b44f8502b898640aa7ecc4d519a131662d685ab1361261e2d4898693df42cc4f74a138c423f624f7ca130b6216bc4f74a13942616cc62c50b5975e16ac5f34c63943616cc63150b38b5616a42d689eaa16326dc2d98a7a8083010404050af8b562e8a856c5ab0b5230e2855c2ad04f142a62d78be0a14f16ac5d35043873a410a852d0a3199a) (ReplayFast.packedGroup 6 0x2faa4d9c139027a04fc708491589aa294426a80f112bd24365df896501e22962429d03d11c920e641c8853122a03ac486485381ce03a44d9483990b620e40788852814302ac39740278142009a440c2951ff521fe43f8880a07b40f48658930a4fb02cc23a4ac387360e74561527b81b605ba8f6c0b923d949e693c898109b625aa93cc4cf098a25a20bec13d02f9444e1ce9112a4ef2c145b483951781278e2d989e2a4eb16c42d789daa283185c8a05273834e3bc2871c48521c53d763018f5ca4e3086411b526f882635c46bc526d88262dc26a5c50d1a95350e33a8d429e9b3d347f1526b858a173a11fcf83047d360616c8d80a4d308cc7b2821ca4cf096c6f745679bd2159c6fa52658a6e498e28485049a2f0e3468b4507891a141a930c0f90242055a80fc419203d09fe13f80b10101497e1c781f304f145961cd9165233549761cd92012335496e05a8da4a4b3180c7be8f1ca4af1cf48f08dc0a4ab2ffc078896ca4a702cc68549a7934e26a2928d07509fd402e691873c9a43180c6904ccf9912402c667524f89b2493a600cc1f20163002927c4df18f5493602885ce91bf31f427188dea497135426e88fca493262c075892ea48f171c2e751d7869a475a922c2bd042a08da921c4dd11d549062e287cea47f17142e7523d86a63eea855c3951cce0f3c11d90aaa47719ac1c683b51a2d0e0612683808f0700643c15239854e3ba291bc2011ec948d605a81bca46703846a25231846208cc032836285630ac47f751f98bee18e48fc47318a26372a227c64b04f9102e1f8844f0e62102a917d02107ee004a916c4851a7148ae6a3850d2453011c2515227874a0b6c1b552258de60aca599c3431665488e15287ce85270a4c1075221854a095a90ec349043208c27a6cf4d1d41486e05e854aa4330d240d75149803a04127f8c0c9022d354e1a48d5285633fc4158506188763eca77dc0171df53cee16d836c9bff01b40358dfe84df072412d826e87c737bc6f483e31bd93bee00f841c9a93008400f82ef0e9527ce06a812893e30ff421746a38af63cec37086a30b31273e4e78bdd1162068c4b349cf939e268c0d08902939f06a40d38850862f01340278316937b0e3416082788cfb164c2c044819e9619f424080c29227168477d435f82460562089c35f13ce044c4f884c913d2133423689da86bf044c4f8835f13b6165c2ca89eb13da3a947b290e903fa136427284df13ca21644f4841120c2351a1afc11313e20d7c4f6859313d611b44f489131a9e13544f249139226107c08989f106be27b42c989eb21d226f44f291cb20c126f6089921b13e1244e08989f106be27b42c989eb10b2486408989f1090a104c6bc84e313d10d7e1af89ee8c0f0124102435f822627c4752841324362792089c11313ce3db44f4872d243a26c41b0834f06be21644de89cf05ae3d6c4f9839d227e039c48941138e5a044c4f28361098a2162089c72d243a26c430389e90cde3ae47ad85e10bf6185c4f98ce5137a038416b836106be21644e7811322923522303c72d243a26c47ad89f31dca26f416b836106be21644e78113073a181a90ed21d13e219b490e89f106b23a2a59cc35903f6487c1818647167215ba90fc5ed0add487631789ed0b2616544f589db03f63a142b784130bda279426e8859242b0d5c90a521b89aa11b44f443478c2e0d1a317ce7913dd0d1e1a3862ea43313744f2521583f643a4742856f060e0fec02380f7004546de2f58f130a09448e2f785e309791d462fc91b68a4314840b38f330ea139de1c59214807b0b3c33a8f650b9e15cc2e59123055208c4119835d007a39da90bc3850f9e0faa1a0c3411dcd48561a08b32a4270e34164867507d5484616d8d13072a1b0c7c1836ca22b445406a80228e6718243994dc58c12371476a50a198b64282907c4b709660772906c2a1013933ce21d8cf2a41702cc040801b08b9480690087268a03142c28052098152015a903c6670bb1015634b80549df7158c39146078c0e371477d4e8f8d9a3a3a7b8cf710f39481676387faa4070e548fe52018e1e47f28ffc0f11d8547f616c836ca3f705747d351f98a161932349c69300ad47de3338f36a3eb19d416485cea2e302041404131826247d21dec66707793b361c59170941f14245074e878a1a3a1a353c06f0d4d34060c58ecc8483063c68040838482020a8fac18d018547ce36e869700a6001c04951f1858a07cc11c51ef88c6061a8f6c03900cd35f61c78d7c8c3318642e48630a3d7078411d827aa297452c33051e98ada43a420751e781e21fea8f2c0470835478e75a87faa3c30aac3e751df83724762690cd210c55477633486370c99476e2e3865aa3b30edc04e4d819b02466a73cc5531cf1475e032812302ad47562898ed4a3a70b4411843398672087c19f51d1823e0cea8e7c555082215b211fc23f0f3547362b9856f0aaa106a520c5951481472e20c91269b5b36b400949c7a35e271a8e4c33b067208541e251c789b2130c60b458b8b1617c28e2c50f0a9521fe1cd887ea3873d940fe878aa23f0fd47fc4ae195c2447a8e0cf750b2246fe2e28256a37b0ba40bb51bb84ae026c23a445988b2004a5c9c2e52315182e3058b92a37309fc14082b904ad46de16e8d8aa0970e6c8258fb8a2f3138c61b4b95a2f2130c26c8b94941f)) (q (ReplayFast.packedGroup 6 0x161400f8017003a09c423492a31bee15d425c842719e64a342188df51b8e37ec68186a30d221a6479a86870d2a083c1598599061a09642af812b1be20d5c1024271809e02a41e080d51bca01ac2c28d510d0e09c46f984411b8e08b43858de688830f0406a8de500d6161400f84b9085e109c2ba84311ff509c605482711bf50f0602b809b01aa379404a81951be601e40cbcdfd00e71b846fd4057813a49941e08dfd013a007c02b846b1bf212e4238842680af03546f2818b00e6015c6fb809d013e4a146f5804f00d61614060801f003a114479f8b73147637b2039c3c11bfa4a149478dea80af110432783c11bfa11a404e809f00e637cc9428deb009e03546f28585003e065c21784270aea10c435385c103161dcc6f38f951ffa024c02b8dee832f110432783c11bfa11a404e809f250a37ac02780d51bca01ac06b8585095a3aac6fc819709da1144342852888830f046fe8469013a027c0398df3250a37ac02780d51bca01ac06b8585018211040928eab079237e41b281971e563c92220c3c11bfa11a4220809d013e01cc6f992851bd603546f280d90b0a030400f842f0aea1ba49078df887830f040398df301b2035c6838d050b12467a374c04f00d6065c0b48451061a3cfc1e483651e490f0604e809f00e637cc9428deb009e03546f2806b0b0a030400f801d0cb237e40cb84571bee119c6d484511aa21bbc79f8f1f1e4a0d9412b8ded00ee0c341e083cb057e4492039c6e901b2035c6838d050b1201ca22ec4e908ba37da039c01f1e5203546f2806b0b0a06549428deb009e035c9538d510dd60e4c00e92871bda072c38b85ad00e54a9e9528df908ce115c6fb52a5897210ba374cf290dd237f2951c0d701aa11ac2348df91bee3aac4f846e981aa37940ca8393250a37ac02780d70b0a00749438ded03960d9c37482490b4a37dc00f84568dd301ac2c280c10dd23dcc79f8fd502d611a427492a19d5237da943c2571e7a0942942cf7901b2035c00e8d071a0a08747a1c5870b1e17c22c2d2a10b0a37f41458fda8b1737e47928df68b0b0a0c00e809d0b0a095c9428dec8b0b0a0c04e92a1003e005c00e8d071a0a0bac7a18585043a172c16883bb250e37ba2c2c5850b153d0e9508283003a03742c6821d0b960eec7a190d0a5430cc46f5529f818205bc6cb40b7853e02da7e3c29f01390a4e1878fc705254a6611681371bcd0a5614a88809477095c22e836514753d166d08dc6815302ac0548de7045a371a78bc28b056d25360558f448563371c6f983cd0512029c7b08de90562096412d8f171bd9088e1118df08dc302746cc8283054e0a746f68deb1bde072c94f80930dc21a944a685a525314a161429267817e37ba7edcfab1bdd08b61168567844a37c2116c43d1bd64a847ed8ded039637ec95180b5250a36940338de90ace006c01284290aea3dbc36c867f1be2079c1169266a5434a84951d28504854a866fd8deb1bfa37d421992810d4737a42b386a28f9b1f3408d4fdb816a3f6a94fc57b00f237f2007c199009a0c3c7ac8f6b1f163e5400782109eb3002c0068f58a53b01b40e58f44a53737f42349299a0ea37da340c4690d014a5e7e281b0a52b06340c78de3065a37ca7c4c2851f113f160978135024e378a3abc28504b60ac43ab8fc4a52710e4054869100b604fc932c0bd1bcd0dee218809f017a02e46f3837b1b8d483e932853883bf006401081df241e465421752919be2087c6f4528f8af637ea88dd2811bd139d60078092816f02dc04e432b86564a3c6e1c1471be10cc6143828d1bde370c6f6432b8246341c6828145223637cc195833116ea39d2947c15b064637cc88dc123025e0c340468d071a0a446c6e3815b064a0ca418f8deb22762dd42ba8427087637d46fd8fe70d223cd4149528d87fa39d26c8c74b1b214a2e6838d051fde014c6f48025039e00ac011874b1be94a266f883251bc54a1e1448df2a50b05446f852839bde08b46f84f8984b60aca7bcc3251be11bb614882450dda16fa6c1c3211be12dce0368f788e4336146f244fd841e05a479a80031f11071627e8ea880af0a1c0e28007039637b4151825104b20acc3798f9100ae371c151816486f704fc02d42718af6093c036806b001a37b46f2877d06f60a8c12c8252849f0a1c02787211b923d540e281cb1bd209646f682711b06093c1bb90f0910315ec5b98880a50308ac6f8527f833a06546fc84fd1bc92dce001800d16e527ce04481991bc612e44f9812f028a016c6e346e39bc63684371525f8cb2467a8c1cd9f1be13d8610f8df09b3f460c6f383d7028e03540958de5032e06546fc8df307b23d846cf83c6a307062c0c88de51bf2456e25c8d86a24b0adc6f7511b829237c2865c2d1017208e281dd03b117722ec89284e509be236a5f2c843108e13544274ad795ae218c2d988cc964b16c48ad4ad78b6216bc42c49d9890a12f24e6c4dd09c631ea4e1c2c524bd1ac65ea84d5177119f684786b10cf912de25b89c30b6227165928be5072a2e1a4e1c5b1137726e456b83a5166d26e61ce839b158912de25b89bb138a0e944ec44b79372270c1ca89cc896712cc25b81d8916321fc8c188b091173ebc11c487f90fe222a465c8610b66232a59acb3507362b0c1ce911a966b460426a8ad5074a2cd233ec54f0cf938465e08bdd09aa) (ReplayFast.packedGroup 6 0x344429b8fd30b1a12cc10e81531ac211c4772903a816f02343808f8d1be20c346f986590eba0f241ed8365016e365c6f28d110cb2025429b8fd3095a13a47d48706816f34146888fd309f23b6a046c2a9055637ac7c68df280af04d4158405580ae378c02685851a0e341406c80550aea023405b8deb0b1a37f406e8de500d6064c0b28d510d0e1a6c0608df3044637bc78b839d0b81030602b8de3009a02346828d0700aa02dc6f580dd1bca064c2c2806b02ca354434d8fd51e6616346fe82170b1e161c2ba80d9061a030400f8017003a04441b282eb20723d0c24a85c11d52193c29c858a82cb015405b8deb042e3ca2088c3c90c9e1704352809d013e1aa206ec0db01ba3d0a05bc0b71b8e01542ba80d9061a015c6f1830f02ca37cc6f88089031a064c0888de71bca0f646c28ded1ede3cd4348820a82cb015c6f180d9061e37cc2c280550aea02340b281971aea37ba0cbc5850152023402a857516e637b402b8de301b20c3c6f9830d049e065c03583cb0e41065e054824f056e003429286f282cb0a741518def1bda02a45b940b781b2015c6f1819700aa023402b8de3045a379c0c681650aea0a7410b82a31bde37ac6f680a9253902360468dc701b2015c6f180b7032f37cc187812b8ace37aa05bc08d1b8e02e404e82ab2535023602b8da1016e023410540b7803e030404a80571bc61a447a08117095a109c02a80d9095e37e40958def016e11bc8a58536816f1a6434386911e6a023402a80d9013a065c6f5858d054e48346fe8df31bda3c5c1ca80b6832f01542ba80d900ae378c1878f6f1be636646f6412b80ae04ac6f1405580ae378c060801f085e10a4256843d1b8e368402a8095011a045c503822480ab036402b8de300aa37bc095d01d017e37cc222830f1bd5015600f8429087a371c6fd80571bc602a402a818d0332379c6f980bd00f21b846fe4055803e10a4218842f095a015c6f18585018204ac08b8d931d2e000c02a412b80ae368208cc12b1bc5036602b8de30b0a007c00b8197084e10a4256857501b2371c11681650172379c033818d042e04bc3e68dea81b303646f780a9003e065c21380571b42046474b869704171e046fd419780ae10c40cb8e970d2e10f46e3820b1bd63eac6f78da10152016a112c43b1b4237ec7f38df4841710f46e381971d2e1a5c35c8f1f086216140e280d91bdd071690480070415065e02b8de3003e341c68282251be6071404a818d0326379c6f2822d01b603746e38119085e162405e81968233015c6f180c1095a368408c41c580ae378c06081c4844b015c6f180c10332071608a812ba5323d1206cc0571bc6030400f8d75053e0a6c14e82991bfa37ac6f98ded01b237ec2bd8f1b1e3e10f435c8dc71b4233e206cc427085212b42ba8f151dfa3c6a05bc0d91bde02dc08ec2231bd502de02b8de3061e072c06c8def033201b402685850182007c08e86e70e3a3dac12483ab0b7237f414f80b7013a371c05d8de7026a3be206cc0571bc60664036804d0b0a030400f812b1bee03646f5830f023a1c747b583a71a12119c1e58de70ec237e206ccd051a0e03646f280db01ba3d0c0958df700da007c00e842f08520894256843108d20dec6fe830d1b3904ae06c8de501ba036c036801f003a341c682812b1bd63d0c2178429044a12b4218837b061a36746fe846b038a37e21bdc0571bc606642c280c11e2a1acc35c8e971ee6095434b83ab1a12379c1168dc706f619e4124437b8c9e16e46ac8dfc825703646f280571bc60664036804d0b0a030400f830f023a1c747b583ab038a01dc6fc86dd0a3e3a5c78a411d9e963e5408e87711e35036602b8de30332030406c816b09d24a8406080571bc6066406c816b0b0a01b4274812b1bd60c3c0e5801f06f610bc2568f8b1e4611245b5437b8aea1a0478d8dfd0dba490438f8d091bcd04ae036858500ae378c0cc804d02ba0dec2288e971b5e1a6c00f801d025637f411285751d5237dc2d285be844b015c6f18199009a16147b58f91003e10a42188df1044a087c6e38ced1bd104ae154858d02550dee02b801f003a0dec6ce858d05d24664217437b9bfa11a495040d980ae378c0cc806d009a161435f8f3f1f223d2c22880d91bd60dec154929a86f7015c6f180c1003e027405e837b02ca379c2138f991b8d04ae10e842f061a12b479140d98d7e3e540e580d5861e082a02bc5850182007c06a8de500d6015c1e0812b1bfa0a7c15582a5055237bc6f98ded1bd602a41b3804f01b24a946fc84571bee3c942338f2a81b304ac6fe80d901ae341c68285888257015c0958def05320a6c6f68deb08821b641c185751edd0e0e02b812b1bde0a6c6f580d51bca0a746f982991bda0d9c06b83830b6a007c2178eab0cba37e46fd86510af62e22220c0d51bca015c0958def053a37cc14c8ded06ce0a6c6f581cb07821614060801f1ee63ccc124816b0b4a1172095c12b1bd611046e3804b01aa379402b80a90782026c0358585003e085c951842f085235447b5812108621a1c7c8805b09da04fc1e581bb1bcd13b60548f16888303546f28057025637ac1538df3054237b41b38df3045a379c1e680a904de08846f4412b81520f0406a8de500d604ac6fc846b0882371c94780a91b92446a220c3c104e20a5621c8dfa84e30a546fd412b8152))) (q (q (ReplayFast.packedGroup 6 0x1dc6f7805b07960aec007809f0106371c029808d0006001a02dc00b00e6378c007808900b6001a046c00f00e6378c02dc18d24c9001e03b8def00e6378c007809f0106371c02586df1ed634947c386911f2a001c256805b012610c42ba842c811301cc6f1800f013e020c6e3806d00d6023c6f68de51f363be2005c0731bc6003c04f80831b8e37cc0cc800b1bde02ec6f38135011a3f6c005c00f013e020c6e3804b00e6378c6f9819900163dac7a580891bd60c3c0544089816e01cc6f18df30332020c6e3804b001e027c00586df0d2203546fa8089004a00a406ccde9039e01541fa8022811302dc0398de31be606640418dc70096003c04f800b00aa022469240d58106371c01580d8801702dc6f980731bc6000c006800b1bd203643488f3501aa3d846f540d9801e027c0418dc700aa014c044c0bd0111002e0078df3016e49940418dc700d637940378df7001601cc6f18199001e027c02a8135079a3fbc348869702de0dcc38c8f410d060d946fc8707252e14541d440b79be6003c93380b700d63794005830d00e6378c0cc800f0106371c02a80bd1bce04d408a86b904aa062a05bc30d00e6378c0cc800f013e020c6e3804b1ed63d2c054c0731bc6003c04f80831b8e012c02a80bd017e379c6f7833d04823e5c6f240a7823201ce00780bf001e020c6e38def00e64a4c6fd40738106371c14a80831b8e37bc0538deb01ba1b3c3a78073097237e46f780a71bd60a1c0418dc7095a003c04f804b017a379c09f81910a7a03640d88df71be20f2c1e68df306460f1c327852309d23aa2053c055014e3de409340a79bde01cc007809b0106371c6838d05024612d425d84b903b237e410e8d9d0aea37f46fd846b05164a4c36d85c10c9e194405e8df30eee056a03bc0bf001d01ce02a812d02520cac097830d001e027c0418dc71a0e341405e80bf1bce056c6f7832506460ca418f8deb1be644ec143818f0aea13f202cc4c909aa2eca007c0b700b204ac6f582870106371c054804b001e37ec04e82a51bda01b40398f6b16e63e442ba8d031d0237d2039c00f013a0aac6f982a51bda04ac6f580a7033a06540c78149086237e46f28de700ee217c4f9400f9bf601cc0078df700de37f405b8059025637ac14380831b8e02a4025857b0dc237cc05386a71a1a05a41ce86ef1e2d029e6f98199033a063c6f18df91bce243c25c85430cc214da039cdfd016e01640958deb050e020c6e380a9086203741388dfb0de61dcc2bd86e11e2e17041d08df2801f37f405b8059025637ac14380831b8e02a40398df3001e27c46b684311bf6029c44084b9033a37e2007c12b00b237f40398df3016e37ac0418dc7015215d4007843104e249fc754400f825601646fe80731be602dc6f582870106371c054844b095a003c6f184b91bf206746fd8439110101ce03980b7a53601640958deb050e02a40418dc7016e029c03c8df2816f020c6e38059025637ac02a8d071a0a02dc0938129061a12d425c8df908d6119c6fe8df71bf60ff404e8439054a37b403b8f350d22482468180251bea3fe486d8e80816f02540418dc700b204ac6f580a900aa04bc195812d097237e42358dfd1bf610e403c80dd1be61b3c6f88147016e379a0a4c1991bc60c348c1412b813a0a846f682a91bfa016405480831b8e37ec7b08de90e5e3e242d286f31bee3e448868d031be9047612c81d680b337bc02c8dfa81133f146f34059823a01642bd8fc71bf901666df8dfd0106371c2228deb201202746f68059053a3dbc6f986dd1e6a1c7c34286910112020c21c8dc68113016c09780891b41020e9419281010637f405c809d1bd204ac6fd8283015208b46f3857b038e024c3be8f9504b61bcc6f6870b054637ca041c0b9013a02a4156822d1bce015415482a5055637ac6f68df3079a4a046f4823107c609bc041830d061e378c0a48126831705bc1b28d0882cb059494a830d1bde02a402a8d831be6062c6f88325064e0c746f1928b253e36c20cbc34d035d062e0b29295061a02a402a836505ca342438e82551f223d3c94583331bc5059609a928881bb0a1c05480551f223e5402d81c5025e33bc6d040a79bc6066437140599b8e02a46f7829b1bd60a7c6fe857b053237b47b786dd0d0a1c7c14e8df3014e379c02c8dc3011301540948127095a12e41868df90ca20a5c0d581c306ca13a406e40599bc636840548def053637ac14e8df3061e0a7c6fe857b053237b47b78f350d221b7474b808905260454256800500b210c421b8fb31be904466d38de481bb05dc6f240c19bf610ec6fa8dc700aa37ac19890751bee03046fe8dbf1bde08dc68186911e6a03746f981111bce488c6f68077061a0c3c1eb8de2822302a40258055031e03643718df9097233ea06ec2ab1dd103660c88da8818341d46fb8deb0662371c21d8df5086211a4060809d1aea027c05e823704e2379c0c78191031a062c6f98df91bc63794191915a818337ec6f5857b08d20fc46e3802b01361b846f980c11bda0a646f782370152340c138869103323cd46f1820f061a367a060c1cb1ede169436c8f351ee64094348824908a601641b2836709d236847858de4816f14f41e681b0811b376c6f540579b7e379c6e38def016e37ac0608dc7011a015a060cde71b8e02dc6f5808d013a043c6838d050cb2) (ReplayFast.packedGroup 6 0x24b415a8a951dc20c7452b8295154a184430b8ab5145a0d0628a832a865328b4195892c863b0c741a0907715560a54552832909aa138c54a8a8910f234dc24283251a9e03e46974341852a2a9419ec4df14d5098613091f48667170c7eb43318b2a452c557423d8a1e08f2194c295154a132418ec65f156508f611e8295095a14da11ec295154a2a5418e887904aa2acc26f84d514d62a2453d823d00b6433211ec31d10f22a5412a8ab3052a2a9426f8a6b09aa2a242428325156a0ca41988a2d047a24b424285f7052a2a941958a5700ca0b3c930823903aa107c0114331945a24b455a8295154a0cac1ae8a568657069c7a64329863a21e454a825515660a5455284df14d613545448485064a107c7fc8327869a34f491c918a864b03fc20a84a6863b2a5418e8295154a3afc2718ab2863b0a545528a570352138c5598ab51dca28b482290e085e7104c07c80ff1a5e15b215bc40d09450a861b08634852f439c8868d2c852b0a5455982a1056e21e42368a6b052e19cc26684d9152a2a24177d22d1a8e121415ec1411af10aee90d8f04856f11b453582b715663db42678a94856f11b42728a6a8563470c75242a188da29ac28684d9151104f62fb813c847b24b431d8639047a290c0b08a9a853f348c2e7429d99ea141214bc46d14d629ec2a082951566143c33984cd09b22a54544852b0a5e17dc54d8ab5125a16cc4db8d271486058411e81c51d360e6c52b42959eda2a542368a6b1ebe133c43c429381e2060a144ccc902c226b2141c5a921e909c65e080f112cd035e06b82ee84df0a0413d8389244109861c68fbb23c234c212ec25d099a45f212ec25d09a213745fd425d916a130c45b425b9d3e44cc5ff88db099e31a20a0c1410a95095630a9144849f0b6417c424982c206841ca8ef11a3e3cea120c4851a8a128c11fc04707ea1072117c3931e7508b616d877e844b14c47f442238e720bcc3bf42178bfa0b647dc86fd0df214f4347420f9b8a1e743d186fb0e1e1b5c3fd919b0eea46a2105c3511b7107fe6198c270992305a0f6c2cd07dd075e07380eb12b5073e06a855d1d66006408241c78cda49aa0e2ceef0f3a1c3c3a28ef483872dd42134085815e02120d9c6771db505160a2833483631d8c2ec41ab81a641520ccc1b31d9d05661a681230c46086408e8e73067617a42ed85ed084a44e48ca81b700be05620cac2dd0ea2455a0c7c5af0b56337a0c5c38d23f105a667a869c82cb34bc100857082af00fc04040898402192c0448d63061105262fc9137204217c208ec61f04323bcc8c48123172617bc2f485db0bda4644212809d232a0a7402f811d045d051e30d86670c6104f63398d7a827316bc2d48c4c826b0e540d08d20825b121424484268257199c15e9246825347a48748d2f081e449a093cf1d1d8e4142092c38f226e0c2208cc637090a351425180ff01f210947fc8fc081b304642ff8cb701b2180c588910b196a04642d78c488233180408c80d90e7a04945478603160e17fc64c80dd2216325c2d889f8824b046406c873d0c02180c58385fb0cd218c41df809d024a239c27284711815049608c80d90e7a18043018b070bf619a431883bf013a06d4030834d024a03840ad41258c06180408c80d90e7a2c1c1a685fb0cd218c41df809d00c20ed45e185ff193208641c985d305ee1bec3938f9f079d046606c85fd023233042d48cc6823b011401d8156823317f43018b190bfe442c661411585ba0d148c540d98c0217fc30185fd0ba617ec06c8c9b1632330c08a8a9f198e04642fa85531eca3a940f08049004a07b42128a0900463fe4092903705ea0ce431d86f9072608fc5bc41198bfa414a08ac6030bfa2c641a185fd0bfe330c2e286031632180464d85fb05ba086419d8425024a02748a991d282230e3c6ad40dd871e07cc59940d98b8617fc65b85ff0c023264239900a81ab007c00d8104818303a40758928817702ec4c180e7150502ee07480eb124d02a67d180a909ba138c63440b7a496237a054cfa319463e8c26b8c6e8127024c48088e3097e23ba053c2e52379025604a8e13027a376204ac13902663742049c09311d2236a049c4d51fed02361c2816e8113104420c84a1231d020e20980779ae2129a039c35723e1016e2ef8d3680af3b1c76a40559f86466c0558dc916e6406a029d2271f4e091412e8166805716c4508402983fe040c184402583ee3d92007c0cf02e1002e43f88b1073a0e94446400787160d02002c0771bde00141448df3050a37b41458dfd050e37ac6c18e70800b003c05e8007010600946fb8de700e6378c6e3800b1bd600143488f411e6a03042258d6d095a15d473a8706804b01cc6f1808308d2119c01240059bce002c6f580731bc6020c6e38135001e00a404f805301aa08940028df51d023ecc2ba84ad23e63a5c383400ba52201cc6f180831b8e04d403b8def0052003c04f809b1fde1a4434c8f930d0e00ac6f68261001637ca015c6990d0e01dc6f7800f013e04741594029800e0c340148deb012a01cc6f1800f013e020c6e38da11df100a600780831b8e02f405f81651bcd00966fe80571bf1001e053808d000d002e0e48756800f002c0038deb00aa003c04f80831b8e012c6928025005600a406c8df480ab0154036806b022237b2003c0730106371c6d0800f013e)) (q (ReplayFast.packedGroup 6 0x20cc232849c851f259426c895684e3191c016820b051d00b602b83890a5e143c1c7838d04e20cc401642f982c211ec370402d87120e3c1c68259051e00b44b2895b09b211b44ab402d85f22b4c0168ad085f30e9417c8bbf0dbe2ed217cc609074a00b4527865701e23dc2147c389071a09644eb8b3109b211b4596402d88f6058427887470e9a0b4c36586d31f4e19e468e91fd15b60b640788833051e17f417c86f7005a244a138cadd12ce2cf452d8bd3178209c423d816109e240643a346e19e123cea36fc16103891b760788b668db71a9c7a686d9943e24cc0788abe8d4f291c4aa80f116d11a8e518894301e22c12350cd8d0ec91a760f481f500451a6605d88d901e221ca074c0e9021a219a074c0e701d228e234bc4851af10dae5c385af16b1058e0cf91c4802b02ac1b6836b02c6072400a46958a1e36ca348c95b12ca137441f468f8c961924320864724363e842a546858d0a492407480e715151a16471884f01e221ea228c4511a8d1a068d38a468cf328cc7d38a208cb303848eb465183b23e3a327c17f1f7e112a319cfbf2351182e48687fb14b1176e1ca8f3a8b83191c93545b9a33649dc1e84567834e466a27ec64709f911762f682e91add112626e917880af1174224838900ae188c246864b0c8e34a420f85cf08e201e404e8457042a141493d833e88bb12e422e451f9c8e38ec7218e330e023772224c38d0712015c22481230c96147c83a869c8a3f147c311848d0c921904323927b16ea10a42b385891f96173a2d2c8fb0b5223fa2ccc34f1b71112622e852b00ae11243238599069e40ea2cccdb92075163e2d48c648b0b315426a8c3c8acf19243208f43067d147e325845289f311ac1b944eda3c60a4a274c5b5038d0cae203900e82d32da426a8b8e821b04344a580eb1079043607880e71125015e2248169071e0e241c6864b0c8e114c2768057165e163c51b8b4d129203c486790430ace2d4202bc4ed09f20e241c6864b089205a41c7832b09d20e945d18a4b12b20434078850f00ae1fea274c64b08a62ec2195c4ed09f20e243258453089205a427484ad071e0e54195810d0a1e163c107c39505b6083c7f1410d821a057467e8f851d2642fa195c169071e0cac53b852b08b90cae85e864b0712114c224838f06562adc26a8a8c865713b40b4838f12461174287832a89db0e341c4838f02d2112432584530a3e2bdc5678aed144a24dc2768abc8a3f192c229864715ee2b3c5768a25126e2af457780f10a56152c0cf8d8089db03c42764453891a14c42298fd089f31924325838d07120e3c0b48449091a161428f85a9175a13e42c7cc3d12fe29fc5ac8af701e20b5c1ca82f70df21bec7c1872724060f440ae81a7141e31522c2c38d071e05a422483890c9616145678ba31496256459782d701e20e9417b86f91cda3e0c76a8fa70a1e42422c2c647071e05a43258389089216142c78aed144a24dc55e80f11b02067c0d391b315dd163e2d4838f0b1e08f2195cfe306561e7453b870f23f6283a2c7c4ad04b2163c22e850f1fc61e7c3d186e50dae156a2c7c39d0c12191c37c86fb1cda1c9c32a83cf0b1716d42c3c2ad0b9d1616578897b14f230e407890cf2086313c2b3c19f2365147e2468c5d09f314c428f84f88ab70b5c1ce919d1eae0f4475782f70a5304c4055828719e113f669484fc895f16a45aa44178b5208f20b4c4af082e35848e7864b0712115c0b4431d863a2f644cf81a111fd0c6e18d83c28a4b48140bf4523850a1c8a20bc4af082e403a28fcf1309fd105e20b848d0712192c756907502dd14560bc919a882f12bc32390e503ee15cc20b82c50f2613f613785ce89f312347e8927b20cd13b60d38d8089773f6464544b393762712257c45d0a5611242d785ab08d2333466e84a189aa321a234c64705691176246864b24a1114e30d8cfd0979114667a8a0e88970e6c8fe4449891a192c1c484a31ac244340b4444596c22dec26a8b848883178c2ed85e90bde3ec221bcf3b06d6064c77e8f6e882b17b42f185e90bde07748e0416f82de14121fec6030bfa2c3a1f1c0f901fe008a177c50d05dd0a5e285829683330d740cc43db8bee438a0c5c67503150f5e1a88d76879b0d843194029871e00a21e3c34924750e8631383a0878301a46ff43ab890a48aa1bcc1d12375036e06d83788753005c3ad43a78bf23b021d0c5fd0c15097612e8c0687070b9c2ad437b9816307428a8c1886e71a840614367911608da1a2c0af1a150cf60228edc86630d847f0419383263fc2132c0a504c90ca61fa8f18863b0c740d181a912c50c7642688ac847b0d145598295154a0dcc18e8879047a0cf41a28ab322960cc45578a6b0b262aac179c2f301050c761a28ab3052a138c552423d852a2a9455a823d0a2a2a542898a9b068a2acc19e84df09aa29ac54484230a162abc9368593155508f61a28ab3047a2ad418e8a57052a2a9426484d509c62a545448879245a0ca219ec34515660a54552833d09922a5219ec34515660a54552836706790dce26a8a8886cf0dec1c98373156a0d9c1a28ab3063a295c6908a2d077e3ba21bdc373156a0d145598295154a051c69184df08e229aa1b9c64f068a2acc11e8367063a295c14a8aa509aa138c5448879245a28b48228d2086cf0c7452b8295154a069c49643458cda) (ReplayFast.packedGroup 6 0x1b2c368818905f60e243f3839f0fd20992079c54b033e02540798dca812b1e8c04a875281e7152c0cf85b501e61c9c2c383d481e71bec3a282f70baa13bc2ce8ac8806f00b41c7800507120e3402b8f6d002a287c56586470c9603a4566850f006e02546e580e58b6a170204ac79d0f3e1bec39c878905ee0bec76885d503c215944dc85731eca101c563849d0b2a2afc9368aba806f0e3c1c48a1f0f323bbc3ce86fb05f607842b28ac50ae6439492984fc802b191c32580e9012a0e6c085850f01ca00542928941162e058401b844a802b0e6c072853b01c2351c00a40e59452246c36f8a2e802b00540788183160605e4327401585b20e6c49d87b50f66250449c85fd02fe137423d80e501e61e743cf87a30dee1bec38787450dae0bd4277919b1f860fcc00a410b8c8e192c2a5819f021603846a3817d0306250449c84d908da24d20c1c0f115f6058492e417d81c2351c5178a2709b211b4511410b87363604514891b145e058477885fd0d8639b47c186551aba167c14a40e98c3603a204acb19128628c404a81610ff61be437f8ebb1f061af468e8183033e152c28784f30b462ca2074c52f036102560708d470d4500e616d86fb0e1e0bdc79d80e102c2351c1f840378e2a1b4c36487a320be13c2002c005004f11cc04e85c50b81001600281230c8e192c1c684b90575001617786470c960e3400280270ec20aea002c057071e009c0028037005a0e241c6864b0c8e3aa4239854b0a1e11b46e0810902ba192432084290036368c3c98067007205f404a885102c223e204ac9b301d237544cc897f088e26aa01cc1090736166401c809513660c6c6ef813b1ba500e67e4827702c221cc29288f6804f188c1c680270ec2123a013c38f07120e343258038800b0e2402b8623091e05cc287838f071a192c32486410c8e09642a184731d0211b475486970852006c6d1810b0f260b542cc803900ce0a3c70d8e191b9a001421a84611366009a147c037005a0e3c342828f0c6605fa0bec853207a05f44c6448f897a11b4247460b82c231dc0788a9c89db0f447bb8ed087e331e40788a9e8407263426c897280730d3401c41c5840615b201cc03905d20712153ca9d1de224ba147c38f0d1e14bc81e8853131a039c546427782c21a6201bc6470b3200da074c1a11366373a01bc037069a03a213aca3909b228d2085c01f0036042a0bdcd2f066103a632080e907561a5c198828f1d01057e5c285a9171503a61c480e916ce226c26d846d169103a61c480e9112613942368b4081d30e2426c84dd08da223a01bc2a70c460e3c1c4838d0c96191c15d852f006e0eac6a380d5020a3fe4025c0cd239100de323864b071a0a9c15d838900ae05cc016838f0212182c0748e15006e3744025806b07120e3c30580e90212150c70e81a5034205ec449889b112a001426c815f241609d413b92531c56388c7108e2907e2072401a8692806f0e3c084838900ae05cc0748e1509da19e401b800502f6387233cc0b91409182e41e894b09ba254a276c64b0c92190405a8fa0854f0a9c04e8215231201e42e04039824605541af803902150a9e0da80b906bd071669e918b054e495c1e2402d8c820e341c4802d038a13b433c86470c96015c7b68d4701c21a5c74383ab04b2182c17b86f90da23e0c3c886e70dd21b8c4b246e985ee1b443c886ff0d7a1be475d8ed112ce2f4c7788161033e152c28784f10ba23bb2373cb3d1da2275a33cc2d505ae0b647628ab88c170e341c4860b0cf21a4659b85af165d182e1c6838900ae00b47438d4701c219047b681c509da1a5c1d587fb0df23e0c30586910dc72f445f5816123fa0cc459d4691805a3a1c6a380e1071a0e2402b81c509da182c3fd86f91f0619e4236869109ca165c2ca88ab179a2f7c0ac8161096647f2348cb9b0b522e7233cc4ed200d182e1c6860b200e2582305c5af12b113b614782ef0059071601681c505dd0cc688f8ec485df3a0434b41c5871e0e3432386410c920e2402b802d1eda29645198a4f0d2e0714147c5830b81071630f891f02c23a1c52d8d4707561214068810505de143c0e283a514420fd48ca402d871a00b4138cba30b562ef2016c02d0c96191c1c682bb06620e341c4838f00ae00b4138864b0c8e152c0cf825908da0a3c27689d714b2243477886c705a6479a276c4d9165a2924204c16101e213b2101cd2f040615ca138cf6d08122f42016c057071e0e241c6864704b2143c0168271114e2ed426e82b517a109c61388b31149a256c451816105b2039c17b86f90dfe3aec35e8ba323de13ca138c64704e20ad434842718c8e09c444684dd056a275a138c47b02c213c43a382d31eda182c26e91e710d100b6297838d0c8e00b4105827117822fac26c846d174109c61c6802d0c8e082c02b827117a22ed4204c4d908da2e5a138c2710a1e0e3420485d508f6256c0b0867909e60e34323802d04162efc138850f0dc20dc436987a31b9616745de46e18b462ef233cc38f071a2934323802d04162efc138850f0e9a1b2436987a11a3a372c2cf8bbc881309c41c78647005a082c287838d08122efc526895b0bfa0b640b084f10e8e1d3437b86d31a3a16845de440984e20e3c323802d04160e34287846d051e058427887470e9a1cec365867909b224345d78409093919e65248b9101e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192412c870f1cce3cec0628d01002a0f446dd87290e4a043c09981930dca448c74986b306263dcc799828d039609142d091a10bae059c23b906707e100561ca870f1e760014070864b1a8a180c29e8179130a126400a4027872a0b6c2568259004e05fc7a68f571b8a1e7405581310e1e1ae47338687050a0aca013c057000a03843258d45071e00b401c805318e620644c281610a3a146c901870f004d014e2878395042e144c29e81e11a4236ec2b2810f18ea3a4c2b74039950a144c541402d85b6180c0028057071e135424c802d152e24a43ef81610a3a146c7d387110e1e1e2437286f70e4e3b4475781cd0af245ac4a6919a805b015c002860301e226543e0851d0a360054013c3950e0a1c9c3c3879d1d0645ac7689051050e15ec02a40158e1e08b473385a1133d001602b84ad071e0e241c6864704b214ec01680051eda03a400a802705b60e5407280e11a8e01ec30180bb0072045c37d870f1e3a399c79d81c9018a340405280a1041e14844c180970932126c11185a100a502861ca81170e1e3cec06286fb1e3a399c0e480310c060b6c05080f31e9a03bc8d040f38c96191c0cf813b0a9603d428786ab1b8a3d0409840a1872a045c37d8f1d0e1e399c0e486030c96191c23d849b04461684077819f0a96143c0508f5681df1684301839522ca34847a6846b0aee1bb201cc64701d203846a3807b007211b41014039895a191c07480e11a8e02ec3018395078600e407883f10e0a1c9c3c385b902c23a0c1e7862b02e6067c7c28207055a36d40f0923124a630242198e5081770e543258647017624c454f8a8d02c20be479d850f0e1e152c3938d9a8177180c1ca853b022e1c3c7338f3b014a2494493847b06d2168411e40a585b6180c680816102f202ec8b28f4d09f236ea03dc0e11a8e0e54323864b01d20f0c256817301e62adc54e892f0fc62a2c30480ef02c20be424d8fa70a1e147428d8e510da61c3c2a5845524a61e8c393819f1ca6380482683d308c60294145807a81e703cc64a80f1135903ce342812f072a0b6c30480f3233649748b28f4d0e4e182c4cb91a10b3626a2079c39505b614ec0cf854b0a1e3f8c7ab8dc50f3a02ac0c681310e1e3d2c79d86cf0c1606b2072c015005a009c1ca82db0c8e192c1c68389000a03a47b68057095a0e3c07280f305ee1be437d8e6d0e063e0c3938e671e763f7414486091b0241347f1919d1f8611ac148813715cd03ce55b8a9d125e05847d387150da61af43d182a702c63f8a072c015005a009c02b83890c8e192c1c6800501d212b41c78259012a03cc23680e4822f192c32387270f3a0f440b1817e81e7180c1ca8d210c56067c3c387850a961c3c736850f1e7605fc4988161153d039612c84ad005a0054013809501ca180c1ca82db0c8e192c1c68389000a03a41c780f309ca165c085811702fe143c2a5819f233636ec39387290e1e1b9421b8312822f2ab40128ab082170b6c3ce879f0e1e1b941898437062903ce12c84ad005a0054013809501ca0e54323864b071a0e2400280e900ae0e3c537892114c629a436f82c50b9e143c920854a81cb0e3c32385930b2a299c064c1f7058a15cc2e790e524a609ba04ac603072a0b6c6de82f70df21bec3818f830e4e3a0c79d83d1079e0a1c68080c9026e02ac6788116804f00541c486470c960e3400280e91eda00b41c78259012a05f430180e501e6291c16b8eed02162d2c2ca8027171105062e28d10821749b41b540f39a8e121434b8141073a143c77787a30dae1e7c372879d0df63d5c1568799095a156c23685cf1a2228d42e28a4081cb00b400a86470c960e241c78f6d071a0014074809502fa0f0c02b82650216042407980e50a1e152c0cf814d029634841e88de10e4a10e47548e6d1cbe054482840e587120e3c02b802d0c8e192c1c6800501d200547b6809502fa0394079c60316f2291c5b482d71d8611ec77686f90dfe175c2b086c10a9a2e1c824849c81cb0e3c323864b071200b47b6838d000a03a400a809502fa096407280f282fb2e3c52290431d86067c37c854b1cda45ba085c0e502150546236859d168d042e7b6838f0712015c04a802d0c8e192c1c6800501d200541e1817d04ca389c718810b06c6143c2a59223033e05447128d211ba63aa421c8e2f0b4611b45a342658c060e74340927716f20b5c23d8ec31dda1be437f85d70d8215342b0849d209212ca0becb8f148a3dc4828410b871e0e2402b8095005a191c1c6800501d2005412c860301e62de45238b6905ae3b0c23d8eed0df2175c2a68561200e2e1a079c4ad20a21e743cf87a30df61b9436b855b08da09d204ac389005a191c325838d000a03a47b68015095a0e3c12c80e11a8e1a9c1ce8609006e039432a879d0f3e1e8c37d86e50dae0f440cf854b08da143c2ad8274806f291436e8952802b3db4002802d00ae0e3c1c4838d002a00dc0708d470db100de016838f000a0e241c680571eda005450f8acb0c8e192c0748acd0bfa00dc2a5819f012a03cc32a85b524d503ce02b8389000a0e341c7802d1eda005456086470c9603a45668a1f159600dc079851d0a36152c0cf810b07aa1c9c39486fb0f120bec76881e10aca26e42b98f651d01042e1c48acb159a042c3c88ed108da444c2ca8597158e00944dc410b87122b341c78a1f1266) (ReplayFast.packedGroup 6 0x15c1c78039152e05841c68a5101ca04bc00a84ad0c9619243208259092e12146a280f9094603fc06280f3034a045c38287270f0e0f3c09883311456180c16d83130c560a1c01684e705661a1c39f41319a5e3ed4550908f1545045e38787451e760db451585d51c0e34e2079ced91de103161c98395021a28aa01cc057071e192c01c80c501e6137c53140f3a4da29d42d78a98818b015c1c78039000a031201cc0e500aa001402b838f071a00543238039034e03cc26a8a4c81e7191c1c6838f002a001402a80e500ae00e429e81a702c2192c3248641090a351425180f30726043451083a514b6192424286410c360e341c780e50c9635142518393021a0e246a483e30c8e17643188a2100ae03e40bb80051d3a439452981170b86295208bc6030b2619f41878e38821b03fc242862306620fd42f6865107c503ce242864b01ca128c6a280ff071a0e3c02a86490c821b7c52d861b07ea0f8c0ec80f314423fe489840f3871a0e3c02a8161002a3cec38a86bd0d92061c2798463149500e60b08ef10d861b2c35e8f830ebe1cac26a8039149a14fc2878513245a296c510861b045e176201cc56707a20e4c1ca8e91007248b46d98a308073289c04b803881cb01540028057071e0e3400a83890c8e0394433887310ea21a40b081a720061b2c35e875f0e56159c1e8887d072603be30d80e99d221762072c38f000a0e2407284e31479039602a800500ae0e3c1c680150c8e138c5288a97034209240b08ef114561b0c35e86231d763e0c39583d123360e4c55485d90a1e13c427985d506e203062d1823c80ab00141c7864b1252137c26a8921124a49b402a402d8b2e16545508025154500560138005071e00b43138fed01ca0e3c002802d004e005406084e310dd03961c78005005a009c00a80c10c4e3faa060ca85018221d200ac6590029031654b84d5150500e6546839b00721b7a00ac027000a0e3c01680151456135451340a18b5629e202ac92b0b5e248a016c0e10c963514002838d005a0054070862703ae015456888a323ae2e7a02ac38d005a00141c78914805b039407080150c963514078802d01d22bfc2d48b00805b07dc07280f10c9603840508d45005a0054002805707120e3432380e915fa2bec06281a702c21c9c05d85b90726186c02a863081d3028407280e701e2192c0708d4501d1031638786c501ca03c402b80050c9603846a2802d05b200541c4838d0c8e2bf457d81a702c202ec0c2818306e249dc038823b0c3609ec0d882ad0a1e03141ea40ed873613b2074c0e123ae45ec7b340e581c2192c6a280a1002a039426a84e31272475c42140e5800a03843258d450142005449e898523ae4052071c6490c8243947528553230d02962cb8595133600944ce40a18c9603840508d45005a0054313800500ae2b8409180a524aa1364639898502c2038c07480ba81c7029432580e101423514002925509b2261407180ed005a00543138ae10246188c323839307360e5c8908f3701ca03a60cf834d02a9039612c8057000a31cc40b8819130a058432385d90a1e03a416c818500e203bc1ea87270df61c3c3a280e481df0ab432385d90a1e00144c2805718e605841c486490c8203bc68e902f0e2a0784364827b09e20a9423b8fb081df0ab411d827b03c23ee437c8ebb09e6168c63f40e985b21b1c36182d31d763e0c072cfb909e213cc1b884830b46072479340a5802a189c002864b01c23514570862300ae00b416c864704b2135426f896917fa03b40d3816124ba448405d8393072e176428780c507aa03946898f070d8e1b0c2e882d30f123aec7c1862b1f7213cc1b880a50b461c8a072c2ad0a1e25a402b8bfd02c20b64038853f0eb21bec3878fb923d60dc2062c1a70d1502ee90083d0814b164c8a58c028143038431380050c96351481d40978c461762029c8b30b5622fa016c64b07120e3c002801501c2351436c919300a628e48eb810c802b00141c78389002a00b4029c4d5129e03c451e402d8c960e2400a80e1005a35144a5402d8c960e341c4838f002a00b4070800500ae35145af8b5d034e464c00a830d071e0e241c6864700a6143c28987651b661a9a029c64b071a0e241c78015005a0c3432386db0a7e1d7c36b83d5055a00ce238829e805b03844a28a3301e235145984015800a015c1c68015061a0384313838f0712192c6a28b9f006624545db8bb5149a138c0b088a3005a3844029871b072601ee0a3805588e2348a029c38d22962eec2c98bb9058a019409581f721ca49a2016d181005900ce4af84d512b500b628986de804f192c9194015802a0e5416d860301c20014256838f0c9609646a280270e1e399c79d802d1a420f446dd87290e4a1cac09981930dca1b3435986b90d760c4c7b98f1f0d3e0a340e582450b42175c24c84ad1ede165429f84e6805b0b6c3018395004e1c3c79d8d01018a399c37d8627027605e45f2802d062a1b9439483cf01560a1415986f30dea1abc34181ad09aa249407a80311e3900b60bc813b033e031403686fb01c2013408781310eea054c35986ad0cfe01940198fed1e3a00c40e481e70cf603d42b184830445009e1ca82db0c06009a00ac39505b6180c2568259002a009e382872706260c541e88529079d005602b80e10c9612b46a2850f004e0e5416d8603071e)) (q (ReplayFast.packedGroup 6 0x2e1206cc1a701b103a632387fb0df21bfc37d8ebb1f061af4393803702c232ec0d3856701c733243fd86fb0e4e036674483d0806f47f422590030726335c65d911d2259009e002801500ae11a4016838f0712192c07080f101b2069c01380370c16497405d8e89192903666a28c8081471fec0b086f90dfe3e0c35e844b1de2452c4e7402f872a1c342ed402d802a015c323802d056a265a016c015000a191c016802f1dc62682017c647002a00b401782b501c6269a017c517002a00b4017884f007240344c540398c9619243208485070603fa017c4e10a2e25c2016c647071a0e241c78005002a00b401780390146247448d883b072a06a41e887251cda47548a589308147191c1c68389000a005401780390c9600b423489531282213c16c839509ae44fc919898a8073187c75c89a0805f001400a802f079a2682017c12f0c8e0e341c48015005a15d425683cd12a625041ca914b135a182408591d4805b0ad44b24015805e137c051802f007200b400a8005071a03642ca859717ae00945ea40d988620b64313864b0c9203640748b9f09ca22a408c8ad50c063bb2074c62708622e7c052c485014903667758bdc814b39fc25140a3805e00b401c82d9002a001402b86470ff61be475d8f830146137c0528eeb1dda17442fd80d902c20db468e84f109ea0e4c28785a30bb23352052c057002a00b401c802f0146137c3fd86f91f063f7437d87271cda09642568095000a192c2ca859709b2139431480e9229602942928d8108960e6c7e18655032206940b0879b050a11ac4118f5481d3332c63e88fd21ca03fa052cb211206056466940a3805e001405184df09b22612051c02d002a00e40178259095a025416c80050c96192405180a5127a3bac77689a30bfe13944ce8119108d028e26f802f805a00e400a8057095a192c324864104b200bc051809501de03a4086843b16e1043624287fb0df61c9c49a810d1da604c4420410d872612142718d450946043442040e9890a1fec37d87270dfe1b3435e864b0c9219040d38ec90ace49cc1c980e915ca138c6a284a3021a22e2074c64b0c8e49b409c8b130c4603a466040ef805a005401c80a30ff61bfc35e802f00ae052c93980ee829700bc26a90b881df191c26a87fb0df61c9c37f86cd1306069c7648567072603bc63c40a3805e028c01680150072015c3fd86ff0d7a1be475d838d029625845e68ba902c23bc40c3853d08c613ca0a5c5af0b522eb2098c0ff09460fd41c18428822f01941af40a380ae0e34017802d0072005432580a324da2e442d58b9c814713545da87fb0dfe1af437c8f831d7613544ad81611de23474370853d09e500be016803905b200540028057071a192c12c811702622e645e5895f100e49b40b08bb708f6052c56a87fb08121be437f8ebb1f061af43608d0f09e20db40c3849d08ce06741d180a3005d052e1c68057000a2f2c325926d176e11ec01c802d002a038c5eb85ff05b21fec37c85d70a9a401a098c117000a00b401c801500ae12b412c81310296058460c80951622038c740900e829700b400a80390ff61bfc3608117000a015c325896d132a49b44c2847b06561272098c02d002a00e43fd86f91f063aec08b82d9000a192c323836d0bb6112c1c9814b026225b449e89a324da188c2ec89850a1e3b5a0a5c02d002a00e43fd86f91f060b641b683930bb6045c00280570c963064588926d18e6137487288f308ba04ee091834d1aad04c6016801500721fec37c8f8305b20db41c9844b1a3a1bfc35e8ebb022e00143258647030e04ec936813108c6343c2798695190504ee613861b0bb2143c27985a3184504c6016801500721fec37c8f8305b20db41c9844b1d760014325864724da30dc2c2847b0c3644b208bc02d00720b6400a800500ae0e34323811717aa266c65a81610ff61be437f8ebb1f061af41b685db0896061c1c98b1b19a2188c2ec850f09e6118c6274117800a0e342d78ba70b5e00b401c8015000a1fec3688791211e3144016801500721fec37c8f830b52001402b899f022e058465c411785b2112c1b683930cc2335201cc389000a00e4079cb510b562dfa01cc389007213545a685ab16c900e61c4838d0c9600e407940ff890a35141f183f5094503ce26f8b2d24da1a4201cc3890c9600e426f894724da25242d7895080730b143258d450712138c26f80f301f212142518047034e00b400a86490c8200e476487270e521b1437d878903123b0c17b82fb00e2174c0f0862b04f6159407f8abb02f62d1207fc48524da103483283e303be48b2079c88f24da015644885af112d00e61c984850c96128c6a28389005a00543248641021a00e40c4807101ca186c02a91131695039607c838f071219243208d49067a0f8c0ee827a80ab192c1c4926d00aa03165a985ab170501561c485af095d00e636382d30f123b0c17b82fb1576174c936862b0aca4192016c005071e0e24325802d147a135451c84df146a49b451b85af147d00b602a800500ae0e3c00a8039152e05840168a8508f603143618737030e12742328a76818b0e3c02b8005002a0e3402a80e5007229440168a97150a11ec0b08ebb1f06343c27885db0a1e28ac06287870d8a061c2318a76818b03cc69c8491018903ce3138fec818b108c551908f02522a82016c055000a) (ReplayFast.packedGroup 6 0x36e0ff80db03820a0c2648a650b2e2a82141ca610b2e2a4a13aca5f0b2e2a1a0ffc0db03fe21c410c862105ba0d0c151832b066d07fe21080db0c4208641a682b300ca49c411a82c522a642ea0b0cc090b2e322a06dc0db02c241cc27188ed0b5223aa0b0c0db099213442d2415b85b207847bf40db81b6398c1a6806524e20b1414182a481b70a541a682190c420acc313815b1ffe17dc096836b03fe09d41b680db06763a9c1c1895d1b1603947da8d9100be08d206dc96d05ca036c29b8b430a0205841448e4e86db16a487b436b89be165c876415b852a0e4c1a6821900ca49c411a82ad05a207841e787270df60bec070815a86d30074173911886630a8c19b91911f9645ca195cfcb087a49c214ac34d043218846b5802f0b8a0274028806124e1070610c86210529056e0e0815a85ef0bdc58a873d08de01e2109c485069a0194930832506be107c011824f1ffa084c11b411d869a047214ac5f905ba0a546b5431b8a3205fa187c12d1f6635e217ccea720410bde091834d00ca0d7c0db8e6f042a0cd45c98fcb046d06d60da807885df03ec01142cd859a06ba0c9c50903250b0e26884c311b90af62f5859085670ba48e840a38cd2028a153c5f70c7243543b642a5a29a274a151c44d01ba0e1c2fc82e50c76188410c833b07522dd48b6400785ba001c14980cd06750a5675381c28527454c73b429189aa32120f6c1b903d90a1e1ae8286851f121428682bd1a8d0a361c5923c830b06dc0c2416182ba05842808c1885130dec289851918190a1e33b8e7c850b0d7413041db99ca17840ed4277a1ee308a13acc1f0992303a137cebd09e9099624291588147028c316424f81360702124c5330bb10916536886b09a22982117cc2d117a1344607422d89a22fba071c3bf01c5088e30880a3216d085e88b8a64841f30842648c10840f09b4897420387762c520efc61b03b70ef468841d785be0d5c6be41cd870e47720e2c1c517e5072e12b9221054618c20a8d27502a107260e48bf30b522fda0e4c5af038b16ac61541ad86ae11320d2c3f909fd06761dd8a12832714b405180578a5a363a01ac057006906161ae81ae830714b4334854a82fb14c425e417b8a16357a0bbc2df06fd05a62958eb682cf0b5c304839d20a21e743cf906f0df61b945e783148267375c0998dce82bf0e548da8e6682b3121c7354151985616b44ef414d854611020a5c5f50c7642cc81c41398cda359a098c5f701a2127c19e412f9a4647640a3411b9eea09e208cc6430c920fba086c6750b9d042e034806f1c0503be30083fc81d3143425540a99cd212a2049c0a9012503961f184a6818318e406040e38cd21862060c5f1017712542498022814719a47e791e10a95027e1c78e94812f133426c89f480af12b41768c250996230201bc1c521ca103a01ac2ed11de30542708ca2805f178c2f68590805b286c50a400588d2005400289a7004f191c0644005800a005402b8469014600b40138389005e2e04325803501c6320201accbb02c2191c24b80f123ce03a437c86ff163e3aec7c186bd0c4600da017c02f002a11a402b8647198a16a40648cbe805f00bc0b08469002a0e245ab85ab171500be016802f01e2125c05181a7002a015c23483890c8e0a4c36386c30d7a0b4c39d8ebb1f061cac76183d10726027c76b86f10a1e00d4565809702d100d612780351a39027e8f38b76805f028c0d3801500ae11a4016838901ca31dc5b3816101820e2402b801508d2238c1c680a316ce00bc1a6817302460c340168005095a096405d8e3d1c6a0e641cb81c10236027c1618f411ea6392a017c02f16050396325802701c7121405280d98876128a060c0e701dd028e32380c9002a11a41c68be30b522f9a01cc0a3007244d454240a390d621d4269886e80e305842ed402d88d200b201cc4e109ae297a016c00500ae0e3c00a8389071a192c4978aa714b22a7452281a702c200b401c86c50e8a0a9c76b80e11a8a2a2a01cc015071e00141c68a59125e2a9c0d3802d0eb214fa016c38f071a00142878647002a015c54e8aa70a262adc30d85d9072624bc52c81a71b2a0e3c1c48a45125e0584387874506da0dbc2ea80c109e9009e00a800500ae0e3c2348027154e2a74016850f0a263b2c55b402d871e00542348389004e29140168057153a05841c68a59000a2a9c0d38743148a29641c9839b0cc22ada013c38d002a11a485a8005002a11a4016861f0712192c01380d9090a028c5c081a700722b2c8678ec3206a2e3c37f82ad01c61af444d81891a8a01c407284a28073015c1c48469002a028c5bb802d000a2e040d380d9004e190401c8b8f02163a3c37f410b890a042a01cc469002a0e2405180d90072226c2428641000a2e0401380e302170bdc16a8d8902bd038e37d87271d123b4a051c0d9004e001400a805708d200b41c680a3034e042c6c080e2821700b41c68057000a0054234802701b2028c077d1e324e5028e65d816101d22c7c01c80a281d33b0c0ed85da81b3009c002801500ae11a4016838901b203a201ac47b1dae343c24e84d30a22168c22f8569006a102a074c0e917022d9c26b889a81d3187c07440d9804e001400a805708d200b430f838901d22e045bb8b67034e03bc39383d101b205a40ac917e81df11ec37d873905f6127420385691d4a))) (q (q (ReplayFast.packedGroup 6 0x5ec4f783c901b63a9400390611d4a10648e78f652296154c30f84851a8e04c40a583c3245d036e0bd83c90a1a27bc7528419239e3d942fb800703663eb40ba84cd09ca43a473480db03fa21720bac5f70a1a06cc75291cf1eca452c2a9861f1a8e11446aa813102ea17142f48eb1245d0f2626f90f88773139426f88ca8673162c8b542b189be282a0bdc2b102f50be617b8278842717e40f981d706ae270c20a830282f705ec0e484d920fd05ee2cb81c8823f16a42df40df87860f242e28d548023139426c88dc800f004414c80070022452c1d383b8800f001c00884070c3a18dc2fa91cb05f2473c8748ff9042639a41f1811f0be20ce406f856b077605ec0b9440780220e9c20340a7814e0cfa207d09304650e9e1178d1085f308bc1a690cb0139044e8d681130b56275214ccee9045f0efc2e391f6817b104405e41ff882634ec21741fd8b66231a0e0c1fb1665051687481fd004502f62a9841903fd00460a2846d000e0e9c0a2850d017a00442398081058a009c80240db87c6339205ec017083207041174011800e05141d380db239e02f48e590e91cd20be40118ce50ce60a6422b847307c647b4067840f233e040c2e78391002204f2207d02121a20e4409e429984a2091c14c85ce873f0e7c62f85b314310be62fa855305f246520e0d1cf0bea15b42f585e50bbe07021d3c00705620e9a1cfc5ab0b5a044a05ecd55017a0aac6884145880e05140038129002e43a47348413081e047c742839f094d103e2038145000e04a400f91070826005c8748e691a6e177c217840b96e2142c89c440980ca0d3411c4407800e0f141fed00f058a009c0fb92530501012e6b2804a87f713542618c3e87e7426c11e43f196b613245af421b8c42171410d859087a7320c2648c70879b13542618c3f0b56328202cc059178a130c5db43c5a1f2135485843bd931e26121dcc0070c4e40ec8e7842881b743a41a182dd03f63a142b783070aaa036c8f243a7838a15b41fa83a68767278c5fc4145800e05141d5c1c508520fd42b643a98b5608f21d3c56d139215ba1cfc0cd020a011411742f7808209f2117c5730ade106469742138bea34bc6c8856c838b155421441458c4e001c0a282131ffd051600381c51d4a3d9402485530bea05148e7848521de4654917919108e907160e282b10427473c21341c59d4a3d9402485530bea05148e78485232a48bc15f82b30172110a0a2c4250835001e17b839f042607140a280070c4e11b41d3822f0b2a0ea21d3c4850756351c34b8efb083a04141fd83a71d4e48ba17bc39f038a084c00382f708da0ea42ca81c8875330a42668ca685ef143417b80a4874b285c2d98c5c85870b0c9218c6a838b084c23683a5075216540e243a9800e0e9461484d919090e962cb80070b2616bc5fa43a38b2e405a1b4c5ab18ad084e1cf8371073e13241098368852316d48fb421389c60e7c0a284df03920a4410983a3063f16ac466429185220e7c1b84291852216540e4839f063e13548b043a389c62412148c39f000e0a421cfc593000e0e662d785a918bd0e5e759918486f716c42d48a1886e3313c2d58ccc86db138c46685ab12090da662085ab19510cf62d58be0865b16cc620432b91f6135446e431f869a01949228ee8854f14243264199870a0eb48aa4145828a0664151c3b31a2106660a280bd86920b3c08681af030a02f4236809d055245ca0a2cd55033205148f08ecc828b189c6aa814503320a9c15182ec854f0d2413082cf07660c7c2428623013a02e48658237054e0cb47e989d8863f0a8c81d4199828a0d241678755035d05166aa82cf028a0ecc1a5809d033202e48134145859e0d2c0d7830f248a0aa40a2430f8f9e06ba166c4750cc60b3214ec4870a160a72177c1e510710ace33a82bf247e0272152ccfd0a0d0a8e1d98ee8852b17dc2f8863f094907fe2fb8e69232905860c78c5c8233457463d41038772027206dc10305dd0176242841d094d00be91484a4800f188410c80db084a00bc02e8349059e001c130823124e200ec7fc833706760ecc25a8423013a496c77f81190ed9017602e8673249a050402ec16101b600bc45d805d00a20a24120405d81b6058401788bb0b86017429a84850bee0864212863903fe3fe42c4405d890a17dc2128621097a0be42c1858900ba4652144c6450b9d017618f805c85070eac20e869684eb090c11941ffa1aa439c028910883830cf4254405d8b8a0274028805d24e1058621180da825b1714774402f8432048c1a6913123120a94861802f0b8617141e240db8c4e07fc151832b025a036c0b08283099a09120b0c2190c420a2206dc12d065607fc15180db03820a0c261830f04e904b619581ff0546036c096830f172904b6178832b03fe0a8c06d862702c20974286812d19ca128c06a90ea82c307fc15180db065618a410c8621069a0acc14a8393061e05841b487a30dae0f3c156927100be01847da85910b8a02721b4c6550b6a16442ac842682c3471c0b0433189ca305a195c1ff054611b406d42d98b522622151c2190c420d241678261243a49c401d82a3054a0da492d8ecd04090a961a482cf24e20a5403083b301390a8e01d8349043218842108065000e0da410241ff843218842e18661077e16442ac8ee9084d036e0ff80db05d90a2616e83430661) (ReplayFast.packedGroup 6 0x180c005862b0f0e1bec1ff8d47088b03842d48ec301410ffe301862b0f0e1bec2d483fe887f138c301800b0c561e1c37d85ab14ee38fc4bc443d8b520b0a21cc4d510e90c5618a887510e2137c242886b0946104c2d48876862b180c31587870df63b0c07084ab1a8a0bb42d4841304650b6e301862b0f0a1c0c16d8395062a04dc69043dba102321a165c55307b505de04d82cb088209e20a7cd2904f104d674386731a8e053c147850f001e3f8c09a838702ed0ace46882b318c910de2d68ef6886b3c3c76144338cce349a14dc29b043910ae2d58ba4882b16a486c440f8b5e2342203c5af18890ffe54989911c7e23aa1f8c5ab22510f4e2d989c0879b46bc4e54165871e17dc339850d027a349c8ee83c31ec6004a014c38f1d4605942b885ed00510dde21583ff094507162a981c4811f0244047410b80d6042a0a6c37702990ef6065848082ab0d840aa439f8c7640e20cac5f90329023e0478f5886133e940f342f78ce6349a15ec3bd09aa13244c042b789ca133447642b392fa2bcc154c1a11d410a7e7ef8280826b002c48589ab16522fa409a8b8c853b115c14e427b8c5e07cc1c789c3058a3dd420740df9d9a0d5c1c58fbb04f6037a142c5ef091612248a9830684f70edc3e7424b89b213944724233a2be458a096c1011a8d044e0fd811306ae0c1c07b812881df130c4c840a989aa130c5484073871a0b0414340158826403a005c007001603bc08c8014804b104c2b94015804a002c23680ef08e20054142838d053e0af200ac02508e2002c16280ef00e617dc003862707fa04b411981f503d239a412586410c96005405484a51d66034414f86248497002c01280ef058a04b423882f9053e091a119d2311cca0aa413d821d00321e4a096c00b004a03bc1fe8471058a01cc2fb80070c4e173c14491ab0c7a199c106842105f207d473480a91cca12940968eb306c6034411b8625087e2dc2054ce69025a0414011840d015104b615b84a481df002c0128471049604b407791f5071a0b1417b8421237d04b61c7823281df001c125800b004a11c4039862701de07d402081e91cd20acc09685c0856f0adc1f142b3858a0e7c144842320c2128a077c2c501de48c42c685c0849700940058471058a0e2417c824b1dd109962d48c9284670b140f98281138617e420a8fdf061108369188e6504f1046e26a902280e70094238800b07fa0a7c0394119858a0e3c08c89c2816f33fc119407380e602da077c11b246102de012846d01de02da08cce6503e6103a077c02508da189c211809280e7002c16280730712101c17c4073841a01cc012846d08660462039c025001611b4003820d05660f0c0328073058a03bc21a842105f20784020823b237e3dd414490750a6e099402c83cd07a60fc46338b3520363984706846314e103be012800b08da001c077806500e617042da843703c201641e683d307e2412c1f94437801617040128065058a16341194435823608ca1cfc2c5050209f40f491be841b002c012806500e611b431382b3058a001c00a842305f208ec7ba923103c20e7c10684330d62406c7fa84d5150d10ce2c98398856711b41c6828505660af2210c01903d245c217bc38d05ee26f2203c24b01390dae01b838f06d50e8e83a8502853f199c694829e857b0af48fa436b8402044c07b830885c70d8c1b3400b801600940958ee8828f348c0a34119a0560462170d085190d08363138445041a164c26a8b62841b2dec2c98b7c822717b417082e31add02de05b85930655002e012846d0015033e66d85a919c5002e50e8025041a0f14003862713de34dc09490e9082635cc04182f30a9a17b4742857321ce192c07080cf03c243c41d183630786002c08990f918b20e742718f5d219e450c72684eb1089002e00383c3037e044c87c836b00163fca1d1c64b08e2355415ed19f05790e7e1bf859309750dfe64784d519a50dee1bd8cda86d724dc2d5893e86572734195436980ca0d74086c2cf047208dc7d782a902190af633a81bd1f79099683a84ff0bc20af2005c00b09c62b0a109c213137e16a44e042138b5a16c4591420d93de0094883846d078907f6144820d23c20fba0d9c35d1d19053e295828e804b053c1fe80250391053e06d80258366009433980c9029d009601283fd09be0e8a0d9c0250b2a0e7a0a7c5950b2e00941b48cd880bf16ac52e4025829e009402f417b815e09f20bac5ab15bd017e02f81c8829f017c06d414b853a358206dc0db13b616ac4f040db8b5a16cc5fb40b39a8e0354141405f81b6017c33982c50282173a02fc0db004a036c02f81f301b6017c1c7817b1d4602cc31d82df00520dac2fb82648167036c02f838f058a270c10982811eea025679c823280bf0dac02f80db016605ec04a814b01b607d40bd8425090a18ec2fb82eb0b11052e04a81f5090a0e24162914b000e1094144869d05d6107425480cf06fd02561c482c524fa0a0202fc36b0b2e036c8a58007016612cc162825902f6189c256801500be078426f8bd51636266c6688aa116f6387c04a901102f21bf202fc2791eea08c4212823306c6017c0a7805c8167036c8fa82c9071a05ec2fb814b02ea18ec23a86630166484c0f481f504fa0ddc734858882eb036c0a580db23ea1714164838d03d2095c13e80b30565052e93e902881b7)) (q (ReplayFast.packedGroup 6 0x2c31587870e1e41e43bf82f70ac62e0c0388cbc80fb0ff403e40a992fa47fc61d407d802608f43018037001618ac3c386fb00be02a40a385af00fa04b20a3c013006e02a4002800b047a49640f086030c561e4436b862712fa314c0d38ec920663a841c982ad09be3194330820d17ed01f6301800b0c561e1c37d8ec301c23534387800524b207843c886d7215616bc4d28ccd1706069c76490331d420e4c156818f028e0a0413c8cff068a01f41268153222a137c20681c88153004c0548124825b26948ff8c86824b314c2648c448153004c2d78059a0ba333201bc3fd002641f2014c6670191004e0148059002600dc0548603001618ac3c886d70f0a39b43398a1d02230ce482840a9886e004e00981250051004e0148013014311b426c81c8806f19cc01b401380be004c02c8029025a42b2009c603001618ac3c386fb002642b42d585a920e247fc53c40138c06002c31587870052016434b80a908aa004a01bc61b0a5e077c0d840138a1a17dc0028673027a0bdc35080128053016402f8029078a0f2401b810113de353c06d4037801627bc62c80db24b20784012402980b2017c0508037005216a42d58111189e30dc1b584d917e104462d584df09aa2fb41b590ac8053180c005862b0f221b5c2428101005235342d585a920e2428c0d384df1d4234845f98c5d07260c94206861b22960524088855c814302841fe81ee814316a42d580a107fa313a050c03700b2017c26f83fd0016180c31587870df612142d585a90bee1e4436b800520e202840e49033034e49647618ec9064a0ab475081e101c20e4c1ca827918ba35343308b530c361034126855d073d00de0bb805f0b52429c26f85ab17522e4401b80f9010507be85181ad89aa42b20bbd0af09aa429a054c6fb088a358202cc05900be02a40d6817703de16b42d590b10986279a0f7c1011a9616b42d580db099a279a0bbc0a9078a06b402c805f020216ac0418176835b02a44f74029820200a2054c0590103017c1ab8080812f07ec0d64059812e016402f80a908da16ac53984cd14b902a605481ef05e6085a0f7c4df099a2a4204bc201001601640f7846d07fa16b404b80da8403002c02c81ef0c0618ac3c386fb1d86038492c81e101dd07be301862b0f0e1bec76180e124b207840f782bd0b5647fc0ffcc37099230d20f7c5ab02ee07362098f81094d05de0bb84df099a30fa0bbcbef09922fc209ac4df099a327a077cce50bd615ba02cc00b00b203bc2d48a9309862a1a054c0a91502132454240ef8c0618ac3c386fb0b52422c8ff80ee80b327bc09a850d0bee180c02c800b0c561e1c38786fb05ee11b40e484cd0b5226445498b6d1d860e542ed81791a4105d60ba8c9d09be303a0bac4cd039104d62d4809f8b56435c627405980be4274044909d00b2180c005862b0f0e1bec092809f0b5a26bc48891ff13a1027e0058059213a180c3158787013e17ac244848b028a15ba092c6730191027e37d85ab19ca03847618a4a81030e3c04f81d703e60b146be80fd050205dc040411183de0492044d21503f6487a014c089040200a408891b1083244da02cce63026a016488381fe826b16a45ea84c9178d01ee2438aea80bf017c03d888909a2139426e84e3161a2ba45808b1d0a1a2bcc93685af164501ee02f817500f6238460284d508da23fa03dc1cd0c06017c0058175115a18ac3c28e6d0f0e1bec03d8d4701c23b0c09a823c80f722b4301800b0c561e4436b831d11fe348475084df0726242c03d88be839b017c0ba88ed22ee0adc26488bf11fe103c937890482eb017c00584dd09c605d40e68bbd131231fc0d08d2107260e7458a8c92839b05d427184e500be180c00581cd0c561e4436b82db1d0e0acc4b782a918610ace743850d0c06002c31587910dae49b415985af134a0aa466f42db8c06002c31587870df6267c6118e3f047a314c87c85af062a33320e6c05f173a2f642868bad24da42a20bac4e309ba134402f860300162f246508c6d05b614342fb862b16de1e1c3c886fb0dae264c0d08e3f1d4208f40e68cb280bf017c0ba85ab110505d602f84dd02ea16ac576417589c6139402f8439087e111c286926d02e9111e2d58aee887f138c27284d115c649bc584443980be05962d490dc80bf017c161816500be13742d685ab13c9059602f8165058716b42d5885882cb017c27284e302ca43e428682c324da036a161c4d109ca0b0c18fc5ab17dd0b0e02f84e302ca49bc87c416593de017e1fe824507fa002c0b286030c561e4436b805f063e13744c381a11a423a841c985a905862c54645416580be1374818405f863e059402f431f863e16ac224431f89c6139402f90a3062a16ac5f843158402104c014405f8016017c18a831f0872180c31587870df60b5c92c8ec303c216a4787843f0b5647fc462443f90863d9424c8f6910950c7e18f84398b5621b218fc60300160b5c77680e11a8e16a418f8d4b0b560ffe46384cd11650c5602f862706c6180c00581bf0c561e1c37d831517ca0ffc21f91ff087110fe00588db034e39621ffc86923fe228a18ac3150c8a0324122c5a9063d017e301800b09ba017c31587870df616ac4ba8e3f14e1017e21f84e509a2180c00586270a1a18ac3c386fb07fe09146a3926d01c23b0c02f4245802a091471f896a87ff) (ReplayFast.packedGroup 6 0xe84339850d007a002c76887870f1a1e143c886fb0e1e1ad473686d7045a085c11a807b02c605fc2668b3e846b2eb40b18b54842f06bc0128215045a002c768878d0d6a0e8428685f505ee036c2668217188908b6016803d00163b443c387851cda1e4436b870f0df606bc01282150bea14342d985ab047a08d417b814b045a13345a38b9d0636306a116c22d037908d606d84cd13fd08c65d6897d18a6159c5aa421d8a1608720bfc17f12ee00c4539422d932600c40bf407b8b5601ea10ec16d00bd085e2d6857f13d9039624280e4842b143405241fd83fa134426688c283fb0cc4478417f969e16ac5b7416382fe058c8cd41bd88562f220a7c107029d06be1fe8183878a11b40c140a79e16029a01ec1cb007a07f40d781cb042a11c40de8d52842b0b3c204403d876a00f20fec46d035d07ee20884288297052c6b090e707ee0a720f5c9dd0b6607aa0f9c1f30992137c60b41f383e6309a096c12d21f106be16781cb03fa00f40fd8e17076a150c0d7420d890a188c091913884030eb48d141fd8692072a0fdd0cb08e907e62988e1682d314240b44197836e065a0f9c4cd194907ae1ff84e5045907760168c5883af14c488741cd8cee14e42a541cb802615cc7b2803d059e04ac874821d04ea0d7411841c1847a25f45798e3f11a106ae0d584df222d06ae54884cd14c9055e0eb81570136095a07bc67301ed06561258c0909ba230a0c1c0db09b242c20bbc9bf0b662bc206fc0df13f904fe0cd837282331d2c08940dd81ba2802089c1d519d5041e31b81dd0395040633583b70c3103ee8368c7e81bf16c419640dd81ba138c264885c81bb218426889fa8177328426888fe805b00b407d863b070e0b7c06f80dd068608648608ee7166603340f581f9032a02ec09f40df81be452c01640fb84f600b204bc0432371019e246906680c708840fe8066808f088419a402d80c6025c0168ee5008d025e89e804780c6011c63181f3071e05da031c06306860462031c359008e318a025c0230356033425e4047808e025c06e8012808f27bc74289ef03f6060c1a18d410096040408980472399012e4f781fb03060d0c6a0804700c60b74226809701f6012c08340fb93de07ec0c183431a82011c07d8d2f0add018e4f78e8503060b744f781c10c8217e430e874b03f60d0c6a08047039a080420d820d00c60272106c051047108062fc804701f6127c69785f083fb464419b41ef8a5e46320f6cb250749073630e83bf042a0cda0c9c5310c36114c32281b082bf138c50540df82be037a0bec5b113d103f60be80fd035226820afc3fd012e004c016835902be316c83d415f8026316c66e413f801e43c207ec8af02fa259206fc02d06b2025c0ef40898b5e2352032c15f109d00b6044802d00ca037c0fd8f6521d20732016c02d071e03f409f89ee81fb00b40c98089060203f48e680de83270224080802d0c9607ba044c08901be04fe0fd856f0bda0c1a06fc72d03250226044802d060207f406f90e90486073206fc1fd0486025c0168387071e08040f6846d096e06fc1e180df1bc204fc72b42018e5a00b4044830103fa011c0c990e92196019c0e64193812e00b41c7819283fb00b41808573071e025c3968192811300b43238089012e0e3c73c819283df0a1425241ed8c8e3a2a0efc01318c5076e600924f199d075e13f8278805b00b40f98176805b00b459c89ee839b08e414d8234805b025c01681fb032500b604b8303002617b42b7802c8327004c0164183812e004a0bec1a303422f6a0bbc2c52129057e48081a7115d054e337852681ef18e415340df802605f204bc17701be025c0eb89ee81bf05dc1c5835301be3b9c07b80a905ba01941678fbb02be08dc197815281bf05dc054806506a6037c0864177815211b40bb417d90ca16cc469417781520e2c1a98d3108e206f20a9c5f916ea0a4a0a4c5af18a902a61a98ecd02a60e2c74c80a902920c2a0a9c35300fe054a0afc2cf08860a320a9c3530716350c167867503f902a692d8152806b00d417680a882a73a64185414986aa19d41c5822907de0f9c8f08d54828f026c0de40ef8cee07b2054c0a909c2131c47740a99202133c65140898c260d6429340818c3a064a03dc57f1755017e243807b07ee141201bc61d240d00c622585150ff5004e018801315e60f4c1fe803100264402018c01307e20ff40b280138102017c0448013047a0b5c0a380810abe180c005814924b200c43158eed0f0e1e4407086fb0dae00dc13385b322d602a463281db235d00de009823d05ae002c30180371dda038492c81e1028e020448c80f101de27da0a3c0370026180c00581490c561e1c3c8870f0dae051c1e690f9072a399c1e883cf034e097c48c4149806e004c87d4147828e020404b805e8063180c31587870df63c743c886d70e1e057c0184147802600dc040823d0c06002c31582d71dda03843c386fb1e3a078487d81470b66099c00590f9206625f20a3ca0d09aa27dc0e6812d89be036a040c03713dd00c6301862b0f221b5c3c3870f24b20b5c7768031072a399c29183ce806f020401b407d8a12060a038c48d0c3605f201bc013006e0ff4301800b0c561e1c37d823d20f247fc1ed403780fa180c01b800b0c561e1c37d8013047a3b0c070925903c20b5c2fb850d1ac2339423b80ef0c06)))) (q (q (q (ReplayFast.packedGroup 6 0x28c1a681898026009c63140a38a8e19cc75c86350a8617d42ee8f7b1ebe0aea007c6731ace00b42a18547001e3594051400f8a8e150c236800f023b0a5c078c4050349003e078846d001e05c400b91cc81e308c40128f65023a03c40c4411d8a8e150c1d140f18346150c2368673023a332467389ad0aa208d40ca8b2b01e23254147842c823b06dc2a18547033e08dc5f38cc5023a08d4593411d9e9a410c28c80e1023a35146584237836e150c0d190b50b6e067c2d5823520de2bd211ad18d085908c61188ce9059e08c60dd82310ae6090c11c423187b20f7c116c5f501ee19cc2a381b2837711cc0dd41038206434210cc1d102c7058c128420f870a3c02100c531200100fe01f905a83ff008400d820483fb31fc2d58c3682a7178c0a940d38212041406984a283f700b4082411182220f9a0f6c225084640ea0f5c02d150d07060fb802481e311ec07887668367116432641a398c216ac670412581ce38fc0d18124832f0d246bf41958c1a1814595418994fa08f20bec02d082d006600c914882f70c7c609417983fa1a5c0ca40d7806a34dc04940af83a6035a020c0af0081025e024809682c744442f34133913e26cc93c81a10265058642d84c110b904ee1a4813a82bf3df417d415d871a0f740a841598bd6407c734415781aa1cd20a8c17b05f105360a6827c801f05640078ce4829f185c0a9413d8b6e08f209dc22f059e0ed41874135a1ce00f40fd41259d6a062208ec9a901e2324208dc40308b5044613e828103a20802083c2e9019a086486040fb87f607fa077c045040903b609a820e817b188c0918e73097a14bc08e40a1823603ea04ac2c103650216016800b082e16bc01881e10b52496457940598f06181a018c02d004a049402c8031189e435c02c8025024a29e40428c5d012a00c462784d51872121430e85f713de00140834085812a001c0448025024a01645d4897b0062313c0d385fd1da203b4819878716a60b940ae89eb01de099c13488cd069a38240428e54806300b4012812500b229e404a8059004a049401883a718b900c60448025024a01645d4897b02222bc40038ed100622d4c0508c41098630e42fb850d02a10286012811115e2001c768803116a60b9431d87910dae1e1c37d85fd017a0bec09d89eb000a04f40508c388277001c133868907aa0e4c0d0813b11990446088839d01c203c405e8c39188235846258519063205e47a641119d861be437d8e6d0e4e19cc08840bd81c203c46a38c3880b300b40128125017a053c2d58058829f16ac05e814f0c7604940128ca913de130c1c4813d190d053e0128095029e0e9c0c7414f8bfa16ac04a814f000e0494012862b211226940188b82829f0494044802517c100c63c387910df61c3c36b8030817b00b40a781570112004c31180bd090a17dc09280250b5627bc4d2800502c633340be8161020f199c69491f904f2041c0af910482fb069c00580ed17060b940ae4163801617dc7438d470a1a337c07081511dd62e0a0abc125004a422205ec157024a009405e4157824a00942d580a1190d053e0448025024a0cf20a4c005072105060ab91b8824b00b404a814f05ca05240a085f70b5e001c04480250b5227bc6298bad12fa0e240ae8c6508664414285812502bf0eec330863b072e05c20aec1a7071217f476884ed20661e1c1c982ad0d8a3cf4140815d20d5053e0a481410bee16bc04a80250b52057c4f78c650cce18740b18c45090a00140a741638992314a0afc5a9029216bc04a800701123b443c886d70461054617b89ee829305242d780950b520e9c6324149828214342fb85af012a001c04480251da21e1c3c886fb0e1e1b5c2d489ef047a2eb44be82f700622d520a0c02d0b5e05042d490871875050604a85af028200942d48c65187608bc26c8e6f039105062d78095000e3b443c387390df616a411e8c3b025b25f405bc0f105f615a476f40b38e0a1bec2b28f1c812b004c044c0892296025404483c702c5025601280b713dd02260448095004a02cc62782cf004a138c26f88cd03662fca077c6c50346039c1358188816702540128089016609841ae812c816702540128089016605f42d9815f15ad02ce2d982b102a10226005809501de02cc130835d0292138c04440b3816603be077826106920d7476887870df600b42d785a9038103be01280ef09c6137c0a08ad702fb0b3c0d94141804a0542077c5af012a05f2059c02503d9025604a80b3059e0a8c0cb40b388da009404a8e7701de05040f5846d0165050604a8349000e39dc012810902823c3c7164141812a39dc0778349000e05040848e5b05de38b20a0c09501de39dc0a040ef859e0d2433b89bd071a345c0778421040105062d885af1361025604a8163028247d204ac2cf02c626f4814846d00e6399404a42178cee46ac23991d90cb6150c1f54117869a045a02fc50b00bd072e00f8428813318e47548098835f121420541ad809a0ef20bfc02d0ed902de4de8e65059e02dc8144163804a27ba096c36d06e102f61b881ad094102ee05d84c909c623b201ec5f50c72121c8738383017900967b281af004a04b401e83a70395055e01f8156807b06bc012803d025b0ff4096407ba0b209da01ec1af004a085401e807b0b56311c2668bf880f732cc2668c30807b00b40d78025042a) (ReplayFast.packedGroup 6 0x17dc00d8015012e005c00e8623090a108c08c401d96e2353431f8ec5084601ca00bc017012e019400a801f0036188c24285f7008200747628401022500763118215037e017411583ed0096001c00e405d8c6e18ec031807e8083005c04b80a9042a010431e8349032e48d403f4041812e019400a801b0c4612142fb8ec50232073c020404b9b5608ac1f2404180ca001424284a90c8a010200bc06503ea121400d85f7002e362c00a841d012e019402581fb020e089c049404b890a006c2fb80171b16005402e4041832e0d2416080410221005e31f8485084a128c01686390c6e005c29a848500ca18fc86985e50036188c14a81e90095005e24280650c7e434c04b80171a8d025e00a801b245a025c04c8425013e18dc31c82830a69027e24285f71e8644c204cc5f7014a10a431f8f46812f019400a801b0c4612142fb8423083e044c2f2809920420a547ef8f3080e700b40e74065802a007c04f4015803604cc76280150389007e00d8623090a17dc00f80650246082c1a8833b0c7a076407f4065803e3514242802f00ca011e0168017802e041200dc5ed00e6404c00d807300c9006e00d82e705ca001404b80a102460d341af8cff0282011c114814c8143025c17e809f8062428204bcd4d00e7494c04b801b05d20b7404f8d47020a01cc08b80bd0429027e17382e5000a46e4174869d058a10341bc827c812f0b9c1728005012d006e17282e7013e006c002809701ca353417e8140813f17a400285f7013e35ec050800505ca093c2208ffd02a10286002809f05ca0d2491d91f9041a051c220815d1a2d027e17482dd013e351c2a2922d0209027e33a864505ce03fc0df40478456011a049c2e9090a128c31f8ec50126072c2c1828881271214251863f0bee108c1cb406596e2007e3228598802f10ec00b401d81fa019200bc02d0c46007c00b801d0096072c04981091df604d4007914b0a69024e00e801f07c63ab4174832681070a648a583aa81030214195405380a60204007809281031334029807d88da04e203dc07d098601ec84085a900f701f4261807b20fd01f603d841521fa01ee007805380a602842d580fa80a700b4005808301c201ec04f805300fa0202029c05301f2101c0948ca8813f16a404f807b05e6014a040c4c90c02057c046407b81060384016800b00f606ac2d48175004a078417d86d10f223b440f98175004a452c0f0808101d9020e05d8083214902ee041802503ee43e2041c4df099205ec041809309924292049c41521f9014e02980f3012602ec11982ed0826189c2d6900f01b902ee0798053001e09142d584d11881014e05d82b708da014a079c5a901e6134420740f38b52101a049d177087a189c007809280a7014c268817a80bf01240bf4055804e017c44b8899016a16b442a4029805a0d8a013c05f112e00a444e889b1132009c00780f2805300a402a4159800e18aa014c02910aa16b444c402782b216a40b085ad0e1e1bec005802d00a205a476887910dae009c44b88491f723bac2b381e11e2222ac4de818b0476415c47a40278b5200b40b086fb0b5a0564013816980a2218c42a8fb903c200920acc63b0b5616a40b086fb00160b0c01888cd03c207c401680511da2135492c82f50f0a231444182d51cda05646c488cf0b6e194c398850f052e23220b0c5fd001641020a4cf6d0291018e01d806282ab1a5c0d74139801e0722099c63d0191036e0e483fd01b5009e87481f7201e009c92991b880c304340308d22824f001c768411d89d2414207bc26d211903c633a80c8816b07dc09c408d847a16ac53b40818bfe057a03ec1e10061015e2968ecb00ad01e628485f280af01f4040852d0a12088c02b80f1005a01e41558d23036a3f9405a82e280af14b4284808d00ad03c629685091f9e02362f0925080f314b4334807d23be06e48ed809c80bf16a444c4051875221b2010c1990109003e236840500f2142407884ff0a5a01e4078840524c6142467b85f501ee18e4007867300be361c08e8021003e006c2aa91cf02de02348e6856d070e349c1ba81e11f9a364402885cf1a2216d42e286250c6a05541158133024e16cc42b85b302c1047603c840519ee109a02fc07900be17d407b8673004e3b8c63140f1890e0fe202fc11d1d4a017c01286270bea01e407b85090ada15548db900f005a05140b6839108da0b3c6aa816901e2497c0c2825c823b0094024811d00bf01e42438d7900f2009402f841102e2052c03c417182da05120b1cf6d08da052628b842c824f228446a886d024e220a051c34d03bd01e603c810308da006c0514103a34a15ba03cc1030ada19cc03c800f0a96143408ec46d0f15040e23681c48147154c214407988da01e40958d1080f314e4874802d001e17d433983fd02c601442e784730a82027403c85c50366028c0e58171020648640a440a39eda0ff4631867300a2173c239809d0b8a01e42da852f0a1e002c0098185114a39fc0bc400f8a861014051800f23c21014051800f0ce63f942e740a38bea19cc2a4822d23c236b42e7400f88e619cc325846d023a065400781b7014600b4874802702c60e44868809d208e4312051c00f014606dc0c4400f832a19cc2368473001e36940dd83e10b9e068c920810c8347385c92292710b95065623983df032a1de404e419587be)) (q (ReplayFast.packedGroup 6 0xfe2a981031eca17d400280170796004c310800b00de01b417280c120ea074472e403d800a005c037806d0bfe40b40ac88310f0e003c362882d1a2a1f1a001c003000a005c1e5800d8106004a001d14b1022000c3c387690e1e00b400280170796004c037806d105e011c2a883bb0522169a001c005002e0f2c00981590bfe014c408803f001a000c172819d0c6e001414c88bb0596418a006c627084608940f6803d20c5000e0248005002e0f2c009861d1eea000c16383bf014d000e7ba8057000a005c1e5801302b217fc186805d04a63aa412c800d00060244035806f1c823914184821080bb001400b83cb002605642ff881100a61804186806b00de0efc2e4865d1d52391404784b91c6d015e00280170796004c30e804903a23dd47d691a304e6029c754810a80930014005806f00da3aa472e403f800a005c1e5801302b217fc408805300ae2c5410180e302e600c4797808a802f001400b805d001600fc024904f0fdd00fe0028017013e02142d48127106e0ccc01f4049800a005c093800700ba027c418833300910176002800b013e19d4064805d1aaa01a40368f031a36382a02ec0250009012631585ff102100fe8478810802f027c01f8787005a001402480170109012604d882e802f1c3c2d48199002d011e3fc87e0807f19d406480050cea41d401f8219004900fe002800b00de01b472e4023875a0df41c282071a320f9c1a58040802f08f47ee87fc800b01e40028023002e00b43e440178046005c002804700ba01a417880630fa2069c02487a7037e039c09287cb069e01ac0348e051c7a00fc70e4049802e001401180630fa2345435e872b034e011c1b080490f963a843a087d480c7008c002804700c60a843d340638046001400b804700d601a40d080e703021b1c1698e3f1dca1f2a011c0471ebe008c2d687aa8047018c0168017008e0684032808d00463b9435e87d70e563a847ad87e480cb005c0d08063008e01ac03480e703021b1c35e82d30e5638fc17d806504ce44aa032cee50fd9018e02380630b620a84039406380c6005c023806b00d2068407385b103021b1c1698e3f1dca003c3f74063805a011c15080511eda1f7423684cf0fb501267728046802f001402487ae800b0254031804700ba01ac0378069002e01fc41487c7101620b4002881d1a1e11ec3a6826f0d96068441981870f5a1f94070838f06b6054c1824005808e005c03f882d0cde1f1c031882900ca01ac03780690a1a0014410847f09ea09bc3a6819f0d96061c070809880ff005c03f880d0b5620aa03fc0470cde018c03f876f0d92024c00785a9013716ac407409380d601bc4138d0f09ee13cc40d881f0a1e0054147407f808e01bc036800f014a20bc021c5af1025005e00b87c70f8a018c3df806b00de34d43a486b7008e01b4052401780ba018c023806b00de01a401680931052202c3f28d15034e1b1c36186bd04de0b4c75d807f0e5611dc23d847f09e60e2440e88210a1e185400a84bd0fe2411c0928ec31e3a0f543d680e103c20ab46a6812105020fd402180168127018c023806b00de01e468a86c31d7634d441385a9016a209203cc05d1012017404d4063808e19b4049809500c61ffc1c4804700f220b48fc881d097e0ad4410407980c6024c3ff8389008e019403c40959eb6011a031c09300ba0d9404a87c7005a015c3d887c100c602843dd80eb0f4a02b425f81930f7902b61eb80468143025401680a10f6102561b2814b0129028686f8062812b02540358069014200b402b808d20d207f2050c09300d601a440e80a10e2a1af441980ac8143024c7ee80ac812b0254035806900da345490886c31f063f741b783930126011c05080ad805a1f92050c02d0cca08043eb87dd2282132c028409580ba01ac03487b9005a1f647ee87150d7a20cc40190df030d024e023805d00d601b404a80a101261ff44048d5d0e2a1af468a81631055024e04a804700ba01ac03680ad017602c43f987d906de489c1a38092816301ac0368d5d016102ee04a80ad1fba02c62d587f4815b011c037806d0e261adc052d02d0a2e2042050c06b00de01b43db87c501421c4c35b85a9205a1f0c4088f65246e078481787b081430174035806d0f6e35743dc40958712011c03280a10cda35a4284850b1056206c25f80948143011c2d585a9016a203a04fc809013716ac40040998a1a03a4672925308aa152c27d810a812f03ac0fe4095856a207a049c7eb07361fa2045c09d061a01ac03683c11c92022c05680b106460c8428f407f80d601b47c1807f100a20a46ae87f680ff3e0c75d806b00de01b469a84f51a661ffa039c00f0f5101967868f5080c734fc7ee405d8cbe011a024c5ad0f89011e40a85ab106901061d781471e91008e68a87b0800b001400e8d2b048100762118023003a04bc04d8ee88047007400282c908e2355412382f8803b42f400a802308260072011c02d1a9a006c06a8023002a2dc432282b500520b142118fdf089e399473d903e80472dc41628d4d004619142118fdf08e2113c09780f680470b14002829f1a99006e00d8d4d01f2008c04a841f0d39008e00d8b710c8a36dc807801f802a007600990a08037104c24283250651005e01182eb070100562428623003600540328097002e0074024801f0bca011c14a401f80ca) (ReplayFast.packedGroup 6 0xe0268002800b001401989ee801f3d6c003400b8a2e001e00283fd000d00160028c62800f4284002c031000a00b4005800f03fe001c00a828301b61334013400788da0016002800b13dd001600a801b00ee001400887870df6001c0f080150c4e104c2b5801305ea0b5400e804b1d8a00d200ec015000a15ac0f080110f0e1bec00982f505aa001c1a68dab1d8a014a00dc00500221e1c37d81e101c20bec009c00b03b900160028012801700540028627006207dc00f40058036002c0028015001e19d40cc82cf1aaa007417991070082172a00dc00b002a0664010801b00a5008601082cf001619d4020800b03323ba400e402180160664236801c80170084012803d001600b4011402588da036c01e80110f0e1bec016803103c200ec2728024807700f400a814b0a1a002c00281b70076073201ec005003a008402980150826353c02d8129019a0552010c9ef001700140e0802d00620784005401583060ff402e8183004200f4170801500f900f626a803d008501760c183fd004241fa013c02101bd008e0118c58804b189c0138fb900a1008e33a80f100221e1c37d802503c2008c7dc89c6802b0084218805d09b200546434043804216ac627400b801600848448043195e0312010c5af00be16a45d68021095e05f4042803102b6004202fc0610abe189c02f83cb003f007c0294061810a00b40088787210616bc2d487390df604b411e405f8abe27ba01ec4d900f9006e02e801b010a108c0bb8369007900a656c860e803b0174007801d00ba0704009805d001e00a402f83b901b5017e1ae800f0cc611d4166820f229d0176009805d010a019202ec0a9010a26d406d80a9059e0e3427284df00a20a1c046405985ae0e7437e405789c2036a022c263244d006605580188087063c2c78c5c807b0c3400940378d4a1a6c01e8043009e0c42015c0ab0322006200ec02b01b5005e2588044802b0054029400d801a3d6c644400d805a005c00887870df61ce40068037003a015c05b823c80af16a4006401d803a00dc00685a9213100de00682d9000a007400b80110f221b5c13881fd034e0f441c9878f0d9a3a4401b400d803a003417090ad003a003426a90a480571364015400d800a003200ec3a7002f004c002c017001e005c0028061002e0164041805f1dd222ea00bc13b00ba018c0408017011200b431b80530c36015a00bc017003a014a02ec13b00ba0da400b406388da005a02ec1011dd2005e02e838d0592005c031806724264764239803106f2427a033c05d002e1f3a031c66b0762485a02ec05d00c6171c688405d82760214313802d0c6e076c0ba861b00b9018e15f821680af121402b406180c214c4029406180c6385c042806100cb002c01881e124b2059459140639c2e0214030802d211101862fa802d00c207e40eb80710a620a940128f13015e019a030c00500f5017e1ae914b00c23552019c66d0a2e3ae42ef8e810ad900be62185ab195900a6041802921d204ac04e82d1017249a2014c005005e018c8a580830cce18dc09591cf056a051404e82d10f9e02e41b3802900ca465a017c069005e199c019402f80c60014333806b23f2121c285802d0c6e439c01784a500be0194082406b801e199c2998063239e001431b85f52396070c7fc82eb036101a603186670b9a02fc7db863080cb473c1f185570ada04c42b740638c22001430e81de80bf08741c84005800a104c8a58e7e800b439c752909700be020c09780630ae602e400240639a9a017e84b8ea500be0ed48ec80b90ae615b42f584a7000b19c4002810c80bf425c333800f049101661db85c7140500ae26f81fc8023014c02f80630022001c768802b001e01640e484d904c90166016800f002a1a5c02c803080c70044015800f000e3b440e484d91916351c11f869680bf11b401540118056003c0ac85ff00a645a42368e8703de07241cc80108057014c0038ed100be018c00a802b09be28442d98c548057017c015806302b217fc0038ed100d2334c271806480d3001c02f8063002a3b4421183b280cb24241798c2e8057018c00a800702b217fc768802b09be0724211837a805700ac6684063800e05642ff8ed10c4e4484211837e80bf08bc041805f00ca07f426c806280cb020c11784df00c73ba40e4405f805a0054041863702b217ec02ec48500ae00c201dc00f036e0d2c1af8031044200ec08a918b03a6081202bc5f703aa017c07784a68007000c3ca40498006451a023c003035901160018f9c8087000c790403f8006364a01ec0030d5100660018f54802f199c2e382b90b9d00160fb800506ba028a002c2ff01aa0bf40a18045001e001408480191cd215b406986450c96154c2ef842f097a089c3aa80170ef6055200bc21f067e0fa40144005801e0bfc00c8045021239a40a1856b000a18dc2ee86392272035a002c2ff021215ac0078045020a17dc0688005082600d2002c4130c3e072a001c003008616a4001c005002e0f2c009803d000620dc09387870d8a20bc007882b1a2a1f1201ec003000a005c1e58013007a1dac3c4812702b220c42ff803f102100f600280170796004c001803d1022026c01fc005002e0f2c0098621001601bc034806d0bea154c7b2821b008e18ec172803f0236397470782731a31011e002800b00de01b479684051cb9))) (q (q (ReplayFast.packedGroup 5 0x1d4689404b9eae12c48798015132101260008029008a0b4c88140458c0a16f42dd80010afa005c8ce839d05ae1ca43cf83d1079e3f8c0c882af04ce0bd437c85d70962032c09b803e802f0e7400b4029873a0b5c75780178e0a1b9437d8729218d00261ce82d70b6a002475786e50e520f3c020858680130e7416b85bb0b7a18142be80170e221c3c16986e50e4e46741e88bcf0011005e30285bd0b760004027857d009200cc00b804500a9005e30285bd0b760004027857d00920e7416b85b5008a005c02085870051012616b82f500b21ccc8a187970df206441578f830bae032c258803f035201242758fa7002f00545b64009873a0b5c38886d30e1e0b4c37b87a30e4e3b0c0638fe307a2005c1e740018b6a000400d806b0095000616b85bd0c0a0e74037804d0002002404383170e661b940f387290daa48941e7406f8b6a01c40378065073a0b5c2dd85bd0c0a00ac757919d0afa043c039850f00321c9c3bf8477097900661e88019079d01c616b85bb0b7a18142da807080e73d3400c8f5680e3006c1ce803300d6218c3e9802b0c1d01be00d806b13f900ee2d885b50076017c879806b122d00660c6801880571a3437287a30e52195c1e8802b079d01b62a782d7073a181418987090d6a160201dc01b0082017c019802d00d60144475885d03ca173c1568796806b00ec01a85a921fd001e15a800680d7071c00340699eda001a033ceb9000d019630a800680c7184c003401f803e2f5a030c01f17c1017e00f81bc80bb007c138405b803e2eb202bc01f1155014e00f88a88097007c4e94025804a210a021c00700760d8402883f308da004a020c66d000d00f6009805703f900ee396800680673d7c0034031800a00548ba8376804b009401180310066001c00f827103fa0d047af801d110900ce00780071ebe00c40fe802509962392018c46d004f05240034025800e009c012801b1dca2bfa013c025003e001c1388027006243cc019800c8063001c0198c6b04aa2372013c007006607aa012c02d000e00940fe8f6d003e001c01281fd1eb609c45408c710062009c01ac34f000d00c6003802503fa053c00f800704e23d6c6388a81004f2be487982a111ad00960128015001e31c2012d0c9000e009400a8ee515f1009600f800704e2069c75087251cda0472011cee5000d008604b808c803f197c003401d899613140fe4005800a001c3228eb90bc2007400386451d723d6c3099253058a071c123844e803b001c00a84a30c8a00b400f836102ae007200fc0070c8a3a2a00eceb90c2610ba00dc033000d005685e80068027136c06d4011899e036a006c00d1915) (ReplayFast.packedGroup 4 0xcc00284c508f212fc008800108da014a008c00f006611b448140058006008c007803300320014472846d00390016001805d004a0012000c00122a2459a006c041000e00cc2d788c68013008c020801b0066006400880070006003c00488dd11d612fc23688fa8013000c0048025001a131465540118006006c0148013007a00440348c6a8053000c00c8023001e006c019890700ae0004828879d0df610d2011c0350006008c00d8aff0066221c0208007098a2c2a012c00102cd00660018033003200e400a846d000600cc028808d004a135c540402580660144265808c8033000c0214017873a3b0c37c86fb1cda1c0c39390511fc646741e783d1000211ac145819b015600dc08f400980060174262805e800b0094001c003000a010403385e101b1000e020806700c600c2000c5b500d6006c0118213000200b409e40018012005c02780030002153c16b85bb0b7a18141ce802b233a043c03980190a1e1c9c3bf8477096200ec03284bc802f000416b80091d5e02cc0364009800216dc2d7805a800716c4000c5b70002006c030400180360e7400082d70b7616f4302800906ca00a42be8209002e467402282d30dee3c7476181e300923d5c1e787270d8a012c258819b0196011c061803f00061afc359847d090605ac35680f5027e)) (q (ReplayFast.packedGroup 2 0x4004800b000d002617880010b52002c00440038036007c665801900060042009c03311f9004600b8034801b00b4000400380060082004c0031919001e0018c8480030004002c033004e000c00a825a8003000c0048023001e010400c80070002017c006802518e2135c2368ca4800300242a780190046) (ReplayFast.packedGroup 1 0x5800d005a00142368001001e001c0018012800f006c0674001800212fc0058015001a00ba000c001005a0062000c01b05e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28914 : (runProg 6 (evenMask 217) (s28914,get4 s28914 0) p28914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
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
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h69 h78 h79 h84 h99 h102 h104 h108 h116 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u103 := (R u104 (R u99 (R u71 Z2010 71) 99) 104)
  have u40 := (R u104 Z2030 104)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s28914 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4427 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z908,Z5283,Z908,Z908⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5666,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u57 Z3021 57),Z6923,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u78 78) u102 102),Z4800,(R (R (R Z295 u69 69) u78 78) u102 102),(R (R (R Z295 u69 69) u78 78) u102 102)⟩,⟨(R Z1128 u118 118),Z5373,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2097 57),Z5772,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3322⟩,⟨⟨Z482,Z4887,Z482,Z482⟩,⟨Z1331,(R Z5469 u117 117),Z1331,Z1331⟩,⟨Z2344,(R Z6024 u116 116),Z2344,Z2344⟩,Z3570⟩,⟨⟨(R Z673 u30 30),(R Z5012 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1498,Z5570,Z1498,Z1498⟩,⟨(R Z2637 u35 35),Z6416,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4619,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z999 84),Z5314,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u99 Z1794 99),Z5688,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u121 Z3059 121),(R Z7085 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4827 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),Z5397,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2180,(R Z5798 u117 117),Z2180,Z2180⟩,Z3384⟩,⟨⟨Z523,(R Z4940 u78 78),Z523,Z523⟩,⟨Z1372,Z5493,Z1372,Z1372⟩,⟨Z2423,Z6148,Z2423,Z2423⟩,Z3611⟩,⟨⟨Z770,(R Z5040 u78 78),Z770,Z770⟩,⟨Z1563,Z5597,Z1563,Z1563⟩,⟨(R u54 Z2726 54),(R Z6528 u116 116),(R u54 Z2726 54),(R u54 Z2726 54)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4739 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,Z5335,Z1038,Z1038⟩,⟨Z1871,(R Z5719 u102 102),Z1871,Z1871⟩,⟨(R u126 Z3199 126),Z7314,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z387,Z4847,Z387,Z387⟩,⟨(R u84 Z1219 84),Z5423,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u44 Z2244 44),Z5827,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3446⟩,⟨⟨Z573,(R Z4964 u78 78),Z573,Z573⟩,⟨Z1421,Z5522,Z1421,Z1421⟩,⟨(R u104 Z2482 104),Z6244,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3732⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R Z5218 u117 117),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R Z1600 u79 79),Z5616,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R Z2850 u56 56),Z6672,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4095 u78 78)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4777,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1082,Z5354,Z1082,Z1082⟩,⟨Z1931,(R Z5745 u102 102),Z1931,Z1931⟩,⟨Z3261,Z7784,Z3261,Z3261⟩⟩,⟨⟨Z440,(R Z4864 u117 117),Z440,Z440⟩,⟨(R u121 Z1270 121),Z5444,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u44 Z2260 44),(R Z5864 u117 117),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3506⟩,⟨⟨Z609,(R Z4985 u78 78),Z609,Z609⟩,⟨(R u84 Z1440 84),Z5545,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u54 Z2561 54),Z6320,(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3784⟩,⟨⟨Z864,(R Z5254 u117 117),Z864,Z864⟩,⟨Z1646,(R Z5639 u117 117),Z1646,Z1646⟩,⟨(R u121 Z2956 121),(R Z6839 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4455 u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z932,Z5291,Z932,Z932⟩,⟨Z1723,Z5671,Z1723,Z1723⟩,⟨(R u57 Z3031 57),(R Z6949 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4809 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),(R Z5378 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z5777,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3333⟩,⟨⟨(R Z489 u78 78),Z4897,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1339,Z5474,Z1339,Z1339⟩,⟨(R u126 Z2377 126),Z6040,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3577⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5017 u78 78) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1535 126),Z5580,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u99 Z2656 99),Z6452,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4647,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1008 84),Z5319,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),Z5693,(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨(R u44 Z3079 44),(R Z7129 u28 28),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u7 Z340 7),Z4831,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z5402,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2187,(R Z5803 u117 117),Z2187,Z2187⟩,Z3390⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z4945 u78 78),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1377,(R Z5505 u117 117),Z1377,Z1377⟩,⟨Z2427,Z6176,Z2427,Z2427⟩,Z3616⟩,⟨⟨Z777,(R (R Z5052 u78 78) u117 117),Z777,Z777⟩,⟨Z1577,(R Z5602 u102 102),Z1577,Z1577⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6560 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4027⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4745 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1049,Z5340,Z1049,Z1049⟩,⟨Z1885,(R Z5725 u102 102),Z1885,Z1885⟩,⟨(R u126 Z3206 126),(R Z7333 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4851 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1223 120),(R Z5427 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u44 Z2248 44),Z5837,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3456⟩,⟨⟨Z580,(R (R Z4968 u78 78) u102 102),Z580,Z580⟩,⟨(R u84 Z1425 84),Z5530,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u104 Z2500 104),Z6260,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3738⟩,⟨⟨(R u1 Z817 1),Z5227,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1605 u79 79),(R Z5621 u117 117),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2869,Z6715,Z2869,Z2869⟩,Z4191⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4786,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u54 Z1092 54),Z5358,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u7 Z1993 7),Z5754,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3293 126)⟩,⟨⟨Z453,Z4869,Z453,Z453⟩,⟨(R u121 Z1277 121),(R Z5450 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z5956,Z2295,Z2295⟩,Z3522⟩,⟨⟨Z623,(R Z4992 u78 78),Z623,Z623⟩,⟨Z1464,Z5550,Z1464,Z1464⟩,⟨(R u54 Z2579 54),Z6348,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3803⟩,⟨⟨(R u84 Z891 84),(R Z5261 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1655,(R Z5649 u117 117),Z1655,Z1655⟩,⟨(R u121 Z2960 121),Z6887,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4315⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4535 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,Z5297,Z943,Z943⟩,⟨Z1746,Z5675,Z1746,Z1746⟩,⟨(R u121 Z3045 121),Z7038,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4815 u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),Z5383,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),(R Z5784 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3351⟩,⟨⟨Z499,(R Z4924 u78 78),Z499,Z499⟩,⟨(R Z1362 u28 28),Z5481,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2403,Z6056,Z2403,Z2403⟩,Z3593⟩,⟨⟨(R u7 Z714 7),(R Z5023 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1547 u78 78),(R Z5587 u102 102),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2661 u116 116),Z6484,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4691,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5326,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1818,(R Z5704 u117 117),Z1818,Z1818⟩,⟨(R Z3120 u108 108),Z7144,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z363 71),Z4837,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),Z5411,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2202,(R Z5812 u117 117),Z2202,Z2202⟩,Z3422⟩,⟨⟨Z547,(R Z4951 u78 78),Z547,Z547⟩,⟨Z1386,Z5511,Z1386,Z1386⟩,⟨Z2439,Z6192,Z2439,Z2439⟩,Z3635⟩,⟨⟨Z783,(R Z5197 u102 102),Z783,Z783⟩,⟨Z1583,(R Z5607 u102 102),Z1583,Z1583⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6580,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4059 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4750 u78 78),Z141,Z141⟩,⟨(R (R Z1072 u69 69) u117 117),Z5345,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1895,(R Z5733 u102 102),Z1895,Z1895⟩,⟨Z3231,Z7362,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4855 u102 102) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5433,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u44 Z2252 44),Z5842,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3472⟩,⟨⟨Z589,(R Z4973 u78 78),Z589,Z589⟩,⟨Z1430,(R Z5535 u102 102),Z1430,Z1430⟩,⟨(R u57 Z2518 57),(R Z6288 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3752⟩,⟨⟨(R u65 Z843 65),Z5237,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5630,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2940 57),(R Z6738 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4227⟩⟩,⟨⟨⟨Z247,Z4790,Z247,Z247⟩,⟨Z1107,(R Z5363 u102 102),Z1107,Z1107⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5760,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,(R u126 Z3303 126)⟩,⟨⟨Z459,Z4875,Z459,Z459⟩,⟨Z1288,(R Z5458 u102 102),Z1288,Z1288⟩,⟨(R (R Z2318 u46 46) u61 61),Z5976,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3546⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),(R Z5000 u78 78),(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5559,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2611 u118 118),(R Z6364 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3818⟩,⟨⟨Z897,(R Z5266 u102 102),Z897,Z897⟩,⟨(R u1 Z1666 1),(R Z5656 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2964 121),(R Z6891 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4563,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z952 84),(R Z5303 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1758,Z5680,Z1758,Z1758⟩,⟨(R u121 Z3055 121),Z7060,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4822 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z5391,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2140 44),Z5791,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3357⟩,⟨⟨Z517,(R (R Z4933 u78 78) u117 117),Z517,Z517⟩,⟨(R Z1366 u28 28),Z5487,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2413,Z6092,Z2413,Z2413⟩,Z3606⟩,⟨⟨(R u7 Z722 7),(R Z5035 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1556,Z5591,Z1556,Z1556⟩,⟨(R (R Z2689 u20 20) u56 56),Z6500,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4734 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5330,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u44 Z1838 44),(R Z5711 u102 102),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7186 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4841,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u120 Z1212 120),Z5418,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u99 Z2233 99),(R Z5819 u117 117),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3428⟩,⟨⟨(R u44 Z555 44),(R Z4956 u78 78),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1390,(R Z5517 u117 117),Z1390,Z1390⟩,⟨(R (R Z2453 u79 79) u103 103),Z6224,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3708⟩,⟨⟨Z804,Z5208,Z804,Z804⟩,⟨Z1590,Z5611,Z1590,Z1590⟩,⟨Z2839,Z6608,Z2839,Z2839⟩,(R Z4071 u78 78)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4773 u102 102),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1076,Z5350,Z1076,Z1076⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R Z5739 u102 102) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨Z3257,(R (R Z7451 u28 28) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z428 65),Z4860,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R Z5439 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2256 44),(R Z5853 u117 117),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3500⟩,⟨⟨(R Z597 u108 108),(R (R Z4980 u78 78) u102 102),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1435 84),(R Z5541 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2547 121),Z6304,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3759⟩,⟨⟨(R u65 Z851 65),Z5246,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1638,(R Z5634 u117 117),Z1638,Z1638⟩,⟨(R u121 Z2950 121),(R Z6754 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4263⟩⟩,⟨⟨⟨Z268,(R Z4795 u117 117),Z268,Z268⟩,⟨(R Z1124 u118 118),(R Z5367 u102 102),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2086 57),Z5767,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3318⟩,⟨⟨Z470,Z4882,Z470,Z470⟩,⟨(R (R Z1312 u28 28) u58 58),Z5464,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2325,(R Z5992 u28 28),Z2325,Z2325⟩,Z3563⟩,⟨⟨Z653,(R (R Z5005 u78 78) u102 102),Z653,Z653⟩,⟨Z1485,Z5565,Z1485,Z1485⟩,⟨Z2617,Z6400,Z2617,Z2617⟩,Z3825⟩,⟨⟨(R u84 Z904 84),Z5277,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1694 65),(R Z5662 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6898,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4431,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,Z5286,Z909,Z909⟩,⟨(R u65 Z1703 65),Z5667,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z3022 57),Z6926,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z4802 u102 102),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1129,Z5374,Z1129,Z1129⟩,⟨(R u57 Z2100 57),Z5773,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3323⟩,⟨⟨Z486,Z4888,Z486,Z486⟩,⟨Z1336,Z5471,Z1336,Z1336⟩,⟨Z2345,Z6028,Z2345,Z2345⟩,Z3572⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5013 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1499,(R Z5573 u117 117),Z1499,Z1499⟩,⟨(R u99 Z2651 99),Z6428,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3854⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4621,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z1001 84),Z5315,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u99 Z1799 99),(R Z5689 u117 117),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u121 Z3060 121),(R Z7108 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4828,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),Z5398,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2183 u108 108),Z5800,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3385⟩,⟨⟨Z529,(R (R Z4941 u78 78) u102 102),Z529,Z529⟩,⟨Z1373,(R Z5495 u117 117),Z1373,Z1373⟩,⟨Z2424,Z6160,Z2424,Z2424⟩,Z3613⟩,⟨⟨Z771,(R Z5041 u78 78),Z771,Z771⟩,⟨Z1564,(R Z5598 u102 102),Z1564,Z1564⟩,⟨(R u54 Z2729 54),Z6532,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4741 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,(R Z5336 u117 117),Z1044,Z1044⟩,⟨Z1873,(R Z5720 u102 102),Z1873,Z1873⟩,⟨(R u126 Z3200 126),Z7320,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4848,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),Z5424,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u44 Z2245 44),Z5831,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3451⟩,⟨⟨Z575,(R Z4965 u78 78),Z575,Z575⟩,⟨(R u84 Z1422 84),Z5525,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u104 Z2489 104),Z6248,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3733⟩,⟨⟨(R Z809 u79 79),Z5221,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R Z1602 u79 79),Z5617,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R u120 Z2856 120),(R Z6704 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4099 u78 78)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4778,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u54 Z1083 54),Z5355,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u54 Z1934 54),(R (R Z5748 u102 102) u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3263⟩,⟨⟨Z446,Z4866,Z446,Z446⟩,⟨(R u121 Z1271 121),Z5445,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 Z2261 44),(R Z5865 u117 117),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3517⟩,⟨⟨Z615,(R (R Z4987 u78 78) u117 117),Z615,Z615⟩,⟨Z1443,Z5546,Z1443,Z1443⟩,⟨(R u54 Z2567 54),Z6328,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3789⟩,⟨⟨Z881,Z5257,Z881,Z881⟩,⟨Z1649,Z5641,Z1649,Z1649⟩,⟨(R u121 Z2957 121),Z6884,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4467,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u20 20),Z5292,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1735,Z5672,Z1735,Z1735⟩,⟨(R u57 Z3032 57),(R Z6980 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4812,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),Z5380,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z5778,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3337⟩,⟨⟨(R Z491 u78 78),(R Z4900 u117 117),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1340,Z5475,Z1340,Z1340⟩,⟨(R u126 Z2380 126),Z6044,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3579⟩,⟨⟨(R u7 Z707 7),(R Z5019 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1539 126),(R Z5582 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2657,(R Z6456 u28 28),Z2657,Z2657⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4659 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1010 84),Z5320,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5694 u117 117),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7131 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4832,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R Z5404 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2188 u108 108),Z5806,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3412⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z4946 u78 78),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1379,Z5508,Z1379,Z1379⟩,⟨Z2428,Z6180,Z2428,Z2428⟩,Z3618⟩,⟨⟨Z779,(R (R Z5053 u78 78) u117 117),Z779,Z779⟩,⟨Z1579,(R Z5603 u102 102),Z1579,Z1579⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z6564 u28 28) u116 116),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R Z4035 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4746 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1051,(R Z5341 u102 102),Z1051,Z1051⟩,⟨Z1888,(R Z5726 u102 102),Z1888,Z1888⟩,⟨(R u126 Z3209 126),(R Z7343 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4852 u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1224 120),Z5429,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u44 Z2249 44),Z5838,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3458⟩,⟨⟨Z583,(R Z4969 u78 78),Z583,Z583⟩,⟨Z1426,Z5531,Z1426,Z1426⟩,⟨(R Z2503 u108 108),Z6264,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3739⟩,⟨⟨(R u1 Z823 1),(R Z5231 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1606,Z5625,Z1606,Z1606⟩,⟨(R (R Z2877 u103 103) u117 117),Z6716,(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,Z4195⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4787,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 Z1095 54),(R Z5359 u117 117),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u7 Z1997 7),Z5755,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3294 126)⟩,⟨⟨Z456,Z4870,Z456,Z456⟩,⟨(R u121 Z1279 121),Z5452,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2308,Z5964,Z2308,Z2308⟩,Z3524⟩,⟨⟨Z625,(R Z4993 u78 78),Z625,Z625⟩,⟨(R (R Z1469 u30 30) u61 61),Z5551,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2596,Z6352,Z2596,Z2596⟩,Z3805⟩,⟨⟨(R u84 Z892 84),(R Z5262 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1656,Z5652,Z1656,Z1656⟩,⟨(R u121 Z2961 121),Z6888,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4539 u102 102) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z945 84),(R Z5299 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1752,(R Z5676 u117 117),Z1752,Z1752⟩,⟨(R u121 Z3046 121),(R Z7043 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4816,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z5384,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R Z5785 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3352⟩,⟨⟨Z503,(R (R Z4926 u78 78) u102 102),Z503,Z503⟩,⟨(R Z1363 u28 28),Z5482,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2404,Z6060,Z2404,Z2404⟩,Z3594⟩,⟨⟨(R u7 Z716 7),(R (R Z5025 u78 78) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,Z5588,Z1553,Z1553⟩,⟨Z2668,(R Z6488 u116 116),Z2668,Z2668⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4695 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5327,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u44 Z1832 44),Z5707,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z3121 u108 108) u116 116),Z7176,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4838 u102 102),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5413 u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u99 Z2226 99),(R Z5813 u117 117),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3424⟩,⟨⟨(R u44 Z550 44),(R Z4952 u78 78),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1387,Z5513,Z1387,Z1387⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6196 u28 28),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3663⟩,⟨⟨Z801,Z5198,Z801,Z801⟩,⟨Z1584,Z5608,Z1584,Z1584⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6592,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4061 u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4768,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5346,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1897,(R (R Z5734 u102 102) u117 117),Z1897,Z1897⟩,⟨(R (R Z3232 u61 61) u64 64),Z7364,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4857 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1228 120),Z5435,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u44 Z2253 44),Z5846,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3489⟩,⟨⟨(R Z594 u108 108),(R Z4977 u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1431 84),(R Z5536 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2535 121),Z6292,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3754⟩,⟨⟨(R u65 Z845 65),Z5241,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5631,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2941 57),Z6739,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4229⟩⟩,⟨⟨⟨Z259,Z4791,Z259,Z259⟩,⟨Z1108,(R Z5364 u102 102),Z1108,Z1108⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5761,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨Z460,Z4876,Z460,Z460⟩,⟨Z1296,(R (R Z5460 u102 102) u117 117),Z1296,Z1296⟩,⟨(R (R Z2319 u46 46) u61 61),Z5980,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3547⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),(R Z5001 u78 78),(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨Z1475,Z5560,Z1475,Z1475⟩,⟨(R (R Z2612 u116 116) u118 118),Z6368,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3821⟩,⟨⟨(R u84 Z901 84),(R Z5267 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1678 1),(R Z5657 u102 102),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6892,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4575 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,(R Z5308 u117 117),Z961,Z961⟩,⟨(R Z1760 u102 102),(R Z5683 u117 117),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z3056 121),Z7062,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4824,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R Z5393 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2151 44),Z5795,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3372⟩,⟨⟨Z518,(R Z4937 u78 78),Z518,Z518⟩,⟨Z1368,Z5488,Z1368,Z1368⟩,⟨Z2415,Z6100,Z2415,Z2415⟩,Z3608⟩,⟨⟨(R u7 Z723 7),(R Z5036 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1557,Z5592,Z1557,Z1557⟩,⟨(R u54 Z2720 54),Z6504,(R u54 Z2720 54),(R u54 Z2720 54)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4735 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z5332,Z1023,Z1023⟩,⟨(R u104 (R u99 Z1845 99) 104),(R (R Z5713 u102 102) u117 117),(R u104 (R u99 Z1845 99) 104),(R u104 (R u99 Z1845 99) 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7295,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4842,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1213 84),Z5419,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u99 Z2235 99),Z5821,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3430⟩,⟨⟨(R u44 Z559 44),(R Z4958 u78 78),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1391,Z5519,Z1391,Z1391⟩,⟨Z2454,Z6232,Z2454,Z2454⟩,Z3710⟩,⟨⟨(R (R Z805 u78 78) u79 79),Z5209,(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨Z1592,Z5612,Z1592,Z1592⟩,⟨Z2842,Z6620,Z2842,Z2842⟩,(R Z4083 u78 78)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4774,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1077,Z5351,Z1077,Z1077⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z5741 u102 102),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨Z3258,(R (R Z7529 u28 28) u116 116),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z430 65),Z4861,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z5441,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2257 44),Z5856,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3501⟩,⟨⟨(R Z598 u108 108),(R Z4981 u78 78),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1436,Z5542,Z1436,Z1436⟩,⟨(R u121 Z2548 121),Z6308,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3762⟩,⟨⟨(R u65 Z853 65),(R Z5247 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1639,Z5636,Z1639,Z1639⟩,⟨(R u121 Z2953 121),Z6764,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4267⟩⟩,⟨⟨⟨Z270,Z4797,Z270,Z270⟩,⟨(R Z1125 u118 118),(R (R Z5369 u102 102) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2089 57),Z5768,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319⟩,⟨⟨Z476,Z4883,Z476,Z476⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5465,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2334,Z5996,Z2334,Z2334⟩,Z3564⟩,⟨⟨Z654,(R (R Z5006 u78 78) u102 102),Z654,Z654⟩,⟨Z1487,Z5566,Z1487,Z1487⟩,⟨Z2620,Z6404,Z2620,Z2620⟩,Z3830⟩,⟨⟨(R u84 Z905 84),Z5278,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1695 65),Z5663,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z3018,(R Z6899 u116 116),Z3018,Z3018⟩,(R Z4405 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4439,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z915,(R Z5288 u117 117),Z915,Z915⟩,⟨(R u65 Z1704 65),(R Z5668 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z3029 57),(R Z6936 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u78 78) u102 102),Z4803,(R (R (R Z297 u69 69) u78 78) u102 102),(R (R (R Z297 u69 69) u78 78) u102 102)⟩,⟨(R u7 Z1132 7),Z5375,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2112 121),Z5774,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3324⟩,⟨⟨(R Z487 u78 78),(R Z4890 u117 117),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1337,Z5472,Z1337,Z1337⟩,⟨Z2346,Z6030,Z2346,Z2346⟩,Z3574⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5014 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1530 126),Z5575,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2652,Z6440,Z2652,Z2652⟩,Z3858⟩⟩,⟨⟨⟨Z35,Z4627,Z35,Z35⟩,⟨(R u84 Z1004 84),(R Z5316 u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u99 Z1805 99),Z5691,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z3069,Z7109,Z3069,Z3069⟩⟩,⟨⟨(R u7 Z337 7),Z4829,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R Z5399 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2185 u108 108),Z5801,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3386⟩,⟨⟨Z535,(R Z4942 u78 78),Z535,Z535⟩,⟨Z1375,Z5498,Z1375,Z1375⟩,⟨Z2425,Z6168,Z2425,Z2425⟩,Z3614⟩,⟨⟨Z772,(R (R Z5043 u78 78) u117 117),Z772,Z772⟩,⟨Z1566,(R Z5599 u102 102),Z1566,Z1566⟩,⟨Z2735,(R Z6536 u28 28),Z2735,Z2735⟩,(R Z3975 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4743 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,Z5338,Z1046,Z1046⟩,⟨Z1876,(R (R Z5721 u102 102) u117 117),Z1876,Z1876⟩,⟨(R u126 Z3202 126),Z7326,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4849 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5425,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u44 Z2246 44),(R Z5833 u117 117),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3452⟩,⟨⟨Z577,(R Z4966 u78 78),Z577,Z577⟩,⟨Z1423,Z5526,Z1423,Z1423⟩,⟨Z2490,Z6252,Z2490,Z2490⟩,Z3735⟩,⟨⟨Z811,Z5222,Z811,Z811⟩,⟨(R Z1603 u79 79),Z5618,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R u120 Z2858 120),Z6708,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z4107 u78 78) u117 117)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4782,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1088,Z5356,Z1088,Z1088⟩,⟨(R u54 Z1943 54),(R (R Z5749 u102 102) u117 117),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u126 Z3291 126)⟩,⟨⟨Z450,Z4867,Z450,Z450⟩,⟨(R u121 Z1274 121),Z5446,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2262 44),Z5868,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3519⟩,⟨⟨Z618,(R Z4989 u78 78),Z618,Z618⟩,⟨Z1447,(R Z5547 u117 117),Z1447,Z1447⟩,⟨(R u54 Z2573 54),Z6340,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3799⟩,⟨⟨Z882,(R Z5258 u102 102),Z882,Z882⟩,⟨Z1653,Z5642,Z1653,Z1653⟩,⟨(R u121 Z2958 121),Z6885,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4311⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4527 u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z940 u20 20),(R Z5294 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1740,Z5673,Z1740,Z1740⟩,⟨(R u57 Z3033 57),Z7006,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4813,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),Z5381,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2121 121),(R Z5779 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3339⟩,⟨⟨(R Z492 u78 78),(R Z4921 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1341,(R Z5477 u117 117),Z1341,Z1341⟩,⟨(R u126 Z2386 126),Z6048,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3589⟩,⟨⟨(R u7 Z710 7),(R Z5020 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1541 126),(R Z5583 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u99 Z2658 99),Z6460,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4671,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1013 84),(R Z5323 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u103 103),Z5696,(R (R u99 (R Z1816 u67 67) 99) u103 103),(R (R u99 (R Z1816 u67 67) 99) u103 103)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7135 u28 28) u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4834 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,Z5407,Z1182,Z1182⟩,⟨Z2189,(R Z5807 u117 117),Z2189,Z2189⟩,Z3413⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z4948 u78 78) u117 117),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1384,Z5509,Z1384,Z1384⟩,⟨Z2430,Z6184,Z2430,Z2430⟩,Z3619⟩,⟨⟨Z780,(R Z5056 u78 78),Z780,Z780⟩,⟨Z1580,(R (R Z5604 u102 102) u117 117),Z1580,Z1580⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6568 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4047⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4747 u78 78) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,Z5342,Z1054,Z1054⟩,⟨Z1893,(R (R Z5728 u102 102) u117 117),Z1893,Z1893⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7353 u28 28),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4853 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1225 84),Z5430,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u44 Z2250 44),(R Z5839 u117 117),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3469⟩,⟨⟨Z584,(R Z4971 u78 78),Z584,Z584⟩,⟨(R u84 Z1428 84),(R Z5532 u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2507,Z6272,Z2507,Z2507⟩,Z3741⟩,⟨⟨(R u1 Z827 1),Z5234,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1614,Z5626,Z1614,Z1614⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6732,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z4197⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4788 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,Z5361,Z1103,Z1103⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5757 u117 117),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨Z457,(R Z4872 u117 117),Z457,Z457⟩,⟨(R u121 Z1280 121),(R Z5454 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,Z5968,Z2310,Z2310⟩,Z3525⟩,⟨⟨Z644,(R Z4995 u78 78),Z644,Z644⟩,⟨(R (R Z1470 u30 30) u61 61),Z5553,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6356,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3806⟩,⟨⟨(R u84 Z894 84),(R Z5263 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1657,(R Z5653 u102 102),Z1657,Z1657⟩,⟨(R u121 Z2962 121),Z6889,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4343⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4547 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z948 84),Z5301,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1753,Z5678,Z1753,Z1753⟩,⟨(R u121 Z3047 121),(R Z7058 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4818,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R Z5386 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z5788,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3353⟩,⟨⟨Z514,(R Z4927 u78 78),Z514,Z514⟩,⟨(R Z1364 u28 28),(R Z5484 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2407,Z6068,Z2407,Z2407⟩,Z3595⟩,⟨⟨(R u7 Z719 7),(R Z5029 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1554,Z5589,Z1554,Z1554⟩,⟨Z2674,Z6492,Z2674,Z2674⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4715 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5328,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u44 Z1833 44),(R Z5708 u102 102),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7178 u28 28),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4839,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1206 u56 56),(R Z5414 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u99 Z2230 99),Z5817,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3425⟩,⟨⟨Z551,(R Z4954 u78 78),Z551,Z551⟩,⟨Z1388,Z5514,Z1388,Z1388⟩,⟨(R (R Z2451 u79 79) u103 103),Z6200,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3665⟩,⟨⟨Z802,Z5202,Z802,Z802⟩,⟨Z1586,Z5609,Z1586,Z1586⟩,⟨Z2825,(R Z6596 u116 116),Z2825,Z2825⟩,(R Z4063 u78 78)⟩⟩,⟨⟨⟨Z163,Z4770,Z163,Z163⟩,⟨(R (R Z1074 u69 69) u117 117),Z5347,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R Z5737 u102 102),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7401 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4858 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z5436,Z1235,Z1235⟩,⟨(R u44 Z2254 44),(R Z5849 u117 117),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3491⟩,⟨⟨(R Z595 u108 108),(R Z4978 u78 78),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1432,(R (R Z5538 u102 102) u117 117),Z1432,Z1432⟩,⟨(R u121 Z2541 121),Z6296,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3756⟩,⟨⟨(R u65 Z847 65),(R Z5243 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5632,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2947 57),Z6742,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4251⟩⟩,⟨⟨⟨Z261,Z4792,Z261,Z261⟩,⟨Z1110,(R Z5365 u102 102),Z1110,Z1110⟩,⟨(R u104 (R (R Z2078 u102 102) u103 103) 104),Z5762,(R u104 (R (R Z2078 u102 102) u103 103) 104),(R u104 (R (R Z2078 u102 102) u103 103) 104)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨Z462,Z4877,Z462,Z462⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5462 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5984,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3548⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R (R Z5002 u78 78) u102 102),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1479,(R Z5562 u117 117),Z1479,Z1479⟩,⟨Z2613,Z6380,Z2613,Z2613⟩,Z3823⟩,⟨⟨(R u84 Z902 84),Z5268,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5658 u102 102),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6893,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4379 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4587,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z969 u67 67),(R Z5309 u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1761 u102 102),Z5686,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z3057 121),(R Z7072 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),Z4825,(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103)⟩,⟨(R u71 Z1163 71),Z5395,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5796,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3375⟩,⟨⟨Z519,(R Z4938 u78 78),Z519,Z519⟩,⟨Z1369,(R Z5490 u117 117),Z1369,Z1369⟩,⟨Z2417,Z6108,Z2417,Z2417⟩,Z3609⟩,⟨⟨(R u7 Z725 7),(R Z5037 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1560,(R Z5594 u117 117),Z1560,Z1560⟩,⟨(R u54 Z2722 54),Z6512,(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4737 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,Z5333,Z1025,Z1025⟩,⟨(R u104 (R u99 Z1851 99) 104),(R Z5716 u102 102),(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,⟨(R u126 Z3195 126),(R Z7297 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4843,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5420 u102 102),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R Z2238 u108 108),(R Z5824 u117 117),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3443⟩,⟨⟨(R u44 Z561 44),(R Z4959 u78 78),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1392,Z5520,Z1392,Z1392⟩,⟨(R u44 Z2461 44),Z6236,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3713⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5211 u102 102),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1594,(R Z5613 u117 117),Z1594,Z1594⟩,⟨Z2843,Z6664,Z2843,Z2843⟩,(R Z4087 u78 78)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4775,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1079,(R Z5352 u102 102),Z1079,Z1079⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5742 u102 102),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z3259,(R Z7676 u116 116),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z431 65),Z4862,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),Z5442,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 Z2258 44),(R Z5858 u117 117),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3503⟩,⟨⟨Z599,(R Z4983 u78 78),Z599,Z599⟩,⟨(R u84 Z1437 84),Z5543,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2556 u117 117),(R Z6312 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3763⟩,⟨⟨(R u65 Z854 65),Z5249,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1640,Z5637,Z1640,Z1640⟩,⟨(R u121 Z2954 121),Z6767,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4279⟩⟩,⟨⟨⟨Z285,Z4798,Z285,Z285⟩,⟨(R Z1126 u118 118),(R Z5371 u102 102),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2091 57),Z5769,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3320⟩,⟨⟨Z480,Z4884,Z480,Z480⟩,⟨Z1322,Z5466,Z1322,Z1322⟩,⟨Z2336,Z6008,Z2336,Z2336⟩,Z3566⟩,⟨⟨Z657,(R (R (R Z5008 u78 78) u102 102) u117 117),Z657,Z657⟩,⟨Z1495,Z5567,Z1495,Z1495⟩,⟨Z2626,Z6408,Z2626,Z2626⟩,Z3833⟩,⟨⟨(R u84 Z906 84),Z5279,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5664,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u57 Z3019 57),Z6900,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4407 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4441,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,Z5290,Z917,Z917⟩,⟨Z1712,Z5670,Z1712,Z1712⟩,⟨(R u57 Z3030 57),Z6937,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z303 7),Z4807,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1135 7),Z5376,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),(R Z5775 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3326⟩,⟨⟨(R Z488 u78 78),Z4893,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1338,Z5473,Z1338,Z1338⟩,⟨Z2347,Z6032,Z2347,Z2347⟩,Z3575⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5015 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1533 126),Z5576,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u99 Z2655 99),Z6448,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4635 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1007 84),Z5317,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u103 103),Z5692,(R (R u99 (R Z1813 u67 67) 99) u103 103),(R (R u99 (R Z1813 u67 67) 99) u103 103)⟩,⟨Z3071,(R Z7128 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z339 7),Z4830,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z5401,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2186 u108 108),Z5802,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3388⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z4944 u78 78),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1376,(R Z5504 u117 117),Z1376,Z1376⟩,⟨Z2426,Z6172,Z2426,Z2426⟩,Z3615⟩,⟨⟨Z774,(R Z5045 u78 78),Z774,Z774⟩,⟨Z1574,(R Z5601 u102 102),Z1574,Z1574⟩,⟨(R Z2745 u61 61),(R Z6548 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3983⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4744 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1047,Z5339,Z1047,Z1047⟩,⟨Z1879,(R Z5724 u102 102),Z1879,Z1879⟩,⟨(R u126 Z3203 126),Z7332,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4850 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1222,Z5426,Z1222,Z1222⟩,⟨(R u44 Z2247 44),(R Z5834 u117 117),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3454⟩,⟨⟨Z578,(R Z4967 u78 78),Z578,Z578⟩,⟨Z1424,(R Z5528 u117 117),Z1424,Z1424⟩,⟨(R u104 Z2495 104),(R Z6256 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3737⟩,⟨⟨(R u1 Z814 1),(R Z5224 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1604 u79 79),Z5619,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u120 Z2860 120),Z6713,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4119 u78 78)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4785,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u54 Z1089 54),Z5357,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1992 7),Z5753,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨Z452,Z4868,Z452,Z452⟩,⟨(R u121 Z1276 121),Z5447,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2264 44),(R Z5871 u117 117),(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3521⟩,⟨⟨Z621,(R Z4990 u78 78),Z621,Z621⟩,⟨Z1461,Z5549,Z1461,Z1461⟩,⟨Z2576,(R Z6344 u116 116),Z2576,Z2576⟩,Z3800⟩,⟨⟨(R Z887 u20 20),(R Z5259 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1654,(R Z5648 u117 117),Z1654,Z1654⟩,⟨(R u121 Z2959 121),Z6886,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4313⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4531 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z942 u20 20),Z5296,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1741,Z5674,Z1741,Z1741⟩,⟨(R u57 Z3034 57),(R Z7025 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4814,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),Z5382,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2123 121),Z5782,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3341⟩,⟨⟨Z493,(R Z4923 u78 78),Z493,Z493⟩,⟨Z1358,Z5480,Z1358,Z1358⟩,⟨Z2401,Z6052,Z2401,Z2401⟩,Z3591⟩,⟨⟨(R u7 Z713 7),(R Z5022 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1544 126),Z5586,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u99 Z2659 99),Z6472,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4679 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1017 84),Z5325,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u103 103),Z5701,(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R u99 (R Z1817 u67 67) 99) u103 103)⟩,⟨(R Z3119 u116 116),Z7139,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4836,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1196,(R Z5408 u117 117),Z1196,Z1196⟩,⟨(R u44 Z2196 44),Z5810,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3415⟩,⟨⟨Z546,(R Z4950 u78 78),Z546,Z546⟩,⟨Z1385,(R Z5510 u102 102),Z1385,Z1385⟩,⟨Z2433,Z6188,Z2433,Z2433⟩,Z3620⟩,⟨⟨Z782,Z5195,Z782,Z782⟩,⟨Z1581,(R Z5606 u102 102),Z1581,Z1581⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6572,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4055 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4749 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1070 u69 69),Z5344,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1894,(R Z5732 u102 102),Z1894,Z1894⟩,⟨Z3211,(R Z7359 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z418 65),(R Z4854 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5432 u102 102),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u44 Z2251 44),Z5841,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3471⟩,⟨⟨Z586,(R Z4972 u78 78),Z586,Z586⟩,⟨(R u84 Z1429 84),(R Z5533 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2509 57),Z6284,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3750⟩,⟨⟨(R u65 Z840 65),(R Z5236 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5628 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6733,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z4221⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4789,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z5362,Z1105,Z1105⟩,⟨(R u104 Z2074 104),Z5759,(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u126 Z3302 126)⟩,⟨⟨Z458,Z4874,Z458,Z458⟩,⟨Z1282,(R Z5457 u102 102),Z1282,Z1282⟩,⟨(R (R Z2316 u46 46) u61 61),Z5972,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3545⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),(R (R Z4998 u78 78) u117 117),(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5555 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6360,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3808⟩,⟨⟨Z895,(R (R Z5264 u102 102) u117 117),Z895,Z895⟩,⟨Z1658,(R Z5654 u102 102),Z1658,Z1658⟩,⟨(R u121 Z2963 121),Z6890,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4561,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z950 84),Z5302,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1754,Z5679,Z1754,Z1754⟩,⟨(R u121 Z3048 121),Z7059,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4820,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z5390,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z5790,Z2136,Z2136⟩,Z3355⟩,⟨⟨Z515,(R Z4928 u78 78),Z515,Z515⟩,⟨(R Z1365 u28 28),Z5486,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2409,Z6080,Z2409,Z2409⟩,Z3596⟩,⟨⟨(R u7 Z720 7),(R Z5034 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1555,Z5590,Z1555,Z1555⟩,⟨Z2680,(R Z6496 u28 28),Z2680,Z2680⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4719 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5329 u102 102),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1834,(R Z5710 u102 102),Z1834,Z1834⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7182,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4840,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5417,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u99 Z2232 99),Z5818,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3427⟩,⟨⟨(R u44 Z553 44),(R (R Z4955 u78 78) u102 102),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1389,Z5515,Z1389,Z1389⟩,⟨(R (R Z2452 u79 79) u103 103),Z6212,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3707⟩,⟨⟨Z803,(R Z5204 u117 117),Z803,Z803⟩,⟨Z1588,Z5610,Z1588,Z1588⟩,⟨Z2836,Z6600,Z2836,Z2836⟩,(R Z4067 u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4772,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5348 u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R Z5738 u102 102),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7444 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4859,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z5437,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2255 44),Z5852,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3498⟩,⟨⟨(R Z596 u108 108),(R Z4979 u78 78),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1434 84),(R Z5540 u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2542 121),Z6300,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3757⟩,⟨⟨(R u65 Z849 65),Z5245,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1637,Z5633,Z1637,Z1637⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6749,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4255⟩⟩,⟨⟨⟨Z267,Z4793,Z267,Z267⟩,⟨Z1119,(R Z5366 u102 102),Z1119,Z1119⟩,⟨Z2083,Z5766,Z2083,Z2083⟩,(R u126 Z3306 126)⟩,⟨⟨Z469,Z4881,Z469,Z469⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5463 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2321 u61 61),Z5988,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3550⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5003 u78 78) u102 102),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1484,Z5564,Z1484,Z1484⟩,⟨Z2614,Z6392,Z2614,Z2614⟩,Z3824⟩,⟨⟨(R u84 Z903 84),(R Z5273 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1692 65),(R (R Z5659 u102 102) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6895,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4391⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4607 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z998 84),Z5313,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u99 Z1793 99),Z5687,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u121 Z3058 121),Z7073,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z334,Z4826,Z334,Z334⟩,⟨(R u71 Z1165 71),Z5396,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z5797,Z2171,Z2171⟩,Z3382⟩,⟨⟨Z522,(R Z4939 u78 78),Z522,Z522⟩,⟨Z1370,Z5492,Z1370,Z1370⟩,⟨Z2418,Z6128,Z2418,Z2418⟩,Z3610⟩,⟨⟨Z758,(R (R Z5038 u78 78) u117 117),Z758,Z758⟩,⟨Z1562,Z5596,Z1562,Z1562⟩,⟨(R u54 Z2723 54),Z6524,(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4738 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,Z5334,Z1032,Z1032⟩,⟨(R u104 Z1857 104),(R Z5718 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 Z3198 126),Z7298,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4845 u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u120 Z1217 120),Z5421,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u44 Z2243 44),Z5826,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3445⟩,⟨⟨(R u44 Z564 44),(R (R Z4962 u78 78) u117 117),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1393,(R Z5521 u102 102),Z1393,Z1393⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6240,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3730⟩,⟨⟨(R (R Z807 u78 78) u79 79),Z5216,(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨Z1597,Z5615,Z1597,Z1597⟩,⟨(R Z2848 u56 56),(R Z6668 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4091 u78 78)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4776,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u54 Z1080 54),Z5353,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u54 Z1930 54),(R (R Z5743 u102 102) u117 117),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z3260,(R Z7735 u28 28),Z3260,Z3260⟩⟩,⟨⟨Z436,Z4863,Z436,Z436⟩,⟨(R u121 Z1268 121),(R Z5443 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u44 Z2259 44),(R Z5859 u117 117),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3505⟩,⟨⟨Z606,(R Z4984 u78 78),Z606,Z606⟩,⟨(R u84 Z1438 84),Z5544,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2560,Z6316,Z2560,Z2560⟩,Z3764⟩,⟨⟨(R u65 Z856 65),Z5252,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1644,Z5638,Z1644,Z1644⟩,⟨(R u121 Z2955 121),Z6784,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4287⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),Z4799,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R Z1127 u118 118),(R Z5372 u102 102),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2095 57),(R Z5770 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3321⟩,⟨⟨Z481,(R Z4885 u117 117),Z481,Z481⟩,⟨Z1328,Z5467,Z1328,Z1328⟩,⟨Z2342,Z6020,Z2342,Z2342⟩,Z3569⟩,⟨⟨Z663,(R (R Z5011 u78 78) u102 102),Z663,Z663⟩,⟨Z1496,(R Z5568 u117 117),Z1496,Z1496⟩,⟨(R Z2634 u35 35),(R Z6412 u28 28),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3835⟩,⟨⟨Z907,(R Z5281 u117 117),Z907,Z907⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5665,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u57 Z3020 57),Z6920,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4419⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28914 ok28914)
