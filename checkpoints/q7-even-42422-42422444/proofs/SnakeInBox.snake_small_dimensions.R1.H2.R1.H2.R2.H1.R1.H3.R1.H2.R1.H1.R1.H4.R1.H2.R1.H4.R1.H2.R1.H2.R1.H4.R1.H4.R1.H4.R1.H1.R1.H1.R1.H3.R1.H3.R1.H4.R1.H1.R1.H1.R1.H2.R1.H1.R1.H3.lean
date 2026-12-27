import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s34271 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978478823964700) (lf 8191237149027105013768) (lf 90117)) (node (lf 88521223381137) (lf 1008889886529028120) (lf 88521223381137) (lf 88521223381137)) (node (lf 98531217821735768159698950) (lf 8855337975369133785142) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 679987) (lf 1035951066443415642) (lf 679987) (lf 679987))) (node (node (lf 106507) (lf 126453166161978) (lf 8191029990041315360788) (lf 106507)) (node (lf 58827831877675) (lf 9150485866255372320796) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750363153) (lf 125351037075514) (lf 53331750363153) (lf 53331750363153)) (node (lf 3482023) (lf 1130484879725854732) (lf 3482023) (lf 3482023))) (node (node (lf 12013723795) (lf 1080981567373705302) (lf 909809593067552790) (lf 12013723795)) (node (lf 12148170915) (lf 963864884029259820) (lf 12148170915) (lf 12148170915)) (node (lf 6376087627) (lf 1008911876090445888) (lf 6376087627) (lf 6376087627)) (node (lf 3391803) (lf 1130514568150859812) (lf 3391803) (lf 3391803))) (node (node (lf 12416393365) (lf 774702703892070424) (lf 909828290939273254) (lf 12416393365)) (node (lf 1414164371814563866) (lf 98962086920244) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 7449927719) (lf 1035937873914544200) (lf 7449927719) (lf 7449927719)) (node (lf 3416479) (lf 5903633718300100444168) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1138823) (lf 864790093830291508) (lf 7010429357724455305228) (lf 1138823)) (node (lf 15235063971) (lf 9150359765465805717532) (lf 15235063971) (lf 15235063971)) (node (lf 14027399305) (lf 963870384271835190) (lf 14027399305) (lf 14027399305)) (node (lf 8121147479) (lf 131949851967578) (lf 8121147479) (lf 8121147479))) (node (node (lf 81000834017446539126980612) (lf 1008911878976176192) (lf 8191075026037589147668) (lf 81000834017446539126980612)) (node (lf 11611234445) (lf 1116978477548650524) (lf 11611234445) (lf 11611234445)) (node (lf 1728595) (lf 131948912263226) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 1130493676355878932) (lf 3244303) (lf 3244303))) (node (node (lf 86321931657349) (lf 1026943867054456839) (lf 855768596293861402) (lf 86321931657349)) (node (lf 103915996881045) (lf 9150593961442522431532) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364418591) (lf 1026926276613275712) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293511) (lf 1130517867088445482) (lf 3293511) (lf 3293511))) (node (node (lf 10470252682) (lf 7896026202248525037592) (lf 7453340383171314171946) (lf 10470252682)) (node (lf 96111964126363120197550110) (lf 98964502954036) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7584145481) (lf 7114276940) (lf 7584145481) (lf 7584145481)) (node (lf 774702707851493400) (lf 7010456377123196321800) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 1409392645) (lf 100064886734902) (lf 7010456379322219577356) (lf 1409392645)) (node (lf 15369281669) (lf 8855256896282189807644) (lf 15369281669) (lf 15369281669)) (node (lf 113263322349706) (lf 8855464076158700388406) (lf 113263322349706) (lf 113263322349706)) (node (lf 25233924214) (lf 1035953267077333092) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433739) (lf 1008916276754251848) (lf 7010456384819777716246) (lf 1433739)) (node (lf 1564847) (lf 85770363551772) (lf 1564847) (lf 1564847)) (node (lf 65427317907479) (lf 1117019159478976570) (lf 65427317907479) (lf 65427317907479)) (node (lf 3195163) (lf 137998776188950) (lf 3195163) (lf 3195163))) (node (node (lf 47832446984211) (lf 1117018060974129252) (lf 882806692772347936) (lf 47832446984211)) (node (lf 135802505339063) (lf 819754093328646196) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101321425) (lf 109958276939848) (lf 15101321425) (lf 15101321425)) (node (lf 3490135) (lf 1130525565414785092) (lf 3490135) (lf 3490135))) (node (node (lf 103914654638221) (lf 7896071238244798824472) (lf 1071964475802632260) (lf 103914654638221)) (node (lf 106115557171361) (lf 98964503085108) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129856929895) (lf 1080990361923141708) (lf 62129856929895) (lf 62129856929895)) (node (lf 83572212580376) (lf 8191093033839028895752) (lf 83572212580376) (lf 83572212580376)))) (node (node (node (lf 188423) (lf 1116992772206690358) (lf 882806691430170636) (lf 188423)) (node (lf 8486322024707295297670) (lf 864776895462899740) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 1026926274868150330) (lf 7449731143) (lf 7449731143)) (node (lf 1720444884563509310) (lf 1130480481410842632) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14026940557) (lf 125351037075463) (lf 8191102048734865047574) (lf 14026940557)) (node (lf 16174817453) (lf 94563100737580) (lf 16174817453) (lf 16174817453)) (node (lf 15101255833) (lf 9150485886046581620800) (lf 15101255833) (lf 15101255833)) (node (lf 3375405) (lf 1130534358689366042) (lf 3375405) (lf 3375405))) (node (node (lf 18143619768329) (lf 1117024658312331376) (lf 8781587015776552484896) (lf 18143619768329)) (node (lf 136902151184567) (lf 864790090541957172) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789603) (lf 1117002666804461640) (lf 15369789603) (lf 15369789603)) (node (lf 3457393) (lf 6272523563778688778248) (lf 3457393) (lf 3457393))) (node (node (lf 6375858207) (lf 1008889885857775640) (lf 8191291221909447508030) (lf 6375858207)) (node (lf 42336097181763) (lf 7379562420672666271798) (lf 42336097181763) (lf 42336097181763)) (node (lf 1080995317645164718) (lf 8486511197877514797142) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 819740903148535836) (lf 855785093397463048) (lf 819740903148535836) (lf 819740903148535836))))) (node (node (node (node (lf 155659) (lf 94567328596012) (lf 1071931485487415304) (lf 155659)) (node (lf 123708011454617) (lf 8855464059666025971736) (lf 123708011454617) (lf 123708011454617)) (node (lf 40136939708425) (lf 100061598548022) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023635) (lf 123153758814298) (lf 2023635) (lf 2023635))) (node (node (lf 1155211) (lf 136348502523962) (lf 828747003763834900) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 1026906483658948636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085573321) (lf 136347495530554) (lf 123709085573321) (lf 123709085573321)) (node (lf 3178761) (lf 1130493675819008012) (lf 3178761) (lf 3178761))) (node (node (lf 7748434236364146507923) (lf 117656804900950) (lf 6051252716781923729434) (lf 7748434236364146507923)) (node (lf 819754100241744018) (lf 1035922479140929580) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 794715) (lf 1116998268757950528) (lf 794715) (lf 794715)) (node (lf 3244351) (lf 138001058676774) (lf 3244351) (lf 3244351))) (node (node (lf 1269787) (lf 8486276976612030644248) (lf 855775193363628070) (lf 1269787)) (node (lf 12953559197) (lf 98963160662068) (lf 12953559197) (lf 12953559197)) (node (lf 131407143526567) (lf 9150666034429723279432) (lf 131407143526567) (lf 131407143526567)) (node (lf 3441023) (lf 828744803935240200) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1204363) (lf 963869285632622644) (lf 7674512144379207122956) (lf 1204363)) (node (lf 8338730055520019054755) (lf 8264952078723155656732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 50032947060803) (lf 100062672404534) (lf 50032947060803) (lf 50032947060803)) (node (lf 8523800631) (lf 8855464099248444571744) (lf 8523800631) (lf 8523800631))) (node (node (lf 774698310208405636) (lf 105562176831552) (lf 765693305211404308) (lf 774698310208405636)) (node (lf 15906218125) (lf 8855446047466539712540) (lf 15906218125) (lf 15906218125)) (node (lf 1761491) (lf 1035951066443415610) (lf 1761491) (lf 1761491)) (node (lf 3178773) (lf 137998641971220) (lf 3178773) (lf 3178773))) (node (node (lf 12147957909) (lf 1035951068658057312) (lf 1071941381092065306) (lf 12147957909)) (node (lf 846776247694688404) (lf 8855464070661142249516) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123710025162959) (lf 1035933475868033088) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162443) (lf 16845832262) (lf 3162443) (lf 3162443))) (node (node (lf 18143888236565) (lf 819738703521300504) (lf 936842186350706730) (lf 18143888236565)) (node (lf 12886466734) (lf 8855446060660679245876) (lf 12886466734) (lf 12886466734)) (node (lf 8121000009) (lf 1026943867054456908) (lf 8121000009) (lf 8121000009)) (node (lf 819738704125280280) (lf 8191047997842755108872) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 9463472261) (lf 100064886882358) (lf 6272613637970259607564) (lf 9463472261)) (node (lf 1368103) (lf 900805692213379100) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 9150620988537844842550) (lf 42336231399437) (lf 42336231399437)) (node (lf 140754200477880) (lf 9150666049822886068324) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1695919) (lf 1035937874518523976) (lf 6272613643467817746454) (lf 1695919)) (node (lf 16040452267) (lf 7379508371979579588652) (lf 16040452267) (lf 16040452267)) (node (lf 12618104419007622332438) (lf 8456585274) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3244321) (lf 1130534358420930582) (lf 3244321) (lf 3244321))) (node (node (lf 84023517546408279781031942) (lf 1080990363466727526) (lf 999900283084193824) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 9150404814656219037748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248821457) (lf 963880277460566088) (lf 17248821457) (lf 17248821457)) (node (lf 3375457) (lf 138003608223814) (lf 3375457) (lf 3375457))) (node (node (lf 846764701413228684) (lf 8855301930079440338968) (lf 130854232637510) (lf 846764701413228684)) (node (lf 17248559265) (lf 864791188308705334) (lf 17248559265) (lf 17248559265)) (node (lf 69826438324327) (lf 136347495776332) (lf 69826438324327) (lf 69826438324327)) (node (lf 1026904287253135384) (lf 7231871349203642138632) (lf 1026904287253135384) (lf 1026904287253135384)))) (node (node (node (lf 1237127) (lf 105562444922938) (lf 7453340366678639755276) (lf 1237127)) (node (lf 1515687) (lf 8486367050803601473564) (lf 1515687) (lf 1515687)) (node (lf 16040730831) (lf 109956263641146) (lf 16040730831) (lf 16040730831)) (node (lf 17248952545) (lf 1130491476527284232) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319057) (lf 131950724382796) (lf 855785094336987158) (lf 1319057)) (node (lf 1974417) (lf 7379562415175108132908) (lf 1974417) (lf 1974417)) (node (lf 1843401) (lf 1008911876090331200) (lf 1843401) (lf 1843401)) (node (lf 3375413) (lf 138001058627616) (lf 3375413) (lf 3375413))) (node (node (lf 1261025489527685128) (lf 702645108646051864) (lf 101166076182564) (lf 1261025489527685128)) (node (lf 106115288703129) (lf 864790091615698996) (lf 106115288703129) (lf 106115288703129)) (node (lf 1876069) (lf 1008916274808094792) (lf 1876069) (lf 1876069)) (node (lf 3424627) (lf 8190984947447971807240) (lf 3424627) (lf 3424627))) (node (node (lf 35736342732825) (lf 1116976278525280280) (lf 1071967769371164742) (lf 35736342732825)) (node (lf 125907571876035) (lf 8265006136212335362102) (lf 125907571876035) (lf 125907571876035)) (node (lf 202317723713616) (lf 1008923972731666518) (lf 202317723713616) (lf 202317723713616)) (node (lf 864776899690758172) (lf 936849886690279432) (lf 864776899690758172) (lf 864776899690758172))))) (node (node (node (node (lf 548883) (lf 1008900883859898412) (lf 8781650052977196253192) (lf 548883)) (node (lf 1008911880453062800) (lf 1035911485635477528) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5436416069) (lf 100062672289846) (lf 5436416069) (lf 5436416069)) (node (lf 2056371) (lf 126450951569498) (lf 2056371) (lf 2056371))) (node (node (lf 1155085) (lf 900825487650652224) (lf 6125039689778361270292) (lf 1155085)) (node (lf 95669055742090) (lf 1116978477548535836) (lf 95669055742090) (lf 95669055742090)) (node (lf 123709085524113) (lf 1026938369496236090) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293449) (lf 1130507969470382092) (lf 3293449) (lf 3293449))) (node (node (lf 83417800140907063963435012) (lf 125353654517850) (lf 720660607472500762) (lf 83417800140907063963435012)) (node (lf 169328347742228) (lf 963864884297777196) (lf 169328347742228) (lf 169328347742228)) (node (lf 794653) (lf 1008911876761583680) (lf 794653) (lf 794653)) (node (lf 3440961) (lf 1130514568285077542) (lf 3440961) (lf 3440961))) (node (node (lf 50029725442067) (lf 8264952076524132401176) (lf 999890383050162214) (lf 50029725442067)) (node (lf 1564735) (lf 963869282344288308) (lf 1564735) (lf 1564735)) (node (lf 130857387704486) (lf 1008923970718318668) (lf 130857387704486) (lf 130857387704486)) (node (lf 100064618266635) (lf 7453160220494521352200) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1597587) (lf 1035926879402246196) (lf 5903633720499123699724) (lf 1597587)) (node (lf 10773132750418740527108) (lf 810733703289798684) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99739700883462732043010058) (lf 8412724203990356328502) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130791) (lf 1035951068054077536) (lf 16712130791) (lf 16712130791))) (node (node (lf 385055) (lf 1116998270033264704) (lf 936849887495585812) (lf 385055)) (node (lf 3154468903) (lf 8855464061865049227292) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 123153758814266) (lf 14430134419) (lf 14430134419)) (node (lf 3211543) (lf 1130534358286712852) (lf 3211543) (lf 3211543))) (node (node (lf 12147925125) (lf 1117015861950873696) (lf 828753601639006240) (lf 12147925125)) (node (lf 34638307581975) (lf 1035922480751755308) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269340878) (lf 9150666030031676768320) (lf 123160269340878) (lf 123160269340878)) (node (lf 3293515) (lf 138004682702958) (lf 3293515) (lf 3293515))) (node (node (lf 18143888187405) (lf 83568923983896) (lf 909831590682116158) (lf 18143888187405)) (node (lf 21475369022) (lf 1026919678201331764) (lf 21475369022) (lf 21475369022)) (node (lf 1630363545429098570) (lf 1117015860944044108) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 864774700399067160) (lf 7010483398720960593928) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 10000375941) (lf 1008906381149601846) (lf 7453205258689818394636) (lf 10000375941)) (node (lf 10847144912193109417990) (lf 1008892084880883740) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465227) (lf 100064014712886) (lf 5436465227) (lf 5436465227)) (node (lf 2105581) (lf 1117019159479009382) (lf 2105581) (lf 2105581))) (node (node (lf 2214731789) (lf 1117002667811340360) (lf 720658408449245206) (lf 2214731789)) (node (lf 1433773) (lf 7379517379178834346028) (lf 1433773) (lf 1433773)) (node (lf 16577650839) (lf 900825483691229248) (lf 16577650839) (lf 16577650839)) (node (lf 3211559) (lf 1130496975293464602) (lf 3211559) (lf 3211559))) (node (node (lf 819738705199775878) (lf 126452897923174) (lf 7453340377673756033056) (lf 819738705199775878)) (node (lf 9076653869361651826838) (lf 1008905279020417076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564843680) (lf 8855401035659521736776) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391845) (lf 1130534361910591562) (lf 3391845) (lf 3391845))) (node (node (lf 2214846487) (lf 900803494398197784) (lf 1071971072872398928) (lf 2214846487)) (node (lf 5033746499) (lf 100061598400566) (lf 5033746499) (lf 5033746499)) (node (lf 69826438291535) (lf 1008923970718351446) (lf 69826438291535) (lf 69826438291535)) (node (lf 1080947482513244184) (lf 8191102041038283653128) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 79791760533807327459983364) (lf 117656804573242) (lf 936825693676290060) (lf 79791760533807327459983364)) (node (lf 1351817) (lf 900805692481929244) (lf 1351817) (lf 1351817)) (node (lf 1071978771065200842) (lf 1026930672914726970) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 3187075) (lf 138001058430984) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 117656804606038) (lf 936849887629803542) (lf 1543675923)) (node (lf 3691421747) (lf 8486367059599694495788) (lf 3691421747) (lf 3691421747)) (node (lf 1646745) (lf 1116998268757835840) (lf 1646745) (lf 1646745)) (node (lf 3522869) (lf 1130517866417356832) (lf 3522869) (lf 3522869))) (node (node (lf 88520954929289) (lf 8264843990133075312664) (lf 7453340379872779288612) (lf 88520954929289)) (node (lf 12953526425) (lf 900818887560986676) (lf 12953526425) (lf 12953526425)) (node (lf 125909316706469) (lf 8486529204579442917448) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408249) (lf 6272559592575707807752) (lf 3408249) (lf 3408249))) (node (node (lf 35736342700049) (lf 963853890255241240) (lf 35736342700049) (lf 35736342700049)) (node (lf 125907571875973) (lf 8855301946572114755638) (lf 125907571875973) (lf 125907571875973)) (node (lf 17248952559) (lf 1026938371241181270) (lf 17248952559) (lf 17248952559)) (node (lf 963856091493089308) (lf 855758700689211400) (lf 963856091493089308) (lf 963856091493089308))))) (node (node (node (node (lf 1138821) (lf 94567329153068) (lf 6051198665889813790732) (lf 1138821)) (node (lf 2885984291) (lf 7379472334386467536924) (lf 2885984291) (lf 2885984291)) (node (lf 12101424440460528091144) (lf 963870381855916086) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1126035161941164210) (lf 131948912394330) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 42333143932933) (lf 963875882433953856) (lf 7231844334202947633172) (lf 42333143932933)) (node (lf 24741897609229) (lf 9150548916650155622428) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080978823360086160) (lf 123151745499194) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3244301) (lf 1130525561656688652) (lf 3244301) (lf 3244301))) (node (node (lf 10268876947) (lf 131950724382810) (lf 855785094605422618) (lf 10268876947)) (node (lf 99517816152213) (lf 1035922479141044268) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825498701915) (lf 8486529200181396406336) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162439) (lf 138001058709546) (lf 3162439) (lf 3162439))) (node (node (lf 85231410240267290920763402) (lf 810731504266543128) (lf 999900283755282474) (lf 85231410240267290920763402)) (node (lf 69823350956063) (lf 9150548929844295155764) (lf 69823350956063) (lf 69823350956063)) (node (lf 7584145509) (lf 1117010363385823308) (lf 7584145509) (lf 7584145509)) (node (lf 123154362793995) (lf 5903651732698609958920) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 872488965) (lf 1116991672695062580) (lf 8781325796003048243212) (lf 872488965)) (node (lf 12148121765) (lf 819740899189112860) (lf 12148121765) (lf 12148121765)) (node (lf 13826089154) (lf 9150593966940080570422) (lf 13826089154) (lf 13826089154)) (node (lf 16577781943) (lf 1080987064327864416) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187979) (lf 109960491532360) (lf 999880487445512212) (lf 1187979)) (node (lf 7449468967) (lf 8855473069064303984668) (lf 7449468967) (lf 7449468967)) (node (lf 14094467220) (lf 1117018059967332410) (lf 14094467220) (lf 14094467220)) (node (lf 3326231) (lf 1130494776001740822) (lf 3326231) (lf 3326231))) (node (node (lf 47830433718291) (lf 1035953267681312868) (lf 8191102054232423186464) (lf 47830433718291)) (node (lf 11437512780695877238806) (lf 9150666019036560490540) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510338081) (lf 109957203198024) (lf 6510338081) (lf 6510338081)) (node (lf 3244369) (lf 1130517868430622782) (lf 3244369) (lf 3244369))) (node (node (lf 86322065875085) (lf 1080947480969297944) (lf 107764488126532) (lf 86322065875085)) (node (lf 12953575609) (lf 8855473082258443518004) (lf 12953575609) (lf 12953575609)) (node (lf 16175177901) (lf 1080989262411497548) (lf 16175177901) (lf 16175177901)) (node (lf 83571944030232) (lf 8191075019440519381000) (lf 83571944030232) (lf 83571944030232)))) (node (node (node (lf 13221666949) (lf 1035927979182309430) (lf 7010528436916257636364) (lf 13221666949)) (node (lf 12282355879) (lf 1080949679992553500) (lf 12282355879) (lf 12282355879)) (node (lf 5302214727) (lf 900825483422728250) (lf 5302214727) (lf 5302214727)) (node (lf 69826975096895) (lf 1117024657037197418) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 5436088337) (lf 117656804573260) (lf 828753600967917590) (lf 5436088337)) (node (lf 16174817455) (lf 819749697295401004) (lf 16174817455) (lf 16174817455)) (node (lf 2040023) (lf 8412616123096857378880) (lf 2040023) (lf 2040023)) (node (lf 3326247) (lf 137999044624410) (lf 3326247) (lf 3326247))) (node (node (lf 963870385950048390) (lf 136348502524010) (lf 8191237162221244547104) (lf 963870385950048390)) (node (lf 101717107974297) (lf 1080962874132086836) (lf 101717107974297) (lf 101717107974297)) (node (lf 7181492323) (lf 1026930672914874440) (lf 7181492323) (lf 7181492323)) (node (lf 3391851) (lf 5460866824533992112136) (lf 3391851) (lf 3391851))) (node (node (lf 4228112411) (lf 8855337958876459368472) (lf 8191237178713918963774) (lf 4228112411)) (node (lf 14161633475) (lf 100062672142390) (lf 14161633475) (lf 14161633475)) (node (lf 131957436235982) (lf 1080981565830021206) (lf 131957436235982) (lf 131957436235982)) (node (lf 83571944439832) (lf 765686708141637640) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 13490004101) (lf 123154362794042) (lf 828744804740546580) (lf 13490004101)) (node (lf 1400875) (lf 8412616103305648078876) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 1117002666804314170) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293443) (lf 1130514566271811592) (lf 3293443) (lf 3293443))) (node (node (lf 10403094675) (lf 1026938371845161046) (lf 7453340372176197894166) (lf 10403094675)) (node (lf 3691405347) (lf 900814489514475564) (lf 3691405347) (lf 3691405347)) (node (lf 16711950489) (lf 8412679173491640680512) (lf 16711950489) (lf 16711950489)) (node (lf 3473719) (lf 1130496975964553252) (lf 3473719) (lf 3473719))) (node (node (lf 12416393367) (lf 9150287705672744402968) (lf 7453250308979743342630) (lf 12416393367)) (node (lf 34638576115755) (lf 900818888634728500) (lf 34638576115755) (lf 34638576115755)) (node (lf 1062975421309026468) (lf 1026930674659786824) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3506553) (lf 666607516339306504) (lf 3506553) (lf 3506553))) (node (node (lf 87046200935750735069642768) (lf 1116976278525394968) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 56630687883331) (lf 900819987072614454) (lf 56630687883331) (lf 56630687883331)) (node (lf 1153054011731837136) (lf 9150666042126304673878) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 1026906486007955484) (lf 8781505937789120135176) (lf 1026906486007955484) (lf 1026906486007955484)))))) (node (node (node (node (node (lf 155653) (lf 85771236130844) (lf 909801896486158344) (lf 155653)) (node (lf 106113677893785) (lf 8855446045267516456984) (lf 106113677893785) (lf 106113677893785)) (node (lf 1646665) (lf 9150485880549023481910) (lf 1646665) (lf 1646665)) (node (lf 1666396739890462770) (lf 123152416637018) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 221195) (lf 9060565050) (lf 5903651739295679725588) (lf 221195)) (node (lf 58827831894059) (lf 900805695837372444) (lf 58827831894059) (lf 58827831894059)) (node (lf 101553310987325458780586000) (lf 126450682921018) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3514795) (lf 1130485979237498892) (lf 3514795) (lf 3514795))) (node (node (lf 14161207443) (lf 1080981567642140758) (lf 936831191234428950) (lf 14161207443)) (node (lf 12148170899) (lf 94564040409132) (lf 12148170899) (lf 12148170899)) (node (lf 6376087579) (lf 1026926274868363328) (lf 6376087579) (lf 6376087579)) (node (lf 3440955) (lf 1130525563267301412) (lf 3440955) (lf 3440955))) (node (node (lf 10805780617) (lf 7895981166252251250712) (lf 936849888703545382) (lf 10805780617)) (node (lf 1414162721943142426) (lf 1008905279020564532) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6912794663) (lf 1080973869248757832) (lf 6912794663) (lf 6912794663)) (node (lf 3359103) (lf 6051207670890045292552) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1204359) (lf 900818890580885556) (lf 7231790286609372577804) (lf 1204359)) (node (lf 11476983971) (lf 7379508363183486566428) (lf 11476983971) (lf 11476983971)) (node (lf 114362699776136) (lf 1008906378532306998) (lf 114362699776136) (lf 114362699776136)) (node (lf 8121147447) (lf 136347898544218) (lf 8121147447) (lf 8121147447))) (node (node (lf 95118293049477) (lf 1026926277485690944) (lf 747678906701889556) (lf 95118293049477)) (node (lf 95119232770189) (lf 8412724189696705167388) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 136347495645242) (lf 6107619411) (lf 6107619411)) (node (lf 3260687) (lf 1130494775867523092) (lf 3260687) (lf 3260687))) (node (node (lf 99516339658901) (lf 1026943869403299936) (lf 8191210137324945391642) (lf 99516339658901)) (node (lf 846777897163571364) (lf 1008900882987483180) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 105784551419033653416149022) (lf 1035933474525855808) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342663) (lf 1130525563669954602) (lf 3342663) (lf 3342663))) (node (node (lf 85772310036618) (lf 8412535036313332006936) (lf 8191210146121038413866) (lf 85772310036618)) (node (lf 106115691372719) (lf 8412724202890844700724) (lf 106115691372719) (lf 106115691372719)) (node (lf 8121016393) (lf 131948912263244) (lf 8121016393) (lf 8121016393)) (node (lf 774702708119928856) (lf 7231817306008113594376) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 2483134469) (lf 864791193341919286) (lf 693631313126834188) (lf 2483134469)) (node (lf 125906229502117) (lf 9150404801462079504412) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388921925) (lf 1026920779055136822) (lf 44535388921925) (lf 44535388921925)) (node (lf 17249018103) (lf 1080989262411546724) (lf 17249018103) (lf 17249018103))) (node (node (lf 1695883) (lf 1008916277022687304) (lf 8191048005539336503318) (lf 1695883)) (node (lf 1958063) (lf 9150666010240467468316) (lf 1958063) (lf 1958063)) (node (lf 65426780905495) (lf 126452293746746) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244315) (lf 1130514567211335702) (lf 3244315) (lf 3244315))) (node (node (lf 47832447049751) (lf 1117018061242564708) (lf 101165807747104) (lf 47832447049751)) (node (lf 101717107859607) (lf 8264961099116549947444) (lf 101717107859607) (lf 101717107859607)) (node (lf 17248821471) (lf 1080973869248512072) (lf 17248821471) (lf 17248821471)) (node (lf 3211615) (lf 1130534361507938372) (lf 3211615) (lf 3211615))) (node (node (lf 103914386137229) (lf 8412580072309605793816) (lf 111063023042630) (lf 103914386137229)) (node (lf 12953526433) (lf 9150666023434607001652) (lf 12953526433) (lf 12953526433)) (node (lf 69826572574827) (lf 1117019159478976588) (lf 69826572574827) (lf 69826572574827)) (node (lf 1008889888475185176) (lf 6272640657369000624136) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 319495) (lf 1116992772475125814) (lf 909828289194442764) (lf 319495)) (node (lf 1368229) (lf 7896071240443822080028) (lf 1368229) (lf 1368229)) (node (lf 7449862223) (lf 1035933474257109050) (lf 7449862223) (lf 7449862223)) (node (lf 17249018097) (lf 1130484879457419272) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805715081) (lf 125351037075467) (lf 828755799991205910) (lf 10805715081)) (node (lf 16174653585) (lf 94564040261676) (lf 16174653585) (lf 16174653585)) (node (lf 16711868617) (lf 900825487046672448) (lf 16711868617) (lf 16711868617)) (node (lf 3440941) (lf 1130493677161185312) (lf 3440941) (lf 3440941))) (node (node (lf 18143619751945) (lf 131950724497520) (lf 7010510435711887654948) (lf 18143619751945)) (node (lf 12416639129) (lf 8265006135112823734324) (lf 12416639129) (lf 12416639129)) (node (lf 15504007363) (lf 109959619231816) (lf 15504007363) (lf 15504007363)) (node (lf 3482023) (lf 7010393326728413020168) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 1026904284635693080) (lf 8781650082664010203198) (lf 1318945)) (node (lf 55530505183301) (lf 864791189114060854) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407076245678) (lf 1008923971389489238) (lf 131407076245678) (lf 131407076245678)) (node (lf 819740903416971292) (lf 882806691161735176) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 286731) (lf 94567060308012) (lf 7674755336560062316552) (lf 286731)) (node (lf 864779649611399312) (lf 9150611964845915668504) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 5436416071) (lf 1008906378532192310) (lf 5436416071) (lf 5436416071)) (node (lf 2023603) (lf 1080989262411497562) (lf 2023603) (lf 2023603))) (node (node (lf 1269899) (lf 136348770959418) (lf 7010456383720266088468) (lf 1269899)) (node (lf 90068884532267570048622602) (lf 1035913683047907356) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 132505178595529) (lf 8456339514) (lf 132505178595529) (lf 132505178595529)) (node (lf 3211529) (lf 1130494775330652172) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 117657073336406) (lf 6272613645666841002010) (lf 1220629)) (node (lf 1482805) (lf 1080958476085723180) (lf 1482805) (lf 1482805)) (node (lf 745549) (lf 105561572720704) (lf 745549) (lf 745549)) (node (lf 3350935) (lf 1130507971215212582) (lf 3350935) (lf 3350935))) (node (node (lf 32437673631771) (lf 9150359763266782461976) (lf 7453340380972290916390) (lf 32437673631771)) (node (lf 12685058221) (lf 1080962874132234292) (lf 12685058221) (lf 12685058221)) (node (lf 135805726941351) (lf 1080973870188331080) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473791) (lf 7010438362724686807048) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1335435) (lf 98965375369268) (lf 8191020978444014092300) (lf 1335435)) (node (lf 1351717) (lf 8486313007608072929308) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 1080963973643976758) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986798679) (lf 1026943868799320160) (lf 7986798679) (lf 7986798679))) (node (node (lf 774704907278172292) (lf 105562445267008) (lf 855785094202769428) (lf 774704907278172292)) (node (lf 130303739076749) (lf 9150593952646429409308) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728707) (lf 123152416636986) (lf 1728707) (lf 1728707)) (node (lf 3195157) (lf 1130514567077117972) (lf 3195157) (lf 3195157))) (node (node (lf 99516339626117) (lf 1035951068926492768) (lf 8781559990880253329434) (lf 99516339626117)) (node (lf 846777897163456660) (lf 1026915281496997932) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 123160269340878) (lf 1080969471202246720) (lf 123160269340878) (lf 123160269340878)) (node (lf 3195211) (lf 138002266783818) (lf 3195211) (lf 3195211))) (node (node (lf 18143888236557) (lf 864774695634288664) (lf 1071950177185087530) (lf 18143888236557)) (node (lf 105565935550638) (lf 9150593965840568942644) (lf 105565935550638) (lf 105565935550638)) (node (lf 8121098313) (lf 1035951066443415628) (lf 8121098313) (lf 8121098313)) (node (lf 819738704393715736) (lf 6125039683181291503624) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 10000343173) (lf 963870384875814966) (lf 828750301761896460) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 85767007715356) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5167996941) (lf 1035927978309894198) (lf 5167996941) (lf 5167996941)) (node (lf 2105595) (lf 1080989263351119972) (lf 2105595) (lf 2105595))) (node (node (lf 927837190414745734) (lf 1035937874786959432) (lf 828750302432985110) (lf 927837190414745734)) (node (lf 12819226791) (lf 810742496027377708) (lf 12819226791) (lf 12819226791)) (node (lf 14430134423) (lf 1117024657037197370) (lf 14430134423) (lf 14430134423)) (node (lf 3277089) (lf 1130491477735243802) (lf 3277089) (lf 3277089))) (node (node (lf 100615582834835) (lf 1080990363735162982) (lf 1071957877122252832) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 864790088797077556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101206689) (lf 8265105225299742343240) (lf 15101206689) (lf 15101206689)) (node (lf 3408225) (lf 138004682096710) (lf 3408225) (lf 3408225))) (node (node (lf 846763051944411276) (lf 9150449835259330035736) (lf 936859785516154954) (lf 846763051944411276)) (node (lf 9445602264933595545760) (lf 900819985864540214) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61030076833871) (lf 1117024657037197388) (lf 61030076833871) (lf 61030076833871)) (node (lf 1035911486239457304) (lf 747672309632122888) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 1368199) (lf 109960223064122) (lf 8191210129628363997196) (lf 1368199)) (node (lf 1368201) (lf 864776897476165660) (lf 1368201) (lf 1368201)) (node (lf 14966972619) (lf 963880277192015930) (lf 14966972619) (lf 14966972619)) (node (lf 17248952513) (lf 1130493675550572552) (lf 17248952513) (lf 17248952513))) (node (node (lf 14027071633) (lf 136348502523980) (lf 882806692101259286) (lf 14027071633)) (node (lf 16174817425) (lf 864785691555921964) (lf 16174817425) (lf 16174817425)) (node (lf 2040033) (lf 1026926274868248640) (lf 2040033) (lf 2040033)) (node (lf 3391797) (lf 1130507970812559392) (lf 3391797) (lf 3391797))) (node (node (lf 88520954929301) (lf 7379400274593406222360) (lf 936849888569327652) (lf 88520954929301)) (node (lf 136902151184565) (lf 8855301945472603127860) (lf 136902151184565) (lf 136902151184565)) (node (lf 6778806309) (lf 8855446071655795523656) (lf 6778806309) (lf 6778806309)) (node (lf 3539315) (lf 5534689829625983565832) (lf 3539315) (lf 3539315))) (node (node (lf 53328528777241) (lf 963853889181499416) (lf 999913472794427462) (lf 53328528777241)) (node (lf 15369543875) (lf 8412580088802280210486) (lf 15369543875) (lf 15369543875)) (node (lf 132507192107217) (lf 8486529212276024311894) (lf 132507192107217) (lf 132507192107217)) (node (lf 900805696441352220) (lf 999900281473581064) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 548899) (lf 1035922481624170540) (lf 5534689831825006821388) (lf 548899)) (node (lf 1008911880453030032) (lf 1116976278525526040) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 44535120437257) (lf 1080963973643862070) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859795) (lf 1080990361923141722) (lf 1859795) (lf 1859795))) (node (node (lf 24740957921293) (lf 900825487919087680) (lf 6272613642368306118676) (lf 24740957921293)) (node (lf 94569476931722) (lf 85770363306012) (lf 94569476931722) (lf 94569476931722)) (node (lf 132506252353681) (lf 1080981565829988410) (lf 132506252353681) (lf 132506252353681)) (node (lf 3326217) (lf 137998105100300) (lf 3326217) (lf 3326217))) (node (node (lf 10182728842672787832836) (lf 126452897726554) (lf 7674566195271317061658) (lf 10182728842672787832836)) (node (lf 101716973740181) (lf 8265105209906579554348) (lf 101716973740181) (lf 101716973740181)) (node (lf 630813) (lf 8855446067257749012544) (lf 630813) (lf 630813)) (node (lf 3522881) (lf 1130517866820010022) (lf 3522881) (lf 3522881))) (node (node (lf 50031738724379) (lf 8486313005409049673752) (lf 8781559997477323096102) (lf 50031738724379)) (node (lf 35738356244535) (lf 8265105214304626065460) (lf 35738356244535) (lf 35738356244535)) (node (lf 135255434215590) (lf 1026938369496236108) (lf 135255434215590) (lf 135255434215590)) (node (lf 109960223064075) (lf 7674521149379438624776) (lf 109960223064075) (lf 109960223064075)))) (node (node (node (lf 1597603) (lf 1035926879670681652) (lf 828744804203675660) (lf 1597603)) (node (lf 12148056227) (lf 819740897981153308) (lf 12148056227) (lf 12148056227)) (node (lf 99740291179273090748661770) (lf 8486511180285328752694) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130775) (lf 1080987063388291168) (lf 16712130775) (lf 16712130775))) (node (node (lf 647199) (lf 105562176995392) (lf 999900282278887444) (lf 647199)) (node (lf 4228243499) (lf 9150611967044938924060) (lf 4228243499) (lf 4228243499)) (node (lf 1728709) (lf 1035953265466703930) (lf 1728709) (lf 1728709)) (node (lf 3227927) (lf 1130488178931875862) (lf 3227927) (lf 3227927))) (node (node (lf 6641530511650192507012) (lf 1117015862219309152) (lf 7231871362397781671968) (lf 6641530511650192507012)) (node (lf 11437260579116744491030) (lf 1080958476085968940) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14967029966) (lf 1080969472141819968) (lf 14967029966) (lf 14967029966)) (node (lf 3342667) (lf 1130511271360757822) (lf 3342667) (lf 3342667))) (node (node (lf 88521223397525) (lf 1008889885857628184) (lf 936853188446388286) (lf 88521223397525)) (node (lf 175926223028256) (lf 8855464075059188760628) (lf 175926223028256) (lf 175926223028256)) (node (lf 1630363545429098538) (lf 123153758814284) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 864774700667502616) (lf 7231844327605877866504) (lf 864774700667502616) (lf 864774700667502616)))) (node (node (node (lf 11074117765) (lf 1008906381418037302) (lf 7674566187574735667212) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 1026906483658801180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 9150666024534118629430) (lf 5436465223) (lf 5436465223)) (node (lf 2105533) (lf 126452293779558) (lf 2105533) (lf 2105533))) (node (node (lf 5435957261) (lf 1117002668079775816) (lf 7453205264187376533526) (lf 5435957261)) (node (lf 16174669997) (lf 819749695282135084) (lf 16174669997) (lf 16174669997)) (node (lf 1108007568553951382) (lf 7896107289032050409536) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227943) (lf 138001058578458) (lf 3227943) (lf 3227943))) (node (node (lf 963853893275631750) (lf 126452293746699) (lf 7674701306558673305632) (lf 963853893275631750)) (node (lf 9076653868811560468630) (lf 1026919677798334516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 9150548940839411433544) (lf 1859683) (lf 1859683)) (node (lf 3539301) (lf 1130525566220091472) (lf 3539301) (lf 3539301))) (node (node (lf 4228128799) (lf 8265042148516679974936) (lf 1071978769453793374) (lf 4228128799)) (node (lf 13624713411) (lf 1008906378532044854) (lf 13624713411) (lf 13624713411)) (node (lf 110621361578709332299202606) (lf 1026938369496268886) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 1080947482781679640) (lf 8781397851398063046664) (lf 1080947482781679640) (lf 1080947482781679640)))) (node (node (node (lf 9740205138888510980100) (lf 117657073008698) (lf 5682272796012252938260) (lf 9740205138888510980100)) (node (lf 12416491657) (lf 7896107269240841109532) (lf 12416491657) (lf 12416491657)) (node (lf 1712209) (lf 1035937872303685690) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 1130507969201946632) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 117657073041494) (lf 999900282413105174) (lf 1812111379)) (node (lf 3959857203) (lf 864785693569187884) (lf 3959857203) (lf 3959857203)) (node (lf 2039961) (lf 105561572606016) (lf 2039961) (lf 2039961)) (node (lf 3359031) (lf 1130525562998865952) (lf 3359031) (lf 3359031))) (node (node (lf 101715631349911) (lf 8486204919017992585240) (lf 936838887815823396) (lf 101715631349911)) (node (lf 16711688377) (lf 8265042163909842763828) (lf 16711688377) (lf 16711688377)) (node (lf 129757741859012) (lf 1026930673317609544) (lf 129757741859012) (lf 129757741859012)) (node (lf 3424633) (lf 828743704423596040) (lf 3424633) (lf 3424633))) (node (node (lf 53328528744465) (lf 8855401009271242670104) (lf 53328528744465) (lf 53328528744465)) (node (lf 15369543813) (lf 9150449851752004452406) (lf 15369543813) (lf 15369543813)) (node (lf 16175194321) (lf 9150621006130030886998) (lf 16175194321) (lf 16175194321)) (node (lf 85771235835932) (lf 7453340364479616499720) (lf 85771235835932) (lf 85771235835932))))) (node (node (node (node (lf 1204357) (lf 819754097288069172) (lf 6124985642184786214924) (lf 1204357)) (node (lf 3422855203) (lf 774704902915325980) (lf 3422855203) (lf 3422855203)) (node (lf 14027399365) (lf 8265105215404137693238) (lf 14027399365) (lf 14027399365)) (node (lf 2023543) (lf 136347495776346) (lf 2023543) (lf 2023543))) (node (node (lf 42334217805837) (lf 963875882702389312) (lf 720657308937617428) (lf 42334217805837)) (node (lf 164929764409380) (lf 1008892084881145884) (lf 164929764409380) (lf 164929764409380)) (node (lf 1080987069898670224) (lf 125351037190202) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3326221) (lf 1130534357749841932) (lf 3326221) (lf 3326221))) (node (node (lf 99516339626131) (lf 136348770959450) (lf 101165405093914) (lf 99516339626131)) (node (lf 103916265447589) (lf 1116987273641672748) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332690001999) (lf 1026926275271098432) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211591) (lf 1130507971483648042) (lf 3211591) (lf 3211591))) (node (node (lf 85232590831888008332066826) (lf 819738698957897752) (lf 1071957877793341482) (lf 85232590831888008332066826)) (node (lf 69823216705591) (lf 963869284760207412) (lf 69823216705591) (lf 69823216705591)) (node (lf 8121016421) (lf 123151745499212) (lf 8121016421) (lf 8121016421)) (node (lf 136348502523915) (lf 6125012661583527231496) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1409359877) (lf 1116991672963498036) (lf 5903651734897633214476) (lf 1409359877)) (node (lf 15369347237) (lf 819740900128636956) (lf 15369347237) (lf 15369347237)) (node (lf 113263322349706) (lf 1008906380545622070) (lf 113263322349706) (lf 113263322349706)) (node (lf 16577650871) (lf 1035953265735155812) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187975) (lf 963880280480464968) (lf 5903651740395191353366) (lf 1187975)) (node (lf 7449600047) (lf 9150620974244193681436) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 125352782102586) (lf 1761367) (lf 1761367)) (node (lf 3490073) (lf 1130496975025029142) (lf 3490073) (lf 3490073))) (node (node (lf 30238650343447) (lf 1035953267949748324) (lf 828755800662294560) (lf 30238650343447)) (node (lf 11437512784544503480342) (lf 1116987274044571692) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332689952801) (lf 1008916274136842312) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342673) (lf 1130525565012131902) (lf 3342673) (lf 3342673))) (node (node (lf 103914386186389) (lf 1116976278525132824) (lf 909834889216999492) (lf 103914386186389)) (node (lf 106115691389089) (lf 1035926878798266420) (lf 106115691389089) (lf 106115691389089)) (node (lf 15906676909) (lf 1117018059967332428) (lf 15906676909) (lf 15906676909)) (node (lf 83572212465688) (lf 7010501413119470108680) (lf 83572212465688) (lf 83572212465688)))) (node (node (node (lf 13221798021) (lf 100064887128118) (lf 7231889365801174908940) (lf 13221798021)) (node (lf 15503581351) (lf 1116978477548388380) (lf 15503581351) (lf 15503581351)) (node (lf 6375989323) (lf 963875879145439290) (lf 6375989323) (lf 6375989323)) (node (lf 69826438225983) (lf 131949851967594) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 9731940489) (lf 117657073008716) (lf 7010510428015306260502) (lf 9731940489)) (node (lf 1581229) (lf 8855256905078282829868) (lf 1581229) (lf 1581229)) (node (lf 1761433) (lf 8486403099391829803072) (lf 1761433) (lf 1761433)) (node (lf 3195179) (lf 1130514567479771162) (lf 3195179) (lf 3195179))) (node (node (lf 1253401) (lf 136348770959466) (lf 936836688792567840) (lf 1253401)) (node (lf 136901614297269) (lf 7379562419573154644020) (lf 136901614297269) (lf 136901614297269)) (node (lf 7181459523) (lf 1035937872303833160) (lf 7181459523) (lf 7181459523)) (node (lf 3457387) (lf 5534653800828964536328) (lf 3457387) (lf 3457387))) (node (node (lf 6375596059) (lf 9150485864056349065240) (lf 936853181466984510) (lf 6375596059)) (node (lf 15235375299) (lf 1080963973643714614) (lf 15235375299) (lf 15235375299)) (node (lf 131957436235950) (lf 1117010363385856086) (lf 131957436235950) (lf 131957436235950)) (node (lf 83572212875288) (lf 7453250292487068925960) (lf 83572212875288) (lf 83572212875288)))) (node (node (node (lf 13490135177) (lf 123154631229498) (lf 7010438369321756573716) (lf 13490135177)) (node (lf 32438747504683) (lf 8486403079600620503068) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843418185) (lf 109959619084346) (lf 62127843418185) (lf 62127843418185)) (node (lf 3318163) (lf 1130517864806744072) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 1026938372113596502) (lf 7674701301061115166742) (lf 12013707411)) (node (lf 3691405331) (lf 8265042159511796252716) (lf 3691405331) (lf 3691405331)) (node (lf 16711753881) (lf 8855401031261475225664) (lf 16711753881) (lf 16711753881)) (node (lf 3506487) (lf 138001058660388) (lf 3506487) (lf 3506487))) (node (node (lf 88520954912905) (lf 702645113209454616) (lf 8781415882289246978086) (lf 88520954912905)) (node (lf 34638576050203) (lf 8855337974269622157364) (lf 34638576050203) (lf 34638576050203)) (node (lf 129757741613220) (lf 1035937872572366920) (lf 129757741613220) (lf 129757741613220)) (node (lf 3539321) (lf 7674512142180183867400) (lf 3539321) (lf 3539321))) (node (node (lf 87046201075363972919820312) (lf 83571340165144) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 98530627489893313900199942) (lf 8265042165009354391606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974947) (lf 1080981566769725526) (lf 974947) (lf 974947)) (node (lf 85771235967004) (lf 882780298453483528) (lf 85771235967004) (lf 85771235967004)))))) (node (node (node (node (node (lf 286725) (lf 810742500255236140) (lf 936823494653034504) (lf 286725)) (node (lf 123705863938193) (lf 1008889887871205400) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120453701) (lf 900819989488533558) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056439) (lf 1080987063388209242) (lf 2056439) (lf 2056439))) (node (node (lf 352267) (lf 9329000506) (lf 6051225691885624573972) (lf 352267)) (node (lf 58827831861283) (lf 85767947386908) (lf 58827831861283) (lf 58827831861283)) (node (lf 101553901283135817486237712) (lf 7114162234) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3547567) (lf 1130488178260787212) (lf 3547567) (lf 3547567))) (node (node (lf 12013756563) (lf 1117010364392734806) (lf 999881586957139990) (lf 12013756563)) (node (lf 12282388643) (lf 1008900880974053420) (lf 12282388643) (lf 12282388643)) (node (lf 6107521051) (lf 1035933474257322048) (lf 6107521051) (lf 6107521051)) (node (lf 3473723) (lf 1130534359360454692) (lf 3473723) (lf 3473723))) (node (node (lf 12416458905) (lf 774702704831594520) (lf 999900283486847014) (lf 12416458905)) (node (lf 12953559221) (lf 1026919677798481972) (lf 12953559221) (lf 12953559221)) (node (lf 61029808365639) (lf 1117002666804592712) (lf 61029808365639) (lf 61029808365639)) (node (lf 3383707) (lf 6124994647185017716744) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335431) (lf 98965375254580) (lf 666609715362562060) (lf 1335431)) (node (lf 12013854883) (lf 810733699934355484) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1026920777310224438) (lf 1663051) (lf 1663051)) (node (lf 8523800679) (lf 8486529217773582450784) (lf 8523800679) (lf 8523800679))) (node (node (lf 6346382602072256233604) (lf 1035933476472012864) (lf 8191102047635353419796) (lf 6346382602072256233604)) (node (lf 11611185293) (lf 8486511165991677591580) (lf 11611185293) (lf 11611185293)) (node (lf 5839151171) (lf 8456454202) (lf 5839151171) (lf 5839151171)) (node (lf 3293455) (lf 1130496974890811412) (lf 3293455) (lf 3293455))) (node (node (lf 10537345173) (lf 1026943867054456843) (lf 8781505947684724785178) (lf 10537345173)) (node (lf 846777897163571348) (lf 8486529189186280128556) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 105785658228184424664121374) (lf 8855473088855513284672) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375433) (lf 1130534359763107882) (lf 3375433) (lf 3375433))) (node (node (lf 10403070090) (lf 8486322012608304431128) (lf 8781505956480817807402) (lf 10403070090)) (node (lf 105565935550638) (lf 8486511179185817124916) (lf 105565935550638) (lf 105565935550638)) (node (lf 8121098341) (lf 136347495645260) (lf 8121098341) (lf 8121098341)) (node (lf 810731504870522904) (lf 693629114103578632) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 4630618117) (lf 900819990092513334) (lf 8781343810401557757964) (lf 4630618117)) (node (lf 125906229436549) (lf 819740902544556060) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436448843) (lf 1035927976967716918) (lf 5436448843) (lf 5436448843)) (node (lf 16712130745) (lf 1117018059967381604) (lf 16712130745) (lf 16712130745))) (node (node (lf 1433735) (lf 1026930675263766600) (lf 6051252714582900473878) (lf 1433735)) (node (lf 11745452199) (lf 1080949680932519964) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248672326) (lf 131948912394298) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3277083) (lf 1130517865746268182) (lf 3277083) (lf 3277083))) (node (node (lf 84022336846697872777953286) (lf 125353654730852) (lf 909828290536620064) (lf 84022336846697872777953286)) (node (lf 100617327796375) (lf 819754095341912116) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321377) (lf 1117002666804346952) (lf 15101321377) (lf 15101321377)) (node (lf 3277151) (lf 138002265882694) (lf 3277151) (lf 3277151))) (node (node (lf 720662262378037388) (lf 8486367048604578218008) (lf 114361557975110) (lf 720662262378037388)) (node (lf 17248559289) (lf 1080962875072053300) (lf 17248559289) (lf 17248559289)) (node (lf 69826572574823) (lf 126452293746764) (lf 69826572574823) (lf 69826572574823)) (node (lf 1008889888743620632) (lf 828753600028393480) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 581639) (lf 100064618856502) (lf 936849886958714892) (lf 581639)) (node (lf 12416508069) (lf 864776896402423836) (lf 12416508069) (lf 12416508069)) (node (lf 14027448523) (lf 105560230330426) (lf 14027448523) (lf 14027448523)) (node (lf 17249018081) (lf 1130485978969063432) (lf 17249018081) (lf 17249018081))) (node (node (lf 1187977) (lf 125353654517836) (lf 7453250300183650320406) (lf 1187977)) (node (lf 1581201) (lf 1026915279751823404) (lf 1581201) (lf 1581201)) (node (lf 14430052505) (lf 963875879145537600) (lf 14430052505) (lf 14430052505)) (node (lf 3457325) (lf 1130494776672829472) (lf 3457325) (lf 3457325))) (node (node (lf 1261025489527685140) (lf 136348502573176) (lf 7010528450110397169700) (lf 1261025489527685140)) (node (lf 16711622839) (lf 8412580087702768582708) (lf 16711622839) (lf 16711622839)) (node (lf 15504007331) (lf 8412724213885960978504) (lf 15504007331) (lf 15504007331)) (node (lf 3359091) (lf 7231754255613330292744) (lf 3359091) (lf 3359091))) (node (node (lf 35736342749209) (lf 1035911484024651800) (lf 936856480001867844) (lf 35736342749209)) (node (lf 97926681079912863791333380) (lf 7896071254737473241142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1974385) (lf 8855446079352376918102) (lf 1974385) (lf 1974385)) (node (lf 85770967138332) (lf 101164197134344) (lf 85770967138332) (lf 85770967138332))))) (node (node (node (node (lf 548875) (lf 94567328743468) (lf 8191264170624869285896) (lf 548875)) (node (lf 1008894837687255184) (lf 1026904286380720152) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 44535120453641) (lf 1026920777310109750) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056419) (lf 1117018059967332442) (lf 2056419) (lf 2056419))) (node (node (lf 1400971) (lf 9060728890) (lf 693635711173345300) (lf 1400971)) (node (lf 90068884532267569981440010) (lf 85769021128732) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132506252353743) (lf 117653784674362) (lf 132506252353743) (lf 132506252353743)) (node (lf 3227913) (lf 1130496974353940492) (lf 3227913) (lf 3227913))) (node (node (lf 29138736029715) (lf 123154362794074) (lf 828750302701420570) (lf 29138736029715)) (node (lf 169328347856932) (lf 1116987273641558060) (lf 169328347856932) (lf 169328347856932)) (node (lf 745501) (lf 8412724209487914467392) (lf 745501) (lf 745501)) (node (lf 3375425) (lf 1130511269750145062) (lf 3375425) (lf 3375425))) (node (node (lf 50029859676187) (lf 774702707247513624) (lf 8191210143922015158310) (lf 50029859676187)) (node (lf 12685058205) (lf 1116991671688069172) (lf 12685058205) (lf 12685058205)) (node (lf 135255904018658) (lf 1117002667207360584) (lf 135255904018658) (lf 135255904018658)) (node (lf 3506559) (lf 7231799291609604079624) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1597579) (lf 1008905281637974068) (lf 8781316788803793485836) (lf 1597579)) (node (lf 55528894275619) (lf 810733701947621404) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979639883) (lf 1116992771199811638) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798647) (lf 1035951066711900256) (lf 7986798647) (lf 7986798647))) (node (node (lf 253969) (lf 1080969473014235200) (lf 882806691967041556) (lf 253969)) (node (lf 8707709974640019669132) (lf 1008892086894460956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728659) (lf 1080987063388209210) (lf 1728659) (lf 1728659)) (node (lf 3227925) (lf 1130517865612050452) (lf 3227925) (lf 3227925))) (node (node (lf 10537312389) (lf 1080987064931844192) (lf 8781650062872800903194) (lf 10537312389)) (node (lf 1499191) (lf 1035922479409578028) (lf 1499191) (lf 1499191)) (node (lf 15034212566) (lf 1116998268758081600) (lf 15034212566) (lf 15034212566)) (node (lf 3244363) (lf 138002669437008) (lf 3244363) (lf 3244363))) (node (node (lf 15944730714125) (lf 900803493190123544) (lf 882809992917844030) (lf 15944730714125)) (node (lf 12819284142) (lf 1008905281033994292) (lf 12819284142) (lf 12819284142)) (node (lf 1621361844068057160) (lf 123152416637004) (lf 1621361844068057160) (lf 1621361844068057160)) (node (lf 83571943882776) (lf 6272613635771236352008) (lf 83571943882776) (lf 83571943882776)))) (node (node (node (lf 11074084997) (lf 963870385144250422) (lf 7010483400919983849484) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 963856087936090140) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 1080963973644107830) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056429) (lf 1117018060370149476) (lf 2056429) (lf 2056429))) (node (node (lf 1187857) (lf 1080973870792310856) (lf 7010483406417541988374) (lf 1187857)) (node (lf 16040452263) (lf 8264952087519248678956) (lf 16040452263) (lf 16040452263)) (node (lf 16577716439) (lf 131949851967546) (lf 16577716439) (lf 16577716439)) (node (lf 3195173) (lf 1130493676758532122) (lf 3195173) (lf 3195173))) (node (node (lf 118209782161559) (lf 1117019160485757030) (lf 7231979448788838760480) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 900818886352912436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17248821409) (lf 8412679177889687191624) (lf 17248821409) (lf 17248821409)) (node (lf 3490145) (lf 1130517869235929162) (lf 3490145) (lf 3490145))) (node (node (lf 846764701413179532) (lf 864774699795087384) (lf 1071967774337515594) (lf 846764701413179532)) (node (lf 1597507) (lf 100060658876470) (lf 1597507) (lf 1597507)) (node (lf 61030076833839) (lf 131949851967564) (lf 61030076833839) (lf 61030076833839)) (node (lf 1035911486507892760) (lf 7453232278088559411208) (lf 1035911486507892760) (lf 1035911486507892760)))) (node (node (node (lf 1122313) (lf 109960491499578) (lf 7453367388276404027404) (lf 1122313)) (node (lf 12416508041) (lf 8855301932278463594524) (lf 12416508041) (lf 12416508041)) (node (lf 16040714443) (lf 109957203165242) (lf 16040714443) (lf 16040714443)) (node (lf 17248821441) (lf 1130494775062216712) (lf 17248821441) (lf 17248821441))) (node (node (lf 1712273) (lf 136348770959436) (lf 101165136658454) (lf 1712273)) (node (lf 1080969475363537040) (lf 864785692495446060) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 1843353) (lf 1035933474257207360) (lf 1843353) (lf 1843353)) (node (lf 3424565) (lf 137999447277600) (lf 3424565) (lf 3424565))) (node (node (lf 84122774184073) (lf 702645109854011416) (lf 7231979450987862016036) (lf 84122774184073)) (node (lf 12416622745) (lf 9150449850652492824628) (lf 12416622745) (lf 12416622745)) (node (lf 1603336999258325028) (lf 9150593976835685220424) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3252619) (lf 5682263782215928414216) (lf 3252619) (lf 3252619))) (node (node (lf 53328528777233) (lf 8265105198911463276568) (lf 1071978764487606342) (lf 53328528777233)) (node (lf 15369576645) (lf 8486367065097252634678) (lf 15369576645) (lf 15369576645)) (node (lf 16175194349) (lf 8855464093750886432854) (lf 16175194349) (lf 16175194349)) (node (lf 85771235721244) (lf 1071957875511640072) (lf 85771235721244) (lf 85771235721244))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987274648551468) (lf 5682263784414951669772) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 83571340296216) (lf 1335331) (lf 1335331)) (node (lf 4899512329) (lf 1116992771199696950) (lf 4899512329) (lf 4899512329)) (node (lf 1859763) (lf 1117019159478976602) (lf 1859763) (lf 1859763))) (node (node (lf 42333143965709) (lf 105562176585792) (lf 828750302298767380) (lf 42333143965709)) (node (lf 95668988559498) (lf 8265105201110486532124) (lf 95668988559498) (lf 95668988559498)) (node (lf 1080987069898670280) (lf 1117010363385823290) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3178765) (lf 1130514566540247052) (lf 3178765) (lf 3178765))) (node (node (lf 10182836931262867980292) (lf 126453166162010) (lf 7010510430214329516058) (lf 10182836931262867980292)) (node (lf 103915996995749) (lf 8855401020266358947884) (lf 103915996995749) (lf 103915996995749)) (node (lf 1826911) (lf 9150593972437638709312) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 1130525563401519142) (lf 3547567) (lf 3547567))) (node (node (lf 50031738740763) (lf 8855247886883911794712) (lf 855785095679164458) (lf 50031738740763)) (node (lf 69823350956091) (lf 8412679166894570913844) (lf 69823350956091) (lf 69823350956091)) (node (lf 135255904018598) (lf 1035945568885194828) (lf 135255904018598) (lf 135255904018598)) (node (lf 9060319243) (lf 8191029983444245594120) (lf 9060319243) (lf 9060319243)))) (node (node (node (lf 7158066364012550996100) (lf 98965107064884) (lf 7010438364923710062604) (lf 7158066364012550996100)) (node (lf 15369281699) (lf 7084369465202851627036) (lf 15369281699) (lf 15369281699)) (node (lf 99740291233317385855918090) (lf 1008906379203444790) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16712130743) (lf 1117015860944126048) (lf 16712130743) (lf 16712130743))) (node (node (lf 647215) (lf 105562445430848) (lf 882786895523250196) (lf 647215)) (node (lf 7449468971) (lf 1026906485403975708) (lf 7449468971) (lf 7449468971)) (node (lf 1728661) (lf 125351439925306) (lf 1728661) (lf 1728661)) (node (lf 3277079) (lf 1130491477466808342) (lf 3277079) (lf 3277079))) (node (node (lf 1237015) (lf 123154363039840) (lf 747685503771656224) (lf 1237015)) (node (lf 11437512784544503578662) (lf 1116987273641803820) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 1116998269160849472) (lf 1843297) (lf 1843297)) (node (lf 3178833) (lf 138001460543550) (lf 3178833) (lf 3178833))) (node (node (lf 88521223397517) (lf 1026904284635545624) (lf 999903583229689918) (lf 88521223397517)) (node (lf 21475368992) (lf 1026919679543509044) (lf 21475368992) (lf 21475368992)) (node (lf 1630361895557480490) (lf 1035953265466703948) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 900803497418096664) (lf 720650711867850760) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 13221601413) (lf 1026920779927552054) (lf 8781370831999322030092) (lf 13221601413)) (node (lf 12282290339) (lf 1035913683047759900) (lf 12282290339) (lf 12282290339)) (node (lf 6376005711) (lf 1080963974583681078) (lf 6376005711) (lf 6376005711)) (node (lf 1941693) (lf 9150666050922397696102) (lf 1941693) (lf 1941693))) (node (node (lf 2214731785) (lf 109960223506504) (lf 7674566193072293806102) (lf 2214731785)) (node (lf 1581231) (lf 7896026213243641315372) (lf 1581231) (lf 1581231)) (node (lf 1843415) (lf 900825484630753344) (lf 1843415) (lf 1843415)) (node (lf 3260711) (lf 1130507970409906202) (lf 3260711) (lf 3260711))) (node (node (lf 7896026202252887867526) (lf 126453166358630) (lf 8191210140623480274976) (lf 7896026202252887867526)) (node (lf 106115288719541) (lf 1035926877187293236) (lf 106115288719541) (lf 106115288719541)) (node (lf 6913040483) (lf 963880279876485192) (lf 6913040483) (lf 6913040483)) (node (lf 3342697) (lf 1130534362313244752) (lf 3342697) (lf 3342697))) (node (node (lf 6375612447) (lf 8412616101106624823320) (lf 882809985267433534) (lf 6375612447)) (node (lf 14161584323) (lf 1026920777309962294) (lf 14161584323) (lf 14161584323)) (node (lf 132507192058063) (lf 1035945568885227606) (lf 132507192058063) (lf 132507192058063)) (node (lf 1116976279532273688) (lf 7010528434717234380808) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 9740205143287027277830) (lf 9060433978) (lf 6124994653782087483412) (lf 9740205143287027277830)) (node (lf 1515657) (lf 900805693421453340) (lf 1515657) (lf 1515657)) (node (lf 53331750412361) (lf 109958276907066) (lf 53331750412361) (lf 53331750412361)) (node (lf 3227907) (lf 1130511267736879112) (lf 3227907) (lf 3227907))) (node (node (lf 1812127763) (lf 1008923973335646294) (lf 1071957876451164182) (lf 1812127763)) (node (lf 3557187603) (lf 9150449846254446313516) (lf 3557187603) (lf 3557187603)) (node (lf 16711950537) (lf 963875879414054976) (lf 16711950537) (lf 16711950537)) (node (lf 3408183) (lf 1130534359092019232) (lf 3408183) (lf 3408183))) (node (node (lf 10805780631) (lf 702645111867277336) (lf 7010528451209908797478) (lf 10805780631)) (node (lf 16711622809) (lf 8412616116499787612212) (lf 16711622809) (lf 16711622809)) (node (lf 129757741858980) (lf 8855464086054305038408) (lf 129757741858980) (lf 129757741858980)) (node (lf 3449251) (lf 7010429355525432049672) (lf 3449251) (lf 3449251))) (node (node (lf 53330676293657) (lf 963853891597418520) (lf 53330676293657) (lf 53330676293657)) (node (lf 1026930679425286276) (lf 900819986133090358) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175177937) (lf 1035945570495938646) (lf 16175177937) (lf 16175177937)) (node (lf 1008892087498440732) (lf 7674701293364533772296) (lf 1008892087498440732) (lf 1008892087498440732))))) (node (node (node (node (lf 1335429) (lf 819754097556504628) (lf 6272559594774731063308) (lf 1335429)) (node (lf 2886000675) (lf 774704903854850076) (lf 2886000675) (lf 2886000675)) (node (lf 114912455598217) (lf 8412679167994082541622) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523817079) (lf 8456585306) (lf 8523817079) (lf 8523817079))) (node (node (lf 80999653353768227677749252) (lf 105562445135936) (lf 7453205263087864905748) (lf 80999653353768227677749252)) (node (lf 164929764360204) (lf 1026906483659063324) (lf 164929764360204) (lf 164929764360204)) (node (lf 8855446076609906933904) (lf 126450683035706) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3162383) (lf 1130485979774369812) (lf 3162383) (lf 3162383))) (node (node (lf 10537312403) (lf 9060728922) (lf 909828290133966874) (lf 10537312403)) (node (lf 103916265447573) (lf 8486511174787770613804) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825498701911) (lf 8855464081656258527296) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227975) (lf 138000118366250) (lf 3227975) (lf 3227975))) (node (node (lf 85232590957989897477251082) (lf 7084369463003828371480) (lf 7231979454286396899370) (lf 85232590957989897477251082)) (node (lf 69823216705583) (lf 1008905279020679220) (lf 69823216705583) (lf 69823216705583)) (node (lf 6913040457) (lf 125351037190220) (lf 6913040457) (lf 6913040457)) (node (lf 702645113813434392) (lf 6272586614173472079880) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 2483101701) (lf 98965107228724) (lf 6272586616372495335436) (lf 2483101701)) (node (lf 12148056197) (lf 8264961085922410414108) (lf 12148056197) (lf 12148056197)) (node (lf 13826089098) (lf 8486529194683838267446) (lf 13826089098) (lf 13826089098)) (node (lf 1117028512710705334) (lf 8855473108646722584676) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1433745) (lf 109960223211592) (lf 6272586621870053474326) (lf 1433745)) (node (lf 1433771) (lf 1080949679992946716) (lf 1433771) (lf 1433771)) (node (lf 47834326425623) (lf 126450951569466) (lf 47834326425623) (lf 47834326425623)) (node (lf 3522841) (lf 138001058545686) (lf 3522841) (lf 3522841))) (node (node (lf 47830836387863) (lf 1080989263955099748) (lf 7674611234566125731872) (lf 47830836387863)) (node (lf 105015777091751) (lf 7084369478396991160372) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510223393) (lf 1026930672914759752) (lf 6510223393) (lf 6510223393)) (node (lf 3359063) (lf 1130534361105285182) (lf 3359063) (lf 3359063))) (node (node (lf 88521223348365) (lf 83571339903000) (lf 936856486981271620) (lf 88521223348365)) (node (lf 12953575585) (lf 1080962874132480052) (lf 12953575585) (lf 12953575585)) (node (lf 131957302001836) (lf 125352782102604) (lf 131957302001836) (lf 131957302001836)) (node (lf 963853892201398296) (lf 7231862342004387381256) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 1105927) (lf 1080963975187660854) (lf 7453250294686092181516) (lf 1105927)) (node (lf 15503646887) (lf 85770363158556) (lf 15503646887) (lf 15503646887)) (node (lf 7449731147) (lf 105559156588602) (lf 7449731147) (lf 7449731147)) (node (lf 1720444884563640414) (lf 136347898544234) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805715085) (lf 9328869452) (lf 7231871356900223533078) (lf 10805715085)) (node (lf 1417361) (lf 9150404810258172526636) (lf 1417361) (lf 1417361)) (node (lf 15101255881) (lf 900825485704495168) (lf 15101255881) (lf 15101255881)) (node (lf 3260715) (lf 1130517866014703642) (lf 3260715) (lf 3260715))) (node (node (lf 18143619768341) (lf 9329164394) (lf 999887084515278880) (lf 18143619768341)) (node (lf 12953526455) (lf 864790089602433076) (lf 12953526455) (lf 12953526455)) (node (lf 15504023779) (lf 109958277054536) (lf 15504023779) (lf 15504023779)) (node (lf 3285391) (lf 5682227753418909384712) (lf 3285391) (lf 3285391))) (node (node (lf 4228112407) (lf 900803496814116888) (lf 999903577189695550) (lf 4228112407)) (node (lf 1017928978064244931) (lf 1116992771199549494) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1080995317645164718) (lf 117656200626262) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 774704907143184412) (lf 8191120055436793167880) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 7379382255801213173892) (lf 125353654517818) (lf 675621312663830548) (lf 7379382255801213173892)) (node (lf 58827026571307) (lf 900805694495195164) (lf 58827026571307) (lf 58827026571307)) (node (lf 62128917192781) (lf 6040420410) (lf 62128917192781) (lf 62128917192781)) (node (lf 3350935) (lf 1130525561388253192) (lf 3350935) (lf 3350935))) (node (node (lf 14161191059) (lf 1035945571099918422) (lf 8191210135125922136086) (lf 14161191059)) (node (lf 3959840787) (lf 8855337969871575646252) (lf 3959840787) (lf 3959840787)) (node (lf 1117015867253129368) (lf 9150548936441364922432) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3522871) (lf 1130507971080994852) (lf 3522871) (lf 3522871))) (node (node (lf 101715631349909) (lf 774702702684110872) (lf 855785095410728998) (lf 101715631349909)) (node (lf 1414164371814629418) (lf 9150485879449511854132) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1892455) (lf 8855473093253559795784) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 8191020976244990836744) (lf 3187075) (lf 3187075))) (node (node (lf 87046201075363972919787536) (lf 8412724187497681911832) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98531217785703672605851654) (lf 8412616117599299239990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974899) (lf 1117010363788755030) (lf 974899) (lf 974899)) (node (lf 1080949681536499740) (lf 7453367386077380771848) (lf 1080949681536499740) (lf 1080949681536499740)))))) (node (node (node (node (node (lf 548869) (lf 819749699509993516) (lf 999873890375745544) (lf 548869)) (node (lf 123708011454621) (lf 8486529178191163850776) (lf 123708011454621) (lf 123708011454621)) (node (lf 4899528773) (lf 963870381587398710) (lf 4899528773) (lf 4899528773)) (node (lf 2023651) (lf 1117015860944044122) (lf 2023651) (lf 2023651))) (node (node (lf 614411) (lf 131950724382778) (lf 6272586620770541846548) (lf 614411)) (node (lf 90067113590792198824411146) (lf 1008892084881031196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553901350691461298454544) (lf 131948912148538) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3383707) (lf 1130491476795719692) (lf 3383707) (lf 3383707))) (node (node (lf 14161240211) (lf 1117010364661170262) (lf 1071939182068809750) (lf 14161240211)) (node (lf 12282388627) (lf 1026915279751970860) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 1080969471202115648) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522875) (lf 1130496976098770982) (lf 3522875) (lf 3522875))) (node (node (lf 6789122479188201341064) (lf 8264916047727113371672) (lf 1071957877524906022) (lf 6789122479188201341064)) (node (lf 12953559213) (lf 1035926877187440692) (lf 12953559213) (lf 12953559213)) (node (lf 61029808136231) (lf 109959619362888) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408255) (lf 6272568599774962565128) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597575) (lf 963869285364187188) (lf 7453151215494289850380) (lf 1597575)) (node (lf 15235080355) (lf 810733700873879580) (lf 15235080355) (lf 15235080355)) (node (lf 50033081294923) (lf 1035927976699183158) (lf 50033081294923) (lf 50033081294923)) (node (lf 8523800663) (lf 1026943867457142880) (lf 8523800663) (lf 8523800663))) (node (node (lf 702640716170477700) (lf 1035933476740448320) (lf 828755799856988180) (lf 702640716170477700)) (node (lf 12684992653) (lf 1008892085552283676) (lf 12684992653) (lf 12684992653)) (node (lf 5839151123) (lf 1026943867054456890) (lf 5839151123) (lf 5839151123)) (node (lf 3326223) (lf 1130507970007253012) (lf 3326223) (lf 3326223))) (node (node (lf 10268876933) (lf 1026943869671735392) (lf 936833390257684506) (lf 10268876933)) (node (lf 828761849185206420) (lf 1026915280154820652) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 105785658223678075989245982) (lf 9150620994035402981440) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3457353) (lf 138001461477438) (lf 3457353) (lf 3457353))) (node (node (lf 1286173) (lf 9150404799263056248856) (lf 909820588183830570) (lf 1286173)) (node (lf 12886466742) (lf 1008905279691817012) (lf 12886466742) (lf 12886466742)) (node (lf 7584129097) (lf 8456454220) (lf 7584129097) (lf 7584129097)) (node (lf 810731505138958360) (lf 7453178234893030866952) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 2483200005) (lf 100064618446902) (lf 6125039685380314759180) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 864776894657544220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921869) (lf 8855473083357955145782) (lf 44535388921869) (lf 44535388921869)) (node (lf 17249018041) (lf 125352782151780) (lf 17249018041) (lf 17249018041))) (node (node (lf 1695879) (lf 1026930675532202056) (lf 6125039690877872898070) (lf 1695879)) (node (lf 12819226795) (lf 1116978477951549468) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856248672278) (lf 136347495776314) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178785) (lf 1130525562327777302) (lf 3178785) (lf 3178785))) (node (node (lf 84023517438318590189256710) (lf 126453166194790) (lf 936849888300892192) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 8855256909476329340980) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025113761) (lf 109959619117128) (lf 123710025113761) (lf 123710025113761)) (node (lf 3318163) (lf 138002668585030) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413228692) (lf 864774698452910104) (lf 122058139484230) (lf 846764701413228692)) (node (lf 141300197695649) (lf 1116991672091082804) (lf 141300197695649) (lf 141300197695649)) (node (lf 69826572574767) (lf 131948912394316) (lf 69826572574767) (lf 69826572574767)) (node (lf 1026904286984699928) (lf 7010510420318724866056) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 1122439) (lf 100064887291958) (lf 7231979437793722482700) (lf 1122439)) (node (lf 11208532105) (lf 8265006121918684200988) (lf 11208532105) (lf 11208532105)) (node (lf 14966989007) (lf 1116998268757737530) (lf 14966989007) (lf 14966989007)) (node (lf 17249018049) (lf 1130488177992351752) (lf 17249018049) (lf 17249018049))) (node (node (lf 14026940553) (lf 126452897726540) (lf 8191120063133374562326) (lf 14026940553)) (node (lf 1974465) (lf 94565114003500) (lf 1974465) (lf 1974465)) (node (lf 16711868569) (lf 105559156686912) (lf 16711868569) (lf 16711868569)) (node (lf 3522861) (lf 1130496975696117792) (lf 3522861) (lf 3522861))) (node (node (lf 1261021641035644936) (lf 136348771008632) (lf 855785095276511268) (lf 1261021641035644936)) (node (lf 12953526453) (lf 8486367063997741006900) (lf 12953526453) (lf 12953526453)) (node (lf 1035953273856082082) (lf 8486511190180933402696) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391859) (lf 630578719320277000) (lf 3391859) (lf 3391859))) (node (node (lf 18143888220177) (lf 1080947480969445400) (lf 999906875724578884) (lf 18143888220177)) (node (lf 13490495683) (lf 864791190053584950) (lf 13490495683) (lf 13490495683)) (node (lf 7584211025) (lf 9150593984532266614870) (lf 7584211025) (lf 7584211025)) (node (lf 85771235573788) (lf 909828288926007304) (lf 85771235573788) (lf 85771235573788))))) (node (node (node (node (lf 286739) (lf 94567328858156) (lf 8191291192222633558024) (lf 286739)) (node (lf 1008911880453062808) (lf 9150620972045170425880) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4899528713) (lf 1035927976699068470) (lf 4899528713) (lf 4899528713)) (node (lf 2056403) (lf 125352782102618) (lf 2056403) (lf 2056403))) (node (node (lf 1663115) (lf 9329164346) (lf 7453178241490100633620) (lf 1663115)) (node (lf 783720904639398026) (lf 1080949679992700956) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 132506252353737) (lf 1008923970718318650) (lf 132506252353737) (lf 132506252353737)) (node (lf 3260681) (lf 138001058463756) (lf 3260681) (lf 3260681))) (node (node (lf 29139004497941) (lf 123154631229530) (lf 7010483408616565243930) (lf 29139004497941)) (node (lf 169328347856916) (lf 94566456328236) (lf 169328347856916) (lf 169328347856916)) (node (lf 794701) (lf 8486511185782886891584) (lf 794701) (lf 794701)) (node (lf 3408193) (lf 137999849930790) (lf 3408193) (lf 3408193))) (node (node (lf 32437539397651) (lf 810731500911099928) (lf 909818389160575014) (lf 32437539397651)) (node (lf 12684992669) (lf 98964502839348) (lf 12684992669) (lf 12684992669)) (node (lf 1108016365720846502) (lf 117653784674380) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539327) (lf 675614715594063880) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1335443) (lf 1008905281906409524) (lf 5682272791614206427148) (lf 1335443)) (node (lf 55528894341157) (lf 8855247889082935050268) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979607107) (lf 100064014581814) (lf 58829979607107) (lf 58829979607107)) (node (lf 7986667575) (lf 8855473106447699329120) (lf 7986667575) (lf 7986667575))) (node (node (lf 647185) (lf 1116998269764829248) (lf 101165002440724) (lf 647185)) (node (lf 1433647) (lf 8486529180390187106332) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 1117015860944044090) (lf 14430134467) (lf 14430134467)) (node (lf 3162391) (lf 1130525562193559572) (lf 3162391) (lf 3162391))) (node (node (lf 12147990677) (lf 1080987065200279648) (lf 738678304516898848) (lf 12147990677)) (node (lf 30239992635415) (lf 8855473077860397006892) (lf 30239992635415) (lf 30239992635415)) (node (lf 15034212558) (lf 105561572851776) (lf 15034212558) (lf 15034212558)) (node (lf 3260747) (lf 138003608961118) (lf 3260747) (lf 3260747))) (node (node (lf 1946378253) (lf 83567984459800) (lf 104465953243198) (lf 1946378253)) (node (lf 1581121) (lf 8486529193584326639668) (lf 1581121) (lf 1581121)) (node (lf 61030076604459) (lf 1080987063388209228) (lf 61030076604459) (lf 61030076604459)) (node (lf 83572212318232) (lf 828750301493461000) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 13221568645) (lf 100064886997046) (lf 720652910891106316) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 85767947239452) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1695823) (lf 1116992771199942710) (lf 1695823) (lf 1695823)) (node (lf 2056381) (lf 1080990361923174502) (lf 2056381) (lf 2056381))) (node (node (lf 1140957193) (lf 1080973871060746312) (lf 7231844335302459260950) (lf 1140957193)) (node (lf 16040583343) (lf 8855247897879028072492) (lf 16040583343) (lf 16040583343)) (node (lf 14967038103) (lf 136347898544186) (lf 14967038103) (lf 14967038103)) (node (lf 3162407) (lf 1130494776270176282) (lf 3162407) (lf 3162407))) (node (node (lf 118209782145171) (lf 1117019160754192486) (lf 855771894828744736) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 98961147248692) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 141302345375905) (lf 8486466154184659615816) (lf 141302345375905) (lf 141302345375905)) (node (lf 3514795) (lf 1130525565817438282) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 900803493458673688) (lf 999913478834339920) (lf 2214846491)) (node (lf 4765294659) (lf 963870381587251254) (lf 4765294659) (lf 4765294659)) (node (lf 69826438324271) (lf 136347898544204) (lf 69826438324271) (lf 69826438324271)) (node (lf 83572212711448) (lf 7674593206973476683784) (lf 83572212711448) (lf 83572212711448)))) (node (node (node (lf 9739988966106397196292) (lf 9328754746) (lf 8781532961585907662860) (lf 9739988966106397196292)) (node (lf 1515685) (lf 864776898818342940) (lf 1515685) (lf 1515685)) (node (lf 16040845519) (lf 1008916274136809530) (lf 16040845519) (lf 16040845519)) (node (lf 1157561459784024256) (lf 1130496974085505032) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1204243) (lf 9060728908) (lf 909828289865531414) (lf 1204243)) (node (lf 1466419) (lf 8412580083304722071596) (lf 1466419) (lf 1466419)) (node (lf 2040009) (lf 1080969471202000960) (lf 2040009) (lf 2040009)) (node (lf 3473717) (lf 1130514567882424352) (lf 3473717) (lf 3473717))) (node (node (lf 101715094462613) (lf 7895909108658213191704) (lf 855774093852000292) (lf 101715094462613)) (node (lf 16711622837) (lf 900818886621462580) (lf 16711622837) (lf 16711622837)) (node (lf 130307497681061) (lf 1008916276150272072) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375481) (lf 6124985639985762959368) (lf 3375481) (lf 3375481))) (node (node (lf 53330676293661) (lf 8412679151501408124952) (lf 8781650089261079969866) (lf 53330676293661)) (node (lf 13490495621) (lf 864791191127326774) (lf 13490495621) (lf 13490495621)) (node (lf 141303419363537) (lf 9150611998930776129622) (lf 141303419363537) (lf 141303419363537)) (node (lf 963856091224653852) (lf 7231979435594699227144) (lf 963856091224653852) (lf 963856091224653852))))) (node (node (node (node (lf 1106053) (lf 1116987274916986924) (lf 5903624713299868942348) (lf 1106053)) (node (lf 2617548835) (lf 9150666008041444212760) (lf 2617548835) (lf 2617548835)) (node (lf 5436416009) (lf 100064014467126) (lf 5436416009) (lf 5436416009)) (node (lf 1728691) (lf 126452293746778) (lf 1728691) (lf 1728691))) (node (node (lf 24740957888517) (lf 105562445021248) (lf 7010483405318030360596) (lf 24740957888517)) (node (lf 1417261) (lf 8855401011470265925660) (lf 1417261) (lf 1417261)) (node (lf 1008921229322158224) (lf 117656200593466) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3195149) (lf 1130517865075179532) (lf 3195149) (lf 3195149))) (node (node (lf 99516071190675) (lf 9329000538) (lf 8781415875692177211418) (lf 99516071190675)) (node (lf 103915996995733) (lf 1008900880974168108) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332690034775) (lf 1008911878103760960) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195205) (lf 1130534359494672422) (lf 3195205) (lf 3195205))) (node (node (lf 50031738707987) (lf 9150395792063801491480) (lf 101166478835754) (lf 50031738707987)) (node (lf 69823350956087) (lf 8855401024664405458996) (lf 69823350956087) (lf 69823350956087)) (node (lf 1108016365720846502) (lf 1080981565829988428) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 9328869383) (lf 8781325793804024987656) (lf 9328869383) (lf 9328869383)))) (node (node (node (lf 1089541) (lf 1080962875944468532) (lf 675616914617319436) (lf 1089541)) (node (lf 125906229436579) (lf 7379517370382741323804) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291233317385788735498) (lf 8855446061760190873654) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781975) (lf 123153758896224) (lf 16577781975) (lf 16577781975))) (node (node (lf 81605370723245044590002182) (lf 109960223096904) (lf 936830091722801172) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 1035913683316555804) (lf 4228243495) (lf 4228243495)) (node (lf 1613973) (lf 1080989262411497530) (lf 1613973) (lf 1613973)) (node (lf 3293463) (lf 1130493676490096662) (lf 3293463) (lf 3293463))) (node (node (lf 30238247673875) (lf 123154631475296) (lf 7674593220167616217120) (lf 30238247673875)) (node (lf 11437512784544503578646) (lf 94566456573996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338129) (lf 963880277192048712) (lf 6510338129) (lf 6510338129)) (node (lf 3211601) (lf 1130514569895690302) (lf 3211601) (lf 3211601))) (node (node (lf 103914654638235) (lf 83569997725720) (lf 1071961177267748926) (lf 103914654638235)) (node (lf 106115691421881) (lf 1035926877456089140) (lf 106115691421881) (lf 106115691421881)) (node (lf 16175177957) (lf 125351439925324) (lf 16175177957) (lf 16175177957)) (node (lf 900803497686532120) (lf 7674566185375712411656) (lf 900803497686532120) (lf 900803497686532120)))) (node (node (node (lf 11074183301) (lf 1035927978913873974) (lf 7010510422517748121612) (lf 11074183301)) (node (lf 15503515811) (lf 85769020981276) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 1116992771602710582) (lf 7449747535) (lf 7449747535)) (node (lf 140754267504828) (lf 1117019159881777254) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 5435957257) (lf 109960491941960) (lf 8191075027137100775446) (lf 5435957257)) (node (lf 1974447) (lf 819749696221659180) (lf 1974447) (lf 1974447)) (node (lf 1761481) (lf 8265042170506912530496) (lf 1761481) (lf 1761481)) (node (lf 3309863) (lf 1130511268944838682) (lf 3309863) (lf 3309863))) (node (node (lf 963870386017198214) (lf 131950724382826) (lf 882793492593016864) (lf 963870386017198214)) (node (lf 12416639157) (lf 98963160514612) (lf 12416639157) (lf 12416639157)) (node (lf 7181475939) (lf 1008916274136957000) (lf 7181475939) (lf 7181475939)) (node (lf 3359083) (lf 1130534363252768862) (lf 3359083) (lf 3359083))) (node (node (lf 2080595991) (lf 900803495471939608) (lf 7674728344649111994430) (lf 2080595991)) (node (lf 15235326147) (lf 1035927976698921014) (lf 15235326147) (lf 15235326147)) (node (lf 132507192058031) (lf 117654858448982) (lf 132507192058031) (lf 132507192058031)) (node (lf 1116976279800709144) (lf 7231889363602151653384) (lf 1116976279800709144) (lf 1116976279800709144)))) (node (node (node (lf 10268778629) (lf 9328869434) (lf 6272568606372032331796) (lf 10268778629)) (node (lf 101166211170440) (lf 8265042150715703230492) (lf 101166211170440) (lf 101166211170440)) (node (lf 62128917192783) (lf 1080973869248479290) (lf 62128917192783) (lf 62128917192783)) (node (lf 3252619) (lf 137997836664840) (lf 3252619) (lf 3252619))) (node (node (lf 10134659219) (lf 1008923973604081750) (lf 855766397270605846) (lf 10134659219)) (node (lf 3959873587) (lf 900814488574951468) (lf 3959873587) (lf 3959873587)) (node (lf 15101141145) (lf 8265105220901695832128) (lf 15101141145) (lf 15101141145)) (node (lf 3424567) (lf 1130494776941264932) (lf 3424567) (lf 3424567))) (node (node (lf 10268893321) (lf 8855139800492854706200) (lf 765703200816054310) (lf 10268893321)) (node (lf 9150449853405433594008) (lf 8486403092794760036404) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 125909249589412) (lf 9150611991234194735176) (lf 125909249589412) (lf 125909249589412)) (node (lf 3473785) (lf 7231790284410349322248) (lf 3473785) (lf 3473785))) (node (node (lf 87045020344130017658339344) (lf 1008889885857890328) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 56630687899719) (lf 7896107283534492270646) (lf 56630687899719) (lf 56630687899719)) (node (lf 17248952529) (lf 1080981565830152278) (lf 17248952529) (lf 17248952529)) (node (lf 1008892087766876188) (lf 8191210127429340741640) (lf 1008892087766876188) (lf 1008892087766876188))))) (node (node (node (node (lf 1597573) (lf 98965375107124) (lf 828743704692031500) (lf 1597573)) (node (lf 11476967587) (lf 8486276978811053899804) (lf 11476967587) (lf 11476967587)) (node (lf 13490495625) (lf 963870382929657910) (lf 13490495625) (lf 13490495625)) (node (lf 8121147495) (lf 1117024657037197402) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000833945388945089052676) (lf 1008911878707740736) (lf 7674566191972782178324) (lf 81000833945388945089052676)) (node (lf 11611234469) (lf 1035913683048022044) (lf 11611234469) (lf 11611234469)) (node (lf 1080987069898621072) (lf 7114276922) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3211535) (lf 1130491477332590612) (lf 3211535) (lf 3211535))) (node (node (lf 12147925139) (lf 9329164378) (lf 999900282681540634) (lf 12147925139)) (node (lf 101716973625493) (lf 8855446056262632734764) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364451415) (lf 9150611986836148224064) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260743) (lf 1130514568553513002) (lf 3260743) (lf 3260743))) (node (node (lf 85232590957989897410068490) (lf 7379517368183718068248) (lf 855777392386883626) (lf 85232590957989897410068490)) (node (lf 69823216672815) (lf 1116991671688183860) (lf 69823216672815) (lf 69823216672815)) (node (lf 8121098343) (lf 126450683035724) (lf 8121098343) (lf 8121098343)) (node (lf 702645114081869848) (lf 828747002958528520) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 4630585349) (lf 98965375664180) (lf 828747003226963980) (lf 4630585349)) (node (lf 15369412773) (lf 8486322014807327686684) (lf 15369412773) (lf 15369412773)) (node (lf 13624688778) (lf 1026920777712959542) (lf 13624688778) (lf 13624688778)) (node (lf 2039929) (lf 9150621013826612281444) (lf 2039929) (lf 2039929))) (node (node (lf 1695889) (lf 109960491647048) (lf 828747003898052630) (lf 1695889)) (node (lf 1433767) (lf 1116978477548781596) (lf 1433767) (lf 1433767)) (node (lf 52232641372183) (lf 1080990361923141690) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162395) (lf 1130507970141470742) (lf 3162395) (lf 3162395))) (node (node (lf 47832447000599) (lf 1080989264223535204) (lf 855785095008075808) (lf 47832447000599)) (node (lf 105015777091735) (lf 7379517383576880857140) (lf 105015777091735) (lf 105015777091735)) (node (lf 1585320401457250336) (lf 1035937872303718472) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424599) (lf 138001863196740) (lf 3424599) (lf 3424599))) (node (node (lf 103914654638229) (lf 7379562404179991855128) (lf 999906881764573252) (lf 103914654638229)) (node (lf 12953559225) (lf 1116991671688314932) (lf 12953559225) (lf 12953559225)) (node (lf 1957999) (lf 126450951569484) (lf 1957999) (lf 1957999)) (node (lf 963853892469833752) (lf 738665110377365512) (lf 963853892469833752) (lf 963853892469833752)))) (node (node (node (lf 73735) (lf 1080963975456096310) (lf 855785093665898508) (lf 73735)) (node (lf 127005875298467) (lf 7379562406379015110684) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 1008911876090232890) (lf 6375989319) (lf 6375989319)) (node (lf 1720444884563640382) (lf 1117024657439916144) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1187981) (lf 123154631229516) (lf 747680006213517334) (lf 1187981)) (node (lf 1974445) (lf 864785690750566444) (lf 1974445) (lf 1974445)) (node (lf 16711950551) (lf 8855337980866691924032) (lf 16711950551) (lf 16711950551)) (node (lf 3309867) (lf 1130525562596212762) (lf 3309867) (lf 3309867))) (node (node (lf 13745439023113) (lf 1117024658043895920) (lf 8781559994178788212768) (lf 13745439023113)) (node (lf 106115288719513) (lf 7896071253637961613364) (lf 106115288719513) (lf 106115288719513)) (node (lf 15369789635) (lf 1080973869248626760) (lf 15369789635) (lf 15369789635)) (node (lf 3309935) (lf 5903588682303826657288) (lf 3309935) (lf 3309935))) (node (node (lf 6375596055) (lf 83568924131352) (lf 1071961172301365310) (lf 6375596055)) (node (lf 1613893) (lf 100064014319670) (lf 1613893) (lf 1613893)) (node (lf 131957436039342) (lf 8412724221582542372950) (lf 131957436039342) (lf 131957436039342)) (node (lf 810733704162213916) (lf 8781415865796572561416) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 1138699) (lf 126452897726522) (lf 7674521155976508391444) (lf 1138699)) (node (lf 32438613270563) (lf 8855337961075482624028) (lf 32438613270563) (lf 32438613270563)) (node (lf 62128917192777) (lf 123151745384506) (lf 62128917192777) (lf 62128917192777)) (node (lf 3449251) (lf 1130534357481406472) (lf 3449251) (lf 3449251))) (node (node (lf 10403111059) (lf 1035945571368353878) (lf 882787995034877974) (lf 10403111059)) (node (lf 12282405043) (lf 900814491930394668) (lf 12282405043) (lf 12282405043)) (node (lf 6376087635) (lf 963875881829974080) (lf 6376087635) (lf 6376087635)) (node (lf 3359035) (lf 137999715713060) (lf 3359035) (lf 3359035))) (node (node (lf 10268876937) (lf 7379472332187444281368) (lf 101166210400294) (lf 10268876937)) (node (lf 1414164371814629402) (lf 900818889976905780) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7449927751) (lf 9150620998433449492552) (lf 7449927751) (lf 7449927751)) (node (lf 3219847) (lf 5682272789415183171592) (lf 3219847) (lf 3219847))) (node (node (lf 87046201075363972785569808) (lf 8486511163792654336024) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 98531217821735768226848774) (lf 900819988146356278) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811091) (lf 1026943867054456922) (lf 811091) (lf 811091)) (node (lf 1116978478555529244) (lf 7674728314962298044424) (lf 1116978478555529244) (lf 1116978478555529244)))))))
set_option maxRecDepth 524288 in
private def p34271 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c543bd86408703184430686050c9a0d4c1ae836504ba34b42ba8d230b36346a17ec6110c1a18143268c51069a0d4c1b2826504ba39742ba8e530b36391a088c64f0c220dfc1c082fd05ee0bcc13d811118a22f041ab832526523b54160934082231b3c0888bb70d53399c13a8ed282230a5c76a8e7324e23afc9a18e9101b64bcc9a281b51d4e3bac0ae92711d7e036c97981b51dd607449a28ea700c2051435786b50efa1d7435486d5022249cc0238f0b04ce3bf29a1c29904e23bf2367d3431daa022c9388ebf26923bac0d292a901f23a4475380cf02be1b3a9a4d2711d7e03540b086cfa68e017c03786890d161df43bf86cf0d5649cc78581111d220a641318efc8223022c9a28ea70222069c0d0534581164d129a3c08b007200ec7488ea7268b03e40dc81a2a6870b045db934187523b4c99fc35d06ce2d125dbc2c1075249c4994864f0c22181417382d507720eb4192834f04ba2ef42ed8bb7267b1714942533b85ee0e6c1bf526981ba49a299cc16102be3a7c9548e808f071e143c19256a66f3b442d78edaa4034804733533588fa10ac7a6533381ea4c62998c5930bc54cbe23480caa65b4bdc7a2532b867e0eb2994c0f924693ade750815d1d6d4c9e77781d11d854c5e1799316a6234c4475981cf1d694b1677381cf03a23b449388eba8ba34b1403186a30daa02dc2e88252a64b02dc9649272a6471db436953219d763a94737931f82be0512346c76d0d194c762d78f10a63705840fb531980c202dc9658148a62f0c34113837ea62b1e1437f4d259a4634942e28d2ea6270dc41b183a6a62307440eb8eca82f7012c0bd530f98a231342e28c44a61b3c442c38f44a6171dfc34b53098afe3c3a983c32d24e54c162c08ecea5f7022497d530380a60292980c08500c6087496e82890da24bfe3bf86daa5934b2436952fd8112014c97dc0e101514be603192dca5ef023c21e52f58d3a1df434a52f38112012405252f19986170c65e52ef80d2193c976807d02e205b40e352ed8c9e012402581ca8ce300e433d8073049a1a2400986710e320ff2975c08f08ca10f296dc46525b54b0e22e84611e8919f639180b70cfa1a9a33dc6cf0dae19c433d86890e424b0a974c6a1016d19de05b869d0d4219c433b86890e3a4b0e9618072a5cf02dc1fe86a125cb1db438e42a385460a42971c6d70e8e1c82970c06300ca3c3a96fc21505294b7610e824ca5b7022421e52d9850232fa96bc3d1097e100296ac02f05294b4e075854b04254b46037800302894b3e96580b6a58f4b1c05b4d338eda1aca692cd331a56172469252cd897e3af2965c6b325931db435052c78d464b1690b8144a587001c1fe52c18b5e3b0a95fc083010a3b4295ec089015149a604481bd24d14aee3be86aea573018401e80d502c24ade03780b724df49bc34452b58eba1b12959c3b9067a0e9a958c2c1255f0b6c1d452ad8112029a945d28b0d9d4aae0eb8144a55306d494d52a78efa1b3a952c77f0d814a16160928507514a8e3be8718a5431dfc34f529f8c9e022404581c90ff60a043f3529d8752032c1d7844f03ee02dc93786c6a537022c0d0526ba4d606ac0448e9aa5330b041d652658c221814034806b069e499294bc3b907514a56338868900dd4a4e1dd83a8a5231ad43ae86d4a51f0514037928d8d5e4a2e3be8688a5131dfc3555277811a49da943c089009202a2909c08f24254a1616083ad06ba3cc2941c6b7043a092c940c67b0dad49fe1038550a4fb1e1c3acc7810eb149ee06c81f6a4f31b5c05b867b0d4949de1638290a4eb0b041de83a8a4e3022c9385273843a092a938c0ff034949be3be869ca4db0f4c2b9526b834e06a40d58eb11d3649a602880a4a4cf117c7a55265818a0eb2931c0bd0759498632586050ec30d9432446818d021d8292fc23f244d48d604581a48dfb0b3c1d446858d0a1bf2113d2350dfd089611282270c3149761248334a4b7490c343c6870f0549660a6834ea4af1874330522fa45e1bfa92ac2f324a7190418792518ee21bae3c086ea8cff1dcc33f924f8e220ec2343c6870ede1902926c2ff0649492e085830ea493198c32452478c3a1902922c6870e19490e3148660a48307d41d9523f8d0e1c341d9523d876648ee19b92398e1a1bce3c286f28403080409281c68ddb1bb41d9867f0e2148de3c192358f0a1ba2919c2f1061d48c609f83368ed31da430146bb820a1862341c6830d7548be3c2876ea45b19fc37b83368e7b1e1439e42eb8eea1bb216cc2eb05b2032a915c62f245304fc263449f858a0a3a24ac495017e127a913c367244b0e14191522381ee04ca90fd21f244348842cc85a51b8548866e5859b1b81487e6dd8db90b3e36d290ecc8119121694643521b817e08320bdc06701c605ec03e52198e3e485e3ae86b4a42b030c0638034a42711ac220521181c605c4105520f8bf20b0c906c46f0195482e07180670306107c03e520981d20bb2903c719240b1df439a5203858617822a7c54f0cad480673c85071cf947fe11f857a8877023c1e9843a8a8f151c233852e883b019c073841d00f910ee232843aa3fb0e3c32b51fb8712195a3a8c2c9052112463c087508913122424880caa3f3197c3b791f78f0a1e0a8fac6210c8147ce3118640a3e312ac2568034a3c70bdc1c9837ca31b478c8ee85872319) (ReplayFast.packedGroup 6 0x4bd405b523f8d3e02da902c0b7090e481434e4ef9811a0b12750cb4507690a7e046829f05253a7630686050b252d5e01c803b1d422d5c7404e5b81ea0512697c37b050d34ae04282869a4b1834302858c9a4748d407c81cc996b0e541d84c65857a0a5261fd2712652061a5f7c7870e031e043804bb780be03540e881f7028a34cc36446dd8eba1b720d0c64f0116068491a80f9039a024493893391d3a058c75a469b8e161a6a5abc08901be0a949814b458ee61c42162c223058a0a5233cc7470cf12cde763865b1d912cd605b926f00e12cce2f985de965b0ee41d346ffa47e1bfa3b9c7750ee52bce35280b695cf3b549388ebe95b349c476943818e821d3c3c642fd85e60c3a14ec06324e6092c96f8ed0822304443088605053a0b0417e838124e24a6494b83a9069e0b6c173825d1666176c99e8b2c8703044414e8381074e0ee4769438182220bf414e82c10c0a192c56c82db07720b9c93b8b331da20e0412e8649165a167c59a43819d9e0ac4980857d07012b66088829d11070b041d442fd853a0b049578b36853b0a74308860d0c0a193417e8ed515b20b7c16d8b4511060e5472d8ae70696098c12e85751ca616647234ae78c1a193413783650aea39742d28e4691070a7417e8ed515b20b6c5a282d105be18443028ae704ba220c1a54ae78bb634947704ad985fa3b5414e86110c1a18143268b37072a0e6c5798ad905ce0d74599834b04c609742ba8b2d0b322c9a17ec29d0c22181493882fd04d20d4c5738b4505b62cdc1cd8ad8968b2d141c9839b1a5d2d16628839517dd2b9e30682fd04de19342ba92710c221814134835311062b9c56c8c3f05be31342d385a517fe13bc6274ae7853a0bdc4db837e91071834137864d0aea220c134860515e6346c16f8d2b0b32164c69149b78762491437f488385b60dcc1738b33164e169459a42fda4e20a743088605069a0bf416d8b3711062b6217ec6110c0a0d3414e82fd17de34bc441c39b1e4d0bf63088605069a0a7479383950726314214ec6110c0a332457382df05b60b446628c6507520a7493882fd069a2eda17eccc50c1a1814326826904de15d465a85990b2632f214eccc90c1a193476a839717b23b4c13783650aea331c2d28cb482231844302811119920bf4160829d24e24a6494b83a9069e0b9c12e8cc5197a0e062ed933c853b0bf40888ed324ea3b2c160931304ea4cac14e89b685fb044466486110c1a193417e8ed51da609bc7668575196a08bc5ab922706ae31941cb8bd885fb3324308860524e20e041a68bd911060bf463248839106221464f8cc90c9e192c1e582d505ce0b9466281a10196081c65585191e5e119c796847d19090e069388cc90c221834302864d04d209bc1a9857517b232d41c08c6506e60b9c66385a519890e0614b8b45072e3c6c78582b107012f06928830c976f2f6417ec3971e4d0a7675981611ccd044632786110c0a044437f87850dc21ba417e8ef9267e49c494c9329069e0c9404581a12532097416083a92652193c306864d24ea098c17381cd0aea176c0489285053a2edc771822f1c761714721429d9782391c117829ca67f3be476952b98c4e14743304ef985fa0de6160929685fb0de417e81110dfe1e143868ef904de3bf41d893449df30bf47934ee385e60c321bcc2fd052e0cb41bc9299168a3c6c13d8380985309a47934381865a4a6414b8b451e360214793838105323a4413a8c291ce530d697b8f369853037c9388ebf01160694954802300623bac0e892b9089e032c22082c316d33cdc22e8f3c968b022c5a243819e4e09bc77e4379865a0bf494c8ed485fb0a5c1bc82fd05ee0e6c1c9895d1a5e0e0461a8ed0870325741c882970c2230a49138bc107022d16149802f24690e06306864d07023be217ec3790722044437f87850dd20a5c3088605168a0bf41ca8b691dc6022c938834d17de0b541488f1885fb0de41c882fd24e23b8a5b4c60d0c9a4cfc1ae835716d20c34115857526854cfe306864d17de4cfc186822b26812d161bc83910c2218145a241118c221814088839106f20e0c17b8b4585e63b8c93882fd072a4d245a28265267e0d4c5f74b45a4e2022c32786110c0a0d345a2832501f206929a4c6110c0a4d2499f9227069a2d129a4c64f0c222da45f7835706453b8e14b8ed11d6f023461ac2bd05210de61bc8eb7186a0e547718ecd1da64d16306864d0aea4d0c5f78c3f045e4cfa9a1c35d06ae2da41178d1a986b18343268c511dc63b349a1835718694d0e32786110c1a19341918c349d6f0de41cd83931a5e3adc771c26f1da53ade308860d0c9a3b349138c3597820e0611785751c8d0de61bc839107020e6c1c98d2f185230d41b88a150c22489c5e092710116183432681a501f20f0c2ba8e47045e3adc7714c358c9e192c1e592a91d1e0a6477d4c299c3a022c327864b18520f2c0d082070a1238da614c22b06e60d9c72e8bc1061a1b3e37887150ef647ca1c0d27106f20e44308860505fa0e541c0822b185209941a98bef267e0dcc627830d0c3a1b3a614d2710116193c30886050c9630a21c0d2710116193c30886050c960e04614c34d18522fbc1e581a1040e142461a43818c220e041ab922717dd0e0693882fd0c1a19341c08b4517de0dcc627861d25e64d061178575187d4bce18686cf8de2)) (q (ReplayFast.packedGroup 6 0x87c77b803d002a01cc07984091e1910a61e8808d00be02dc350876d0e3a161c20084bb0a66032414a821524f10646046808300be02dc15e829f24a20a4414a8297042a06447a2869f0efe19cc34e877d0d2a020c02f8eff1d2600f421441918106017c05b869f0efe19cc34e877d0d2a3a2401e8f011e223a2c1e881909e03017c9bf4e898d3e1dfc339869d0efa1a54041805f1e023a241e880390323064404e4f058576020c0ec805f016e1a843b6871d1e3e3c1c78e82c580be0f442c38401273612ec79084670a650a8e33b93c71ea24b0c792808d058a0e449a481d90106017c05b869d0d421df43b686890e3a3d2c1e882a3081a3d5423385410a5d0a8e046805f07f601cc25d8039007a14cc74d8f0501920a8a9e5c6a10eda1b4c34e877d0d123c9404682c51e2e0e449a4805f25a20af410b933d052a092c0ad8025005e0cb419881511d914f1e0ec808308de14bc29a93a11df20b342ef8f1d271617949e38719081e1df439a848726f94f261988690a7174f247a28f1d08a24e2c7a353c988b2114c78f938b1e994f1e2378533097614bc02f938707a210041fd857d081a178c16493bf8a823c829c3cf1f27164e1a9d0c46f27131834302933185864cc27a0c0f506624c6233bd3890a064e847a486771e8221fc79d93bf26bf3d5c9af82b508c2020c02f9381843a4dfe2c3927890ff3d0404181d906f621fa7a0c0cf01ae4e0243fcf411eae3d2423082b500be02dc34e877d0d121a843b6871d0da621fc15f93af1ea64dfc9d5c57f27394dfe04793aa90ff3d5c15a8f4908c2017c30686051e2a165c10e858704a621fc1fe83ff065a0cc400384bb1d8e01c4352c15b02ad19de9c485031eae4e847a48461011e020c79182c51e2a0ae42c3937f0d4a3cec0ec8676a6ff140c79193a1057a4dfa33bcf410cee3d227a0cf49081210347a0843b1ea54f1678a8f570c1a18147a493c38b2e4f062c38cbca4a30af4928535fa6be3c529ccc2c127320ea2352c08300be023416282c71e2a0a541d682b9042a0cb412586d70e8e1a9405b93bf839e49d47794429a74a02742148191832200529ddc08f00be10349dc85c127754ee604793b8a77b3ce49598f2ca777121c28b93aca7734eac9ce53b7a75e49d477853b59e6a4ece1d483b91e514ea678593a907514ec619683aca75f023c23280ed271f4e3c22053ad87f64eae1e6843ea7530ee478453a78b8617149788193156d3cf69428f3ca6ff023c06680cf01ae4dfc14a8025019611949288e96a74b00e405052678b0e19da666c0d524ea3bba3afc3c31e55174e35287470ebe3d4415a926706f6196c7a28f51199a17942bf85d2999b33243068605199a17042c68cc2a7473d4430686050b2e4c346615389a7124e8628185051e9d4e6e228805f07a24e6a9cfc5e30afa114406b808300be0acc05b869f0d421dfc3b686c10db61c749ae8f49273b017c9cdc40d07f94e661dc8f2ea6db017c16282951e2a087c15b936d1e05121639a8484a72f0b641dc9264a72b11a4599539388aa035c02f840d090e145c1ff53918976056c0a9538f804e032a9c6cf53010611449c68f23264b0ac4992538d811a0b6c148538780be3c7c7a6808d058a0b2406b9386a71711a43068605011a0b141649330a713023c236843ca70f0a542068f11043e0adc780936d816e00f49b653858bbe17cc7a353839eae12fc76453819d324b6c7a9537f9e463a34790850725b63c7a9bec5f31e414dee1bd819ea6f34acc78c53779df23c62935cef51e7a49ac1bd8297033e003c14353758d4e02da9b9cec70a0e3b0a9b8d37105663cd29b8cef91e3919d63b68674a6c34a5478d82b51e792cde220936107a63cca293d2bf0a4e32940cf80f5166d149e97a837b1d763c8c32d84bf0a4d4dbe05b936d8d3a1df43448072a6d73b9c0d48ea4a6d3057c0a3536380be4d8a01bc05f006e01ca9b3c111266e3b829b2c5af086d4a561599294a6c702dc9b0c69d0efa1a2402f803f081201ca39cc7390e761db4385871d0d4e0ff405b83cd07a20acc2208f1ea40b14ec902535fa5663cba9aec2b306f60044009819f085e0a329adc40f0cef017c33b53598a1a06629abc4bf26314d560b08bb6a6a7058472d52c3a5863d2c22c8f50a6a31a7405b534f881a121a9a6c37b19314d2e16f8290a6934d2415c82bb1e154d2678b82b71e794d1678d8f1f0cb6141c70b5279a4f209329a1c60d0c0a165c65e53418b5e3c6a3c0c12f09711d9e3c087670c05317610e837b052e0a1a36ac6d507260e5c6524be797ce342c1cd8c5c9e1b3c3425b8ea2a67b017c99e43a186f60e8203ac05f00e94cfe25d85350a594cf601e806ea5a33c9414f8f04a59314ec25f8c8e8d5f017c357529585763c92947c53b090d1a4602f86910e8e1b5c125800f000a4a3a348c05f0d221adc968526788c6499a617d2c904a11b56617839517a11abe94a869c8b97074494d864f0116069407c81e3039a037c07781a70562087404281450d5e1ad43be875d0d8e1a8c36a81f9016e094c29a808b034a008c22785cb019614bc16192671ead4ce607a81d7010a0dec19881991cb634cc36152a1802a02dc95086728dbf1d1c36f53138586178a97ad2f51dc10a7e10f829ea607032424e52f586f63c92957c2bd1e0d49be3858722a4a302241508290a48b) (ReplayFast.packedGroup 6 0xcb41a38cc926673c7476082b526654e5616693b4a6f319dc0c88cc525e314cc308860505820ea41d683b9099e0d3a903c0b72596051a662c09105163cd22e3c3cd07a23bdc7a644839e72151c7754439859a10e2048c677032214bc299828b0106017c04892f7057e120c0c685c71e7a4b0c52b82b5199202dc6629394999306240e793111dd60d1c1d64cc587a212ec02f86a10eda1c7420783fa94af3be49df852e8b8f0afc2ef85f32779120e04882bf0cee064429792f71df214d429984bb0516020c02f8453081a10e479e84831e6e3c7c93a83ad056a3bbc1968347039e4ccc76144838516017c0c886770a6612ec297853501220afc20684391e7a114c04183d107f61c6438e877d0eda1cd435084870906111c21585c7016e065426e8c748b8f3be415a85c71d1a257406f93d48873114c2ef85e30bca15f4662409183220a2c33b808300be4e2479e84610872332434b871d0eda1a8405b81cf012206347778eeb05470b049db418d8a8e49d479c4091851606449c48f3d08c2020c21c8cc900be19dc34b871d0eda1a8405b818d032a073c38c877d0d2a0624327842527a24f0c0488039013e10ac1518a570a8e072234bc4610a6612ec297805f0d2e0f341e88ef7261a4eac1ff4ef7811e1102664c2af056a0ae49a483a91e0e3c4c1dc808d01da32fe93280ca8d2f118429984bb0a5e017c20085871ded10e6145819127123cf423086770a6612ec041805f081a1a5c21c8cbf0b0e481c78582b524ea02dc0e78ee4997f017c0c886770a6612ec297853505164e2479e840d0d2e10e423086050c1a165c0418cbf1991481e9868587011e1104783803318c9332623092f1198b0ffc903848688731184350876d0e3a0fec1ff83cd08724c3234bc40d051606449c48f3d08c2181430685970cee14bc29a85330976020c02f83d107f61c6438e877d0eda1cd43508487090610ac34b8cbf832a02dc15782b927511a5e2f28cc90b8a0b120c8c0c905164ed4064828b0cee119c0c88f3907520ee47964197858a33242e28cc483230a2c33b846b0d2e064479b92b31e5506460cb828b0cee11bc79e819108ce192c32685af1992349465e85c50bf233120cbc6970cee11ac064828b0326065c2828f37075a0ea493a832d068e0ebc77793551d851a5e1458677032211ac0648697197e3cdc1d483b91e5532fe33b846f0c0a18342cb828b1e7a03242d78cbd0b0e4ea234bc28b0cee11bc79e8191056a11ac22780c90106017c0ca80b70d421db438e86d3275208742c3939b04a64ec479b42c5a5e232fa0c8c28b03223be49bc8f1a83230a2c33b846f1e7a11ac22780c90186020c02f860d0c0a165c34b93d9191606449288f1b1e0e49d415c82c5258a19f20c8c28b1d22064493a81cf1d0d322e2238c8aa7b33c7c9868f3705224bc41d482e1197d322e6428c8b0e6f17246414697851619dc22780c9010606540c98697084e06449288f1b07520ee478c4191851619dc2378f3d08d6113c74681911d151a5e145867708de3cf4235844f1e3e3c440c8c2b90321109e01c83d1088e027c34c86970eda1dfc38e87371dfd0a2e33b828b01aa035c2138f470a8e3bb29ebc4671e8d109e33b828b01aa033c06b93d301124f0c1bd80cd084e4f5421e93d0a7ab01ac15f80ca884f19dc2358426a7a73a5c2a38e86a7a3183430293890b2e4f3c2a38eef1dea3b942d793c0a79f3d347aa85af05454f0e35285471dce494474346a59d2e4944790442d9e4a494474d44278516035c33b84670a0a3d32151c60d0c0a4f0c789428b8cee10a433b828b0d4a3d14151828b06f6109c2168c848d4b113c297845908a64e52145c28b0d494f362978535278f0afc9c285df0bca105c2434f4183b2020c7a0535988de3d2a145c2a30566020c0ec805f016e1a843b6871d0d3e1dfc1bd86770a0a0a2c299852f09764eac9ac83faa75710349cac5411e994d66360808300224d62145c2a305660a2c282867708ce3d34206808303b2017c05b86a10eda1c7434e877d0d124eac9a7c05f000e01ca998c58325b90a2e15182b30106076402f80b70d3a1df439a867726620afc1458f5108de177c9ca852f0bca3d3429a934e85170a8c159808303b2017c05b86a10eda1c7434f877f0db61b0434e877d0e6a1a241bd867726ba4dfc2068eff07f610ac22384bb006e22141458533052e02fc23780a91d354cc633b860d0c0a4f1c7a8846f26614f1e15182b30106076402f80b70d421db438e869f0efe1b6c360869d0efa1cd41bd867726ba4f1c786937f0a5e0b0c99f53c780be103477f83fb085612ec1468533043a11bc78b537f80be3c34299852f097610042be85e3267f15047aa4f0d88ce11bc7aa4eff80be10341fd933f09050a8e33b82a30853023c235843c854719dc9e392c305460aec0ec86770106017c05b86a10eda1c742148ef91e3e3c74744cef907a23a2402f85330a5e12ec1fd840d277d3a2677c84671e4215fc9cd4429854619dc78284290d4b14147a24429811a0aec04181d900be02dc350876d0da61c7434e877d0d1210a4788930d049a094410a8013000a0cb41988295080201bc76180c509761a92214c08300be02dc350876d0e3a0f442148e89019214cc29784bb07f6103477bc5411e253a26046869f0efe19cc34e877d0d12020c02f8295042a))) (q (q (ReplayFast.packedGroup 6 0x2441459389035e3c547898f170cb603b4652891d123e032c1bd92ae835f0764041805f05164e249a481af016d0a1e7a98f2301da10d20d7d349000e024430686050b2e4d340d785871226384464e8e1706f6196c2e18f232696384a0d7c69f0efe1b6c36081d90122020c7aa93cb01da0dec10e819d033e0a1c93580f3052e3ac40d792691d350a2e003828b26922d5c048860d0c0a165c96f8f151e2e196c2bf8e16a5bf0764041805f016e1a843b686d30192030c048934f0b0e327470b837b0736196c79192df04a54d3e0ec808300be02dc34f877f0e561b6c36080911eae3d549e584650ba6499e1bd8effa6ba1c660ce869b8a2610c2145c1d9000e020c02f846d08d23d347898f4707a20adc05b86a10eda1c742c1816b881e0ff2003c28b000e3c2c0b580910d3614cc2979389097614d479e8f350c1a181420681730b0e165c38c8e171c221df475cc5c30e6a121a34dc091010611bc2358f351e7a3cdc2c383d127363174293c71b08af1dfc3954007800e0a2e227845308ae4e247a5400782d6001c9c49349051510d604682bd01950a2e29984bb2712020c0ec805f016e1a843b6871d02e63c3c7a084cf1d8105ce02f840d0515001e0ec816b0122020c02f846f08d64d2405b869d0d3e1a843be877f0eda1cd4395871d000e3c3c7888f1707a23ae477f40078106076402f80b70d3e1dfc39586db0d3a1df434a846b0192030c048869b081a4d647a28173086a10c42d780070a4d1a6e04181d900be02dc34f877f0e561b6c34e877d0d121814237860d0b2e11ac06380910d363d140b9934f08611a6e04181d900be02dc350876d0e3a1a7c3bf86c10d3a1df434480910d360dec0cf8c9d01de004400180f50b0e0fec03893911d911a6e04181d900be02dc93393ca82d705ac34d8f34a70f11547a4469b8d3605ac048938926994db607480caa69b18343028f491e96165c32d8e17194a387448e85c106f6388478e934b857a0b8a79fc05f016e1a743be868900e6001493c42e3811a0a4417180ca9d4703a4106469b82d61a6c79a4c5da6ca10c478d844724a23a4234dc16b0122017c34d8b578192030c048860d0c0a3d247a585970cb6329470e8e1706f6170478e934b1c411a6e0ec844f0192030c041846d1e8a3c3c15b80b70d3a1a7c3be877f0d2a1b0436d872b02e610c4003935d0a4f3c7492882911d260a5c0504173856e02fc06180830886111c79f8e9324a2015478e8c5d015105ae048808300be18343028453081a05ac9c493490b2e05cc79d8f0b1e7a076c2c380b71c2e384434e86a10b861df43b687350e3a121c28e828a82e705ac9c49349081a114c04880830312017c308860503b202dc34f86a10d461dfc3b6875d0d821c743a2828b09761a6c0748b57011e1104013803101960af4293815902a605cc1a54b578d421db438e869f0efe1cac302860d0b2e114c048808316ae4e74751930d0b0e10c475cd365088e3a2e78392511d153a8e350876d0e3a114c04886050c1a165c5ab939d198b160c78b4b5787a20fe47a78f510cb6385a34dc05f08a610349c486a10eda1c74145869f0efe1cac360869d0efa1cd434481d90c0a18342cb872325ee11cc3258551081a114c04880830d364e749868587086e3c5477285c1251d1c8e239864b0aa202447ab8ef5279614ec9a6469b8122020c02f800700220f441fc807103363bbc0f58e0085170fec1ff83cd07a23bdc9868f5082d7103422980910106017c306860502d63cec78581db05163cf49a485970b0e02dc70b8e110d3a1a842e1877d0eda1cd438e84870a3a0ffa145c4530122020c02f846d1e6e0f44145858327350a2e38d871d0efe1db439586a1086202dc22382b102df3a449288f1a82d7103422984730106017c0ec869b269211c405b869d0d3e1a843be877f0eda1a24360871d0e4612ec662816f0516056c0b58071000e00ec9ce8eb10b0e3a8a145c0c70186054c018843e82df031c048818900be193c3088605051605640a9834b02b605bc03881c7007a2d5a662c08303b2017c05b86a30eba1d1434f877f0d82032406180910312149c9c1936d052a12fc10a8f011d711c8e350876d0e3a030c206845300be4eb234dc1d90192031c06184530106017c662869b09761c8c05b82b3056e3c5478384bf052a3ae4017817502a51c8e34d84bb198a11b4064840d08a61a7434f86a10efa1dfc3b687350d821c740c8939d0afa176c2f28487197e14d40ba80bf018e1844302815704260f0c1a5469b88da076406480c3081a114c041805f26d602dc15982b7270e3c1c1e8925105220fec74582970e46111c34d93a4a6d7017c34f86a10efe1db4360871d03220fea662c46d03b2114c23980910106017c3258551198a02dc15982b7270e3c547838ee524a214ec74584471b353316236840d08a6024402f869f0d421dfc3b686c10e3a06441fd939d097619dc65fc5831e2a12fc75c4677818e1844302828b02b2054c0bc834a8517076406480c3010600bc07780f7052a067c0cd837b26d506460ec8091010600441e8819f06f64e1a048c6770516024406680d5019e035c24193d3058249d41d480891de20ee42338cbe81233314048867703224ea629785411e8d4de60c9879e998b0a2c0c886770a6602449bc93951e7a115c77c84bb01060afc66283ad24ea) (ReplayFast.packedGroup 6 0x327c59bc5af1e891c8e9e68f488323020c02f8007006e4dc405b869d0efa1cd439181911e691c8e0018007057e3be40358091278e3cd478e853b06f63bb443b936c806f000c0038ef90122020c02f840d006e1c8c9b080b70d3e1dfc395887f1e363cf49a58c3490ff1a843b6871d0d3e1dfc39586c1000e3be4048808300be1ce429984bb25ee0fec744801126f51ce604880831eae3c8c43f934b1e9d1c8e00382bf1df210e43918f3a8873103402f85330a5e12ec29a84388e470244791939f06f61ce47a740378006001c77c80910106017c01b9361016e1a7c3bf872b03223c6c79e934b1e6e023c59b41918006001c15f8ef900d602440c4819101d2032c43b891f0cb64bd20c8c6a30eba1d1428a80071df20244391865b194a14941bd853b1dcd00de2068003000e0afc77c806b0122020c02f85df0bca00dc0c88eeb01d2032c044808f1d223cdc614c44711b9064628a8e8f240900de00382bf0006178c2be85df0bca3be403580910106017c01b80e90196023c43b891f03220e7405b40378a2a103423980910106017c3258551006e4abc77380b706f6064439cc877087900de29d928f121e1ce2001c00700064acc01b8f288d8f3b049a98eec835f017c0d78ef283fb020c02f8f19056a02dc350876d0d663af472d81611dd100de0018007057e0eb41a3832d07520ebc1c8927519924acc77c80910106017c2068037250a30a477f846b259a0ad405b869d0d3e1a843be877f0eda1b1c395871d0d664d0425d852d0a6a4d2c7778ec302c207f29a5c3d126c94d061fd801107a2052476152cd800e4acc9bb4effa6be3c8a614c40d0122020c02f86050c1e145461484d3056a02dc350876d0e3a4b349a540378006001c959846f1e5e183c0018007057e0eb41a3860508de134c23992750c9615441c88cc91df20244041805f185200dc05b8c5d05063874701851d1bad31766528c990a3a323201bc46d0006001c15f83ad068e0e4493a8cc900be1a843b686b3006e3bbc761816101ea12fc0a340378d421db438e869f0efe1cac34e877d0d1210340018007057e0eb41a383a9017e030c048808300be0f449cd83fb086215f425f84470bb600dc74182e1015130a6307860509a611cc32585511dce3aec29d84bf1ba1000e0018f35000e3be477f800308e60244325864d1e963c741bd8c9f194a170c2fc8ca08007001c00181d91851000e0038ef91dfe4d84048808300be02dc9a0869f0efe1cac0018f3b1e7a11ac79b83d118b9000e0038ef91dfe4d84041805f016e1a7c3bf86c10d3a1df43449341081a02449a7837b033e000c039534f9df23c8c2358e898d421db438e8ef927963a2478f53419dfe001c9a08c28a697375c1ff85c91bb94d06041805f016e11cc28a8471018602449a0837b194a4d8c32d8f4307a610fa9a0c6a30eba1d1404893cb0cb64bc629b85249dff001c77c80910106017c237846d267e4bc479a8f1d1e8a0dec15980b70d3e1dfc36086db0e563bfa99fc1d903b63cea978c08300be4cfc05b92f126820acc7935341800e3be49788f189d1f11cc32581e30a761544747533fa5e21034236846f000e0afc77c869d03221df42be87350bb617942438f2f08da103478c8f2701224dac1bd851d19494bc61348006a55f3bac1598ee69d1f32647048e0305060e7478d41afa6a63b1a0c8c6a10eda1c7434f877f0d824e6c9ce81911e6d001e00381af089e3a3c9c482c1250a11847a393af25853a3e227845325e24e1a0d7c00705820ea41dc9265012206bc74792af1e2603b49d7869701963c44942808d122e16bc78352af800e0b041d483b9255e3ca296fc6971e594abe74781af000e0b041d483b924ca0244306860527124a142cb85871e5a245407680ca9d1f06bc00382c1075249d4048864b08e64bc42a88e8f1dca3c5429d8e091c06243c9cb85df1c0a170c9424e8fa4ea2ccc16083a907223a3c79e926985ce177a0d7c1af000e0b049d94e8f9e0a11cc16083ad065a49d432585511d1e4e62782c2c107520ee493a8ee89d1f020c02f82b9012214ec7048e030b9230ba0d7c00705820ea41dc9275035e073c77441af835e001c94282c107520ee4784800705820eb4196808300be0ae42c38c2e835f001c16083a9077211a40d78f2c985f30bc05b41af800e49d42378b3305820ea41dc81af1e512cce0ed81cf1de506be00382c107520ee40d78f08886b0ac493941af800e11b416083a90772020c0d782b10b063cac1e8939b05820ea41dc809101061c6c3bf872b0862111c78c92511d1d06be16083ad065a017c05b86a10eda1c743698583273a004c12940078122001c0d78f3901da10d42278b32886b001c0d78f3901da024421a8f3b08ce2cca21ac007035e3ce4076809103b610d4599c69705a63cd258cc08d2682245a169cf3d1e16183430285870b2e244c48a8e11193a385c06585c3057a384c78d82d305022c6234bc2c3166510d600381af1e723c2c041805f08ca11a479b8f3526923cf41e8858702d702dc350876d0e3a05aa0d7c1af089e4e24145c44f25ee4b0a0d7c1af000e0a2c0ec808300be4e249a480b70d421db438e84350d2e4ea221ad33f0a5d0a2e048860d0c0a030c064846708de11ac78693d71e263d342cb85871c22327470b85af072a170c7828d051c260b8414841af800e)) (q (ReplayFast.packedGroup 6 0x3b64045929b034a4f5407c887483fb1a5c489873927110046161869712261ce42ef85e50bc615f400882b3010a000c02f8453271210e40c680b703fa1a74350877d0eda1cd438e93931dbe3d3c045843c9227000c06a80cf01ae3bc474b92a91db91ce6001846f031a11b422780c300220acc04286970586017c05b869d0d421df43b686890d6621fc39c8edd006e49c40d28ec501de03e425f93691d5921fe001805f1db249c40d28ec101f23aa401d815f00dd1ce6001805f03fa3b6c7a79271034a3b0c07780f9097e4da475546a5a4e2069476180ef0cfb0cc49ab40118d2e0b0c001864f0d4a19f477c8f211da20044045929b034a03e439c93d510eb037c07481cc8e73000c76892711d76022c0d280f91d4a057c01d811100be11b423784851e461b1c217c42f0e47103425f807107f61c6695186888dab000c76a8f1b01160a1a33ed3890d4a0b0c00180c308da11bc33e86c7090a063415b86d48d4b033c06b86a48dab021c22782c30006017c05b86a10eda1c740fe8edd006e160c93892d71d891b1e0018ed9050e3c7233ec0031d9e0a1c783448580063b6c78f8287a5aa06920fec003022210ac0b5418d83ba078476392711dbd05ae043840d00be024405b857d0d3a176c3be85e50909024602f80870cfa4e6a001c09100060354782409183fa024400180cf01ae05ac0c6860d0c0a0a1c15f93af0d8e3cf479b8f350b5e16342bf8e108d8f07f41bd809102d60a1c30686050c96193413182690aea16343248c9b193a166c651428783fa024400180cf01ae05ac0c682871d223cf496d8f370b5e1a6e7858f3d0c1a18142cb8f350b0e3842245c7150e260ed2143c09103fa0dec0b58ca5193e18343028597193a172478b85831e9507f60488003019e035c0b5818d01aa1834302842d278605bc143806b1df20afc79193af03fa06bc2c6857f26890a1e00180cf1d16035406b93c302d610b4048848b269a183430285870b2e244c70b865b050d122e0488003019e035c0b5818d0c1a18142cb8b570b0e103c7088e171ab6170c2458006831b3ce47aa86a506f6064464f8f530b5e3d34235818c82d705ac34bc4690d2d05ae00180d7019e03340488f391d2e1a94161837b011221d4065816b04d23cb20b5c16b0c1a181478985830b2632722e9c6d517cd173e1b1834a8b8f4c7478b442786f60cc45e8428b8cb6161c70b40079c4238642e48e128007001c15f8003089e004421393850515109e008844f057e11640c693af0d2e4b0a0c6d2f71e990046227845308a24cb2001c007057e000c00881d9199249d40c6933e8023000c00382bf1df201ac04880830312017c3278011084e49d41d483ad075e0cb41a385cf270a4a142e982b5016e1a843b686b30b8e03b49d780cb0112245c0e485af0fe63bbc0d58e948ba73c847738ebb01da058407a80cb176e02240d58e8c8b9f020c02f8f1d03160ad405b86a10eda1acc36345c780be3bc49a98ec4884f00440018007057e3be40358091035e4e1461a8f391e7a03b49d78b19019507f67928f1b1e42196c076891f019506be9eb8f1d03163cd47a4819186f6196c652418b9e9605ae2348f468023000c00382bf1df202440418011075a4acc196834702d64b7c94281af01ea062c77f853314ae12ec15a931882d7004400382bf075a0d1c196927500063be4048808300be05ac94281af03163bfc233846b1e423d3415a819083171814307851509a6062a0d7c011000e0afc1d6834700063be4048808300be3b1475d93af056a3b0c0c8c0b72696115c34f418b810603d425f8dd71bba173c98c416b81061814325860f08de11a401b855109a63c847628c5d01ea12fc6eb8283263100460018007057e3be4048808300be00440b59361016e1a7c350877f0eda1cac38e8191031621fc39c852f25ee3a249d583d126964dfa0c5c08300be001c77c82bf000600440b59361016e01ac048818b06f6329443b865b019603b47aa416b80be177c2f1869726fa15f479c85c7056605aa008c003000e3be4041805f002200dc9b080b7035e3ce42338f3a835f1a7c3bf872b000600dc0038ef90122020c9a7873908ce11ac786934b1e9900de23784691ea500460018007057e3be4048808300be00dc9b080b70d3e1dfc395801103233c6c79c8f3d275e4d2c79b40118106017c05b869f0efe1cac36080030122062c1bd8ca526c6067c0ce865b1e8600447aa843b0d36174a0c5c6a30eba1d1434f877f0e56000c00382bf1df2024404193cb1e42196c9d785251e3e0f442878430806f020c23684691e9a3ce479083d105660dec05b869f0efe1b0439587188007001c15f806b0122020c001803703b2332493a80e9267e032c044808f10ee3cd47488f370316109a01bc003000e0afc77c8083006e0e4493a83ad065a0d1c0fe8191272a4a140d7853309764cca0d7c08300be3c8c0d782b5259d07f601b800700060244041805f081a4b340c881fd250a4d7c15a85330a5e02dc29a869d09ba1df46ae8eb91ac507f695984391e5d064601b92cd000e0afc1d68347065a0ea495992750722000c2398ef901221814325860f0a2a07f42a884d31e7a31742ef939705c2245c140880e806f000c003808300be00dc9b880b70d3a1df439a81910e4630d479a4b1996323cda61acef901223d2c97b8f1d06f6) (q (ReplayFast.packedGroup 6 0x44421e808b24e2069421c80ef01f20af41ce8b3724e23c7c75d81dd02e50e7602f8ec91e4a3c5c0ee833125061cd20b9c08b034a03e407792710006044402f808708ba16bc7838ea51d76057c19881450d6a1d7435180b701aa033c77392a91d190246008934902d6000c02f80910a6612ec0b9808f088200cc01883cd246a3b84767930508c2100439087470dae3194001805f25ba3b420b9c16b012214cc25d852f00224d2400181110c2218140b9927108720d4c15e854109c213742a2891303420e74242840d275616bc7904485933e27741cd89ac873b068493880030222017c7648f251e2e3bd419885ca82e74b0c001805f1dc23b3c76d818b0b0e0f4414f84011d9a1c8410b87470dae0932048c605002218342cb934902d6000c02f818d0122023c2208031079a0f4c91a8ed71dc23b7c982840908c2196c1fe89530e3a1db435080b7019e244c96d8e8481231814008860d0b2e4d240b580030222184430792c3012205cc938843906a6134c15e839d010a12142d7930d1e9e3b0c32d869c890b022c0d280ef24e2000c0c68ec927063c5c198931901aa033c33841738c0a18342cb80031dba3b847678edf031603b432d8587011a0af44a880ca812300449618003031a4d240b5811100be184430280d70122022c93881a508720d4c07780f9057a0e742e88085016e1a843b6871d0d6605cc39a84bf2581024606b92c300063b847678edb0b0e024221cc64f0871062e001936682d705ac0c580c9018e004477c848524e2030c0d2802f1a4a1a92391c08526311b1e75d93551dcd121600181111dba3b849d793368317000c0b586c70192030c088848503163b640d2802f052a3c742d78f45275e3d1a363c0c90186000c08884671e1a11ac76e8f4d034a16bc01782951e41121630280110c1a165c0b580c90006183c24293af1eaa3b747898f530b0e49c432d8ec509a61a7625f8df4890b000c0c680112692032406181110c22181434e9271034a0d4c01780ef01f20a5424280d5019e0e7433885af1dde4aa474a439d8c0a18342cb8f23085e0e7234ec44f0192030c00181111dc23b3c76d9337010e494414a8e85042a033c780416b8192031c06180110c1a18140b586c7087a49c40d2802f0d391b1e001816b0d8e063400893490e451b1e06480c3000604449ac846b166e1b1a391c0d7089e0324061805f087a49c40d2802f01de03e414a8f1d1e1e3b0475480850662057c9634485889e000c088805f090a021405b86a10eda1acc39a85af1e223b0c3918eaa8e6b017c7648eb10e463c5a242c44f0192030c02f806d090a3c1c75d8087066202dc9659320887b000c76c416b8c0a00440b59271087a031c06181a5005e1834064869d8b1a1a9221ec0c901860694017829501f203bc93880030222184430283530d3a11ac21e81dd1d923b0c2e3c5af1d7510f694a80d7089e000c088805f087a10bc04280b70d421db435985c700be161c7648eb10e470cc498f443d8c0a18342cb80d7089e0324061805f01223d4478884851d863aac10e808508791a7606181a5006211cc21f84708ce33bd49548e9a8ba3000c0c686050c1a165c94a805f1eae3c8c78a8ec71d5e02142c3821d087b0cc40af85d1189510be79285871e0d0e767928f071d7607f632d8331189505ae06b844f0006044402f8ee1057605ac77c92bf266e11ac0c68edf016e196c34e86a10d461df43b6875d0e6a1c743a293bb25e105ae0018ee10576103406b844f02223b3c2c381fd266e11ac0b541fd8006017c92886711d0905ae0018ee11d9e161c302860d0b2e0aec06b8473089e017c0c684711dbe196c4a980b70d421db438e93b88023000c32782c30d2e244c0088ed51e72022c94d81a5004603e40fe800315ce3b5404581a501f23a9c0af934700be113c236846f1e6e3cec79a83d10e45004634b82c30006193c0b5843d02d60044001842f0586177c1ce9388885f022c044808f1d0a30a476d439d85d24f520b5c0110d2e244c00186050c1e030c227846d08de063439c816b1dba00dc7a69271034a021c76284d301de12fc6ee8c8d073a10ba39cc00308de063422780c30d2e244c161805f0d8e021415980b70d3a1df4344887e82d7000c237818d08da113c06180110d2e244c16186050c1e05ac2428edb1e9e02141599271034a3b0c26980ef097e3774646842f87364c620b5c42f1df2000c237818d089e031c061869712260b0c02f816b24e2069401780ef01f21a942be939b01221c7c159875d1e463aec75286b5097e4da2352c6110c0a0984134834c82d710bc77c800308de063422780bf01861a5c48982c31da20acc0b580910886111c2be8ed71d0a176c02a82df015110be001846f031a11b422780c30d2e244c161842f1e22121476d8f4f056e0214352442f800611bc0c6844f01860b0c2179271034a00bc14a8739056621d615b8f068e730f44043840d0d2e244c02f8091016e1a843b6871d197e0fea217c00308de0634227869712263b3c15b85830121004634b89130586000c32780111daa3ce4045929b034a008c07c81fd00062b9c76a808b034a03e4753815f268e044402f844f08da11bc79b8f3b085e3cd2008c69712260b0c001864f0e72004421ecedd0873022c94d81a5004603e40fec8750195004634b89130e72000c327801103fa) (ReplayFast.packedGroup 6 0x441a98f1b1e3e3c1c75d83310c1a181478e8597085e141461340378c2218140088353006e3b5476d8ecf1d660cc4302860f27423b642698edf097e140460c4037802202a4308860506a6068495f93a102e200dc0c8c2751e4d00de30786052742134c9c4869706f600dc0c8937305463c447a28f4f066212fc5e741918ba62f446468191078608244d8813f1d790a8e9b985071e2a0cc45ec827d88562f3201bc60f0c0a134c22792e10c9615440c89373006e03d47888f451e9e10f433e419197a2317478a83311d8d00de227850726e63c54779803701ea0cc406c8bd3016e1a7c350877f0eda1b04359819903d605120b8c6110c0a0d4c0018e6d1cca39cc90084268153184430283531e363c7c7838ebb06623aec302860f27423c742698f23097e141c60c401184fa00449b38191054603940548439079a05c407280690c2218141e1834b02a200a40d7c2d5019502a6302860d0b2e0a8c07280690c9e06bc79b8f0b1e6a3cf416985870b5e251c65e80cb03262adc97680a9039106be302860d0b2e0394034837b035e3c447a28f510b0e0b14440839d85ae032a0d7c37b0c0a18342cb81af0b5e32f42c09308835f181430685971e2e3d2c2c18c9d197a10ac6414191802209f40d782a3087205c405f81910a8e14a410983c305ce3cac302860d0b2e0e747858f391e7a16042d785e71c9d0e761bd8f310b5e065a0d7c27d0022113c0d092bf0322119c97081af1e223d1421e93811ea106be30280110c1a4afc13e82a30322165c9708467089e02fc0d081af1e163cd41ce8f3d07a2161c05b85af0d421a6c65e876d03261c7455b83fd08064bba0d7d2e1089e02fc1bd81af0a0a327c2d78ef501b202dc34f877f0d821b6c935819c835f4f3c7a3419188e211cc0c88f371e9e3d441bd865b274506460c88f3b1eae0dec2d793c48323181430685970a0e06bc0c8869b0b5e3cf20c8c37b0322331464e42a3800618343028e6d1ce639e473f837b0b5e165c9e08e7680234e2400880e90586000c30686050546399c21c844107990a8e237801101d2000c24282a31cfa10e41e683c31e5d121607480031cf210e43af83cd82e2084c90884dd25dd0a8e970844f002203a4161827d03424afc30686050a0e0a8c3bf869f0e361b443a180b7079a05c421c84bb0a4614d4109844185ce164c2ed443982e201a4308860502ae09d41a543cd8a0e4b84227869700d2000c7368e731cf639dc1bd83d1194a0f3429184bb02ea4c1c0ab43cd8a3a0f32151c507089e1a5c395843905463ce479a83d10862111c2218e911e66012490542a3889e0a8a21cc72b0db61b04283800324ce39ca008c697034210e476e8ecb01b200449c44439a7121a5c13e81a1257e113c2378011073a10f421c8ef301b200da21ecf4d01b23bba21cc37b053a4b8432585510a0e0a8c6528c990efe147438d8177136207cc7768ef107a20f3624083fa873b3ce406c8eea85471cac36d86c10a0e499a14ec0031cd2036473d427d800639bc13a8f1881530b4405441a183420acc1588f0a834321d478d4011a5c211bc2278697257e000c05b8011034209f4354844f25c202dc350876d0da611bc14e8f0b26623cd214ec32d0006174c90082751e56141c797427d889e4b8405b86a10eda1b4c06182c304fa0a74767427d889e4b8405b86a10eda1b4c23786110c0a09f41a592731e163c4478a85070ba509f622792e1016e1a843b686d30d3e1dfc360846f000605ac1bd827d04ea092c736427d801e08740cf8f110a0e3c520d0c2c305ce062e74e85da82d7000c13a8e7280231a8c3ae87450d3e1dfc360844f1e363c7c7688f211e463b9c283853b0a4612ec33b40038022062c0b582cb07520eb41d7832d068e000c93a9311034211ac21c4003879a00440b582cb075a0d1c19683a9075e3be493a84390006068423792848007062c0018111258a16bc99341a181160694077929b034e49c40c581a126aa077c77941a19d6a0754763418b8022062c0d0816b05960eb41a3832d07520ebc77c808f24ea0f3494d81a5087a10e40d380ef08da1b1c15a92848343004406a80d70545062e0088003022205ac77c82cb07520eb41d7832d068e062c4898ccd073a022c94d81a5034e03bc93a86970d8e16bc942418b802205ac16583ad068e0cf477c84410316022c0d280ef2536069c00883ad065a0ea41d78003022201b432592750872068461f86c7056a0a0c13e9285136225f434b846f05c215444d789b9266a26ca0c5c0110752000c088818b1da20a0c13e92750d2e12142ef939705c22022242cedd1d963acc302864b0c1e11bc76f84d30aa24b2476c444182d60f3421ec08b034a03bc94d81a700224ca416583ad068e0cb41d483af1df201ac02f92750872068436380bf089e021494e80b71d3e00ec35743cd802205ac16583ad067a000c7694173a4e2220c0b99298873b0354008800324ea3b2a0b9c3b9069d05ae00880030c22181416083a9075a0ee456c834e8123171c76440118006044402f801101223b545738f3d011606949a3803101f23a9c0af816b010a0ad42d78f3708823cd4227846508d6244c79c8f3b081a077c59a416b81221b5415e8f1a812300440b580911df20afc21c92f7031502460b58003012205cc04784411db200c40d24173812200449a4816b0006))))) (q (q (q (ReplayFast.packedGroup 6 0x856167932e83fb1a2c3bf86ab0225069607b815180d205420d0c7630dc9065e0cb81ab0352409a0cbd051035a42720c5c1d900c60cc472d40a78112037405341738cb21902088c6dd0d8902de15b806303b20e8493986d30eda1c22048d181066243ba003c0110c2218140b9801105820eb400882c10752001c16d9276800f07f400882c10c0a0ea493a864f0c1a02dc0e480910222062c9d08597250a0b9c003819703262b049d38abc8317044416083a90582183430282e704e2062c2c792850342141c003ce1d000e171470841a19e2a3c8c74c8f0305620a642c09300816f039494392b100210246008860524ea193c30681c901224e842cb928526ce16bc7838ee71d1a3c740d58587153e10ac5454091802249d416083a90c9602447658edf1da24d9c74286971dba154429d844718fe0a0416d8b048123004493a82c1075202dc06180911dce16bc93492848123193c0e480910a0e1fcc43b81ab1d1a0a0416d880e8123030c7918091034a3a6205bc01124ea2ccc0fe80e50342499416080870196113c10a8ee51de63b9c74380630562141c2d792850d2e0a8c7788eed016e111c1e886a7086209363858732842b0044160860507520cb4306821505ce062c2c79285000e170c1264215858249d459983a90a0e3c540488e9900c61a5c068938c83fb068416941a58bbe06ac170929f0fb906861bc8010831b1df435f40a9802a19e436b40a181e205740a2401180060044134826b1ce102460fe8f22806f022c2174011802249c404580030c2218141a980a1034a00bc63281a1006e022c0d2802f18ca03a49548189022249c410a82870152063404840a9a4e206240888215050e0b54173818b1d3a3cac0548f30842b0f0c13a8214831b022c0d280ef00460624088927105861a5c065844f08de063414e8f1f1d863d3474a8f4f1e8a02141e6429d853a174a143c2871d790b4e0018e70842b174c0018e6d1cf23994198829c8143000c10a803681233cac2e98091085602841988f070b5e3c5a10ac011042a09d4327864b0796004493886110c0a0d4c79585d324e20624088842b1d7a0a1c050429d88560282143c3311e1102860508be2842b062408892710116000c7368e791cd2399415b81d30662085473f85af1cde0af41434215810e018c00182c30d2e39ec14e8451016e1a843b686d305a6094c10a821d052a39ba169c0030b0639da008c01104d6000c1348e70858b052c08442a385463bc40698e86854703640688e968517102c973427d811a1d4213cc04f083902860508395182d09362e08e1683fb16bc7ab419580c609320c8c6a3016d05c602480db257905be031933881432f6413e8bd08023004400186a88023004413c80a102de0a7c77e80431e16018c0b88b691e7a3cdc0419349011a0af414a82151e6a0f442c381911d7e03d40eb80150ce61dfc34f871b016e4b5c06980d109063cea0c8c0031ce6004404682bd05460a52054c1fd261e17242e08c548143076404181710022023415e8295004a184430686050b2e06541a980a9085e02847888ec31ea24c341988c270a16303a050d251011a0a7c15e8291052e0a54012808303b20644302860d0b2e4b8410a827901420a2c16282751e110b161988ec51d063b042238c8b0b0e0e6c6e2428ba4a209e40fe82c51d160a2c78941fd83fa309a162c5871e8e3a4c145c4471822172460b41fd988a10ac60740a181063b247aa842d25a23d2c07a80a081531844302808303b206541a981710c1a165c0548f111d863d4498681fd1e9d02a6008808d057a0a440b8808303b218140ca861106a60a2c054842685171814306859705163c5c7878f150a0e15fc613428b8c1e18142698505184e30642c093831e95064696192e1000639e40c8842f05150656302817125864b84008808d057a0a54017802505220a5c928829f0c220b4c2178195058910be07682e388ce032a169c1710022023415e829505460a2e302860d0b2e000c7368e7f1cee48041458e7c82e3004404682bd052a494400186110c0a183c34b82d308de05c476f8ed91daa3b6c7338ecf1dba3a14151844706a63acc2698331097e301a0b8c01105a611bc34b808d057a0a5413c80030c0a183c0b88e731e6e3ce40b78f3b1e6a0a8c22385071d7e134c25f8d8e85a7023415e8295004a0b8c2ef4171810605c434b8011011a0af41488297052a494414f827925c24e849c582c505460b4c7888ec31e8a3d3474a8f4f056e0cc407a83cd897e034c98c42d3a7421814308835325c2020c9288697011a0af414a821505220a5c14f82d301ea0f34283842785b6174a1e6cf531e923c0c74c80a187a2010c22380d30142005433a869885a74dcc7628e83088e31f46d3839b18110b1600181911cf10a8e01780250c2218140cac275069605dc0a84191800639b473d8e6b1cc20adc021844701a6491405040118c1a1814008817126ce076479b8f0b1e363cf42d785971e6a1a6c2c38195197905c60b88ed5274206320b8d3a1267d02a6283937306623c52008c003002200de0c88e728023181401b860d0b2e02a49b3861100220d4c1bd81711e223b0c7a8930d06622f5a0b8c0a9006e4d9c308860500220d4c0b8420994660e5c523417186f6141464f8bd10b5e3c5c1988ec11d9202442c39342815300dc9b386110c0a) (ReplayFast.packedGroup 6 0x1f3c3f1879f1cd21f7c14087fa8fbf1f7c7428e878d9e0bf2742c79f018602e40478019011a1fcc74290c9027e057c3f88fad09ae01f2742c15d02c643947c3850700fa439c26b84e90a5539a6046808b0ff60a0485e908702ba442a3e7c02906e200641b381331cca02240458e6d050239a47428e87205e40ec0ae87ce9cd30dc41b38029003204cc73682811cd13a1e14c81b104de4422742c0890116405414c826f21093a0e3b886eb1dc539b60468e6d1d0606ac0d690929d0739b4044808d203a06a48244e699cd21fea73fc207039139f608581ca9cf318bc9184e73911639cc73c88010326246a73dc28108564684872833122f139e61c48d25040e39d64998509123516d62ab8281085616d2739c089011639cc40083891ce939de1c48089011639d61e181c89ce739cc13781a7011200a400c808d01160dc41b387d7026620ec0879015210a0a648434e7385b6205a738c281070616cc737c6030e0939b6044808d011640f488581b1210d39ae7358867072a210a735c393073622d23a7c4590e9d39a60c989169ccf02240458ccd99923332732c02902b2136c0a84e4f8c46393a664ccc9212e06b48264e638e021bd2730d22d0f113336666910e9bbb377419b4e5b8112022c886903f03624222727c3371c3b19046eec6850ef5375e2e191249aeb1af419b4d2f913a142c44b4d2b8c460bdc1c9923c9a4b022404581c88d471a8c3c44ccda11606c48204cc9835206ac81045ff8a3221da262c5fb0bfe1312293d2fb071e4ab221bc45907a210042938436998b15142984cbf81da126a65ec6250cbd32968a191af0582327e1de83a4993b013403e4c8b8b5216946be4c658b3e168c2cd8d748f071e0c3b74c5d8aae15b2622c75f23e517f607580dd20510cee883858121bd0cce19985fd067530fe01c8c35888e027a0ccc1d701ea0662617c2c107491a6634686989853041491a4c19802a1a2a60bc061240d304602d8034980f086414c8d2a97cf038c0c1807c97c7158c31c8618976f11842bf83fc96d303fc0ac4b5785fe0e3419242c7858e0e9259bc2a901be4af259ac2eb0e212cce14085c323492c661cd925a95cf11bc9014ad982460c92560c23906452af607c81a294af170c32f4a478cc6195a33bc677061928ce30a857893730da419549b18c76134a4d7c63b069925f61c2823f0655254e334865692270bc41cb833690ff0e1432b487585fe0c9a3c2c38506491dfe10383ca8efb195432985f88cd719ac32b476b8ed60c3a3bac12d09711db62b0855f00691dae2fe86408ed308142a847658c421d8e320875f968a0eca102c20501951d7609783288eb708fc191475785e60e0a3aac7730c811d46031872125ca4a04974800b03291176043845d0d3507860f081d70ea107860f090c103be448a0f0c1dd03b20784861475183b6076487e474f87a2103c38cc3fd0e3201ca171c0eb05c51d3603084bf08b648640a4409d836202723a3c0bf017a177a3a2c1dd066205123a0c055257917b62f682ec8e7f0e34191473ba51606520c5c33103164a441254739830a084a048c09123611cd6303864887ff0ffc127473385fe0c8a395c05125790efe1df86568e530ee41d24727802e4ab2389d3230e2517de03480ca854b17dc2fa865680a7037c02982a525791c76160842e8e2f03dc0ac471580d20852389c32d08691c2e167920c87ff4b8c1ff470985e60df2383c30d0dd61bde38783b08de302f41d446e780660fd2372c4bf02911b7601782468db7046c11980348daf133c0ab46d5834e044a369c0dd25791b360178101064a091a21ec435252210f2346c68d00dd1b2e34284408d8f014405546c580761b060fe806e8d7f19f41d943d587ae0f5430c42ab80a60aac95e46bd8de61ba235ac0eb092d0d461a88152814f014405343518c760d2a1a4c3490c160d42359c25125c60ff2357c06324f11ab60318c2e8cf7019433d46ab810a34ba354c08726951a9e15b8f4088b7116c96b40a183a20282352c4532739000e001920080e7017c039406f80be01ba038c05f00e1066604181988497018c1254289810a0a220cdc0830335067e041819e87fb01941fe409d81020272219c08708650fee03283fa8803019420043ff80ca0ffa0cec0830339093e031824e84a7018c129425180c609420a4c0610291051e0308146828b01840a24431810e10c204fc081013d0a36042828c886f021c21b46a38eea1da2350c7750e7d1a7e3ba86f68d3b1db4356469b8efa4d4234bc77d0e5119f638a87128cf31c5438346778e2a1bc233ac7150dcd19ce38a86bc8ce31d3c3a646598e9e1d02301c7630eb5174e3b18726887f1e1421f45d18f0a1d5a2e5c70b0ea9171e385873a8a8f1d743a2449f8eba1b2a00ac77f002912163bf871689071dfc36644418ed6180a21fc7650c0500563398014886b018c21a443d81ea0184955417d863e015c0be81328873023424f40ab811202aa212c08f087d09860358260852b023414a428f811a0a3a148c08d05210a4e046829282af01a40ab415980d2056203ec06700f9029604480a482ab01a40aa415380d2054a0d1c08b0345001e2128006885b013c9054427800639e220ec0031ced0f360018e748743000c734437980063992151c0031cc50a760018e60850f000c73341bd800639ca053c1bd014d)) (q (ReplayFast.packedGroup 6 0x165430385909dcf125c85b473981761ce2772c039256d3a2e875816122811b562018ec08903070c05241b380ce102c0d98fe51dca3b9c0d9840b00ce3f948e3806921da01ac8bf84810216057c01d80f11e061a2434592bb25121d148d78ee9030e1b547454ee98816019c0d98fe500d243b40af8ee89e07019c7f2803b00d243b40af806e8d3300e434c809e8e4f02ec3934f019e0244440d6904e9e0306c40d490428f2b1c6427e41b3882e06ca353c06921a214f60af909a841b18dc74a41b58c3a19720d9c4790816019c803879508ea120406381b302b606040c28f791f6a06d425d8530836b019c0348f8f03a203c40358fcb018a305c15b92971fe106ce205806700d63f2c0348f8f08ea12042018719017613f425d853d1f6a083410983bb1fe2077419882b70d4e3e940da81b31ece3de404080f126313bfe01380170b6e0fd277ec39524ad3bd606380271ded3bce06283b7876e0eaa778c31d071204941bb4eef9dde3d7c0d68f989ddf06c40d48f5c9da702ec0ad82131d9d3ace06385308e33136438c4eb180ce102c7f24ead80ce102c7bc47199d5a3acc38c8ed3027e13bc42283651d613b4e7598ef08e333acc76980bb1d5a056c1098eef018e01a429890d6800b004c00287189de313bc45d4eef89de3a92759ceb3018e3b7e2988ede9ddb01a4033840b1f1d3b5e033840b1f693b4e1b98ed70cce13cc2778ed30f693bae2db85729dd311e43dc4ecf80d2019c7674ee7896e42ba09dc13b026e4a82772c40d082646e2770c68925460fea76bc36109de3b5a1b0c63506c21f7a76bc6671dae0dcc7694edf80ce3b762058417200d3b4e75986491da6102c8e34ed9881a471a76bc8451dae3b6276dc5bb0cad3b66034885306e63b4c8794ed7827e22ec31988528e0f0bc43834ed587220d4a769c0c70c6614c275fc5df0b293ace0638eb31d7d3b3e1c38ecf1ee601a40338ed182ba3e22767c069070e019c7d74387870e05840b19078870f42540af90ca816f01a40338f6b00d63dbc0628023004a0ebc1c38389076e0a3c0d18f751ee23db419880b69d9b094c94881489d973e4c0ae8f7a9d93057c8784ebf9d5a056c05d8ec91d7a3ab42778ec909b2019c75f8ec1201d3afe0ad8ecb06e63afa765c16122ba103c45d813f06ca2112764c4ef1d82473a763c16122913b0e05d821307120832760c0c70176125a75fc069220a435c2078ea49d7701a40338f951d763ee275ec37304253aee0ae8f7c9d733fac879815f21653ad62c1858123d93ab627980c7018a1f647568eb10f523ad43ef86330a620eb48da839b0f593ad63d487d9018e03143d883ab072e46d4759c4d90a613ac6062806b00d20d2431a87df07513ab63ec86451d593abe33e878e9d5b214c1b287b10f523aae1cb86290cc23aa63c7867d07613a9e28787b89d4b23043da81f511213a7e0b0816320fd1bee74a87c68cb3196437d4e9d80d2019c8768fe502c2450a74dc7cb0f6a0fdc3de4a338b76090c51983229d3301ac03482ff069d3a5e034806721e23fa40b091469d2b01ac749c55d0b2519ee33d81949d2348e41d94e8f842e3a3615c81948093012406d807c9d1703a41de8545042103ce07981ad03353a26283819e9d0f075c07a81489d0b0f6c30c4e738562094a734c5d10dd1247e03481530052032a47bc63b0c310d661ac8b5690a70dcc3ef472b8caa072439581c6902315742b948098606047c19447f78b8215642d843e987d20fc401a47f3872e0eca3f8c05501551f8e8e08fed081247223e7c6310fbd19de33b87528f470b6c04b4797811202342dd82430559146e11c832a812f025c28d887b1cee1f9c28688768e771cec039451b8a1221da04bc09709d6025c73b87a30d9e205c4008089011623b404d851b1235025e3d180971ce9146e0c9903e812f1b3c28d80970712030c044808d011613640e4852b223e46641bd83bd2369025e28d80970d9e13643f880c3011623cc29587e28a371b3c33380970c9218cc13dc8f311ee14644854097831e025c3e7838909761b3c3338e65018603041d685310796080c13d427f8c62192213dc08d0116447c8da839b06f61f6c09f90e6831f063c487851d123d063e28b851f126d025e25d80c30a561f3c3678e650172022c279820d1012204409f90bf012e1fdc28b87f2812f076c047808900fe02340c9818f101e1e5c487851b03d6432481890d321a209ec13f8093012e0f4495048118f82145c3e248098116447c40293790f81201609f90f28fc7064c88f47df8cce19223e7ce690d9e213c73b87e30326201c044808b0fbe40fa3d1c7a30f9e1fee73f87ed8fe6142c3f647cf9cee1f3c42947dd8b6e195a3e7c6231cee0e24044808b0396042c0979255105d1e8e28887fb0f4614243f947a38112022c1c481cb021604bc2848e8710551b3e1b98e730f9e202416d8807101e1b3c73b850910211b3e1b3880506e21e8c17b86cf0fb939fe289850d11b920263e782db101139f6178810f061d207e044808b03951f3e1b98e730f9e207c4204e77871202240458e7e903f0dc41b387af103e0bc473b87e70d9f043c367830e9cef207c178808901160e248f987710dd639f418747cf9cee1f3a734c8530ff7142442747cf87861f3a3efc09b10910bae1758ee28f9f00a41b8801906ce04cc1b98e731cca) (q (ReplayFast.packedGroup 6 0x87400a413d827a07061e18738827b100c29a84eb09aa241409e85a90b4616ac47c88fd1e6209bc2ae8eff0ae905ce1988594827b152c240411382261a7436140b780ce05cc80280b7008a01a47c78fe5083a100c0138017087a056c09f815d027a3ed42a68545200e11540e086570bda16ec1fa84808bdb115403580671f96031405d87250eee0ae41e185ed20111dde778806b00ce3f2c062805d004a4ba499184350eed3bc60628067004a02143bbc28f1fb11c9605d8067002e034c95e8f66838301ac0338fcb018a02ec02e80250782082c0e0838f1ece0a3c04080d3264a3f6221ec173016e1c943bb854d09d601ac0338fcb00d23e3c7f2841d018a02ec01287d51de2195c1e0820b071a0e3c0db8377051e3e94196843d1fb13bc620180671de23fec2d58eff0fa13bc61ef84808eef1c9405b84eb0faa1ddc33485ab0fa11dde02280671fca02dc29a8fb502e6401406c83b7083a100c32b87b908f61f4477f8ef51ff6110c801472589da02da1dbc06700d23e3c0e880f100d63f2c062805d0e4a07e43648d3301421d1419683b71fe11c960338023034e13060d48f0682e702dc03380691f1e01142a58fb502ba150480384c109da019c2a0900708e63c9c0358ead0b460f7c3e584190b221c942e985bf0fb247dc3bb81730cbd3af60fc81a703624ab47b347958c2612e205bc6d500ce40140228fe5016e06147da87950a7601ac0338fcb00d23e3c7f280c506c60dc41d5885106623fc23cac0670976031c2989006816f12ec03380691f1e100c05d84fd0e323b0480280b71d7a3ed205bc15d0a761f0a022c403018e02ec0228497016d17d625484b8816f02dc799848180ce070e78284811ff5011679980b700ce01140e18ffb1f6a152c240c4112009070e03384071f66152c78240459e6602dc03380451e223f92022cf3b1e6602dc03381c31ff601147bc43e18a921e5432b40458302019c20e8403082240142a480451ece1e5432b820d9e3a1202022c067082240142a4818100d23e3c20e8403018a0174012808101a201141068657063a3c7479c84eb034e06ec778828f1f4a0cb47ec80f50562087412586d1261600541f0809e841b17d478941c3816e3ccc10681e31e7614d428a806b038619442a884eb09aa0a8c2c184bf11fa24142c885ab0bd63cc23cac651018e02ec3ca84989e3f01ac78ac6370b25070e1068003016e3ccc79d81c30cae152478f84bf1e293c7e03480671f1a10147c94f0588163c1278ac4d5016e3ccc10680031e76070c32b86690c8e3c7a001c515018e01a403380270046183c30283791dee48d426984bf000623c2151c06900ce101c7c641c388be07540338583080e3ddc0c0831d1e723c540e1838909d602141588f6506ee03441514f3b9e6602dc03580671f96101c7e44f33882a3cca79cc023002e13b4099406f8d1201ba79bc54b1d813cce20780b71e663cd620b91e49e67100c76080b7081e46e485a818100d243fc2a5915702c23ab4793c4eb0fa93ab62d185ab0b521f2c3e887c70e2716dc40842a3865a1ab205bc20d1e4e1c4c20780670806009c00b84b705460fd406380bb00d601a47b58f6f1d5a12fc7bd85831e2e125c26a84eb09da152447e86571d2a157405b86390aea08fc1bb43c580d2019c0ea81df1f010efe1e283be9e6324b426a89008e271c4c25b90b700ce105c7bc4f2b8502478a784c0690c26181c26947139e4e083420186d5096e019c20e8f170a92195c2a58535017601a401180171ef241f484d81df02c2149c27684eb1e12068c0338f7900d241f40b080d500d6428c0628025034e0e3c1c4838d03f20a3c1bb86c90e2642a234cc1610d313ca60b0909a9e4f019c25b8f73081e42ba792cf73215e1034858469981aa1a62791c0c7018a009c77b929300213c8625f8f1f920216ac4824f1d8046005c1c5838f02653c6e10e86ae9e330ac497c4f17818e02ec77f84989e2702ec06384989e0f068c7d247958176005c29392fb0b72195a240c0bb002e12022cac3a51fe10836106879500ce16547838541200e101c25b90009e0f1e542ca8f071e253c5606280670046005c012831d026612dc1c7828f1fad109e063806b00ce009c77b8007800e109a783c06708163c1a789c5950f2a019c8028411096e3fea787c4d50a65165620a8795041a16542a084b7082e103c8f24ec3a28e10348a14595881e12dc8f3420d8b2a1e547878ec30e3224c42018067096e0834788c4071fc53b0e2068ec29e1f1e5478784171d853c3e3ca85950e32019c49884031fca08360c084fd0b4616a4494820d12453c363b886eb24651e5603387951ef23c3420b90b69e13423484d81c51e124092786c5950f2a42e406385410e3224c42d185a91252248c10685308f2b103c3ca469983561a62784c1ab0f391e563ca84d500ce1b54786479580ce3df42018f090f2a019c2a08f0d9d5a3dea784c4ed00ce3acc7be45958806031c05d80670a6a06cc2ca8f09092e3dea784c5350b2a06cc78480670a6a100c76090048df71f5432085a30c361f2c2d486fa9e1715742ba4f098806031c05d8595092e019c0d98f07896e3c162038ffe9e070adc9e44ee98a221ffa2cac59503663b0e201840f082a12dc76091e48cd71ce4761866a8b2b103c2ca4ee78dd60c422cac1b30806031c05d8ee68b23) (ReplayFast.packedGroup 6 0x166c645454985661aaa293c4590d51116e032845a89870e3456c44c1872e490a240c0e10a4d11d61b3897c81430184050435987161e5a091c12306b110e60ba921a878b161c1474005800a093a1e0c639069e0ede30a85928547185c1a74071a51a01c2147c0050cf5088e10e8e7283f318ac31086271cad06ce2d385a10b5638fa0d8c1a91b0217046c341a98b8a170c6bd418d8b32169c2d28d7e827b35dc6328d7081b7019c06d870a81e3085c15b824a816f159401a409d844610e2037c107246901161c58a328083176406485da804f161c7464003804e01a4033800300de100c06380bb081e010424b8f928083000c776402780de103c013806900ce000c1bc806f016e06c4240828f1eb601a4033800306f2009c03780b70362152c2a08f95078a3e040228023008203442038f8d01e20a5c1c7809d03461a547bf818d087603cc2838f9081e3019c001806900d63e14037858308be0de40fc80c5017603c47c182170d5e0ae41df82ed0be63e5a078c26f03f102de2018f170545009e0348067000606cc7768f92800701bc207804500de000c013815d0806019c7828f37080e3eca013c003035201bc0228403004e02dc08585f4816f04f427e4027800606a40378067004e1f5426f8f050f7a150425f84072001009e0d48ead0007130420181a903f201bc022810b018e02ec0358067098602dc0af84750006009c0788fab1f6e160c24b84d50a8223f425f8eba81e3100c03580671e6e3f3c2c1894d0b56252477f866b09aa151447e84bf201d009e0af8403000603c403580670afa16441db80271dfe3c5c77a8fb7201611641e883c109aa1514790900e878301ac0338fcf09fa1ce425d83bb08023fd438f81dd0662485c0a443b7818e02ec0338549076e3edc2f7849c804f057c201800308ea02ec0358067004e008c00b865707ea157474a85750c720c6c779837707820e247d58fb1255a068c1988eef0fc115262a4854d1f6d11d60338f230741000e3238645080601ac03384eb09b21c6400184bf08ea23e42d389011dfe19ac1b286571f56212c77983311f6111d606380bb00d6019c74a849711fa160c7e740b7835201bc05b84eb09b204f609e8718816f06a426184c1008a03c4037840300d212cc23a87c309fa1bec3b887790e0219c429f851503be02dc288850909a61ac431d92a50f521f640cd933b0f59130e261804502ba06a475344c3808a05740d487c3008a057423ac1a900de100c03584d509d611d474d87d5097e130c2c885bf0fb217b6343865c8983102c03743c78da206521dbc3c70e7106a627684db00de01140fc81b31dea0edc0c28ed7008a01bc0fc81b31dea0edc06381a911ea12fc76f43b788060edc260453b8a8214aa260c18502b603c4035806720163f3c7db845907a2074426081470d7249bc2c184008983019c25d84bf201e13b4759428f8106020404280c500ce008c01284811eba3d84147838f0345120605d80170a4d0ede2768ec083f3011408581f91d9e019c037840300d20edc7c4840d1e6e3b221dbc06703f201140af810b1d9e100c79b83b688eb135427687bc87c313b410541f98366019c0fc83b79d623fa20fcc403018e02ec24b84d50a96019c03481b31f1201bc022810b030e1ef425f85411fd506ce207806e827b12fc3de40b783be12fc0a3406f808a01a40fc90ed016e057c09e803b08063cdc8e280d700de07e405b804500d243b40af80f1080604f479b91c501ae06cc2a291c703be11541db839103c64aec0a2832d194906ce0fc80b7008a01a4876815f01e2100c01d813d1e6e471406b81b3238e077c22a83b701760ef410881a70d810ede03490ed00d645fc02e8349235e0adc1988791258d06ce05b804500d207e4876815f080604f479b91c50a2a06cc3e180c709b63312153c503033507e602280b703f204f20fec3bb074907e60fc83c308063cdc0fe82a1882a3cd20fec0c50176009c00b8eff05da16ec1fa41f983f20f0c033841d018a02ec0348025030a1ce4105854b0a9a195c1c7828f04de105c881917320e246a40af82990f4107e605d8017255a2cdc95e838f0786019c20e86570a9a1ce209ec0b7008a04f48a181f903fa0a9c033841d0806031c05d841722b60f8424b41fd8176005c95e41f980d24344078810b0d4e00ec82780cf03f209bc89781fd267907e60d38f010046068a09ec1f9027906a629a8474827b06a409e80b7008a01a488180f102c6035436241a9827a011401181a7035207e40d1912683f3105c05b413d827a074403481d5220a150436a413d8806031c05d8497016e01140b180d5007604f434686c8827b14d405b804502c6035401181f9034e04f40d18f008363152432b413d834e1c9a05bc067083a011420180bb00d2005c7f28f8f01e202dc09e8fb502ba07440a38d330d920a842409005036203447b3852707c106c629a806700d23e3c0e8815d083a07e41db81b107c23d9a240c53500ce01a47c781d101e205740a38d330d9202ec00b80d91d790a8603380691f1e01147f280b7027a3ed40e880f102ba051c69986c908063b0480280d908ea07e40d381b105423d9a23ac53b03650a86033847505423f6223ac0d900ce01a47c781d101e205740a38d330d9201ac7e58023010a0ac460b8475098207e2150c0bb002e0a84052443d810a)))) (q (q (ReplayFast.packedGroup 6 0x1cdc6424cc1998e1724660491d926a247428b8908a51f197c32e87a1072a2f4c28c8bd0a4b318ec92c528d829a0d22635cc6d0a3e31aa943c395072e2f3a942c7a124f2189462452798f4249e432f5283872626f24f5c9eb13ee147c4f649fb93f627d628b89f4a4d333d4934527d872e49e61ca8bdca4eb362c23c8dcca4db1a7c3c440fd8c6a49b207dc0fb01fa1862939c0bf042549c63188592a4db0c1c1a542279dc60e54113526b85e60bc45e94bdf9d0a2f7a934ccd71a02343c67b851f07ee471a933c06907520d225b0cb610a3e2d7a932c61f1be9496e5c5847916f5495e11d82aca4a318dc2c7524b99a62f8409f89bea48b2bdc2858af89abb35042858d5ca47b2dc42858b6ea46f18743108dfaa46318743118c54a45b2da40e34b8f9742142c5c751ef81c21d024fcc9f90a1627a25b6c6251be52d265b68b991692265c5cf8bc70a3e128c8f74dc99c36142c6e44b7d9786169c5be45b18aae16c283fc46d20fd48a62ce8e54898f189c263520d8a3e483290cc397076148362519228a4172ce41178bc2a40f0dac1e552059d5e197a35fc3970d7e1e82901c0bf0a6548062878b84a3f3143c604507d8b522d6a05bc563016d3b562b2907c898f1cf48fb84a30a3e131c33081351da947be313813f09820e061c084c68d73187435c4755a5721d543c446778cee31728f6c233047a00d28f3c63904ba47962b18592a0f318ec83c44af895e2f8a8d4c50b1b7545ce314862f1bd1455e1ad91089ddf0e5c2e18eee9b23142c6c8512f89de2dca893c51f1b21444661183971c1141fe047938e8df71bec83f8e38a21b06240e3510b86e61f3a884c12f0649441e2878b02a1ff146428e8dd8a1cf142471050e5898248dc74249eb8a3214744f54cf58a3233d2864c5570b65430e59a830ea17b143c6db50b78a1e34f285ac5bd0cad42a68fc8640a14707d44c244c386da130a3adc36f0eb5427609582450651422636980550395421e1ba8648a10b170c3d043f187e215da245c48b0f1d41fe2e08e30a0fb095c2c9507986c64962838c55d0aed410e31c8592a08316dc785503f8b6e15ea369c1c70da6072a817c2410af5402e17886230669401623585309fff000c3da4fcf8c3a188c30f8c4a9f5b054c1a44f998ac208d42bc4f97916e143c4604f8388fa11fc5b74201824a08043a081ca9ef7047425c4f778b26163412d85de9eeb143c5c44b9b8a1e2e2a5c8cb911742145c5cd4b918a3a14645c84b8197022e0a5bbc5ab16ed2ef65de85ab16f13dc628c85c9085647ba5c0c50f0a122e027b7c0b9042634927b0c0bf0a553d7e2878cf09ebb34242858cf081bb071c0e580dd04253d5e287850918113d5691b830e9ea7170c0da43db87b63bda7a8c2650c913d3e4fc84db1bb53d362878d8e9e8b143c6d144a1894218047a24cf58a3a33d27a5c5b7148d3aa6754865e9e93147c0da4f4784be164a7a2d24b097136b6611850b1815360e09f837321e535ce6c185a50b5635ca6c1ce430b52360a6d0c50f0a123682516ca2d0a262e22546ca8d1b593d0e2878d40951b14442878a8c9b5b36b42898aa69aef14646bb4f418a1e14246ce4a318a2228c279dc39725711e0e08781e90f0536c679d850b0a1236c279dce070a1e369279cc26b0b21379e28f85191bcd2e0e5c1850b17393cce79985091b4f143c6d34f3785e2494a79acc310a123092799cdb30a163822674cf3319d2142c6804f338a12143c6734da99b52142c6ff4f318a3e377a793c561046a15d2791c6370c313c867908a910a1e2aaa790c5130a2236c278eca0b09b637ba519c39723e628cc3b7853923ee490a788cf110a1e14445444f139e263c5e674851314cd3c4e287851114c13c466d4851315452a4e5498db30a262ab2549c50f0a222a4a786ce2b1b7b143c6de4f079e0e2e0c2898a289e0f143c2888a2487b716dc1ed4f058b923ab493e8cbc9deb16dc77a4eff872e1c1a77ac3db08493bce2e486250cb93bc628e865c9ddf3aa43d04eed8c720d3a773c55d1d2b18e474a4edf845e2f065e091f29daf0bc49794ec98cc61d821cec2e907391d8631a876095ab08bc56a4ec1845e3a16178830c87b30f647424ebd9e163ace13185909d6308ac7854ead8ab217242d84ea7891e17e274dc2f11d193a5612e85928f070e5c3c14e8d84560c32744c6370b191afe35f878e9ce7000c4604bc185e22f026bfc19314f11b6e36d86409afb16942d48b7a9af716942d48a7e92eb07bc4ba4d778a3a374a6b8c1e9146532e62d285a71b091d5630e8754994b0d741a44c8b87263112632c00311a92c6600188d09123000c4484ad983de28ce1cb8c449363199432b497d9d4219023d0c629072e197a3cbc25d0b21089e113870887b70f6c936479181d612723c1c6ed24651dde23685de8e9b15743a647578c4a171432e474d8c621632393c5c30b9235f2392c13f21e91bee2e185c91c5d1b6e77387708dab147c6f046cd8962053c4d846c5a3ee1302361c6690aa11b063ab82271dc51ae63c186408d630e5465c41a98352360a355cf0d23e51aa62e28cbc8d4f0e5498b469d8006208a34aca810b4a29fa346c0030fd51a1e65485c9196119ee3148b188cd708f436d462b81ee1b322fac4670a6117be0ef874c83170adc0c540db8112036a21ec0630879176e0ed8e888bb3) (ReplayFast.packedGroup 6 0x19b493f413b80c204ea4dec061258d26be025807c91570e2c56048978ae63c9c1f4485b8b6e15d2360c2f30d77043c929469985864db2343d0c3258117c698985f888e3146492143db80aa01640e2434d8b6e05bc1c6823f0aea18543ae420185e60e5437641bf8c12182c084416f85be05ba0ddc55f07d615ca0dbc5b7031f0fcc817416f837e16dc0dd8f0b04de098c138823504560ba4389874107e60fac2ae82d705ce12cc25b816f09da13542c9860b0c3618e41d386c103c606dc2a5815702121df490a85bf20fe063c95b897d18ca22d4102418f83c6063c58c88070409063e4be85ed142a2d2c1798b6082df06ec38984b7096606fc2db8f0b04de098c138823504560ba43a083f307d6157475b82e7034e08042c984fd0c1618e40ad83a725da0d340db81750212485401a8cc502de063c13d434d838a2da40c34201837616dc78582630aba3c520dfc5b703763c2c138826f05a63af432b41bb9d6e06ec0df8561046a09541828228837f16dc17382d70376080425b85b705ce0b5c0dd8201037e0ba43a083f307d613541a683db0052008c0658ef50cd20ba42db82e71d6e1234907877d0d8616fc0f18471045617c43438f5d076a4b3438786eb0a162e32343c5ed142a491c3bd867d076a2d8417992c888e33adc2ba85530be211c430e85ed248e1dc43bd867d076a2d8496482f30ece13fc66a85a31a0917c62f88d8d1cae373c72e8e231bfa4ab421583f7234d17c60fc897d1a16142c679447196da3d741da870d23ee37cc32e8395192a147c65143dba42a178c3be854b246a07121a6c5b712a63bd494942018af615cc131826f252906fe0dd8eb705ae0ba410083db096e06fa100c3f307d60b5c17385b70186031c8cc83a90402031c1f583f30186466490a834d09fa18ec0a789af04d20d4a1a6c36302960d321edc5e3092e1df21a6c34904c615d430a8607069906fe1f982d705d20b9c35d836324ce06fa100c561046a095411441bf87e61aec26d8741039a4b0c2db842d05a63bd432b82a50be211c20ddceb705ae0ba417385b70d0e08ac120823504e2098c13792bd05a608042768953137a15cc309855f09721354085811d037e06ec0aa921507b6178c3be85410d322c6401a880791da142c48d4699874e3f3c5ef88070db61a645b08c6b236d201e40380350d3a224400190e51089201e44b8eab100e210442d82271039225e57888971156210c44e8e7b10d126f6343857104e209bc16985b70402254c174824104c608ac16b82e7096e4af427682d3074e1354360863d03c6055c259854b0c321df417785bf20fe26f450a8b49061a1ba48fb92851eb9285692385ed0ee21dec375867d061a0ed45b042018d0e08d4120822b05ae0ba417385b725da08042b986130abe12e408e8125242a00d42f184970efa3dba100c68704560b9c137827104820ba410084b7257a084c36046bba57a084c0e64201896616dc17482d705ce1a1c120823504e209bc169822b25da0fac2b884db0c7a0804329911f024a056c95e8263074e3adc0d38619061204140808ef5038a05bc0f186bb137b26f495b46bba4d24b746f34201a586080401a91f10d751a1e16b82e905ce16dc2bd857507e615841308a1509da1a1a50ac37700fa09da343c2e71e6636c47e792470ede1dec8fb867d19d24a3c34383b0933306144cc49bd9f9e2f7a4ccc42d04ed1b060e292d70d811a665e4865b21d244fc82f8fe12362446422486988b17162c30c498d8712081c0e646c1838a3b440c492d5167a26f450a898d0d82266259ed2470ee21dec59e867d076248644cdc39513354bb634e8b1900062f04422529d87e64a72961c81f024a3dba94ac6150c0e4a5275ec5b70be23af288fd11f0bf211bc2f15265a58634d28dfd2f7002107e60fc926482370e340e681c9023646fa14dc28105353b461c38faf1da23dca5efc6410ee22e3c3758bde9cd339a42d94f0588563c12578cae90b462bc2973c3eb095612e296fd2df25c332642858c7ea5bf14242878c7ca37f022c01a51ad8ca607325e4d1ad237e196c8e04b3d8e021bac5a5933b1dc62cf25a5cb4b17822f2296ecea1248d4b6e02d8572843f087c14952d781fe054296ac9bb1426265c4c586c185021b02968cd2303914b3e212855f07a615e27a7cef70021381e0a9834e9bcf379c7a7851d1c0d4b365cf8b1b1946089c70d4bdf9dc62f7a376c6ed06192db60fc8b6c9be7197c65e81f91be531ae32d83950fc631aa965c2cf0bc54b2663185a318b14ab69568b3aa58b18a448952c3999e0e4c62b52c1872a0eca95fc12305fe0d4247bc2ff11ed0d461a883489d873b0c7d752bb9d0a1af44894ddd8c3a377492342278502089a94bc6392332186293ed27d252d4ade62b8e5d1b9e388c2158090a5670e545e545d18ba216ca628c39305023142958c34f255f040c30c52ad9cba0a0466752ab8816105c7f252a98aea18542af856106524a8608d8034a53f0c041818034a53b0e341f5929ca3330c148cc526780d603149335199860e00d288fc467092d05be8cc918521e6447c0b791b4a153187485445ed8c3a17b25c6cc891dc62e3294ec12f19094a5e633839b17e511c6065852d08e14a561d4834aa527220c008473799e6143c68b4687872a1cdc2878686990b2024194830100691a1e3438caa8e6f)) (q (ReplayFast.packedGroup 6 0x1a410988af1d7607d4850815f21ad1ce647a87188cbb070432e88510f8519761a0810b0152070403580690e32259441c86270a6e218444482fd0dd247dc95c865d072216fc1a986150b2e253477989588c8b01ac30a888905fa1ba48fb865d0b7e161c2cb894c8a6f20e4178813f105a13363138e6125710fe603483f9100a21821fcc83912ca01ac0348349069e0e441778f5525710d061a087b103821c6427d88e6868307043ea88d10e310c464969184843714440e041399d5e4b02054c0a9043613343228827018e12ec29887190a6e070409c915d03ea1ec43ea41398c8a031c41384bb0a6202a410d8739238d02a610d84cd0c8a209c06384bb0a621c6429b81c1017601ac58c80a909e21f5410981f5227102a626686450e322c64278821b099a191441380c7097614c438c89650a6e20e43cd81c1017601a4033805d0faa084c0fa8fb921ae45240af891d027e04e41bb90a10f0e18e41a084b70dd625348aa915906220fe401f80a8904f13343228719104d191626681c10c8a209c31988518006227a413c90509ae2c62322c4cd038212ec32287c28f6313c458c4645838212ec10d84cd0a6e000c42884fb0c6a070428e8865097602ec034821311a207d409f8645219514de0e088af0e3218cc459851d1131133610d85371122133426b8898899b086c29b84cd0382147445945378382133429c81c10c3619043bd867d0766143c29b8827108e18ec3d888f0904f0704266851d11dd14de26681c1104e14dc30d86410ef619f41d980030c120cb4178839324a6042c25c886b0c7e086c05d84f104260ddc20d9146904f13340e0863f043621c434e883d1036070406280bb0a3a0e5c1d5882709ca084c3d2837703ea44fa438c63b1246209a266c4cd0382086c43888a9112b143c44a48a98c3619043bd867d076201ac034839106c60d22438c003099a21c4278884490e321c430d86410ede47dc00184cd098213c446a4871899a086c3fac4f111211ec61ca8870899b070410d861b0f6222a4266863b111a2262266c8a90fea086c35c80030176084c31f83771be6133426b8ea4899b13348a44df391320e5c42548a984361ec405d82130c7e031c0348067097614c445483771a1743cc7638fea91531fd431c87b10436186c0e085ed111a22942e488a8911b07d44be47b18fea086c3d886b9072a1eb23fac63f0436223447883770fea3b4c3ec47f58216186c32087710dd61fd441e48f18c762422446c21b0176084c0e080c700d612ec446863912a222cc29887d903ea44e42c1915c911b12ec10d80bb042618fc0e080c706ee22cc29887d903ea45223fac2fd1119086e0e08c650fea342c47885ed0b7e01ac3fa863f0436379e2c8863c9a1723c43fa806b00d232941c886b899e7019c80385872021325617886ba98d70bcc1bf48f18382086c47848d98a1e2362632c50f11dd2e3628887e0926b13c434e49318b7e17b2496c069066243ca3fac21b03821fd441c882712531c64491c51d107921e643c895e923b186c330865d0662161c4308639129923d60e088f1923a147428c88f091cf000c42848d18fb214743de47f58436070400187f511831c6444fc4ef10a322ec28e88d48feb086c3fa835d10c20dc43ea82f110a121e623e88ea90a32414430813f0382186c03589650f8618f42c885bf0cba1e2434f8337105b0e6c44447f58006234410d89050382031c062806905ce257c29889650f8643cc27887d5027e218431c894d0bc217148e947c392ca147448243c19096147443242f58a1e239a10dc00309ae3e5a0e0c0031182070426b88f483832e34498806b00ce07043fa892905ea20b41e08851027e1f0c1b68277047e248c10d85a51259086e3fa892905ea20b41e0885105ce24d410d8397113d0f0631c83571d310bd63fa892910f221440e08b8d12621884035904316960f045ef83910f860d7444f864105ea1dec929867d121b05741d9421b80d61fd449485910b7e2e3410d89308feb070448687f510a124365c6893100d601a4632835d0006227c46091f50ef619f4486859b12462d8430a860706a60e441d8490d971a24344984c65971a24c44868bdf171a24c4632859b124531965b08e7297bf01ac03486150c0e0d3a486c59f1259128637582f3094210fa43cc1c10feb04fc3fa87c28cbf00fc60c41c1971a24c4310806b0c821dbc8fb81c1125216442df887910a22d2c1c8865e90f301ac0e089290b2216fc5c68879126107065c689310c4219043b7873d0382160c26484a3121921e649a90a9073621e23fac00309e2230232fc65f12690f06035806906c60f023ccc0d701b205a217ac2f310f1086e8548934838301ac03490d903822e34498862106c60db44288bdf10590706034806b21b201a403584bb171a24c43e184fd0806019c7c286210436058c0e090c6843701ac03487c321be019c7c280bb20ea12dc86e83cf007e086c4168367025e227c10987f503d2431a10dc7c300d2019c0358f85171a24c43cc80bb00ba2f7c428835d113e084c86386db24a607c410d82f5183330640394bdf85e2387419c4b8d800613bc4604b6d85ee0e4c19a4b6187da3baa5a5c06b00d218e4821861506a52d2631c8e98967b157403592708f2b16ec3ca857895e316dc078c3ed102102a610b80a901e12b061c6909c942b) (q (ReplayFast.packedGroup 6 0x160c147481b87a211641fe480d8c4618845fb480b8036202a1bfc2f706fd1cd683981611ed915c62b88734901700c41fa4033806600c418483d48fef28ec2858a388feb057480f47c3954a25cc0fa8a688f372a0c53b851914e91e6607f81528f17012c911401381c6084a006c00d00261aba351c51d0d031a040fa81ef12dd1a064e081eb14c510f621e8d17139a07ac537443d887a2ab40f48a04887b07d40f7897a878f10f41e3458581ee05521adc129065505be3518b0d02de2c2c2d5858515ed05be3518b0d02de2c04310835b1596161457b85a90b462c1c584855d208208ac76b86808b0b13a42c2475ba3ca466492c416f89ae0d6c56586a3161a2bdc2d58b0b0b522c1c0b78a1b161e187426d89810d822b823abc22b178116162c28b028e6b016c12346a38e6a1a8c2758b048d471a8c3ab836515a51d5e27989810d460d6c565862f027e0dcc575875707262b823abc2f124764902351c35b15962c3c35186490c6a18cc5698b0105e213cc2758981160a04fc266839b15c11a8e58786510cc619943338b0515d613bc351873589b22c02351cb0b15ee169c58385a1161215742ba822b06b62b2c28e90e50d033a54569435b86b62c343158b070d46198c58585a70d011a8e1ad8b0d0c562c1c1b786490c622c242ce868189de2bda315c36f047e18ac19186550ca61cd42ba462b8c16185432486510ae90d6e1ad86a2822f0db408b435b86b618ac58385a50b522c2c3408af68e870e5c85446818d020b9c575468195a613c42748981160a07d426b8b01027e34ac570462b847e15742bb9041161616ac1f68af686b71a04586835b0c6a19243298733249a015c3a18b0b05fe202c406875b160e166458491e704ba47b4315834e8d031a04351c6a316111a061ab82ff1016203431c825d06960d3c1c88757160e1694585868123ce26043c5823d23da18ac1c2838d15d6286c3788b0f03d2082c35c8425160614048a2478ba44e1b923abc23f0aba0c8c32a85748e870d6c92446e585ae0ea2351c59b0b46167c5838af7161608fc2db83ed0af51a067648b0d05fe0db4405880d022e2c1c2cd85a916122bdc31c825d23ce01ec1a78277029647b208bc5b7047e3c9c8ff8575064e0f5c02c8117006917a60978b568b0b142458245378d461982291c52303364a943a144bd85fe455a222ca670a6e12f455582e715522a1c5538aa50b8a0d8451e84450b0a32f2222c7870f161d6434087f7088a17a225ec537154a12f4372859f15511b962db859b154514de53382e70a6d15be12e83ac8a6f299c25e85371552442c555856f15461b942d58a768dcb15741f685768adf1694555453794ce15bc5518537154a442c3728aaa8c8b16fc854456f847e16dc2b78aa714522aa43228aa50eae0bcc52847578ab2189411f8a291d1a1ba48fb843f0eae13fc54d4645847e28a4115910b15563a545e08a3c87f30e141fc44bd94ce12f43b886eb0c8a1e64551910b154a14de2cc85368f330dcc1b087df147a182c303925f0aea3a6c5144739870a08fc1fc464594ce2aac3228aa30dcb169429b4645955614dc2cf85ab154a03c453b44bd897a0b9c55486451556167c2d28aa51e162a8a322d10b06e61f7c55286070aea191225ec4bd0a6f0b9c55444bd897a2a942cf8aab0a6e19162cc8aa28a6f08ac11f8a2906c214dc51e87870d5216161cd8a508a6f1bac7718a50897b442c9238aaa86ab0d5492643f986aa1cca1cfc62925750d063148e6124850c4602f936e83e711641e883fa8303077c37240a98c424952038c0a9038201ac034834107f247d43b791f700e220f428e92b90bda0e442df818110360d4c30a859710623bcc41a418180e20704063853106820fe441e89350f4a14748fa876f0e7a47dc18881f30c0248aa038c3f90682031c29881c10a6e16141cf84bd02b606040c28363078201c443244bd86820fe405485370b0a0e7c0e091f50ede47dc31f80c70a62319428e8757097a21741738376873f07048fa877b0cfa19141ae8363073e1f644a888b303ea0ecc32ec39116950e7e310851d0bda16fc1cf88a5111a1f2a322c3c110ca215c2f685bf073d12f68fa876f23ee188403580690a3a4ae42f683910b7e0d4c1778eb5097901c6498800300d601a4033851d0bda191487091391fa201c4852464580d2161c679915d220a42e4038c0d5014200ec038458586820fe429b81c123ea1dbc8fb82f10c8a3cec32e81f2897b01ac034919121c2161425e843e8cbb0dc43fa41f3868207041fc851d0bda16fc19691f50ede47dc001863f018e14c4034806706ee07cc1cf87cb0eae0b9c3e8439f80d616420f9d1f50ede47dc95c839f0a3a17b43bc86710d061bcc310813f06723e54882858308c20a3c3cc81f30a7d191663281c08a6f07048fa876f23ee031c29885370622319229bc1c1018e14c463291f50ede47dc03580690a3a4ae42f691c7230a0e442df85830692164442b431180d6147418892b887f323640e0434186821ce4482434183820d0449488388683070400188c106820fe40e0853712c90fe632e8341018e14c405481c100d21ce43e188610f360fe4322835d21e51916033815f06ba3faa1fcc80512ca189c0358069217242941fc83bb0c8a0d4a402c0691d761ec4850816121011ec60af816321ad1e6e0ad81c10176) (ReplayFast.packedGroup 6 0x51e7e185af1fa503ce7ea85af1ff10346060802b04c2023c7f98f911f9a2264198885880cb030403280d10c720eb2068c0d101e6034e06180c11d7d034606980d1026a01940b980c1028e184c26983ad1d92023c045891b120e12fc80685051f51051e2c980f380ca03042b740d181a2034e0618f0f0a5d0346032808f011a022c0688f9d1fb63e1c7ee850701e50346068806501e6023c01480d3201a051c0a8815909ce259c28c84e11265051e047833f1fcd034e03280f302e6030c060802901a610ac0a381590c720cfc1a385910bbe49244ad4147828e03ce06083ad0186030431c833f068e16442ef92491235034e0b983d108b201942be802901a603cc218872d25ca4c8c20083fd0976101c0ac832d068e088c7e440f387a211642be80290116051c0ac80f30db249bc1fe84071f46141c800414787a211642be80c1011612ec2008721250203cc1d640d382e60f4422c80650afa00a404580d30276100c1fe8721250203cc0a884e502b104ee016801907e903ce196834704463e6c2838fd081a70f4422c802908621cb497284010976054c279891a81a315f40b9808f0112022c7bf8f5b1f2a3e44283845f03b60f4406884310e5a1cbc97292b507fa03cc2038f6b096e3e32068cf95011e3e440458f7f0a0e246c0478f9101123d6c016801908923e34049c4ef07e901962be817300ca023c044807f005a0064046808b03160d4c42a813b028e02640f080d11efe3d6c7c38f951f22141c159845f07a2034c7c98093086211247c6841b07e9024e159850706f61cc4397824d0dbe4ad49ba85db033a024c007854881a70194069828a81a30d4c42a813b028e07742be8065011e022403f8029011a022c13d900d1ed23ea47ee845906f60acc141871b25ca4bfc95292e9180e06640688fc1034e06b47dc817d1ef90a0e047900d07a21164016801907fa100c20383f5200109ee25f84eb09b209ea0a3c57d011e022403f808d01163d8c7f98fa11faa02647c580951fed04ee014817902a1026627580c30a5d02560eb80f507a2116425f85070bde116c21b871b0e3e4a9422b92170bb6066c218814705060a1404a80990275215631880c3018219243ef86510ca6198c2ef85911093098c3e9483b98a220623e9c0c10172022404682ad05d90d4e31883650d9d062e2be81730186030405c808f011a259c3e9818b0c72222c12e83c706c6410c4588615072a0d4c7f98fd51f8e247c22c83d11e3212ec4ac418b8fa6259c2be817310c60f1c4588397109220ec0c5822b0e0d062e424808d1faa3eec43882df11163994134818a9093023c7f983d108b202347ea886306da39943eb8f8b027e100439092811e3209a47e347d392ce1f4c418c6390d9d1f4e43187bb0f4622c23ddc3971fc11b3e12e85958b2618541a543c786ba1b3a123c217056e1aba0c5c08f0112022c0c58f631fe63e847c58fc71f760f4407a80438562087402183c68317023c045837b1f363e9c7bf845907a20cc442a885f0b4e23620b9c1730316246c0458fa5011a3f64418888b048e0dec7f842478182222c1d481931cee20020c5c08b1f4a02347ec808f2006030c060863111fe442c1b7836504d215f40458fa5011a3f64060801900563f2c10e8f190da24bfc2ca8fbf048e0a5c0c54595811a3f6410e808b1f4a02247b380c10532062e2a4859482e7030405c802d00520064015817313d6232c3dd87d306e60dd41b2815104c23e3c7e5818b10923ed4109893b07e921260ae84b71ef1062e0468fd9043a00a40a88f8f01163e940c583a71fe11f4e465802910921f4c463837506ca1f240a888551f1e04fc27188fa8fa7232c0148599119e0dd41b281510fa6217c7c7813f09c6240a3ddc0891ece023c8018ffb08921eea424c59d0b4224fa3ddc02911ca167445c837506ca138c0a887bb1092236c09f8f8e93d7250c2ce859911a6258449d8830938323b4215891a927700b400c848f1246108a418c0c30a5e022c7d2808f1062246a465c08b1f4a02347ec808f2006030c06088cb11ff192433286630bbe14bc80488310b5e245a465c0c3018200ac31a85e304c21f3680485811f9505ce4a7893b018200a401587cd1196169c4a58ec904c221647e58fe506e60dd40a881731f1d1f3601484fb09c61f340a988ff1f1e04fc42c83651fc926de0468fd9011e400c80485af12b61d344a349818b72291a4bdc97b19321444527497b8a1a14245284973969e32245e08bcc92df0e5490292c081c7038c64e496585c2025a127c217049d11162228aac92b34b8c2004951872e0d0249ac9eb13f62812498c63906a50e0e1798281070524b61c983b08dcf00743734929847616ec2ba469988de1a62491c4e907e9247601c8310836b14640da43818c4e0e0433043d39e9e0f4c00848f587360bdc1be48f188de2192399c3570e6512060e28481038d23be8d7858322f9239e15b825091b3160c15b86b2918318dc76a91e5006922ce6948c6307362fb21e2c461078922be1408c69085631b2454c0cf00e522968f18393136d180634f86a1066e132630084c8913f3abc3f948999132463c2bf91929133160c2c091e89113409484d81ab211921c64a18817045e20ea432c2cf0bbd21460178132907b142c50e483587120722418d0070a0e400a416c1d321810a1e94d8286904f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43021ccc02908960e1c1ba8151032e0a0c036808901160e6415081c502160eda1ccc7b3104202e40148019011604cc10587e9021e1cd484143878896065c14180c101160eac1c38869116a210c1cd9118870f112c1418e65032e01b405c802900320e1c318864909e6194c3328f6f042604cc72d8ed10f3d0e1e14180c108960eac0cb806d01860234015808b04c209dc115838707320b7c2f180d108ae116c41d888e88b70e541cb884088af44842c191148733112c141806d018200ac130827704560e1c1d58197018617841cc888712c61a9c41b438790660e1c4aa444b832e0a0c06180c1011618d43b083651d9205cc36786510ca619942ef87d30a5e112c22b8399110225544a383951bad115e0458919110e258c4978519072a448a1ccc5990b420e6441f888f12ba251417985590b8208ec73888188733023c044807f011a022c2e29117224a44a4822912b05660e6422c80cf1239112e04588b5115a229c450889d0b8a1464896419789e6065a1c3c88110b20e54383419785060304044808b032e0a8469281c50ca6042c3b083a5013213641db815910ce20fc3ed890b111e0bdc1c982fd0c5e04fc6ba4159870e00a40a887af108221cc43b839702b10e1e0148151070e1e9c3e087ab0f7e0bf428f86c50dd10e1e1ca844b103a213c42683870a3e058487e444b872a112c41581591051112e31482fd070e1ba40b086f312250ede41087b3108621a445a82f305fa1af4314839b066e136409f889a85430a0c150438785e61a1a150c0b909d6084a145c40f0541065e14180b90416065a141c3610f45065e00c80290266030c06080b9032e0a0c26c891e8507022404584ef01320a2c3cf82830f6d0a2e047815f02c61ec486990d10a0e112a0cbc019005204cc047808901160edc1458197081e0e1c27787b6870f0e1c207845709de224a22bc0c1011200ac0f49017212a033c01c83650e9e15f42c1826121210ede00c802902661e7c1c383b70fcd0e1e014836106e605441c343b7818200a422b8151074a0eda22bc08d06ca05cc853837b2155112e20788be876f0d4c1bd83b686a70234736909306a641da1dbc0891992425c83d835382c21e7a156c0b9011a022c0d381e9021e082c841909306f6425a141c40f051509ee2c0858312de058487b421980be023c044807f011a022c8ba911520ae462c86d918922c60864067803901ea103c1e88c1881a718c492480d2828f21dc140891681a303442c0857f22ed034613d91aa8087051c06880c301820234021836105ce0b6c4ad894f111617744b08817050217047ef91ab04d609ee2c1917a81e7160c80440438086034413d814705060b7c40b895b129e246c476842b01e60a0444540f3811e02347ed826b01e50a0e13d894f018202e417689610b7608ec2d0857b07da234a13dc0c10172022404687611d921944329925705d9051e0688ee70085034602180c3018203440a3827104d6410413d41478aba051c494809684f7177c2c841478aba03041d28929018202e4176904104de09ec43188b10f76259a068c28303c2010c15680c30182178c0a380d1136d0a0e02182ad01820b6c16f83a5028e0a0c45342ad811202341db85bb05b624a411d82750c0e0ab4329864906a50ede1388275018202e404b82ed0b6e15d4303924906a703041d2802b04c2218c458888b129e0e4c47743518c2a15da145cf011111051e06080c30bc600ac13081470f990a0e06080c30bc6252c4aa8859128e170c1cb8ff884f7030c060874d0bbe06662db8663031503460688947028f160c0a3418b8aba18c42c98f511e15056609f851f21f9019622591a0808701940ac818b1286010c4a7859912c20304015826110c60b9c13a88b103320e9447741998726222a021c199005205440c587d710c6023c044857d04f609c4135827501221e8c458888b072622948d790e920be45f48b383d1026e010a0f0c0c1050506660c589430332253c03d88d30b4e07844b04283812e0e9213dc0c10759078643189651162259c135839712b616442df888b0f421e1c380875906fe16c40d6c5051235067630583b68333167403d88d2831713cc00c80b909de01f20bec52f031505660ac8ec90c6a030c06087610cca177c297817d0317062c0cc88e50b3223a20ccc08f0332258c49789571ee224620ccc599124e1424488418b9256142448a4159928605644b08599129e18e40bec25d01a50566032896701860304046895b02b20ebc0be888b072a062c1ab82ff1156205c140819904ba253c2f185c92349066617f80890052022c1a492bf06a22004908816d1999062e445827105be023440b8871050245920bec3af02e703041d4415985ce22c2079c08f011a469c2c1917880cb056403280c30182023c0468173129e255444083610752229c1ca8ff31d921784079894682e7056403281730afe05f42ce85990316234c4b0893b1ce9062e1b08ec901820ea406185e112c622b444383951ff105f606180c11286251443e83610752228c1ca8ff91d9217820acc06502e6051c2c1894701820eb40684147818200ac13080c3011a022c7e18f9b028e17841d68fc712ca0dec4348841072e223a0a3c0c1005609840478fcd011a051c7e9857f128d034673280c100560984061808d0bc6034407981470b0621644aa839b1101) (ReplayFast.packedGroup 6 0x40e07f901501de00bc0818437256a067c237846d087240aa282c459052b3bdc813419f806214940cf9213204d067e07f901503b210dc95a80ef005e0a5480e837b0a0a067a292c0ff202a00c421b92b501de00bc8158ef70873409c2ed837b0ba110de08181ed01fe40540ec800b2036018c04182af03221b1408180ff202a076404182af0016406c03181ed032200a40118437205610bc814443788be40920f6c0230052033439a80cb08d240a2081c0ff202a07640778023005200bc8168103019a1cd4065902908ce1194812902b204e196c28381ed0e5e149c2e841ed8e6a40a4233902b08ca409c28380af256a151c0cd8525034e14d40f68439202d040e816800b2036160407f901503b2002c80d8063055e00bc14a901d043a0dec081828d0b5e409c2a483438062113c77b410381060abc97f8731247d002e1a190251d02040c080802f04c20ac481680ff202a0abc2c584370016076c815846b0b12409a21bc02f0e6a40a42328467204e40ac28384370ba30a5480e400b9d020ac40058f59205a11842be808326b5162e38d80290046032c0668e81020604040178261056240b4230857d01fe405404182af26b600a401181cf26da405a0a2c181028a052481584bb0a62151439690168b13409413082630afa3ce480c85d11eb10abe38382ae856316242c542afa0360ac480e82af0f5f00bc14a47ab855e4caa36fc2b9097e161c36f47a785864cba0bac17525a51e7e94082228e6b035c39a473b853e407239ac5ad1eb11cc623090248e5b058438dc00b1eb11c1e134901e800b103c2c180048bef056c0a281d1030a405a129c0e90bed002e136901e80130774030833100124ba498c9323001e094a004c00900163b32370c2af057e0b0480d9021043a0cc436fc25325223a1a36bc101255d1b3e94580728d8b114c81246bda03e1ac659690208d4f056c0b0815120251a1e394901e8bbb019c07280ca87ab0f5460845d1807a1d3a125c00f0495172e1e1901e8b63035c03945ad84ea407a2b7c40d080a3d64216902286870d0c80f44378afe0f442d78527086e1cb425f92e520262edc203840f20463d640bb82788a93021478d42c7858e4072000c00100161cea273c6d702f305e480f44e5804e4092270c50d1b39120e3588d1e88b722cc66183931895115e6218d21072632ea225c44b17d60e6c630444b872e0e545ea43b791660e5c1ca8bd6874b0c4494189cc86230c444d44399a4fa49921c3cbe90736317a1bac0d526350d4e4c28509130d0c7e7458fe28623266c4ce42b3881e0a82156c395072e2f4a142c0e7135d0a0e1cb92b284f7325c610839319fd08660f486be83c335bc2878d46835b273c28789d282fb2fd42898a36828f403c20791ea823712a479140d191ae0e544364043847e3c2a010c0d100860082069d1f3245e478a016c281011e0224046808b0136417481e842b03262212015c23f208100860108089005a00640158e7f01a6046c3f6404381a2010c0be810b028e13540d6850b10ee02a447941ad90de02a446d417d8112022c0e287fa81a3051c068804302fa24642d584e9117d05f60a380d10086142c47485ab09d222e2068c0d1028f051c46f850911b9051e285850f121d03460f1804305ce34bc1da87110ee60342069c82b0a162092068c4d501a2142c8fa88da81a347d44794091871a04bc40f407f913e1302032c6531edd010e03f804300ca201c06180c10c561d8476486650bc205f2021c06500fe030401582610f460e94021888b10d222041b7888f08b623ba021c07f0f460194021806d012222c406888a681230194060802b04c201fc732804300da022c1d783a501a6034443183930c5a115c048836d0fae051c10c827b12cd051e03f836d008601b405c8089011608fc18f89430b3216744b088d31276084c0e28cc91001024643180c1075e0e94032802b04c2399404781ad0121034606083a50056098406180b9011e0234045836f04ee39ac11c845705da198c32486330a66178c44c80d1231a141c0a3880e81a7030403f83af074a01940158261008601b44a7885906de0e4c13b81e10472204c140894680cb01fc032828306de18c406986490ca2194c331884883c3022404682b280cb15f403f804300da0224046888b055a218c032859104620a1404b881703c222c41c9895b05020ace82c8039019e023c04691a10e9e467a142c269115508c630586150b190196021806d00fe0ab4431888b0afa0c2c060808f011a0acc14b82db04720d6445883a512860e4c16f896112b623b42d3831104620a140324311811e02244e090688463033c01c88a90d16120c118916f0e9e45c2159c8631116025c40b88b10b7e256c4b3828111ea2fbc3d042ad91160d5c17f825d115616448218277102e16fc2a9822b12b60a6c14085d10dc10a8601c85ad1152172c349407f808601fc4034197850222920acd13f02c243a204cc15f215501fe1cc802908960e1c1ba8151032e0a0c06080b90032022c1d280990266082c03f815908b64304733815f0f3d056600c8029026620fc44787db055a200a03fc08f011201fc0458353202a423c845908d2106033c01c82b303a6103c22c831081330304141844b074a0e64014838706ea05440cb808901160a840e2810b013213640ac888f10ce242c3ed8393027e)) (q (ReplayFast.packedGroup 6 0xadc80f87ab2041003601e80cd00190026004817902a5018e20685b0807b009c01e8583204900f6031806900d6404c80d80ef007a215c19886bc807b018c2d68f59204a103c035901b01660cb401e901904de407a077c5ad1eb2018c812840f00d6406c03480b3033a03bc1968639069e09bc80c803d849e00f436740efa03e018c07780c50e5103be2d68f5900d6406c81280690166404c004902116960adc0ee81031e06114c0ad86a7203e40a480b83c325a5018e01380ef205a00842d68f59057203fc0658063204a118408140ff857216b47ac844f01fe4094081c40f051d03fe2d680b31eb103be01085ad1eb200dc161902901961cd42369025204e4e6c39092810e9e00f480c826320363c6439d40b381aa405c0598185203d02ce39a902901aa405c96980d50b96405a031cf5901aa405c39a9029019a032416182bf057a40b480d901d0b023c6436c926f204a01841e790230a96106c24b4061881e2eda01bc0ed0f4d002e80b8f5902c202bc05980b5001601ac80d901f006e4084596832d0d2100de05780b300d600a6781901a80170084161842e801300c48128009089e1412004c00900c640ac0a281030e0e406c812800b20260abc014901703a200362c1800c805300dc81680632056008c0148698806f0024031902b0046018480a803720524094383901b0b0e0514081800b20260abc00681d1202e16b4126400982061c1c80d90250016404c15780ef02ea40b42c3800905824082077c0c902061c1c80d806320564094005901301de02b439a902901fe0b0c15e8149205a407435b85870f3d05d608187072036002c80982af01de0b3c1649021203a077419887228207018c81584bb02061cd40a29029019214ea081d0250016404c25d87072036018c81580ef004600a408181d103ba050c80b90210b5a15140ba8f59200a40b4813858707a2060417190290d4a1c7c9b683bd242e49cc2fb901e8303032466241038206408416084bb03221c1c80d90250b061c1c80d82af0a921abc80e8217053e4062081d0250016404c25d870720360cc40c081030b060abc38386ad20350646031902b004600a4043902708d6480c065418180c640ac064853282eb11bc6624145804600a406687350196119c8144083810a3be480e4063804e4094041902d0b0e018c005901302ea051419681be80c74094005901301de0af4160901d20420cc4031818082eb4094041902d0b0e002c80981df097e0abc00640838016404c0ef9025097e0abc07782c303da040c98c8083065a0cc480b8c9f2041040e01780850ba1020e16181ed0016404c0ef9025097e0abc0778c1702c21fd413a8f58801b1d44006840080c305d481681032036002c80981d70106409415780ef004600a416181ed00c2032c2ee80e901da3d6480b902902c2114c80f89bd065a0cc4358406182ea40b4005901303ae020c8128061055e113c236846f08d24dd4813902b205249bc1e884bf08160fea0bac17501924094081901b0b0e002c80982bd05824074810821d0dc20cc436f84bb032240ac39a853b205105d681281032036161c005901302ea067c0a281bf86621a1c810419f8016404c081901b203e409423081d7055e020c0308af32502161c1378e8f2031064681284610016404c0eb82af0106040c80d85870d5905d681284610206406c2c3800b2026075c04182af065a1ab40a2d0250016404c07780230052033439a80cb2052119c232902b0bde409a081d0250016404c0778023005200bc0818145019a1cd481482bf27aa1e9c217826108ca40b4815832d204e15fc2f741458312040c0ba800b2026075c0419025055e0514816901f04da3d642bf935a828b020c005901303ae0abc0308189020605d40c89217204a03bc01782cd04c20cb40c0902b08de05120bad0250016008c014802f089e118422f902d20560b3413080cb060e0424258920282070624812800b004600a408182cd02ea113c22980cb01da40a20bac00b0312040c16681ed0afa002c80981d701064094157901f04da4d6c7ac4103837e08c42c68613021100060008f3e81ff002c809802300521c74076902127aa0cc480d4063a522088a013c7072035002e0058027058640b2013c0630da2002c15f901b057a009a031c0ff202a002c1609021057a40741bd82bf2036087406482af00624bfc14685af0529009e80e821d09c9002e01480270016094c80b400b82ea409c1a180ff202a073c005901b033e40b42c0800b203603fc80a8083055e00a40118027019603340818063204109362b783c51eb105d6812819f205a002c80d858702e9067e0138103204200c4965857d204a0a540bac0290046009c06580cd02064084005901b01fe4054157845902ea40ac0cf81cf202e16b42fe856f051e3d620cfc0830d5a0cb427341758106076c031d3b10d59009e81283fd2052002c80d81750f5e4074227806301fe405404182af01de009c816846f08da40ac81381db0a0e0f440c89375256a09340cd85130861009e10e844f01fe4054157801b004e161c36c854924de076c0cf902b07a211ac81343fd82ea1ebc80e844f017e040c810800b203603fc80a82af00521c542339025205a40ac2c381db0a9105d608190210e6a40a42d68f5901aa405c1de8174833f113c05f83fd0d4a100c7ac817700f9) (ReplayFast.packedGroup 6 0x192431886ff91de232237ec5e50dfa000c2cc88c88dfb031c062806b0c623afa350c6a109d22242350c89503810da63108623109507b627681ed06e2146c11e836905ce1a8436fc5490b4a3c42350c37109e613b40f6823d0a361b7a262c6a109891b863708c6908fa31da370c47908fe321a36fc3691e411b662878c6886d30e140948369249a136c3698203039a0c465b48310820f041c36942bf857e0982367c03100461a9433587328d8b2a6c54a851f15591af66b98e4519723962357cb910d5e2e7235bca5f03263352359d1f109711116287851308891ac665b8d1d1dfa392a0ecc1d903ae07440ee910e83b31ac40e781d921991ac641690ba813302647f0451b8716146a155c2ab0399161e37d8e328a93161c54785111b5d0826104854914b91abe5d6851f17251ab67988e2a8d4f146428b8d54893b34f42898a7885970d1c16543fb81da12721f8c3fb07e11a961ab8b568d37185c25584ad23da04f234cc0311ded1a4630586150b1d1a1e2858aa085c70b8c1d945fd87261bfc2b845ef8a2217ba2edc50d0bb517de1418c7a8bdf14242878a848bbb143c54545db8a162a1a2ecce67100117462e88a650a1629822e8c50d0a26339a2e5ccd50b52340a104c2090a931524537839b146916e655985a7158516b654185a91569162e1d9870f0e221bac3b9876a8b1332b42cf8ca8830b061450b45878a1e144c554457187260dfa2b7cd7d16f915261ca83931489151e0f792c08a7718942e4896e896312c46888aa703d2280229cca03139207bc4bb4457872a1ae2225c44b08ad149e1ca8c6a833735ec558412788fe066a08cc119024e00d2292c1f508d9087611f821c8a0b189c778437583a20dd2153c1db054d009e076802682db05b43c54221844215c2273c0391151108631b91e483f318fc0fc424d8842093210ac6050c1a164c02040eb81d6109c010821489cb0e349544307860e4ac2268c64f25a1132e313920c83f318740fc44c39a92358c28e8d56849734cc991824b0e890eee15c83ba8547182415144bd825a047405b44b1896207ac0fa8a6a896325d44e3446da5822d1492344618b7247f222fc39308b110be09f839b05ee13321fec3fd1eea2e9a1fec42f07f9116617b8e788863189c1ca8cb51d5e1982217c42f0861114e23785de8873042c886443784ba3292218c4e9177910be516842f07fa2de431f834d0b522ec2217cb890a1e13a45d3440183d247d45a292c087fb13ac5df43fb87f639542e48e5887f7170c2e28e5087e3395c72f85c11cb905660ac8fe087d3452c87a81611fd90206040805f019e3b921ddc4610b0e1aca1dcc66d10fd0e96074821286f704fc19c435589d62bec2878af686a344c486c81611f890b2e1658260868713ac57d433d871a12f2188c171030d0b8e91c8334859b0bdc3b342c9872a491c35c877b0a7219f496042c7845e0b0e7419246858302142c742bd872a4ae2157c5a70b4a363214fc2cf053e1bf41c48d22853f20d41d442958c2a0c1c18283e91dd50a3e3338385240d0a3605e820a851331bc0fa8c5883930e4c1cd8ce280c7018c2298ee080a3072402881c684a702e4108424f8b6639bc1be42438716090c64241b3a50e2f92004c0090366093c2d485a31c79093e0d98e490ad206cc914424d82fe0a12111c8971e4e1db41f4902e843b0d4492f41fd8aee15ec30a8655065107b61c289b883bf15741f841d5871e071a0dfc6830ef1067e1c582390e65066e23d8d9a83232a6c2898d9a831b00c400f8132830b2b0c0878bc2830343c4858815f1fd105e628b8dfa82eb375428e8e008293381487f8e20828b486c298414385020fdc8cb41418cda0e243bf41138b7615e2066c0cd1e6618dc0898c8f05ee0e6c30d924721521dbc2df86f324ba164209ec38d0eb9044e089813d13663ccc066861b23ea1dbc39e920d193104f6089863109e231bc2d48ca7069a16ac6564113819a3ccc0d3863705ee0e6c0818145248e393c35c87710286050428f86eb0e0204f45ce80a918d63b8c0cd8047022505161cd89350d71044647a933b051204440cd413d8c16130a081c39b05ee04fc6ee40ef850223d2066c6390c62186c303860901de30c406683ed097215dc085812f04561b6c5a140ff883612e2077cf330c7218dc60d91f50ef619f42d28c3705ce2fa465a8bd2819b2fec1a685ab186d02ce916818681433ba40e040858c2a181c1a540838b7608ec785403d86220e941cb839b135500a619880a12522239a013c2c30be60bb2006c38506a9002e26584d10449002609e85d9031a3622002c027203e002c15b9021165a002c00490130b5a3d64006901702c200f4066826f20324cf434492a7016a0cb40029024801b03a401e400b801a40940049013007a16b4229846108be40a42fe902d001640aa006c085203600340049013007a02f42d68f590052058480f9017067a07f2014c0852036020c0144085801a16b47ac80092026021480f8161202e0eec378803c810b00340049013007a03342d68f5901d2405c0e88691203e0cb41dc8029010a0b1a014c009202600f4074901703a203b481480cd0b5a3d6402f869b0d1201d42069024801b0024809803d019a16b47ac902103ba03a480b81610e0e00a2004c027007a03a480b80ed2052002425d84cf204a40ac22981d5001a))) (q (q (ReplayFast.packedGroup 6 0x167c464402580ba01a4057806b0002005c011871b026602d476783bd0692109c17380c7018a00942ef83091bce186205ac71b00ba02d403840af8e3602bc1e040b589d23ffa057c00500020d741b4800300ba01c405084e91089028600180af192a1c5434e4005802e008c38d805d026602ec00082db014a1f5440a87ff1072043c050800480bb0004173806b06ce017423a8785033a02d40008367070a0174195806b0f0a0674039405d80020d9c02e873907f22d24039800105ce02d64af868d128102b638d800105ce1f441b3806b00ce169413b823f0f8d017638d801700020d9c05d82db014a01a402e87d5102a1ffc4828861027e40cc050c09b11d501761b486410ede1de437986830e5e1c6c1e08003021600041b38385014202b402e80af89d21faa056c00303c6059409f84e911750176000866d0006042c02e8e9d079613a425b83910f2622ec3918e79027e0f3c17d82f902ca059c0f3865e814300040e084b7043a144400082e70ffa16943fc4073847e000417380a100e61bfc050c59b0b4a2522039c00105ce08fc49e40638dd639f201fc75d065100ee0978764801f07fc05681fa80030a8c10d86a10cba1c6c00087cb0c3e19043b8870101421bf4007838d06ae1ea4274812f0e9e0372007c7150df9000637e84e90dfa135c35081c103ea1c6c05d82130002028406380710076003c01f80670a7a3ed2007c00f0002086c15186a106ae1cec425403f8a5612fc402400f8002028438d80030d4202ec035806703ca070410981f5226a3eac0af9091001e44dc25b9133007e0f3c03184bb007704bc038400f8e3602ec109806b00ce3eac89a81c104361bf432e8003083644cc01f83cf001e1a2c24282f50b36143c1f2400f8e3602ec109806b00ce3eac0018427018e139c823820d054a126a000c06b00d2000437e871b0176003c38390c6801f1a8424386fc80031a8437e8487000202bc05a816908aa02840d3800303e21dc43bc86eb0d06059401d80730d121a2c953928904a2065400782171d0a04520f8c65d04361bf48fa84d711f900060b4845504361c6c1518003017601a400081e50426434413790c5042e07c48fa91f307fd07c675086a083cb13a437e40018d42086c37e865d000607d40f881e50382000426e82b70ea223f20b4c4550d421bf4243821b0dfa197438d80bb00d2019c0b48f810ce6084c3bd84dd23ea23f222ac6fd0d421154243c1f50e51115610d861f0c821de4341871b000602ec034816502d200ec2c190d104264b4c2a285352206441406b84550b621a4c2e3859f090d086e37e865d0e360a8c35080bb00d601a410d87630faa13a426b87150382084c482835703ea218409f90c70b0643423b1c6fd0ec60a8a10dc7631299028637e84d70dfa13a427780a10dfa1c54151835709d207045c6821b0d421bf427481c10e361fbc3ce813f03ea34ac3f2421b8dfa13a410d4765827a1d7630b84b88dfb000c45b850b11791976151865d0eba2c641b786fc8ec70dbc27a475d8e52135c32e82a30a6a01c4287836f11d51d1611c813c8cbb1974001806b0b2216fc3a28f1f1e1214542f684d711a91d1603585910b7e24248548391169637ca32ec0030e8a197446a474580d616442df91f50ede47dc3a286a10c421c6c3ec84e9111a07023a8c67f23e91d16282872989d2070232ec06b0b2216fc00186a10e8642a432e88448e37000c278871a8dff167c49c468d8b322532151c68d09d20a8a1e0c7b90a261e72151c68d09ae1ca405d821303821bfc1e087d50d421ef403891f506161dc415187010f521d14097838d038e1d3e0c485710f591d1637f8729038214443ce472f8fc2144c423472989e21a32151c06900d60d241c88bdf0546109c3d288f70f7a1d543ec46ff8dfe1a3438ac4d709d201c237fc15b0d1a02ec37f870789d2084a37fc68d07821a84063806900ce3b3c74e84d709d204bc0e081f521961bfc48284bf0a62342a37fc069038207d4865806700d60d4439d8b8d06923a641c8861b0ec51a361e086a100d601a4033800316321c541ef87290e0e1bfc39a81290d1a3ffc0f4835121961cbc422873b8662311237fc6a10d3a1ca41e08b19000602a40e0873b1d4a1cbc37f473b8e0e0494396c5110d1902a6383810b0006135445d80a910d51ca61e08b1900061a8405d81e30e52084c39686ff8dfe211239ac12f071a1cc625c861706491cbe035806906922f7c1c8800300d60ecc38887732086190430f88c88e53000c38d47158d420f0438a872903c62c6405d872f04261cb6034806b06920e4400184d50e591cbe35083c10e2a1ca40f1806900d60d241c88b190006136c396c76511751ca6383872909da12dc09281c1228207bc34647298e0e3ffc25b872380d2019c18f471580061c5438dc4ed1f2d1c5638a80bb04263ffc0f18003108a0f0458c86a109aa22ec09f8d2b10d51c561e08b190006211431186410ee21bac03480670e0e042c919869d096e04a47f18e8b1ffd1c1e0348067030e3b447ff46ff8c4625f227ac4e309ea01c21e0d26707811bf627584d900e10f0635080c5017601ac034806707561bf427a84e303821c641e084fb11a2084c0fa835102b20cc486546fd818a0eac35080030dfa01ac42288d5118a0e5c59e86fe8dfb01ac37e8003108a235446683970cc6) (ReplayFast.packedGroup 6 0x151c6a645cf8b9e37c41618c908b9f097431c91f50ee21bac7718cbb0a8f1d542a383910b7e1a442e7462b8c5619fe31f867b8a1e487a339c1351261197628789e28c5718ac1b18dbd0cba197e2878cea8cbb18fc32f83950a1e4872315c5ab0cf619fc41883910c56197432f86728cff18fc05082af19b214944ea467b84ba18e444185cf04ba1a442df85ab0c7e13c405082af19b20e54854467383ea0ecc388877323ea135c6f8465f8cbe07d432e466b8cfe491a32fc75f248d197630f8a0c8cb316fc3cb462b9a42187e3228796859f097431c82ff06960ea416787968a570bfc006852b01ee0d3a183c3071c0d17de6b285ab1c51151e28e85ec8a5707041fc44f59a82144c53e44e59e8635a21bfca190a262bda16ec4f501eb03d4039c07303aa151c30f862b248e1dc4380865905ba0e6c1bf819309ca14ac0f689d10206352426a85110bed0b7616e8659949219ec3cd84ed12d6040c26a8a728c57075429e461f83aa05f22a3c1d5039205f429e861f0a8d17de0c98d568a8f491c35c85f70ee21dec380867d06fe1e6c0c98cd50a8e355a30fc17d0392491c3b887010c3e0dfc27386b68c3f13b42e345f798b2292456c8c6e8b8f31645248d711359165e12485bf24a114ae5b88edf05c22be20eac1d509eb0b9c03941d5839214ac0ea84f50b2e139c66b867b0a3233522d9c4c30a32147c6a545b181220bd22cbc52b09ea07240ea84ed09ce26fc08184d519a513d6634850b18d9075663d8d7919c613d46b791f319161dc40f181f50e0227741bf81250312071c0ea838d15fe3b7c5bf44f598f613b44ee82f71c9e04fc27a452b839230145e58be108ae2fec2928755133e136c5fb445789aa115a039c073180636342958d608a8b04fc266452b98f20bdc1cd85091ada13542768d5313b6132e09f851f068103d663c8d8d1ac203d428484ed1ad903d66708c0313b603d46a984d51ada07d428c807e81eb0e6c265865908b101ce050807301ea0abc2a286950b4a0e6c29591f28a8b01cc24e453d9506144c6a3452b8ee21c041bf81931abd13d626a8d5481eb05f4039c0a1034e01cc00480f5055d01ce0508073034e35e45fe80f50011139e8f982a78ef619f465a40f58c520e6c17b857d0c82393c33d87710ede1c04379837f06fa0cd407a8f190da24a9415344e59afe3562157cd79055e362a0e4c4e517c213940e48c5888af30146018be117962fe45fb851f08ad13962fb839305063012271c80b0001121e2888b7280d301a424344bd8a22274a226c44d14fd12262a985b283db04a40f6448794ea142c5384485890a144c2888d3a890b29dc2878a7088ef292416ec51318d10b4616882dd017511362898d428893297c2898cd087c302fc105421187c20842221c449089a111c2219060889b46ec2269062889341948e584492379115691a81ca884f48d441a43ff9a8a142c6b043e59a7e142c6ad407180e234f21eacbfb0a1e2fd21e7c6d918dd0f06668850f19ad0efe1c981f51d2211621cec1e5069d017602e8d6686d32dcc2878b6e86930bec13b432f84ee013c17dc0e500f903763cc80dc8143028463c42f9825e1a920d7c2e5035d02b60568d3a8003000435942f580021a6a08cc00102310b6600084bc855700041ce42438002090a14ac00105290a8e0008768816f000405b422380021d6a110c00107a900de0008036843b000494b421b80021db20d7c001035d083600088c0822f000408b42058002088a0ffc00109c907ee000929e83e3000494e41e7800232120f2c0012331070600091ec82d300041024167800219aa08ac0010e15032e000871c818f000416c40c58002483a05dc001019502d60008488806b000401a40af800247c2056c50b1aad02a67648ad0814331c42d28c7680e730042d28c0280e3142c6ac406b8a16357a034c5130a1a34e2033c63709f901762878d3e804b000409592a0804719a4753401781ee054a002c6d702a5000e30586488003000400283730dfa000c00284f50002001427187cf11fa0b9c31589010b3223e2001c00509d6070438c851709de000c45e40058046000400283670e290016011871500020b6c00b80bb257a00141c482e7018e01ac0348067025e0cac3c2898d033a070465f8025030201cc43c40258e3602b43ea4023800200141c484270176008c33682070cae009402e812f05560caa02ec0250002001401182071632000c0548822804b00041b3869d00060d7442282f11632188c21380050712008c3368657040e005c0124023800a2c640008389084e005c011836707860d741df80030d3a211431182f1004b494c0858b370399008e58c800105ce1c6c01187d10b561ed2011c003018e000417383fb0382233401283bd00463a5a012cb19000a01ac034806706922114311802521d245f47f08099065e057c09792530d390096034806b00020b9c46680c707f60704033802521da43647c490f1056e035c23b8826804b0704034806b0692211400082e7119a031c1fd83312306008e23e88b6800b001426a81c109ae1cb2002c025000a01a4057806b0002005c011871b00ba04cc05a8ecf077a0d241b4807105ce028442e402580021c6c02e80af002e008c099806700d60b6c01286130972088413b4025800a017438a80250c12000417380c7018a01ac2ef85970b56)) (q (ReplayFast.packedGroup 6 0xb9c00241b58baa163205dc0bb069d066e85492df072a33a20b2c0af0439048e08786c481770bfc19f815301ee0c92042c1310cd501de00282e7017601dc042819b04ba164404284c7248e1dbc8fb85bf036a172a05dc0bb00ef135403b40bb84ba164479985bf21520e5496f408589ae01da03cc25d06c641e494682e70d22175c1d44077800a0b9c0428077059e01e483e8b6480f300141738077010a0b3c03c87970b7e42a41ca8b4d0b522d4a03bc00505ce021403b819b0cb2491c3b791f709ba3d242e54077810a09740918077017605942df859082cb42a41ca8391248e1de4341861d037e059452985a9149106fe4da85a9135902ee20085ad08da043c0f4858b072218848fa81bf02c901de002825d00ee17542c84077800a0b9c03b866900421e5c2df85d7042a17b428a82a3092602ea10ac08508da47d43b88759000a02143cb85bf042a16a46c38c7b21920a0416f8afe842b47d43b887590f2e16fc12e8e4719760b7c595904305021222091c00505ce13b403b4085800a0b9c274807680f32dfc2d48bb480ef0214002807705de01e40918b6280f3097431c82ff06ae01e41a54123842a2d7a03bc0850c72097403b8437055e2e4c4f68de305fe048c1ab819f041e2a541a592771626323c0f4828122750abe17782af086f0bbc21b821505df021417782cf17590bbe04282ef14620b3e1ab82ce85df048c2848ba0810b0bbc042819b098e085426eccf90b52334a263cd0d0b52335a042c2ef09ba021467b87970b7e33d42f6408589ba0bbc10a92470ede3c5c8f3825d0c72008404284c71a01137639b82ef80ee18fc17784fc842b491c3b791f7042911b66f885a91aa9100650685a913b90bbe03b8f3305de0e4430f42efa48e1de4341861d04ba100426e846d152a27b40b2c10f0d7607a40b282ef0ce511b6340846d0a22293226ed2470ede47dc10a82af8f2e16fc923876f23ee42a47a482ae8803100421b8c8f0f2e0e543224437a48e1dbc8fb87970b7e42a40da83951919100612e8639248e1dbc8fb91e7004208543cb80850b7e131c85482af872a326210ac6590a09066e67185a91a4101de00286e500ed04d62888a7280f30ea42eb879680ef0d8c41840058c7e001403c800909ba01da05ac50b1c2501de03b80790b361694717863f0a1e4882050c3e7006901e600284d5016a001431d80770b5218fc010825d06ba10842958079055e02842b7861d026a491c16187710ede08ac2b5832f094104d612e819d20f101e61ae8078816b01dc2d285a9016a35ac66f80770b5218fc15780050b4a136c4ec8525014102d626b8005816a001431f8422816b01dc2d280050b52151c12e80770b4a16a431f80b506ba066c15781351abd02d610a80b500ee16942d4863f03360abc66f89d90802028209ac639026a1854821419b89d2001205ac25d0c72001403b85a50c7e008421b835d033602d451791e70a5502d60108123016a15ba0cdc43700ee1694002819b00ee16942d4863f004202d415780a105b60b1c57e4437800a01dc21b85a50b52151e2748d50833713a40cd4437800a01dc2d285a90c7e13a41578cdf01420b0615391f4842b13b4002c0770b361694002867f1c5d001631f800509fa01dc2d285a9000a35ac31f825d1aa20abc1b182c0800b13c42a380050c55021630b81e507de1dd2002c35d0c7209743cb85bf042a42a41c88437010a0012315c54700ee1694923876f23ee1e5c2df862b1a26141467d462ba15217b41ca8cad0a3a324a2a3c0770b4a439c71c43a397362ea21c0c50f1b2d01de03b84d50a8e0e0431f83a30c562ac21c0c5471c9619ec2a38ded0702282431c862107462ac412e835d196e1b045d982ff026a382a33dc5470702282468e83a3156237b47258401196d19ae08f80348a8f167c2a383a3155e18fc315c513243d183654e850b1511151e2d580770a8e13a46a645478c42151c31c85ab074601dc31f825d06ba0e0427482af14f202844ea86c116ea0bfc09a8d58870313b403b41358a3e128c1a5834f072204d41c045cf9dc62cd465a442389d200221d1c3a30c7e108c00443a38746392c6f6862100ee048c5d985cf07120d743368207079632dc1c882f31c16128c28f85370aa63a522e7c3a31bda47d43b78e0b23ee392c28f86b0874716ac03b863f0042151c1c4835d0cda081c1e58391016a0abc6a68d590a3e1ae205ac389040e0d7433683cb074602d22a3c5ab0c7e108c15783bd19b1108e2748076816b0b9405a8a15022a1e5a1dec66b072a31c203bc0771b51059e12f9042824718e4091838d05fe008435286cf06ae1ccc12e8167069e10840a9435f865e12e203bc077029b143c6dc40779e220be431f867b0c560d742d58077216e01e612e84210c72008474a87970c1a18542b2808511e2219423486cd242a01e413b8221084501de12e862b06ba01dc2d58f110c7e053415782c11a9905360a685091ba505360a69200858318e4160414d84ba18e41ae814d19760b0628e85ed0d7216fc1c882c08447047401a414d85e618848f3825d0c720e24010835d0c82494c3b8810b0dd63b8c115827700f207941a5834f077a1e640e340778c563c4431f867b04060d7c03b85ab0a8e13c45ba407784ba18e4010814d0446048403b81868a8f097431c863f0b9e08ac13b807b055e) (q (ReplayFast.packedGroup 6 0xb7431d923c83df07bc0564125829a001431f862b07060e2432c84fd000a049232cc63f05ba0da425486230aba3cdc5e0810b045612e478590890c9a30a408d43838c56053400283d5167e081c5688bff0712301430e8383179504961b881248c57053403441f9829a07e22ebc5d70669134e0a68484898f00140394335800a0534039c63f00e507e6002817c829b07e404181f9029a131c2d585a9000a310416d8d1d23e61dbc37984ed141213546f6845f196d0cce124833283f3001426985ab098e16a42fb86590c7e053427683772462197c26a81f9066a0ff43158ace866b19043b786f305e22f041159071065e092419c8335027e00f232fcbf117b60a9c62a46598aba008411f81fd1e160fcc1f5865503ce07ec13ec08504ae08a413e85908c572dac0698b5883f307e46498b1501a637da2fbce4318822ca465b80d31a391376901855089a716ac26385a909ba11d4263814d0bee16a42d584dd09a618aa322ce1d2015134e31d83fd159e2d642698bc48c77081c1c486ab1782042c11581cd20e2037c3a0462b8b56131c0a685f70712081c0029231189a2b6c5a38bdb07074954320810b0ee2071c38083828bef17dc23a84c70b56053400284ed0c7618ac26a8645152e25dc52c8103158919163118513192a279a31dcc130a262902315cb8b0a2628ba2fbc5ab098e16a426ec4dd1c9505360a680830bed18860f881fc88eb00840fe847524be187e1f58301010917de26385ab000a48c40f78b1f186e38cc6568e390502190491788f48623143c609428b847e0d6a092c38909b6049410181cd0622071a0a6c4c70b5616a40a685f683870a2c0e145eda5563fa420791c4898f0b7c26345dd9c1e145c6f844c7898e175e01590410c7e0d3411580051d6616fc2eb85dd17822e3a2eecbc10bba28942858a268bbb18fc854839b0a2625ca2ebc0050fee0014289850d1811175608d84fc8b5b14442d645cb97823c1a2d6c5131815131e17385a9000a131c31186410ef619f42d692190a5516b631186410ee21c04690858f95de346c0778c608a4b2fac6188c43134614945ea458b8b523c422b7d0bd1c4d12262448ca68ad72cac572839b215115861cb92191d5e295a2a3ce331a2630dc58f80d3195914ae6908e47165632ec069c28101a5131e2638c428a2b47cc3bd85018cfa486226ec0050c7e01cc2d586bd18822ca465b84d3a3e648bc07744c797aa0a9c5f544a1816e163a1decb630a1e2d720b2c55d004205942b941f999a616ac67d41e583ca05ba0f7c50f0a1234e42d58da283cb142c58b400787d607ba002c00503f207941f681fd1dce001c2cf84e905df2e942878b86800f00140f283ed03fa001c0fc8b8b09d20aae2878ba883cb07e4003800503ca3b9c12f41e5847e079212fc25f0b3e2dda12fcb7b0b462ee20fec23f03f907e600282ab04be0bbc77384e903f219043b791f70b3e0ef425084018a1e1002250cdbf1b8a36ac28e8f52877b365428784e91bc10ea61d4850f0a2613a455243a9951614442748daa85df097c15585ab0b3e00147738d4f1b0206c42f6851f1ab50b1628989e484bf0aac2d5859f000a097c26b8d5b0a1213546b342ab800e0b1400283ed05de0aac91b83a91b9a143c2748e38875319041d48dc70a1e13a471943a98ee21dbc8fb87590ab23ab477984a10a0232821c1c18907050bbe26b82c5800e0aac2d1806b80d6350a155c2ab000e02d605a8dc08583144c6e042ab9dce001214ac23f0e6507960f286550e65097e31d820584ba3a4a0fec0210aee07f42af8561010905961f983eb1e8e05920f7c55d07e6059203cc5f108de0f842a84007800e13a403c4109871a254a03cc63f000a0d3400386690b6e01e42fc82e705d204240a5c46f04221542084c6690b6e3b9c2f84079800e123401082aa800f00142db8021000e3c9c102801b07da02bc7bd8007000a16dc1f691ff0042081400d8f27015e04240a5807909710426003800500420a542db820515e20fb400d8f27015e40fc26b81f9045647fc94d810902161b6c78341e59e4e00841ab82ff047e15d4193855f010906d63e181e903de27fa003c0050c7e0d342428007000a18fc1a681198b460bbc19f407981ee04cc02b80210af615d41f9821a800f18fc002834d0b6e1c4c820800709fa016c2ae8639004206ec2c981e504be00d4057811925360b12003c00505821c4c820805b0aba18e42db8021036a01e40dd84a91dee08741e986f100fa097400342c18aba18e401081b5018d08565158513170d01de2898cec800b0ea42748077000a0b0410a8437098e168c1de44c799660a9e153924689272abc2898db485830ea40028077092613a42cd85a91b02336c6a782c118e5124e26a83a888db29ec2898d3e886f34642d18cd8875300141d484370b4611b47158d0d1aca135c6ef91f50ef619f465a8ca688db0ea4786846d07520b24244c50f190111b61d480050cbd10de1d4807719660ea403b8e4100ee001468c8e250a4a281c1ca875509b637aa19fc33f15490ea62cd8077075236ac200c50b1c010ea603b84010b360ea2200c40100ee166c164850f1905100600280770b36143c67643a98a1e37121b1c50f1b290cfe2898daa85df14442ee42af80364af2151c4a909a508566bc85a31c8106fe3568dfe80a3014495e8834800b) (ReplayFast.packedGroup 6 0x132473c40cd840e263407c8834816b193430c80fb020d02863a2803b10120c041f780a0802b02d4274801501a6167c00280cd01e330cc2878c0e819b043405a83ed20e208ac0b7818f01e219342ae8015000a00840ef8235015e0004085811d0612186430d80cd0db6143c5a0416f83fa043605a84e901a600542d280051e69005605a84f10029011e7a08da8802b08540b780d30b3e16940c481f1002a19744fe40158c4619043b780470a1e364c6db8b8511c6238400a40478c4619043b78ba3124224947138ddf002b0bc45e086ab008e043400a41f189ae02d20c4c21502de188c06985a5016a00840f8812f071a19043b8870102fa0bd425c83ef07ce07ec3a29089091206242b88ce883e3085406985a502de3c420cac5c30a0902ce1c48371040602ca00ac6f3027e39e419c8217056e065436880150ab6129421f416f816a08540b781fd07da41c41158bc1170105be05a80d30b3e08540fe83ed046e0bba069c0b509e2034c0028215048202d426b816f01a608540ff82450c4619043bd867d01a607c42878cef03ea0ed20f8c6230c821dbc379821501a6344c22f8cac82df034c10a862303e205bc1d142459406143c4f341ff870237920b7c1ff01a609142878db91dbe0b6c0b7424583fe08540698e291dbe0b6c58f41f1804202d40f880d3042a04bc0ff86410ee212441c6800505ea05f425c83df07de0f9c0f3822b0472151c2fb8c5d1b4107fe10a80d3000a07fc120c311186d07fe01081f1016a0fb40ff80d3042a0e8c11bc6ab1782042c11584b90c2615da0ffc12f007612e4122823683fb02d40fcc3ed03f9063e10a818e83cb183428984e083bf09040ef418f9e0e07942cf80b5031e0ea41f6800520e21d5c08b41f1816a13a40f241ef8a222a5a0f2c0d30a910756010860903373b54057418f8dbe034e16f80d282eb4bac1ee412b876e116a069c0b503ca04ac069412580420492095c5b700422d841f6818f0c263dec10d4125847e07fa08cc1750a321b52069c0b509d2079408c812b03e202d401080d302fa3c34092859b03f104ae05a84e903ca046405a81ef0582097c92387710ede1c048fb86f303aa04ac2c7819b054d0756010838d025e075417a84b907de0f9c13781e6858313c405a41ef83ca046405a802103de05f492387710e0204ac15382c10ad6172459342c1a48e1dc4380848901de15ba153cb25196603bc71d412b800a166c095816f0a1e2c72095d2470ee21c04375812b1dbe03bc5aa41ef800a02d401081ef02fa143c0b78b41179a0b1c606417d86ce0752069c1f1000a05f42cd8b311ca634a40698cc284bf001429281ef0b362fb41648bd683df00140f741e583ca085627480b483f3390476f8bba83e30014621859b189507960f28a9283df30cc2cd8c3083cb02d400281e507da07f481f822b0b96045a0f2c11903ca00147888f13022e166c519833e83cb04641d78f11088a166c6d585111515066e1cb87a10b92160480583fc82fb14ac6214119816a13a47998119016a05f409782e700420e3417a84b907de0f9c0f38eb30b7e066a0eac12f071a1cd419281bb87de0f9c0fd417d816a2bc41738f33016a00140be84f103760ef427382c9168506ee00281bb02de143c0f241bb8586491c3b88701045e0a9c2c7852482fb12240be81bb077a28cc5a841bb9dbe145456f417d97a6143c5e64125961e143c5914025824a08f4119802482570ff41178bc11dc62f62092c38d0e7e0cac09581fa804b0e3401281fb0649031e05f80c6823302d42748a9305ce02d47898005022e13c4519811912e20e5c30e84d70c821d0c54a876f0b7e04fc37983330b21046651985131ae2278208bc5ad1472143c51e40b5824a045c05a863f001204640a6c23f0042188208cc11703de049408b80b50c7e002411f80210c4216ac08b85a303f1045e08b8119016a001431f80210376075208bc021016a0b7c08c814d047e216c30a925f022e05f427a84490a7a171c069837e82fb001408c817c829b0464092846d0b36127208cc0b505be008408c814d037716dc11f81ff10b61854560414d824a0b7c2d185a9029904662d185a9016a04940028021092616dc0dd818f03f6497c08c8513147e2adc50f8a6901a6295208ccdbf03e2303a05ac119016a08542cf806a842b049405a83e483df04940f7844d0a26167c69f4119823218fc1a680b5098d046603480b5824a18fc2d485a3016a097c5d7834d0b46085205ac5a30b56049408c80b483f304941608ab882330b7c08c863f069a168c2d48125029b001461e82e7029907c65848ced01a6320a08cc125023207c42d1812503f22a2c2858a9e83f313b40928623192a0b120f8c5a3000a28fc2898c0e8233049408c41ef94f6167c53f414d8b4616a40928b251c7632cc0698436824b04940418334824b0534002863f05ba07e4092823f03e1049600281250c7e07bc0a682dd09da0ddc2ae81c9074e0d7c30484ab0b2635749228425013a46c4457919486bf0e0c0a680050c7e04940f784ed247a07241bb86230d562f04322810b045609241af438383de0534092863f000a115a0f7c14d0bae07ba11bc237015d07e6092814d000a175c26984d5101a07e422484f5089a158429e4125829a001431f82dd08ea04920f8c02103e241c2092c125029a001431583830c7e))))) (q (q (q (ReplayFast.packedGroup 6 0x27e20d5c5a903c905d603384eb020e0e9c25b817507c20a342a5854d237e00541cc81ab0fba48220d5c0e301e905d603384eb09aa041c00a83a70b0a0e640ac82c682e705d42a8842907b9019e0838067017205cc0a281a59cca030c107852f034a05646858e6b10f617fc44741a58f8a14243e0406780ce146c45580e505be041c1d38303008a12dc0d284d902aa0bd40d5852d041224d401e91e123b2104c7fb4209808a069426c88ab020e083c181815505ea14b41b341ab85be12520d2c10706b203d2033c067002a0694192860b24923c820d2c1a5047a02ac0338107041e083414282a5074e06f414383a1053a06ac104420d834a08cc11e8311002a09c40188107041a17b417a420d854605520d2c0670646182c924814e80cf08340a281a5046608f41888267047e041c3a380bf002a088c03382a31ec20e9c0df835f03910a8e26c8f20844700c41d384a10a5e0a8c19981bf837e46d2106c1a5046608f41888031020e083c1b5820d1da202ac111420d834a08fc106860500ce002432190b480cf18c4033420d896e069418c8107047e08cc11e836b05ea02bc1d3820f041a002426c833302b217b42fa89351fee476420491dc86670824286851122223c4a106c33304190dae188803102a10696072832b020e06941ac82f5874e083c0e4815905e90d9e1d38d0b02b205242d3844a81cb03940a2435f825616742254223807a0e9c10781a3199a088a0dac1b513890a8e0a8852f05450d6624a85ec86a3373c2898ac6837f06fc0a4430988860b76548850d1b490b1e4bc851313d1041e08384e90019041e1738106858b0bdc0bec2810b92093a083c17d058a00342778106858b0d9c3e7814e82fb05f40064295879220d20dfc1bf023216646bb85dc8233046470b85171be906fe1328599037d099608c8e3084c7143470f420d85a618620a7c0151e41041e2a48f210b3e0b02006c367020e09c40064107801a0e14195804b01ca05fc03e4099813243a2006c10709aa0032083c36705a6003426c8107070a0a54173800907f20034010814e820f041c26c800c823712dc0e1410786ce0b5408382e7023608fc24a82648237489413b830104c1041e3d18367001a0e14199811b06060c04083801f058a098c10642c5870a0d9c1738495065612dc8388264848b30a41944143848a3d92086cab30a1a3832071c0e3021a102420991da81c7475c7f7840d23a9025e0718308801b00340a1836b012e1cd20a1c00d06ce050c0a085e9253108a61488228801b0d9c00641fb93b2273c23e89d2821b3fc42028ff481770d44501847b13c1025e1c287df0c1612dc192400d870a0b6c086800d07f2489419580970c220ee405d861f05ce16f20f6c2c7157d02ee086800d244a18441dc861505b60b9c2bb85bc801b0b9c006405b82be43b2006c0bb05b6043402d8385096e003419280970c2207ec1dc83eb0b7902ee08684eb047e00241c282330e6204c405d87a3062212d413182d5058904d650b85a7141502ee086823f09d607b409a80bb001104d612e8008821b0b9c0f684fd0c7e0ebc09a810c84cb17b416e41a984ca06a2188c1fb06210d4623c847f13cd0d3e0a4812708fe449a039c07313b50cfe19f85810b06472219fd17f0afe461a079c0f31f9615fc7e9433587d216041a8430982f60caa079c58101e50bd625e896a85df416c83685af20dd0b162b185910eee0f7205dc38505fe18e41a582ff0c7202ea147c5b309861a9c6b7426583620bd2122cfd705323ef20f8c2650b2507be162841708223f8a0bcc1790b4e37bc706851f1c9905e66fc8e1f0a3e397a0a2cc9d00fa04c4195414383da13f209ac4eb028613ac885804103da0d840bc81b1028a04d46a5414586d607c487a8245051e05140f7424585de07be8e984bf239105e66b58d8b13b230046a8842f18ed050e0a1910b00820d84885836b03da0e140f887df0c160c8c19284b704e20c220a4c1790291050e0a181ef1bc9050e0f681431d460a3a0a1c2db22160dac1b0927703da07c40a18244866718542b18565062302141924143828604fc87190ed07ee0c420a1cbdb188e050c56d4311a5b22cba184c7e3061217042e18df5142204fc6254309a1d6101c87642f58e4e362a0a4cde51c72147c0a44179a1fe05e40a442ef8a620b2606483ac83ff3b648e7410d821a13bc55f84e90591043608681ff08ea1af2164c5111c690b1e2868e1a858b3fa420a91bc83ff13ac546404583fe01120d4c1a91b0d043669684eb02190b0e318836f0c910b062008d9f0a1236aa15cc2b90a2620f215cca1b0a1a2c0a0f3c2b90a26079a15ccc7d0a1a292a10ecbe3016e0872153c39b0d51079e2858a4e807f4b9c01f83f303cd0a2e10d885a84bf121c511424383d2085a08ec12d023a086a120cf571b5908de2db91fe846b16c43c0422392e2143c4b641138b7608ec08987951f32157c0968222842f29b40fa8aa880ef1f0c0da807683ff0fac1f984b703fd05f6048817c83db0e140f64095810e025210ac62f0c01076e0ed852283ff0d6412141fd85720f120f6c367051607b20f8c58502aa0c0c3c241df83d21fca0c7c3eb03f5062630b84ad09560704193403b807606ec09e414f85fe18e41ab825d069e053c25781c0821b29ac2888d10820f02140e0832a81f319bc85a40d3827e) (ReplayFast.packedGroup 6 0x2ac1f5827d007d00ee00a829d1d5e00ea048c9db1806077c540403b941e31240ef8aba804b009401d8239071602fc01080a08077041c00a802500060dbc01d827306360e9c1cc81bd0121038e00a8d2d17e62bd40778c668077041c001836f004a023401d80bf80060dbc00a8025014f13a4790409189d203e2039ca5b0a263222012c00306de0024001836d004a01241398073071a04bc12281ca804b0094001836f020e01cc1c680a70472038c19483a701ea182c30a8015073213541188f7708d211bc04840a7814e0094039838d00060dbc08380e309aa00541d380f5073206f405f85bd0cae150c048410d88de14ca071c12f00e502fe8f785bd0a9e0732053c23500e502968d48e0c80e70054001836d06de041c05280731b122a046708d8d180636142e18218814b16e4131810c812305e409a40679486144c60a402580060dbc0048003004a09cc1368067033a04f2033c00306de0db4012826d00ce0c7427e84a9084212e402783f480cf041c001836f06da0094139826d074e202403383290c2e0c0427e8421002a0e641298035009e12e2033c809074e012c189807d017202fc05b91bf0ba90096001836f020e19bc1b683a700160e340978091002a0e640de86570b7a0aa40e6927305a1002e083800306de3c847898a93022e139c4bd4003800600941c684ed09e6053a001c0030016019c11f885b0c2a0c9a033c06702ea107c052806709de009400584d70c7a041c1c684e902ea0f9c32781a50376062419386190466159a033c0250caa000c052817501c60e2c1c687f10016041c1d3864f014e04ec373880b04ee0a4c18a82210346019c31984eb02aa083c17a8ed106be088c666896880cf05d4012865500060294053813b01c61b9c13b864f10160c5411080670509029e11f81b7014d06ae00a839882eb000c00581752492182425c418f831e3fbc20791d4831f10542038ff082eb002c0838025074e0e3419980150116022405c839910020844666400b896e002a053cf2705d201f413b400b804a0c8400180a50c9e04c400584e909d6135431e82e9069201f413b84b50449002e012838d02ea041c00a802500060c84174838d041e04c408f903f014a0e9c327834900fa09dc00584d902aa0bd40e1835f0be6056419280a7096210f42e481b4814f453420a8fb080170e9c07a839909fa002c25d8159141e167478e40a5814a13a405340e5809e01f2052c107004a194c1618003002a0e641d380a7014a12dc071838b0ca60b0c327810701ca08fc18a8eb301ea041c25982b1050e17b2072c4d5064e0c0c0aa8099041902960538107004a194c1618003002a0e641d380a500420cca052c1070ca60b0c11b80f509aa0e2c00a838d0c9e0c5c19081310b0a0ba41a4807d014a02740728299096a06fc3be40e59316282c4f483e30089038e02782e900f9029e07280248007000c277828509d2000a021c0151676005472e8ccf1a6a3cac62b4003800613ac02180a681570fcc0c7406789aa18f2021c003004a1954083835300ce010c07a406780ce000c27680ab193a099c3a385908157041c012800306a60e2c0468067064208cc11f823d09da000426a880b004a0c8411f838d020e06aa046c0150182030c0464067804a000c1a98653020e019c055804f09aa13b45f3827909ba01f2055c01507320e9c25b84d5064e13b418181550411019e01286551e16000c1a98653020e135407180ab026204a4033807d02f60992055c75d064d019e26a801507320e2c1d3838d026204a42c280ab0532019a055c01501560c22071c003004a1954785810706a600541cc83a7011e13b4071832b0667062425c432b82620bea071c4d501c6119403382990d32055214cc54b02b1098e2d485a704c506fe1588348826b478420591dc8007041c012838d000608fc0728333074e002426c81be81cb00541c6865305863c82001c0250ca60a140728003064d03960128653050a0b0c0208107074e0a6407284b70532041c24a83a702690a660128107071a0cca142c025071a053a0a2c6c3240648d439540a78082041c00a83a7014d025e0a2809704cb0a1426e4045a33a45b414c9066804b01148848045004a0cac13243538cca0b0a012c091004902362ef808c84cb011428d8303003e0992195c12f0089032606483aa811b02341d3895b102e222c4b3896107322cca192d1df081e3fe2191ccc1199d0c669398cc4862316042bf9188857f182430383dc826b04d48ea841123b509ee6588d17072630ea0c1c0bd017e17820b8c17103060732132d2350da506ce13d81b307364a1c62d4119823209920a3cedd028d0a1e0138590808b0114276828684ef0afc13b429d802a0fc472b8d270f423122146cdcf01362b1a143c045050e13cc790425384a61762143c04506b608fc083863f09e2162c07a4223807a0e9c107852d126a0d4c8aa91a3050212c20dfc52d037d06961d381a4808b0114274817589de053a09ac40b080e475a072c1a9236d019e0338134808b039402240a787320fc48db40678b5616a4504404582ea146c083806709d6011425b80f504460f842a580a7002a4bdc1844223820e0b7c275851b09aa161402283a7002a0e640ac8134841b00544fc417580ce041c26a84eb02ea0cac192823f060603d40d5c155074e06ac1cc82098132)) (q (ReplayFast.packedGroup 6 0x20422e905082670dc4172820307120f2c036818702420b6c95e82948263035406b9146825f023c23581ae8253005462941258186126a091c03708de154208fc55d0c6207c208ec1f5022e046e26c80fc822f04e415e41098736093a083c2811cd20bf207ec0fd1a6e143c2758d4a81fb00546a940f9967e08bc56840098032002207ac21703d6090c68940dd9fce3fac2838f9e80230e9c00840bb8306084a057c3a7037a002c20e40a7882e102c7f840a3a4e61ad204ed2730f21012e84f8fb702be4352012c02509fa012c04e819d014d027631a809d015e12e4197880b0145012e01284fd0056037407a80f9009602ea07cc04909fa18d407e864881eb037427e8635004a00ac07a816d009606341ce40f589fa02bc25c804f017701f437880ba81bb13f4764849501e900960128ec909f90096135825d092a00ac07c8025096e041a012c4fd0c6a192432980dd004903e624a802b022e12dc08440f58bda03da012c4950a5a03e40c08eb9051e052407a8024822f083c24a852d01f2045c1478feb2166058c8a441178a5a083c7618f25087a045c35789350d46048a08bc1ff1fd504260f78484820f07bc07b40fd802646b207cc52d092a01cc49a91ce81a711a42f0402b805613a407e402b800a03e416d802b01a603e207ec361000a36c207cc36109f903de296804103520a3c8e940f5829211ec1a740ef87da01142b940e38cca1d82069c66d0ec2028205fc6350409029e31c80a6817703f47d6402b85ca00aa057c6350c26185c18340ab845e2c72053ceed01ee381a051c19d0441010e0518042813b00bc18282551c0d026e94c83ca812f181432b409585fa10e46354085a532004202bc0570dba04ca01dc331007501a628485da80cf18bc069403b856e092a015c02b007501460af90d0808b184c08e84b88087006c0968454805748d4157802a8077081c1c48050805b05fc0b8402b840e0334213402588fe35bc23d8db2801706cc0e483f7025500060058107059e0002001c6cb08bd0006012800105f2000a011c26700ce01f2004c0b900f90006000816f09aa0a8a000c02500060024764863500020bfc08f81291c0e008c13384eb09de125408d80688047009400180090e66194c3b0400982de029c083816f004608fc01d800102520094001819f13f204c40168233015e047c0e0821f06422af436382ff013a3c840048669012e0ae40f38069096e17441e686570056381c1ec811b017617ac2a08085031e0b2c7458d0b1eca3e8c7fe8f8d1ff63f5c2ce80948057181c07782be804705bc0128003020e1ccc04d802b00463c82015c001025213f4083816f004a000c0cf802d0002047c098809b05160274071812913f21ccc36382e900fa00ac12a825900864bac013854b0089027601d806907c60b72022c09d0572079c2e88085008a0b2c7458142810b02ac1ca828d05dd010e1748653017e1df2015c001096a04a401280030e66194c08f82ff033e041c70386070086021401580ef82e60f8497b40e3896e0002055ce5d1a5a0e54663409b804a00040b7809b084636c204dc0030e661954098811f02de067c016821b015500060128003249a194c3b08025000621d40b7819f005a08fc11e823300020f7c11582b903ce079404d87530cea0a6c0f640bf8296178a01dc03b09063932016c95b1002222c40b88ed005a246a05dc54b17ce046a055c4b70af1028616e85130d0d026e2b68c5d0aaa3942046ce9f1d9501e6215910080e702ec0fd40678de20d2a021c2d70451008e33486550046123c27b8078805712dc1ee402586ae002e00582df0049002e083800306de0094021823f002a0e6442d86150aa616dc793802b207e0e9c1b6829300ce002c3f88073011a2cec56392ad1b9e026c82c408d858e02340508a43189e31240f4853a8143028417b80bf157e05f455d40a195ba02fc510408d97ba296c191821880e700541cc8af51a4e34b45f98d35058a319a033cac10249010e083804300060dbc0d54043804a0b7c00a810700060dbc0338ccf1c9a2cec0218e5d1b9e1c1430185b51c45019e001836f002a019c60a836f0a1630b2033c0250006041c1d3808d00ce01cc0d380ab014214d407180ef03c600941c6808d09d213540978235039a202c8f7814481df0bdc31483b30bfa01fc4b787110a06118c34f8459066e04dc0ed40e3800600541b78c890a16328a039c16b0211019e001836f002a019c05580a100060dbc00a808d00e602fc55f8197144102fe0f483b30bfa1c440c9869f08b213546ed40ab81420054001836d06de26ec4c589a7032e284a050c02505be041c001836f002a2fcc6338d3506da272c04680e30e061a7c22c84d519f90236050800306de0054012808d1c6a32bc61c819705be2c82046c00306de005404640a1820e000c1b780151ebe3452048c27b055a0e1a046c50f0a12369201fd1111a0100ee7228dbb1c7e39347828e0c804b000c1b6836f020e009400a803b1cb2285c6988c531cbe332c01f83f10f421e3c33e892c807f332c62986290aba020c59c80ef0e0619e434f878f08be2db493c85971bf100ee01281f9004a0534001836f002a0d44083800306de00541cc803f06da023401d86a90f1e19f42d08090811b005467085a11a4d00fe012823f00060dbc0838f0b0aba41c40418655011a) (q (ReplayFast.packedGroup 6 0x38b208ec00106ed04561b2800109b213bc012410d821a13ac0d6410d802a276a081c1f5022d010e1c78042816715940b3404d81662f0a011c04d004502d632a80b4818f02e406340f780e203d4002c00506ca1364279810d0ec21944793836124c2038c0818115010603da08ac4d901fa01ac149811525c2316463a89ad032a0a2424541158c6a01ac090811515f62ba408e897e824335a44eb811d19b904562e1828123360594020410d81c60782002c00507fd040e764834d0196121207acbf501ea005460140f58a1e13ac5fd40ef9e5e009206cc45901f902c63188e92811302245d483fd002a2eac06c8b430162442c5b18eef1759036600a8bab09de00545d580d909e61d843258365105e042206cc015175602c406c80bf168503665d683fd01122ea400a8bab0162442c7778b6281632e940448ba9002a2eac2d0912e81130ff40448ba525c200545d586310cc62b34764910b210e02c45a14089a5c20ff400a8bab159a3b245a18089175902c65b180d9016213645c940e98b6e018204ec39b00f501e62a5809c80cf001465784ef00ce0054657406780f2019c07780bf01d103be0008b5124d603bc88584f309b2040a077c06701ea32b2033c06700f300045a880ef195e01e40778caf194e31bc76485a71959042626c802480f313cc03c910b021103be65385a918dd01e60748067194e03bc654406789b2019c03c40e9995232b42c485a101d232ba084c4d924d6040e64789b317a632c404884cb193103d62778c6f0b4232a203cc4f31365019e64784ef18de056c2db86631d922f4c09f818b19520fdc0008b5100ce1ba474d8c7f1d9216dc6558c99259e055c03c4067991e2f4c379873d00ce03d41b9809081eb14b46478bd3027e056c6588c8f1932147c0ab90f281df1674074c4ef18dd036e27784e91b6103664c7850f13220364275899681b318fc00a8996819713ac06540d782ba3e3a028c16300a1032e06580d5869a028600a80a0819f4b6c2ba40cb819e19a4065848f0aa1033e26a86690a8216dc08685f8819713ac27682e701d2082c274834c814f029c8ed840f1fe902ce5c582ab000a2f1426a8b97168e2d6408184ed132902262ac85c9011102c622f8e631e55027e1cb8ea881130a0417b8108810f198c13f40818056055a03dc2810b860df412786790bf61e3c52b407585360bac371406d81ea14e2030c0ef0699017e70a850b1b8500ee275849480732d9c4c981f51749007600e8850805b00b4207840b1f6d00b68ad84171f69003e16d800f071200b2007c37105ce0b9400784030bda119c01c814107f5003e1b882e505ce003c23380390282126a01cc0cb1cee0492007c039001e080c1b882d505ce3ebc8a3807b00d6179c229914a8073003c1b8803b1fca00ec01c808704060dc4173807b04d609c4035805f15ce15f403091af238a45fc8b481d308a20364123406181b60a7a02fc371238a179c8e4403b8072003c1b8815b034e0b5417383af08a6017c40d803b0e3e1c8424f928100c249ec0e981d100da3f8202fc05f04d60cfa02fc57f1fd900ee17382d506e200e422983d1001e056c0d383af10361c7c390849f2502017c030927b03a201b401d8f8880db01ec03585e702ee43d2030cfe923a209ac13891831d1e45aa02fc15b065a017c93d8fe923a209ac1dd918280bf0cb405881d104a2017c03d826b00d6461c2f3918280bf3e241a38fc48077133c0404039801e04bc1b8815b034e0b9417383af007243bc7f391cb03a201ec13580d903ee01ac8c086c90042179c01d91cd022a46c201cc00f025e0dc40bb8fe6801f04bc101837102b6069c17283af00da00e409880750d1e127c02f81f703a6073c007911d2362022c08a91cd099e470c0fe8081068e4602007c15b06e2080c09880750d1e127c1d781a700be003c29a81f703a61a2495392a300720b6c03081f3097614b2030c06d06e2133c040832d235e0d1c93b917f086a465a02fc371040604bc8a2815b06e2080c09880750d164c2c0d3805f187e018404f846f035e0224825409f84060dc48a5406186e2080c098914302b601d434492a300c1020638b80b280bf0dc41019146807301b4101837105b60b940c381210072035406780d7257a414a01cc20306e201b40c3812f02b6069c17280750d121a2c951930b010200e402f808b0372045409a9145013e30fc8a3409f80c2413a02fc0390102056c03a868b26161a240978203034e0b6c16a809f053e04cc09c805f026d04e68898c3f2075017e09a805f03ae117415a8291227a30fc824413384060dc48a2409f84060dc4036818702420b6c17292bc8073056c03a868f093e0dc40d383af03ee0dd40e790bf02b601d4347849f034e0ebc1ba80810d164c2c34492a304060dc40368187025e0b9404581b9022a43bc01c903900c240da01cc039013e111c878408182b601d4347849f0d164c2c34492a306e201b41018187025e069c1d781410a5e11bc04081d9037204cc1ba81d3206a43e461f90fa826704d409981dd21a604de86a8c3f206104ce8a8914f00c30f44030408186e20504101852f08de113c0ad80750d1e127c345930b0d121a5c951806d030e017c09781a7075e07dc09981b9026a02048a8914f22a6413422e83d11036111c2e68432826b457c82a8039186a4582040c05f0576) (ReplayFast.packedGroup 6 0x2fc7098027072a0bcc70c855902f90186275805280bf3b24029405da20e2c5a029c01500a6036c02e8e0d000a0b7c2d38e1e80a7017c0298db080bf369402e8e0d07c600045cf8b1b045e328c17986771c35017602e85bb0052246c02f80611c3d017e02e808300be36c4274806b8b42001202ec0291636017470f8ca30286386c0008b9f05e601ec04e8391072a30b4684835d028236c202ec0cb1b61014e274800480a330940058c2a805302842758028805b169c2778004805317bc0c840279936002c65040239ba6002c6ec40198b3204ba002c053005a009c01483610782014402e806b075e006401480270c6a0d942798005004621b408a4019804e01f4014822b1e160d9400c406b804e0cb4014807104560d9407b856900d60066279876104ba192c1a48019022901c677186eb0e1e009c0148365075e02b431a84f3000a0434011924101a20452013c02900d6442c1e081e100520f54044802714ee00045c18783014d009e1ea808900022e0c035807d012a1bac0138e851d6201c204ac3970ded009e1ea808900022e0c04a81e30dd61c047608afb071e009c970409581120f541cb83b30e221a7c0008b83258a00a409d84f3026e03f2044c3d5012e04340fa807f0a3a031407e406b80ba0146028816702850146044809f015200a4028800b00d60a9c3c4878f0d3e19f4496809480a302a40288071026a000416f8ac8818b136401440a980a200a4044809f0152002c03884f3021a046c2aa839b05e2189422c84cb027e1bd434283410dd61c04166878f0a423a1473e8709094e32f411682b50b920442054c089013e0e6c03582a70f121a7c01484d901fa1164053c4f30219027e028802906aa022423b82df00d61714196857d079e0e3c03e80291362010416d81c91e790226028809f00d60b7c054802880a302240358051013f166407b408980a200a40008ec9167e02241798bca811300a4764800105ce2f8414b800b00e203e459f830d0dd247dc26c84eb01fa2fec14192b880a302240288071026a00041968625005213cc1738b5b1d820bc437491f70de6136407e924b09d60ce466b85810a090226028807100020a5c014839709e6043404f87a10d7e1e1c3c481f50dd61a7c760808909be03645a6409f8002014403883970c4a16041d8870f0e221bac34f8ec116da2d32028c6250052002c03585c5013e00a4005806b014e1a143c782a700a23162053c029012a014404b810d02360bc419681c91cf1025e2798028812b00a4000807d16b6199c4298165169a136404b80fd07121164062825e80fb014c000836900a2025405386550c9a01f403880291e9601ac07b8eef09d61392053c6550c9a01f403886511db62bfc6c380a7032e31ea062c4f90219029e07b807d80fa029c57f80c5180a3b04374931500a2338c6c38f2b18f5031632880c4814f01440538cd1014e01f457b822f1a82089c63440c58ec200a2053c0a70a1e1944014876100fa00a41a1822f0b9e3bfc5e540a78a1e014401484eb19ad01f602984e500a6078402980a700fa34ec32a80290c9a260403584d901fa0654279878f021a19f40fa92c1079d01f6053856900a6143c4618655005219344c0806b0616136407e84f3021a01f45fd8365004901f609f807c814f014404ac053078101f6842926d2589014e275802880a30144173806b0052442c1b981b10082214c31980f509e603f4028810d02ae1c92028c361005100b60008368805300541ff4027872a0252005c00b0cc6032c2db84d902d63d842fa80c48017136427782e71d9230bc27980530b6e3b240cc800b1e4e0b5c13082e905ce0b7c06581b700fa00b401380a702ae00f40678119066a0cec137857b096e00a40288f28819f401c882816122b900b617480cb0b6e06dc03e8ec90016033c137857b096e055c016810d01fa03d4147813f2209033e76482e90196198c0db807d0c92181c77584b702ae3b44016810c80a70b9c174819909e6014a053d1df23ba0c4408c40538cc6032c2db9273092e17c2005c5b71e4e0b5c764819904c20b9c06580a7001615ec4cc83a4801716dc33180a703320b9c065826f0c92181c775800b09f6106c93985f0801709c42db8f2705ae3b240cc826105ce0b7c31f80cb0ad2179402983a70015029e05382e71d920e9a053c4ef05be16dc79380cf04ea0b5c764819904c20ba4173863f019615a42f281b7257a002e00580a6805b051c0168934805303cc08c8f7d1fa23ee40148f94814f05b40538027064a0c4408c817082db0a3c0b640cf8cc61924303885b04e23bac2db80cf1d920ba417382df0c7e15a42f284f3096e4af40b7803d02ae3b420b8c40f1fed05be7f082b320bd05b683582a11fed05ae061853081af13ac06b40df81ae13ac09e40d786c6378203ac07525c1014e02980df0e8215ea016c04b005a105c20580d71ef1059e2858d46804718440118efa82cb2dfc1cd8b4c82bf3b440c389f8829f3e0c92d4037806e16420a6c27f0ca23c2a0a5caed21462c5a0a4cdff0a1e36720a1c143002a388a0a2c49521e1050e2758da71c1104f600a805e826704cc5c1413b89aa1364046c0151b61012e046804a8047008c1694139817a4c0a09bc13f021904d62cc859d00d504ce17e92e0826300045c1412f8b4a017a092d0cf1f66057c84c41218df6)))) (q (q (ReplayFast.packedGroup 6 0x140188021101602dc74a8001009a0054058812905e20f7c06b40398066007e08e801e806704bc018c0a1000a00c412e80968063001401c841b0062013c00282e70066008400d825b019500ce096801b09aa136c051811d02a20312018c0210836001404b825b04ba00cc31b80af00620b9c065c1ab074e032c06a84ed01190356106827902aa04740ac40cb811a12340b44033800a025c12e841b00020084057801107ae1632008c469087600cc00883d301d60b6c8f784d0815f038c1fa4097800a00e62f98590800b106c002802f012e035408b4005883604d433184d9001603c404b847307be0004279827905ce00e4057800513de28344e1809593fa14747554005800a2d945da8b83172a0e5c79d80f3027e08543c440058c5a0bc400280531bbe37c41cb81f505c6160435f400581e600146908e2b077e32ea002c13f019634341cb92c5012a085437c86eb0e22174c09983b302c60012065c13f05e20cb422584cc815f037c7208e25175e281c68c851d05e204fc4a8403980c2037c19680af007234a45088e3101570efc66140398072343c5c189ff0f0604fc552839f08c202aa01cc51d007201dc29f874b0e921bac8fb84c1138a032c73e8a6880731474196846102564ae43c3878d0dd619c429f803905e215147608988822f0fb424a40f1826e3b24173809701e213cc0a284d90016050c5f58c43183a268c0fa811717a9050e0a180f0828b002c618814388360182078c09701e2025c2778ec9092904de04b84ef092904d604b812f8836125204bc41b012d032e0008b66812f13ac04b40b3934601844d24097827a00bc03580cb014a025a017c13d00c2005200fc4eb09aa12dc2a584ed041a09e4768812f027a00bc00d801f02aa18e4059402f89d6008426a84ed0a9612dc13c820d1da20b4c097813d005e001c25983f500ba0f5c0aa821d068a410a003c00702ad04be26a84ed0a9612dc13c84eb041a3b443cc806b00c2005406583f3014e000424080f3015a42ba059c4d509da152c25b827909d6083476882d3096600bc059801b02a502ce0108035020218642ae8922805f00bc0598154800b10640024127880a0012091c40b0009046e204800482331034002411188260012086c41700090426207800481fb104400240f9880e001207bc415000903d623f800481e70fdc00240e98b4e0012071c00b01d1036e0618122816b006c05a40d9800a169c00a40d78cee017a001c62f0005034623c8004814b142c0114015802a0292014c015005100b600a802c818b00540af40b1802a482a056c015030902a600a83f0814f00546fc409f802a366204ec01519e1025e00a8dca81130054561407f802a2ce203ec0151b9d01ee00a8c8880e300546654067802a2f1a032c015158d01862ce800480bf00546e4405d805e138a029c05319ca13ac2878cf680a7005467e40478c5e0dea021cad5183900a66678bc71c9a2cec0148e5c805b2e640878a9880530bf437781a1045e0a6a013c6350c91008e0118061004e33a2011c05309b200a4021815b00e201840ab802d000a008c6118dd1027e011c23d82e71c09011e030805300e20dcc17381448047050c030852d005a01c4002805308f2011c011851d06e60b9c24a91ce804701c402980050046442c2d080d6808f014c023910b05ce035c2cc8dd8808f01c400280530286018429680290a3a1674023910b184d011e014804302b6014c0ab8d828087014c2798046805b014c275802c807f17b4002402d80a613642798029181231f46cd89df1b1e10bc0a1402980a60d84013805306ca18d49248d0700523414038806a8053009c0298029017e340a014c02700a600a40718d008053014c2b48001005214d42798050804f0004013805309d62e02013c02709e6014a013c027007e00b4023804303ea050c02982f10c520e5c1718545049213640588dd2804f00fc01391f9008500fe023804303ea00fc0a1822f00f63d5c2b4830b0052014c1d780430a6a01463b0836509de192c0328108805b00fc0238051008607d40a1822f040200b403d8ca100a63b245e8402d80a200b40294051808e010c0fa814300a6014417883970fe6151438684d923ee037c354802280a3009c0298051184e13bc035404380a6010c013805d09d6308a02ec1430086014c0308dff001638147778e028087018401f822f02863bfc61185cf00cd00fe09d8061075e00a402f838f1ede01740298043007d01ee17883970dd900fe01f8f4d007e011c0fa81430a3a01fc8fc403f80c2011c1d78dd100f6308c01f82f11cf21a7c927407b80ba01841d7802900be0e3c7b7805300870d94277811505a6010c17d405f80c2050c1d78b170296017c588811715c5017e26c805280bb01840238569004e050c029805d15ae2c5c17883970a8a017a02ec0470ad2009c029800b028616ec03d82f1072e04ec2778157000a125402e85451e990176014813b00a601746e88127027e3b14878864723f901ee013824080bf1364588404793be014c28784eb13ed009e0308053008e009c7648e0a804f011c013805300163d1402ece0505be2c5a023c027029201740388005024e1794201849502861794029808306ca01048e885a10b863842013c061004e011c02f800500e313bc029405f80a6168405f82c0804f017c705814300a6) (ReplayFast.packedGroup 6 0x283203cc0f3027e43b201ac04d006a01240228a10806b00d4024804f189601e409d80de80f302ac001407181ea01c201ac04f006901c624a8012806b00ac01a4049809a01240278071092a021400980d101ea01e460982f100ba0e5c09d80830a8a365a02dc0ed00b502160008495029e004a024c045009e01340018049010a03a46184085809e01c4041804f009a04ec011852d1b2204fc01890f2809304ec0278071186e280c6f28049027e4a648744083808a013424a80730025020600181210b8a161a024c049072e30da03fd1b901ca3f9203ed1c72392196c8d7407ba4c6005a03cc00f000500c628b851f0005001e0188006804f009c003400b8016001a03bc14d000d003600680a280eb003403c4071810e001a037c00d017501b613f800680d300340484067a492001a032c00d1105018e31a800680bf18cc0034053801a014a02ec00d19dd016e00682ec80b300344e14057801a271202ac00d1a3101463248006809300346894035801a345a017cdf10a32377a00dc00d0631005e00682128027001c279800709d604ec0118013006a00ba009c04d007e001c2778013002e006c85884b7237a03e48e24017800e1364003800d02b61e6400b8013228e3cb427584ef001201240ab8115038a3b2405f806d00d601da00bc13b002d004e00384eb001a056c009400f81ea49d2001c00d000e345c0078663001638ac0308e310c621d8400090871c6e30ec5c18a050aae0bc409d8de925c2000c2518022808b13cc003400f8002003c71580e91c71003e5498b83126e003c0228051164615dc71b822b00e9014649b8112801f38e4035800f1c61013e2758006809b13bc003404b86ca001a00ecec9000d0046312862701bd003600383730019003e003800b00210036025800710a6182427784f305ca00344d784b8801b001c006836125310036003804d05b6214c303860922160dcc1b0800f09de003427986670796195425c8573003a015c13b404d800e003c27984eb1d45003e0038373000e199c1c483610136001c007804d0cce192430484b909de00ee0bd804e801f0e2400782a5000e13bc01d404f800e13bc01f400f800e013427784f30c1e12e4172800e809b001c1b9804b800e13ac27784f305ca03941738495009600e600f803880973f94002801e808f001c0088810807b27fc508851d01bd00d601a89f5140900d628f8034807304348e2403781f203dc7f240358a3227b2019c00709de002c24a402d81e6147c0674007800e00b40114007800e00cc052809c8067008c01a813b0a1600cc04f4035814a01ea019c4310a3e008a003c007011900be29691ce8057142401140298232016c857402181ba04648e3911b0a0e470a00fc10902463fa200cc12702223f92003c4ed000d003e4d782d2800f13ac003801f05aa02840a0800f0759001e26a8033003e006417282db05ce0004275820d000e19b427485510932036c79c802b01020b2404d8ed102b20fa46858655096e196c4088028803f006413483c3078e19b40d780db0b210066275813d09d201ac17382db00fe0004026813d000e01c402f80a90ab2041a00ac015215a42bc08481231ee642c407380e4802b03e4857400f801e39dc0d785290055001e003810b0042081c1c481c7131a0b8403784b9018e1d02003c10b09d6001c27480a109d613544c68207071213b402481c70f320312003c03309aa0dc41ae8157006a13ac0858371041a13a400084d5000e12e43048613004600bc056801f006e09cc13685770b26006400a402f897219b42a886090c2613ac4c682db25fa038424c84690b1a15dc017402d8a1601f2003c03509d619b40038550803f00b428f801e806f033c01b8f9502ba3ee201bc10b0236058c092403586e2135401a835d02ad00d6085837109d608342a084e9006a00dc0258039024a04440938fb48073058c0ae8f8d024e3e3a01bc4e9021600d425c861306e213ac000827300922634056857701b100d6085837109d613a401a8049131a028201ac10b06e213ac1068021131a00d41d0815d06f100d602a866d166e47ea019c207004313ac050401f80ce043c032401ba1e205748a34011817e006c01084b30aba18c41f583f307da0014279910b041e3a4c12b80350022186407d8101003e194478583a7023e099c7688073007a46ca00fc6311d2609a413f40118c9a004200dc0830c620fac1f980210e9a3a4c76a81d5006a12dc00d810521121954329818a8037157431882b1016a0046325818a800b001c27580050016045a002c00709d6007c279800506c20cf40284005803e006c01980050042004405b82d901fe0172008c007003e006c00286310b1a000400880928067001400386310042066a018c4f304f1007e011800709d601a200dc00707de0014275802309e6006c88580a300d248d41ed4007800a00c4019800707de0fcc02c805509aa005400080e9014e0134276820d003e092412e812900720bc44c680470112018c37a401f804200da003c01f000a3b9c0768031003e0fb40278005010647bc2ae83eb0066008424c84690b223a2412b803509da001c13c8097010a08340d5811d0531025e01991ef0192021606680a0809f10ec042401f802a007c02780e8803f007c027c4e90065007e0028021101602dc74a804f006613b416d801e809f)) (q (ReplayFast.packedGroup 5 0x13c006400b85be002a006c02b13d9002e022804f001604ec00689a11836010c0fa8201179d00360278045001604ec1cb800f13de377c004924109821c3c0068c90801f0e5c022813b001e1e1c00486eb1d82260a007c04f008a003c2ab82f10c521304280844109fe008a007c13b183e27c46f18397001211c4011400d8e02149c281802280130bc43c387890f1e1bac34f867d061e243496240078096013c006800704ba019400680630b29001e09d8045009a003400e8495001e004c0038569001a000429680250046022c04780090041003e006864b004d001e00a800b000e0134038804d002a002c0078011000e005c0268015001600cc00980d100ba040c3704017802a002c0414007809a0054005804101024724084812301f23fb400980072381004600a800b01be00446f2804d00d50046008800b009a003a008c0df00a6002c008804d002e07d400c8df70b9225bc649401981ea171400980750272034c8a54017809a037c005806b13e50056026801513de1f2450689fd0a3a0034000852d01dd00560068063002a019c0074015802a0034000852d0046005c0128f2f006200ba00bc0b90182030c00488fb123e005c016401581be389402a8e41140e040c659400d827601140ab804d001a005403686510016013c0234015808a003400d823b0016013c00a8029003204e402d4019803e004c00c803900fd00a600a800d003608ec00580bd00b600fa00ac0150976013c00d800d00163274073818324c63d84009800f010a01f200dc00d00ee013400d8f270af609dc0228029065d006e022804d001a01dc32880510c0e15dc027800b092a004c0078073096e4a6400d808500bd0056006800b009e00540368651008d005609d80df009a00ac00a402984c202f40724015801a002c027806b1bc90036022800d027600d4027801513de268c04a8058802b0114006804d027600d4024804f0166018402b803d1d550036022804d006a0124027801500f6003401d801b802604ec0268045003600a401b806f00f210b407e8bc880f33ae404c865b1fd900de026804500ce182417484b907be039400f807e801b0114027804d00190056022804d006e01e4126827900be005407c9140802b0114026803700f2093402f8279002a03e48754015808a00dc03c824d009a057400a405fa1da017c8a14079809a004c04280fd00f10216026812280f343b48dc9143096e017e0ae90ae806f013476884b7006e0c7a01ac04d006a021402f807900c2310a02fc04f009a017c09d8086801f000c24a800f0025021e00180711bf5017e026803500ce017c0308df0810b013401a804500c2) (q (ReplayFast.packedGroup 2 0x40278004800304ec000800300a6013c6f4800b1705001609d800300a637a460d917300022e0c6f2800d0012295c6f14003809a000c027929902760014011852d0062476407c91dc8007013c098804f001e49ac94c804d0006008c31384a3006214dc8f08661024613143c4400f827614b2006c0450276) (ReplayFast.packedGroup 0 0x70056000402780688003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34271 : (runProg 6 (evenMask 217) (s34271,get4 s34271 0) p34271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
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
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h79 h84 h88 h93 h99 h102 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s34271 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4116,Z6860,(R u1 Z4 1)⟩,⟨Z795,(R Z4885 u117 117),Z795,Z795⟩,⟨Z1791,Z5451,Z1791,Z1791⟩,⟨(R u57 Z2947 57),(R Z5818 u109 109),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4404 u93 93),Z7050,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,Z5000,Z1032,Z1032⟩,⟨Z2048,(R (R Z5536 u93 93) u102 102),Z2048,Z2048⟩,⟨Z3335,Z6032,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z427 65),Z4610,(R Z7272 u99 99),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z5259 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2297 46),(R Z5625 u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3591,Z6380,Z3591,Z3591⟩⟩,⟨⟨(R u108 Z588 108),(R Z4773 u102 102),(R Z7591 u28 28),(R u108 Z588 108)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5365 u102 102) u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u52 Z2620 52),(R Z5701 u127 127),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3875,Z6749,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4264,Z6892,(R u65 Z24 65)⟩,⟨(R u65 Z847 65),Z4935,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1862 108),(R Z5480 u127 127),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z3021 57),(R (R Z5836 u109 109) u127 127),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z270,Z4444,Z7079,Z270⟩,⟨(R u88 Z1105 88),(R Z5034 u109 109),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2083,(R (R Z5563 u93 93) u109 109),Z2083,Z2083⟩,⟨Z3385,Z6116,Z3385,Z3385⟩⟩,⟨⟨Z477,Z4649,(R Z7363 u99 99),Z477⟩,⟨Z1331,Z5296,Z1331,Z1331⟩,⟨Z2420,(R Z5642 u127 127),Z2420,Z2420⟩,⟨Z3649,Z6476,Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4804,Z7654,(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1574,(R (R Z5396 u109 109) u127 127),Z1574,Z1574⟩,⟨(R u52 Z2672 52),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3982,Z6770,Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4316 u93 93),Z6923,(R u1 Z40 1)⟩,⟨(R u84 Z906 84),Z4963,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5496,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z5856 u127 127),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4486,Z7179,(R u71 Z325 71)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R Z5053 u117 117) u127 127),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2208,(R Z5579 u93 93),Z2208,Z2208⟩,⟨Z3443,(R Z6208 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z509,Z4686,(R Z7445 u28 28),Z509⟩,⟨Z1374,(R Z5316 u102 102),Z1374,Z1374⟩,⟨(R u108 Z2485 108),(R (R Z5659 u102 102) u117 117),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3722,Z6620,Z3722,Z3722⟩⟩,⟨⟨Z692,Z4829,(R Z7747 u28 28),Z692⟩,⟨Z1644,(R (R Z5414 u117 117) u127 127),Z1644,Z1644⟩,⟨Z2826,(R Z5744 u102 102),Z2826,Z2826⟩,⟨(R Z4020 u109 109),Z6803,(R Z4020 u109 109),(R Z4020 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4362,(R Z6993 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R Z4980 u102 102),Z969,Z969⟩,⟨(R u7 Z1996 7),(R Z5515 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3234 u61 61) u64 64),Z5956,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4529 u102 102),Z7224,(R u71 Z364 71)⟩,⟨(R u88 Z1223 88),(R (R Z5224 u93 93) u102 102),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u108 Z2275 108),Z5596,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3527,Z6292,Z3527,Z3527⟩⟩,⟨⟨Z551,Z4724,Z7482,Z551⟩,⟨Z1427,(R Z5344 u109 109),Z1427,Z1427⟩,⟨(R u121 Z2542 121),(R Z5685 u109 109),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3829,Z6719,Z3829,Z3829⟩⟩,⟨⟨(R u7 Z725 7),(R Z4852 u102 102),Z7788,(R u7 Z725 7)⟩,⟨Z1713,Z5431,Z1713,Z1713⟩,⟨(R Z2876 u127 127),Z5797,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4062,(R Z6839 u28 28),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4200 u93 93),(R Z6868 u99 99),(R u1 Z12 1)⟩,⟨Z803,Z4891,Z803,Z803⟩,⟨Z1822,(R (R Z5456 u102 102) u109 109),Z1822,Z1822⟩,⟨(R u121 Z2956 121),(R (R Z5822 u109 109) u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4414 u93 93),(R Z7058 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,(R Z5006 u102 102),Z1046,Z1046⟩,⟨Z2061,(R (R Z5540 u93 93) u102 102),Z2061,Z2061⟩,⟨Z3351,Z6048,Z3351,Z3351⟩⟩,⟨⟨Z436,(R Z4618 u127 127),Z7293,Z436⟩,⟨(R Z1282 u93 93),(R Z5263 u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5630 u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3609,(R Z6412 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z599,Z4779,(R Z7598 u99 99),Z599⟩,⟨(R u126 Z1542 126),(R (R Z5369 u102 102) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2652,Z5705,Z2652,Z2652⟩,⟨Z3883,(R Z6754 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4280,Z6896,(R u65 Z28 65)⟩,⟨Z859,Z4945,Z859,Z859⟩,⟨Z1876,(R (R Z5484 u109 109) u117 117),Z1876,Z1876⟩,⟨(R u57 Z3031 57),Z5840,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4454 u117 117),(R Z7111 u99 99),(R Z296 u102 102)⟩,⟨(R u88 Z1118 88),Z5039,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5567 u93 93),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3412,(R Z6144 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u106 Z482 106),Z4654,(R Z7382 u99 99),(R u106 Z482 106)⟩,⟨(R Z1339 u122 122),Z5300,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2432,(R Z5646 u127 127),Z2432,Z2432⟩,⟨Z3661,(R (R Z6544 u28 28) u99 99),Z3661,Z3661⟩⟩,⟨⟨Z653,(R Z4812 u127 127),(R Z7668 u99 99),Z653⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5400,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u52 Z2680 52),(R Z5732 u102 102),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3990,Z6776,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4328 u102 102),Z6934,(R u65 Z62 65)⟩,⟨Z917,(R Z4967 u93 93),Z917,Z917⟩,⟨Z1931,Z5501,Z1931,Z1931⟩,⟨(R (R Z3119 u116 116) u122 122),Z5860,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z4494,Z7190,(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),Z5196,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2213 u44 44),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3471,Z6232,Z3471,Z3471⟩⟩,⟨⟨Z519,Z4698,(R Z7450 u28 28),Z519⟩,⟨Z1388,Z5325,Z1388,Z1388⟩,⟨(R u108 Z2497 108),(R Z5672 u109 109),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3758,(R Z6644 u99 99),Z3758,Z3758⟩⟩,⟨⟨(R Z702 u110 110),Z4835,(R (R Z7753 u28 28) u99 99),(R Z702 u110 110)⟩,⟨(R u88 Z1652 88),(R Z5418 u93 93),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2836,(R (R Z5748 u102 102) u117 117),Z2836,Z2836⟩,⟨Z4028,Z6810,Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4372 u93 93),Z7003,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4986,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u71 Z2013 71),(R (R Z5521 u93 93) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3304 126),Z5972,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4544 u102 102),(R Z7248 u28 28),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5235,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5601 u102 102),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3563,(R Z6312 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4737 u93 93),(R (R Z7524 u28 28) u99 99),(R (R Z571 u28 28) u44 44)⟩,⟨Z1432,(R Z5348 u117 117),Z1432,Z1432⟩,⟨Z2560,(R Z5689 u117 117),Z2560,Z2560⟩,⟨Z3837,Z6728,Z3837,Z3837⟩⟩,⟨⟨Z770,(R Z4857 u102 102),(R Z7822 u99 99),Z770⟩,⟨Z1741,Z5436,Z1741,Z1741⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),(R Z5801 u127 127),(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩,⟨Z4072,(R Z6843 u28 28),Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4228,Z6882,(R u1 Z16 1)⟩,⟨(R Z808 u79 79),(R Z4897 u127 127),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u52 Z1830 52),(R (R Z5460 u102 102) u117 117),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u121 Z2960 121),(R (R Z5828 u109 109) u117 117),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z247,Z4422,Z7069,Z247⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5010 u102 102),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2074,(R Z5553 u93 93),Z2074,Z2074⟩,⟨Z3357,Z6068,Z3357,Z3357⟩⟩,⟨⟨Z461,(R Z4628 u109 109),(R Z7300 u99 99),Z461⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5277 u109 109),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5634 u117 117),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3616,Z6428,Z3616,Z3616⟩⟩,⟨⟨Z606,Z4792,(R Z7615 u99 99),Z606⟩,⟨Z1553,(R Z5382 u109 109),Z1553,Z1553⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z5718 u102 102),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3915,Z6758,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4294,Z6902,(R u65 Z32 65)⟩,⟨(R Z885 u20 20),(R Z4951 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1893,Z5488,Z1893,Z1893⟩,⟨(R u121 Z3046 121),(R Z5846 u127 127),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4464,(R Z7132 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z5044,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),(R (R Z5571 u93 93) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3424,Z6168,Z3424,Z3424⟩⟩,⟨⟨(R u106 Z486 106),Z4666,(R Z7413 u28 28),(R u106 Z486 106)⟩,⟨Z1358,(R Z5306 u127 127),Z1358,Z1358⟩,⟨(R (R Z2452 u79 79) u127 127),Z5650,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3668,(R Z6568 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z663,(R (R Z4818 u93 93) u109 109),(R Z7735 u28 28),Z663⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5404 u117 117),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5736 u102 102),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3998,Z6784,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4342,Z6940,(R u65 Z66 65)⟩,⟨(R Z942 u20 20),(R Z4972 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1981 7),(R (R Z5505 u117 117) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3201 126),(R Z5864 u117 117),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4506,(R Z7195 u99 99),(R u7 Z336 7)⟩,⟨(R u88 (R u84 Z1209 84) 88),Z5210,(R u88 (R u84 Z1209 84) 88),(R u88 (R u84 Z1209 84) 88)⟩,⟨(R u108 Z2225 108),(R Z5587 u102 102),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3500,Z6248,Z3500,Z3500⟩⟩,⟨⟨(R Z540 u79 79),(R Z4706 u127 127),Z7455,(R Z540 u79 79)⟩,⟨Z1392,(R Z5333 u93 93),Z1392,Z1392⟩,⟨(R Z2504 u110 110),Z5677,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3776,Z6672,Z3776,Z3776⟩⟩,⟨⟨(R u7 Z710 7),(R Z4841 u109 109),(R Z7762 u28 28),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R (R Z5423 u93 93) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2842,(R Z5789 u109 109),Z2842,Z2842⟩,⟨Z4038,Z6815,Z4038,Z4038⟩⟩⟩,⟨⟨⟨Z163,(R Z4386 u93 93),(R Z7017 u99 99),Z163⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z4991 u102 102),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R Z2024 u99 99),(R Z5526 u93 93),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3318,(R Z5992 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z389 1),(R Z4590 u109 109),(R Z7252 u28 28),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),Z5242,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5606 u102 102),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3570,Z6332,Z3570,Z3570⟩⟩,⟨⟨Z577,Z4744,Z7533,Z577⟩,⟨(R u84 Z1437 84),(R Z5355 u109 109),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2596,Z5693,Z2596,Z2596⟩,⟨Z3859,Z6736,Z3859,Z3859⟩⟩,⟨⟨Z775,(R Z4872 u117 117),Z775,Z775⟩,⟨Z1754,Z5440,Z1754,Z1754⟩,⟨(R u88 Z2913 88),(R Z5806 u127 127),(R u88 Z2913 88),(R u88 Z2913 88)⟩,⟨Z4088,(R Z6849 u99 99),Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4252 u127 127),Z6887,(R u65 Z20 65)⟩,⟨(R u1 Z817 1),Z4925,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1840 u44 44),(R Z5473 u109 109),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z5832 u109 109) u117 117),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z265,Z4434,Z7074,Z265⟩,⟨Z1082,Z5027,Z1082,Z1082⟩,⟨(R Z2079 u102 102),(R (R Z5559 u93 93) u109 109),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3375,Z6092,Z3375,Z3375⟩⟩,⟨⟨(R u106 Z470 106),(R Z4640 u109 109),(R Z7353 u28 28),(R u106 Z470 106)⟩,⟨Z1322,(R Z5287 u109 109),Z1322,Z1322⟩,⟨Z2404,Z5638,Z2404,Z2404⟩,⟨Z3642,(R Z6456 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z620,(R Z4798 u127 127),(R Z7649 u28 28),Z620⟩,⟨Z1563,Z5388,Z1563,Z1563⟩,⟨(R u52 Z2667 52),(R Z5723 u102 102),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3947,Z6764,Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4306,Z6916,(R u1 Z36 1)⟩,⟨(R u84 Z901 84),(R Z4955 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1918 u102 102) u109 109) u117 117),Z5492,(R (R (R Z1918 u102 102) u109 109) u117 117),(R (R (R Z1918 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z3059 121),(R Z5851 u127 127),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4472 u102 102),(R Z7155 u99 99),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z5048,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5575 u93 93),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3430,Z6184,Z3430,Z3430⟩⟩,⟨⟨Z497,Z4674,Z7420,Z497⟩,⟨(R Z1365 u28 28),Z5310,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2458 46),(R (R Z5655 u102 102) u109 109),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3691,Z6584,Z3691,Z3691⟩⟩,⟨⟨Z683,(R Z4823 u93 93),(R (R Z7741 u28 28) u99 99),Z683⟩,⟨(R u88 Z1637 88),Z5409,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u126 Z2813 126),(R Z5740 u102 102),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4006 u102 102),Z6790,(R Z4006 u102 102),(R Z4006 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4352,Z6973,(R u65 Z70 65)⟩,⟨(R u84 Z948 84),(R Z4976 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1990 7),(R Z5509 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3230,(R Z5869 u117 117),Z3230,Z3230⟩⟩,⟨⟨(R u7 Z343 7),(R Z4518 u102 102),(R Z7217 u28 28),(R u7 Z343 7)⟩,⟨(R u88 Z1217 88),(R Z5218 u117 117),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5592,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3506,(R Z6268 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R Z545 u79 79),(R Z4714 u117 117),Z7465,(R Z545 u79 79)⟩,⟨Z1423,(R Z5337 u93 93),Z1423,Z1423⟩,⟨(R u57 Z2518 57),(R Z5681 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3803,Z6713,Z3803,Z3803⟩⟩,⟨⟨(R u7 Z719 7),Z4846,Z7773,(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R (R Z5427 u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z5793 u109 109),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4046 u127 127),(R Z6822 u99 99),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4394 u93 93),(R Z7043 u28 28),(R u84 Z183 84)⟩,⟨Z1023,Z4996,Z1023,Z1023⟩,⟨Z2041,(R Z5530 u93 93),Z2041,Z2041⟩,⟨Z3325,Z6008,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z418 65),Z4598,Z7259,(R u65 Z418 65)⟩,⟨(R u57 Z1250 57),(R Z5250 u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2287 108),Z5619,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3577,Z6356,Z3577,Z3577⟩⟩,⟨⟨(R u108 Z582 108),Z4749,Z7572,(R u108 Z582 108)⟩,⟨Z1458,(R Z5359 u117 117),Z1458,Z1458⟩,⟨(R Z2611 u122 122),(R Z5697 u127 127),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3863,(R Z6741 u99 99),Z3863,Z3863⟩⟩,⟨⟨Z780,(R Z4881 u109 109),Z780,Z780⟩,⟨Z1779,(R Z5446 u109 109),Z1779,Z1779⟩,⟨(R Z2925 u116 116),Z5814,(R Z2925 u116 116),(R Z2925 u116 116)⟩,⟨Z4098,Z6855,Z4098,Z4098⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4120 u127 127),(R Z6863 u99 99),(R u1 Z5 1)⟩,⟨Z796,Z4886,Z796,Z796⟩,⟨Z1818,Z5452,Z1818,Z1818⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5819 u109 109) u117 117),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4406 u93 93) u117 117),Z7053,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1038,(R Z5001 u127 127),Z1038,Z1038⟩,⟨Z2052,(R (R Z5537 u93 93) u102 102),Z2052,Z2052⟩,⟨Z3337,Z6036,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z428 65),Z4612,(R Z7273 u99 99),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R (R Z5260 u102 102) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2299 46),(R Z5626 u109 109),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3593,Z6392,Z3593,Z3593⟩⟩,⟨⟨(R u108 Z590 108),Z4775,(R Z7592 u28 28),(R u108 Z590 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5366 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u52 Z2623 52),(R Z5702 u117 117),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3880,Z6750,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4266,Z6893,(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z4940,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5481 u109 109),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u57 Z3022 57),(R (R Z5837 u109 109) u127 127),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z290,Z4448,(R Z7100 u99 99),Z290⟩,⟨Z1108,Z5036,Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R (R Z5564 u93 93) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3386,Z6120,Z3386,Z3386⟩⟩,⟨⟨Z478,Z4650,Z7367,Z478⟩,⟨(R Z1336 u122 122),(R Z5297 u127 127),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2423,(R Z5643 u117 117),Z2423,Z2423⟩,⟨Z3651,Z6484,Z3651,Z3651⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4807,Z7657,(R (R Z650 u93 93) u109 109)⟩,⟨Z1584,Z5397,Z1584,Z1584⟩,⟨(R u52 Z2674 52),(R (R Z5729 u102 102) u109 109),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3984,Z6771,Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4320,(R Z6925 u99 99),(R u1 Z41 1)⟩,⟨Z908,Z4964,Z908,Z908⟩,⟨Z1925,(R Z5498 u127 127),Z1925,Z1925⟩,⟨(R u108 Z3103 108),(R Z5857 u117 117),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u71 Z326 71),Z4488,Z7185,(R u71 Z326 71)⟩,⟨(R u88 (R u71 Z1165 71) 88),Z5054,(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2209,(R (R Z5580 u93 93) u127 127),Z2209,Z2209⟩,⟨Z3445,Z6212,Z3445,Z3445⟩⟩,⟨⟨Z512,Z4688,(R (R Z7446 u28 28) u99 99),Z512⟩,⟨Z1375,Z5320,Z1375,Z1375⟩,⟨(R u108 Z2486 108),(R Z5660 u102 102),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3752,Z6628,Z3752,Z3752⟩⟩,⟨⟨Z695,Z4832,(R (R Z7748 u28 28) u99 99),Z695⟩,⟨(R u88 Z1649 88),Z5415,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2827,(R Z5745 u102 102),Z2827,Z2827⟩,⟨Z4022,Z6806,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4364,(R Z6995 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4982,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u7 Z1997 7),(R Z5516 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3301 126),Z5960,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4531 u102 102),(R Z7228 u28 28),(R u71 Z365 71)⟩,⟨(R u88 Z1224 88),(R (R Z5227 u93 93) u109 109),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u108 Z2276 108),(R Z5597 u127 127),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3530,Z6296,Z3530,Z3530⟩⟩,⟨⟨Z557,(R Z4728 u127 127),Z7492,Z557⟩,⟨(R u84 Z1428 84),Z5345,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2547 121),(R (R Z5686 u109 109) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3830,Z6722,Z3830,Z3830⟩⟩,⟨⟨Z758,(R Z4853 u102 102),Z7795,Z758⟩,⟨Z1724,(R Z5432 u102 102),Z1724,Z1724⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z5798 u117 117),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4064,(R Z6840 u28 28),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4210 u102 102),Z6869,(R u1 Z13 1)⟩,⟨(R Z805 u79 79),Z4892,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R u52 Z1824 52),(R Z5457 u102 102),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u121 Z2957 121),(R Z5825 u109 109),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4416 u93 93),Z7059,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1047,(R Z5007 u102 102),Z1047,Z1047⟩,⟨Z2062,(R (R (R Z5541 u93 93) u102 102) u127 127),Z2062,Z2062⟩,⟨Z3352,Z6052,Z3352,Z3352⟩⟩,⟨⟨Z440,(R Z4620 u127 127),Z7295,Z440⟩,⟨Z1288,(R Z5265 u102 102),Z1288,Z1288⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5631 u109 109) u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3613,Z6416,Z3613,Z3613⟩⟩,⟨⟨Z602,Z4782,Z7599,Z602⟩,⟨(R u126 Z1544 126),(R Z5370 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2657,(R Z5706 u127 127),Z2657,Z2657⟩,⟨Z3884,Z6755,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4284 u109 109),Z6898,(R u65 Z29 65)⟩,⟨Z864,Z4947,Z864,Z864⟩,⟨Z1879,(R Z5485 u109 109),Z1879,Z1879⟩,⟨(R u57 Z3032 57),(R Z5842 u127 127),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4456 u117 117),(R Z7128 u28 28),(R Z298 u102 102)⟩,⟨Z1121,Z5040,Z1121,Z1121⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5568 u93 93) u117 117),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3413,Z6148,Z3413,Z3413⟩⟩,⟨⟨Z483,Z4656,Z7387,Z483⟩,⟨(R Z1340 u122 122),(R Z5302 u127 127),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5647 u117 117),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3663,(R Z6548 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z654,(R Z4813 u93 93),(R Z7672 u99 99),Z654⟩,⟨(R (R Z1604 u79 79) u127 127),Z5401,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u52 Z2683 52),(R Z5733 u102 102),(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3992,Z6780,Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4334,(R Z6936 u28 28),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),(R (R Z4968 u93 93) u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u46 Z1933 46),(R Z5502 u127 127),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u126 Z3195 126),(R Z5861 u127 127),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4496,(R Z7192 u28 28),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1172 71),(R Z5197 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2219 108),(R Z5584 u93 93),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3472,Z6236,Z3472,Z3472⟩⟩,⟨⟨Z522,Z4700,(R Z7452 u28 28),Z522⟩,⟨Z1389,(R Z5327 u93 93),Z1389,Z1389⟩,⟨(R u108 Z2498 108),Z5673,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3759,(R Z6652 u99 99),Z3759,Z3759⟩⟩,⟨⟨(R Z703 u110 110),Z4836,(R Z7754 u28 28),(R Z703 u110 110)⟩,⟨Z1655,(R Z5419 u93 93),Z1655,Z1655⟩,⟨Z2837,(R Z5750 u102 102),Z2837,Z2837⟩,⟨Z4030,(R Z6811 u99 99),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4374 u93 93),Z7006,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4987 u117 117),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u71 Z2018 71),(R Z5523 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3305 126),Z5976,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4546 u102 102),(R Z7249 u28 28),(R u71 Z369 71)⟩,⟨(R u88 Z1228 88),(R Z5236 u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5602 u102 102),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3564,Z6316,Z3564,Z3564⟩⟩,⟨⟨Z573,Z4739,(R Z7526 u28 28),Z573⟩,⟨Z1433,Z5349,Z1433,Z1433⟩,⟨(R u52 Z2564 52),Z5690,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3841,Z6731,Z3841,Z3841⟩⟩,⟨⟨Z771,(R Z4868 u109 109),(R Z7824 u99 99),Z771⟩,⟨(R u106 Z1746 106),Z5437,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2907,Z5802,Z2907,Z2907⟩,⟨Z4074,(R Z6845 u28 28),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4236,Z6884,(R u1 Z17 1)⟩,⟨(R Z809 u79 79),(R Z4899 u117 117),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1831,(R Z5461 u102 102),Z1831,Z1831⟩,⟨(R u121 Z2961 121),(R Z5829 u109 109),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z261,Z4424,Z7070,Z261⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5011 u102 102) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2076,(R Z5556 u93 93),Z2076,Z2076⟩,⟨Z3359,(R Z6076 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R Z462 u42 42),(R Z4630 u109 109),Z7302,(R Z462 u42 42)⟩,⟨Z1317,Z5278,Z1317,Z1317⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5635,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3619,Z6432,Z3619,Z3619⟩⟩,⟨⟨Z609,Z4794,Z7622,Z609⟩,⟨Z1554,Z5383,Z1554,Z1554⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z5719 u102 102),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3927,Z6759,Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4296,(R Z6907 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z892 84),(R Z4952 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1894,Z5489,Z1894,Z1894⟩,⟨(R u121 Z3047 121),(R Z5847 u117 117),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4466 u127 127),(R Z7134 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z5045,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5572 u93 93),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3425,Z6172,Z3425,Z3425⟩⟩,⟨⟨Z487,Z4668,Z7415,Z487⟩,⟨(R Z1362 u28 28),(R Z5307 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z5651 u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3670,Z6572,Z3670,Z3670⟩⟩,⟨⟨Z679,(R Z4819 u93 93),(R Z7736 u28 28),Z679⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5405,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5737 u102 102) u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4000,Z6785,Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4344,Z6941,(R u65 Z67 65)⟩,⟨Z943,(R Z4973 u93 93),Z943,Z943⟩,⟨(R u7 Z1984 7),Z5506,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3203 126),(R (R Z5865 u117 117) u127 127),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4508,Z7196,(R u7 Z338 7)⟩,⟨(R u88 Z1212 88),(R Z5211 u102 102),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R Z2241 u99 99),Z5589,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3501,(R Z6256 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z541 u79 79),(R Z4707 u127 127),Z7456,(R Z541 u79 79)⟩,⟨Z1393,(R Z5334 u93 93),Z1393,Z1393⟩,⟨Z2507,Z5678,Z2507,Z2507⟩,⟨Z3783,Z6680,Z3783,Z3783⟩⟩,⟨⟨(R u7 Z713 7),Z4842,(R Z7767 u28 28),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),(R Z5424 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2850,(R Z5790 u109 109),Z2850,Z2850⟩,⟨Z4040,Z6817,Z4040,Z4040⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4388 u93 93),Z7037,(R Z164 u20 20)⟩,⟨(R u84 Z1010 84),Z4993,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2030,(R Z5527 u93 93),Z2030,Z2030⟩,⟨Z3319,Z5996,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),(R Z4592 u109 109),(R Z7254 u28 28),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z5243 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z5607 u102 102) u127 127),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3572,Z6340,Z3572,Z3572⟩⟩,⟨⟨Z578,Z4746,(R Z7547 u99 99),Z578⟩,⟨(R u84 Z1438 84),Z5356,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z5694 u117 117),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3860,(R Z6738 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z776,Z4873,Z776,Z776⟩,⟨(R u106 Z1758 106),Z5441,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u88 Z2914 88),Z5809,(R u88 Z2914 88),(R u88 Z2914 88)⟩,⟨(R Z4092 u109 109),Z6850,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4254,Z6888,(R u65 Z21 65)⟩,⟨(R u1 Z819 1),(R Z4926 u102 102),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u108 Z1855 108),Z5474,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z3018,(R (R Z5833 u109 109) u117 117),Z3018,Z3018⟩⟩,⟨⟨Z267,Z4436,(R Z7075 u99 99),Z267⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5029 u109 109),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R Z2080 u102 102),(R (R Z5560 u93 93) u109 109),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3380,Z6100,Z3380,Z3380⟩⟩,⟨⟨Z472,(R Z4644 u109 109),(R (R Z7355 u28 28) u99 99),Z472⟩,⟨Z1325,(R Z5290 u109 109),Z1325,Z1325⟩,⟨Z2406,(R Z5639 u117 117),Z2406,Z2406⟩,⟨Z3644,Z6460,Z3644,Z3644⟩⟩,⟨⟨Z621,(R Z4799 u93 93),(R Z7651 u28 28),Z621⟩,⟨Z1566,(R Z5389 u127 127),Z1566,Z1566⟩,⟨(R u52 Z2668 52),(R (R Z5725 u102 102) u109 109),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3967,Z6766,Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4308,Z6917,(R u1 Z37 1)⟩,⟨(R u84 Z903 84),(R Z4958 u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5493 u127 127),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z3060 121),(R Z5853 u117 117),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4478,Z7173,(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),Z5049,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2189,(R (R Z5576 u93 93) u127 127),Z2189,Z2189⟩,⟨Z3437,Z6188,Z3437,Z3437⟩⟩,⟨⟨Z499,Z4676,(R Z7424 u28 28),Z499⟩,⟨(R Z1366 u28 28),(R Z5312 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2463,(R Z5656 u102 102),Z2463,Z2463⟩,⟨Z3696,Z6592,Z3696,Z3696⟩⟩,⟨⟨Z684,(R Z4824 u93 93),(R Z7742 u28 28),Z684⟩,⟨Z1638,(R Z5411 u127 127),Z1638,Z1638⟩,⟨(R u126 Z2816 126),(R Z5741 u102 102),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4008 u102 102),Z6797,(R Z4008 u102 102),(R Z4008 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4356 u117 117),Z6974,(R u65 Z71 65)⟩,⟨(R u84 Z950 84),(R Z4977 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1992 7),(R Z5512 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3231,(R (R Z5870 u117 117) u127 127),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z361 71),(R Z4520 u102 102),Z7218,(R u71 Z361 71)⟩,⟨(R u88 (R u84 Z1219 84) 88),Z5219,(R u88 (R u84 Z1219 84) 88),(R u88 (R u84 Z1219 84) 88)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5593,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3519,Z6272,Z3519,Z3519⟩⟩,⟨⟨Z546,(R Z4716 u117 117),(R Z7469 u99 99),Z546⟩,⟨Z1424,Z5340,Z1424,Z1424⟩,⟨(R u57 Z2524 57),(R Z5682 u109 109),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3806,Z6714,Z3806,Z3806⟩⟩,⟨⟨(R u7 Z720 7),Z4847,(R Z7777 u99 99),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R Z5428 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z5794 u109 109),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4048 u127 127),Z6823,(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4396 u93 93),Z7044,(R u84 Z187 84)⟩,⟨Z1025,Z4997,Z1025,Z1025⟩,⟨Z2042,(R (R Z5531 u93 93) u127 127),Z2042,Z2042⟩,⟨Z3326,Z6012,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z421 65),Z4600,Z7260,(R u65 Z421 65)⟩,⟨(R u57 Z1251 57),Z5251,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2288 108),Z5622,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3578,(R Z6364 u28 28),Z3578,Z3578⟩⟩,⟨⟨Z583,(R Z4750 u127 127),Z7577,Z583⟩,⟨Z1461,Z5360,Z1461,Z1461⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z5698 u117 117),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3864,Z6743,Z3864,Z3864⟩⟩,⟨⟨Z781,(R (R Z4882 u109 109) u127 127),Z781,Z781⟩,⟨Z1787,Z5447,Z1787,Z1787⟩,⟨(R u57 Z2939 57),(R Z5815 u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4108 u117 117),(R Z6856 u99 99),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4192,(R Z6864 u99 99),(R u1 Z6 1)⟩,⟨Z799,(R Z4888 u127 127),Z799,Z799⟩,⟨Z1819,(R Z5453 u127 127),Z1819,Z1819⟩,⟨(R u121 Z2954 121),(R Z5820 u109 109),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4408 u93 93) u117 117),Z7054,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1041,(R (R Z5004 u102 102) u109 109),Z1041,Z1041⟩,⟨Z2053,(R (R (R Z5538 u93 93) u102 102) u117 117),Z2053,Z2053⟩,⟨Z3339,Z6040,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z430 65),Z4614,(R Z7275 u99 99),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R Z5261 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2304 46),(R Z5627 u109 109),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3594,Z6400,Z3594,Z3594⟩⟩,⟨⟨(R u108 Z591 108),(R Z4776 u109 109),(R Z7594 u28 28),(R u108 Z591 108)⟩,⟨(R u126 Z1539 126),(R Z5367 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2625,(R Z5703 u117 117),Z2625,Z2625⟩,⟨Z3881,Z6751,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4272 u102 102),(R Z6894 u99 99),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z4941 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5482 u109 109),Z1871,Z1871⟩,⟨(R u57 Z3029 57),Z5838,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z294,Z4450,Z7104,Z294⟩,⟨(R u88 Z1114 88),Z5037,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u57 Z2097 57),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3388,Z6124,Z3388,Z3388⟩⟩,⟨⟨(R u106 Z479 106),Z4651,Z7369,(R u106 Z479 106)⟩,⟨(R Z1337 u122 122),Z5298,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2425,Z5644,Z2425,Z2425⟩,⟨Z3652,Z6492,Z3652,Z3652⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4808,Z7659,(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5398,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u52 Z2677 52),(R (R Z5730 u102 102) u109 109),(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3986,(R Z6772 u99 99),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4322,Z6931,(R u1 Z42 1)⟩,⟨Z910,(R Z4965 u127 127),Z910,Z910⟩,⟨(R u46 Z1926 46),(R Z5499 u117 117),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u108 Z3107 108),(R Z5858 u117 117),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z328 71),Z4490,Z7188,(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R Z5055 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2210 u44 44),(R (R Z5581 u93 93) u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3446,Z6216,Z3446,Z3446⟩⟩,⟨⟨Z514,(R Z4692 u127 127),(R Z7447 u28 28),Z514⟩,⟨Z1381,(R Z5323 u117 117),Z1381,Z1381⟩,⟨(R u108 Z2487 108),(R Z5661 u102 102),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3754,(R Z6632 u99 99),Z3754,Z3754⟩⟩,⟨⟨(R Z700 u110 110),Z4833,(R (R Z7749 u28 28) u99 99),(R Z700 u110 110)⟩,⟨(R u88 Z1650 88),(R Z5416 u127 127),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2830,(R (R Z5746 u102 102) u127 127),Z2830,Z2830⟩,⟨Z4024,(R Z6808 u28 28),Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4366 u127 127),(R Z6996 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z998 84),(R Z4983 u109 109),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2007 71),(R (R Z5517 u93 93) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3302 126),Z5964,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z4532 u102 102),Z7232,(R u88 (R u71 Z366 71) 88)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5229 u93 93),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u108 Z2277 108),(R Z5599 u102 102),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3531,Z6300,Z3531,Z3531⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4730 u127 127),Z7503,(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1429 84),Z5346,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2548 121),Z5687,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3833,Z6723,Z3833,Z3833⟩⟩,⟨⟨Z764,(R Z4854 u102 102),(R Z7798 u99 99),Z764⟩,⟨Z1735,Z5434,Z1735,Z1735⟩,⟨Z2878,Z5799,Z2878,Z2878⟩,⟨(R Z4066 u93 93),(R (R Z6841 u28 28) u99 99),(R Z4066 u93 93),(R Z4066 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4212 u102 102),Z6871,(R u1 Z14 1)⟩,⟨(R Z806 u79 79),(R Z4893 u127 127),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1825,(R Z5458 u102 102),Z1825,Z1825⟩,⟨(R u121 Z2958 121),(R Z5826 u109 109),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4418 u93 93) u127 127),(R Z7061 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1049,(R (R Z5008 u102 102) u117 117),Z1049,Z1049⟩,⟨Z2064,(R (R Z5551 u93 93) u109 109),Z2064,Z2064⟩,⟨Z3353,Z6056,Z3353,Z3353⟩⟩,⟨⟨Z443,(R Z4622 u109 109),(R Z7297 u28 28),Z443⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5266 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5632,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3614,Z6420,Z3614,Z3614⟩⟩,⟨⟨Z603,(R Z4783 u127 127),Z7602,Z603⟩,⟨(R u126 Z1545 126),(R Z5371 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z5707 u127 127),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3885,Z6756,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4286,Z6900,(R u65 Z30 65)⟩,⟨Z873,(R Z4948 u117 117),Z873,Z873⟩,⟨Z1885,(R Z5486 u109 109),Z1885,Z1885⟩,⟨(R u57 Z3033 57),(R Z5843 u117 117),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4460,(R Z7129 u28 28),(R u7 Z304 7)⟩,⟨Z1127,(R Z5041 u127 127),Z1127,Z1127⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5569 u93 93),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3415,Z6152,Z3415,Z3415⟩⟩,⟨⟨(R u106 Z484 106),Z4662,Z7396,(R u106 Z484 106)⟩,⟨Z1341,(R Z5303 u117 117),Z1341,Z1341⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5648 u117 117),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3665,(R Z6552 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z657,(R Z4814 u93 93),(R Z7733 u28 28),Z657⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5402 u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u52 (R Z2692 u20 20) 52),(R (R Z5734 u102 102) u117 117),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,⟨(R Z3994 u93 93),Z6781,(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4336,Z6937,(R u65 Z64 65)⟩,⟨(R Z940 u20 20),(R Z4970 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1937,(R Z5503 u117 117),Z1937,Z1937⟩,⟨(R u126 Z3197 126),(R Z5862 u127 127),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z334,Z4502,Z7193,Z334⟩,⟨(R u71 Z1174 71),Z5201,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2221 108),(R (R Z5585 u93 93) u127 127),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3489,Z6240,Z3489,Z3489⟩⟩,⟨⟨Z529,Z4702,Z7453,Z529⟩,⟨Z1390,(R Z5328 u93 93),Z1390,Z1390⟩,⟨(R u108 Z2499 108),Z5674,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3762,Z6656,Z3762,Z3762⟩⟩,⟨⟨(R Z704 u110 110),(R Z4837 u127 127),(R Z7758 u28 28),(R Z704 u110 110)⟩,⟨Z1659,(R (R Z5420 u93 93) u102 102),Z1659,Z1659⟩,⟨Z2838,(R (R Z5751 u102 102) u127 127),Z2838,Z2838⟩,⟨Z4032,Z6812,Z4032,Z4032⟩⟩⟩,⟨⟨⟨Z141,(R Z4376 u93 93),Z7010,Z141⟩,⟨(R u84 Z1004 84),Z4988,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2019 71),(R (R Z5524 u93 93) u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3306 126),Z5980,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R Z4548 u102 102),(R (R Z7250 u28 28) u99 99),(R u88 (R u71 Z370 71) 88)⟩,⟨(R u88 Z1232 88),(R Z5239 u109 109),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5603 u102 102),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3566,(R Z6324 u99 99),Z3566,Z3566⟩⟩,⟨⟨Z574,(R Z4740 u102 102),Z7531,Z574⟩,⟨(R u84 Z1434 84),Z5350,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5691,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3854,Z6732,Z3854,Z3854⟩⟩,⟨⟨Z773,Z4869,(R Z7831 u99 99),Z773⟩,⟨(R u106 Z1752 106),Z5438,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u88 Z2908 88),Z5804,(R u88 Z2908 88),(R u88 Z2908 88)⟩,⟨(R Z4080 u102 102),(R Z6847 u28 28),(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4246,Z6885,(R u1 Z18 1)⟩,⟨Z811,(R (R Z4900 u117 117) u127 127),Z811,Z811⟩,⟨(R u52 Z1834 52),(R Z5462 u102 102),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2962 121),(R Z5830 u109 109),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z262,(R Z4426 u102 102),(R Z7072 u28 28),Z262⟩,⟨(R (R Z1075 u93 93) u117 117),Z5022,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2077 u102 102),(R Z5557 u93 93),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3372,Z6080,Z3372,Z3372⟩⟩,⟨⟨(R Z465 u42 42),(R Z4632 u109 109),Z7323,(R Z465 u42 42)⟩,⟨Z1319,Z5282,Z1319,Z1319⟩,⟨Z2401,Z5636,Z2401,Z2401⟩,⟨Z3620,Z6440,Z3620,Z3620⟩⟩,⟨⟨Z615,Z4796,(R Z7643 u28 28),Z615⟩,⟨Z1557,Z5384,Z1557,Z1557⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z5720 u102 102),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨(R Z3931 u102 102),Z6761,(R Z3931 u102 102),(R Z3931 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4298 u117 117),Z6908,(R u65 Z34 65)⟩,⟨(R u84 Z894 84),Z4953,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1895,(R Z5490 u117 117),Z1895,Z1895⟩,⟨(R u121 Z3048 121),(R Z5848 u117 117),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4468 u127 127),(R Z7145 u99 99),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R Z5046 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5573 u93 93) u117 117),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3427,Z6176,Z3427,Z3427⟩⟩,⟨⟨Z493,(R Z4670 u127 127),(R Z7416 u99 99),Z493⟩,⟨(R Z1363 u28 28),(R Z5308 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2454,(R Z5652 u127 127),Z2454,Z2454⟩,⟨Z3689,(R Z6576 u99 99),Z3689,Z3689⟩⟩,⟨⟨Z680,(R Z4820 u93 93),(R Z7738 u28 28),Z680⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5407 u127 127),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5738 u102 102),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4002,(R Z6786 u99 99),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4348,Z6945,(R u65 Z68 65)⟩,⟨(R u84 Z945 84),(R Z4974 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1986 7),(R Z5507 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3208 126),Z5866,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4510 u127 127),Z7197,(R u7 Z339 7)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5213,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5590 u109 109),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3503,Z6260,Z3503,Z3503⟩⟩,⟨⟨Z543,(R Z4708 u127 127),Z7458,Z543⟩,⟨Z1421,(R Z5335 u93 93),Z1421,Z1421⟩,⟨(R u57 Z2509 57),(R Z5679 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3800,Z6688,Z3800,Z3800⟩⟩,⟨⟨(R u7 Z714 7),Z4843,(R Z7769 u99 99),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),(R Z5425 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2857,(R Z5791 u109 109),Z2857,Z2857⟩,⟨Z4042,Z6820,Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4390 u93 93) u109 109),Z7040,(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4994 u109 109),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2035,(R (R Z5528 u93 93) u117 117),Z2035,Z2035⟩,⟨Z3321,Z6000,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z398 1),Z4594,(R Z7256 u28 28),(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),Z5245,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2285 108),(R Z5617 u109 109),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3574,Z6348,Z3574,Z3574⟩⟩,⟨⟨(R u108 Z579 108),(R Z4747 u117 117),Z7569,(R u108 Z579 108)⟩,⟨(R u84 Z1440 84),Z5357,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2608 u116 116) u122 122),Z5695,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3861,Z6739,Z3861,Z3861⟩⟩,⟨⟨Z777,(R Z4875 u127 127),Z777,Z777⟩,⟨(R Z1761 u102 102),(R Z5443 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u88 Z2920 88),(R Z5810 u127 127),(R u88 Z2920 88),(R u88 Z2920 88)⟩,⟨Z4094,Z6851,Z4094,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4256,Z6889,(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z4929 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1857,Z5475,Z1857,Z1857⟩,⟨(R u57 Z3019 57),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z268,(R Z4440 u109 109),Z7076,Z268⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5030 u109 109),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z2081,(R (R Z5561 u93 93) u109 109),Z2081,Z2081⟩,⟨Z3382,Z6104,Z3382,Z3382⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4646 u109 109) u127 127),(R Z7356 u28 28),(R u106 Z473 106)⟩,⟨Z1326,Z5293,Z1326,Z1326⟩,⟨Z2407,Z5640,Z2407,Z2407⟩,⟨Z3645,(R Z6468 u99 99),Z3645,Z3645⟩⟩,⟨⟨Z623,Z4800,Z7652,Z623⟩,⟨Z1568,(R Z5390 u109 109),Z1568,Z1568⟩,⟨(R u52 Z2669 52),(R (R Z5726 u102 102) u109 109),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3974,Z6767,Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4310 u127 127),Z6920,(R u1 Z38 1)⟩,⟨(R u84 Z904 84),Z4959,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z5494,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R Z3069 u127 127),Z5854,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4482 u109 109),Z7176,(R u71 Z321 71)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5051 u117 117),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2204,(R (R Z5577 u93 93) u117 117),Z2204,Z2204⟩,⟨Z3439,(R Z6196 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z500,Z4682,Z7429,Z500⟩,⟨Z1372,Z5314,Z1372,Z1372⟩,⟨(R u46 Z2469 46),(R Z5657 u102 102),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3716,Z6600,Z3716,Z3716⟩⟩,⟨⟨Z689,(R (R Z4825 u93 93) u127 127),(R Z7743 u28 28),Z689⟩,⟨(R u88 Z1640 88),(R Z5412 u117 117),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R (R Z2821 u102 102) u117 117),(R (R Z5742 u102 102) u127 127),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z4014,Z6798,Z4014,Z4014⟩⟩⟩,⟨⟨⟨Z88,Z4358,Z6976,Z88⟩,⟨(R u84 Z952 84),(R (R Z4978 u93 93) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1993 7),(R (R Z5513 u93 93) u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z5871 u117 117) u127 127),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4524 u102 102) u109 109),Z7219,(R u71 Z362 71)⟩,⟨(R u88 (R u84 Z1220 84) 88),Z5220,(R u88 (R u84 Z1220 84) 88),(R u88 (R u84 Z1220 84) 88)⟩,⟨(R u108 Z2273 108),(R Z5594 u117 117),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3522,Z6276,Z3522,Z3522⟩⟩,⟨⟨Z547,(R (R Z4720 u117 117) u127 127),(R Z7471 u99 99),Z547⟩,⟨(R u84 Z1425 84),(R Z5341 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2535 121),(R (R Z5683 u109 109) u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3823,Z6715,Z3823,Z3823⟩⟩,⟨⟨(R u7 Z722 7),(R Z4848 u127 127),(R Z7779 u99 99),(R u7 Z722 7)⟩,⟨(R Z1706 u99 99),(R Z5429 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2874 u117 117),(R (R Z5795 u109 109) u127 127),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4056,Z6826,Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z189,(R Z4400 u93 93),(R Z7046 u99 99),Z189⟩,⟨Z1027,(R Z4998 u117 117),Z1027,Z1027⟩,⟨Z2044,(R (R (R Z5534 u93 93) u102 102) u109 109),Z2044,Z2044⟩,⟨Z3328,Z6020,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z422 65),Z4602,Z7262,(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),Z5255,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2293 108),Z5623,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3579,Z6368,Z3579,Z3579⟩⟩,⟨⟨Z584,(R Z4770 u93 93),(R Z7588 u28 28),Z584⟩,⟨(R (R Z1469 u30 30) u61 61),Z5361,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2613,Z5699,Z2613,Z2613⟩,⟨Z3866,Z6745,Z3866,Z3866⟩⟩,⟨⟨Z783,Z4883,Z783,Z783⟩,⟨Z1788,Z5448,Z1788,Z1788⟩,⟨(R u57 Z2941 57),(R Z5816 u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4110,Z6857,Z4110,Z4110⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4196,(R Z6866 u99 99),(R u1 Z7 1)⟩,⟨Z800,Z4889,Z800,Z800⟩,⟨(R u52 Z1821 52),(R Z5455 u102 102),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2955 121),(R Z5821 u109 109),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4412 u93 93),Z7056,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z5005 u102 102),Z1044,Z1044⟩,⟨Z2055,(R (R Z5539 u93 93) u102 102),Z2055,Z2055⟩,⟨Z3341,Z6044,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z431 65),Z4616,(R Z7277 u99 99),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R Z5262 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,(R Z5629 u109 109),Z2310,Z2310⟩,⟨Z3596,Z6404,Z3596,Z3596⟩⟩,⟨⟨Z593,Z4777,(R Z7596 u28 28),Z593⟩,⟨(R u126 Z1541 126),(R Z5368 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2632,(R (R Z5704 u117 117) u127 127),Z2632,Z2632⟩,⟨Z3882,Z6752,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4278,Z6895,(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z4944 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1873,(R Z5483 u109 109),Z1873,Z1873⟩,⟨(R u57 Z3030 57),(R Z5839 u117 117),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4452,(R Z7108 u28 28),(R Z295 u102 102)⟩,⟨(R u88 Z1116 88),(R Z5038 u117 117),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R u57 Z2099 57),(R Z5566 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3390,Z6136,Z3390,Z3390⟩⟩,⟨⟨(R u106 Z481 106),Z4652,(R Z7378 u99 99),(R u106 Z481 106)⟩,⟨(R Z1338 u122 122),(R Z5299 u117 117),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2427,Z5645,Z2427,Z2427⟩,⟨Z3656,(R Z6536 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z652,Z4811,(R Z7667 u99 99),Z652⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5399 u117 117),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u52 Z2678 52),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3988,Z6773,Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4326 u102 102),Z6933,(R u1 Z43 1)⟩,⟨Z915,(R Z4966 u93 93),Z915,Z915⟩,⟨Z1928,Z5500,Z1928,Z1928⟩,⟨(R u108 Z3116 108),(R (R Z5859 u117 117) u127 127),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z329 71),Z4492,Z7189,(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R Z5056 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2212 u44 44),(R (R Z5582 u93 93) u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3469,Z6224,Z3469,Z3469⟩⟩,⟨⟨Z515,(R Z4696 u117 117),(R Z7448 u28 28),Z515⟩,⟨Z1384,Z5324,Z1384,Z1384⟩,⟨Z2489,(R (R Z5662 u102 102) u127 127),Z2489,Z2489⟩,⟨Z3756,(R Z6636 u99 99),Z3756,Z3756⟩⟩,⟨⟨(R Z701 u110 110),(R Z4834 u117 117),(R (R Z7751 u28 28) u99 99),(R Z701 u110 110)⟩,⟨Z1651,(R Z5417 u127 127),Z1651,Z1651⟩,⟨Z2834,(R (R Z5747 u102 102) u117 117),Z2834,Z2834⟩,⟨Z4026,Z6809,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4368 u127 127),Z7001,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z999 84),Z4984,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2012 71),(R Z5519 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3303 126),Z5968,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4534 u102 102),Z7235,(R u71 Z367 71)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5231 u93 93) u117 117),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u108 Z2278 108),(R (R Z5600 u102 102) u109 109),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3534,Z6304,Z3534,Z3534⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4732 u127 127),(R Z7522 u28 28),(R (R Z570 u28 28) u44 44)⟩,⟨(R u84 Z1431 84),Z5347,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2556 u117 117),Z5688,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3835,(R Z6724 u99 99),Z3835,Z3835⟩⟩,⟨⟨Z769,(R Z4856 u102 102),(R Z7800 u99 99),Z769⟩,⟨(R u106 Z1740 106),(R Z5435 u109 109),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u52 Z2884 52),Z5800,(R u52 Z2884 52),(R u52 Z2884 52)⟩,⟨(R Z4068 u93 93),(R Z6842 u28 28),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4224 u109 109),Z6875,(R u1 Z15 1)⟩,⟨(R Z807 u79 79),Z4896,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R u52 Z1828 52),(R Z5459 u102 102),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z2959 121),(R (R Z5827 u109 109) u127 127),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4420 u93 93) u127 127),Z7062,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5009 u102 102),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2073,(R Z5552 u93 93),Z2073,Z2073⟩,⟨Z3355,(R Z6064 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z452,(R Z4624 u109 109),Z7298,Z452⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5267 u102 102) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5633,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3615,(R Z6424 u99 99),Z3615,Z3615⟩⟩,⟨⟨Z605,(R Z4788 u102 102),(R Z7612 u99 99),Z605⟩,⟨(R u126 Z1546 126),(R (R Z5372 u102 102) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2661 u116 116),(R (R Z5717 u102 102) u109 109),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3886,(R Z6757 u99 99),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4288,Z6901,(R u65 Z31 65)⟩,⟨Z882,Z4949,Z882,Z882⟩,⟨Z1888,(R (R Z5487 u109 109) u127 127),Z1888,Z1888⟩,⟨(R u57 Z3034 57),Z5844,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4462,(R (R Z7130 u28 28) u99 99),(R u7 Z306 7)⟩,⟨Z1129,Z5042,Z1129,Z1129⟩,⟨(R u121 Z2123 121),(R Z5570 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3422,Z6160,Z3422,Z3422⟩⟩,⟨⟨(R u106 Z485 106),Z4664,(R Z7404 u99 99),(R u106 Z485 106)⟩,⟨Z1355,Z5304,Z1355,Z1355⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R Z5649 u117 117) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3666,(R Z6560 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4815 u93 93) u102 102),(R (R Z7734 u28 28) u99 99),(R u46 Z661 46)⟩,⟨Z1606,Z5403,Z1606,Z1606⟩,⟨Z2735,(R Z5735 u102 102),Z2735,Z2735⟩,⟨(R Z3996 u93 93),(R Z6783 u28 28),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4340 u109 109),(R Z6939 u99 99),(R u65 Z65 65)⟩,⟨(R Z941 u20 20),(R (R Z4971 u93 93) u109 109),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1977,(R Z5504 u117 117),Z1977,Z1977⟩,⟨(R u126 Z3199 126),(R Z5863 u117 117),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4504,Z7194,(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),Z5205,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2222 108),(R (R Z5586 u93 93) u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3498,Z6244,Z3498,Z3498⟩⟩,⟨⟨Z535,Z4704,(R Z7454 u99 99),Z535⟩,⟨Z1391,(R (R Z5329 u93 93) u102 102),Z1391,Z1391⟩,⟨Z2500,Z5675,Z2500,Z2500⟩,⟨Z3763,Z6664,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z707 7),(R Z4838 u102 102),(R Z7760 u28 28),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z5422 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2840,(R (R Z5752 u102 102) u127 127),Z2840,Z2840⟩,⟨(R Z4036 u117 117),Z6813,(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4380 u93 93) u102 102),Z7015,(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4990 u127 127),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u71 Z2023 71),(R Z5525 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3315 u127 127),Z5984,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z387,(R (R Z4550 u102 102) u127 127),(R Z7251 u28 28),Z387⟩,⟨Z1235,Z5241,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5605 u102 102),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3568,Z6328,Z3568,Z3568⟩⟩,⟨⟨Z575,Z4742,(R Z7532 u99 99),Z575⟩,⟨(R u84 Z1435 84),(R Z5352 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2593,(R Z5692 u127 127),Z2593,Z2593⟩,⟨Z3858,Z6735,Z3858,Z3858⟩⟩,⟨⟨Z774,Z4870,Z7841,Z774⟩,⟨(R u106 Z1753 106),(R Z5439 u117 117),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2912,Z5805,Z2912,Z2912⟩,⟨Z4086,Z6848,Z4086,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4248,Z6886,(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z4901,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1837 52),(R (R Z5463 u102 102) u127 127),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u121 Z2963 121),(R (R Z5831 u109 109) u127 127),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z264,(R Z4428 u102 102),Z7073,Z264⟩,⟨Z1076,Z5026,Z1076,Z1076⟩,⟨(R Z2078 u102 102),(R (R Z5558 u93 93) u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3373,Z6084,Z3373,Z3373⟩⟩,⟨⟨Z469,(R (R Z4636 u109 109) u117 117),Z7342,Z469⟩,⟨Z1320,(R Z5285 u109 109),Z1320,Z1320⟩,⟨Z2402,(R Z5637 u127 127),Z2402,Z2402⟩,⟨Z3633,Z6448,Z3633,Z3633⟩⟩,⟨⟨Z618,Z4797,(R (R Z7645 u28 28) u99 99),Z618⟩,⟨Z1560,Z5387,Z1560,Z1560⟩,⟨(R Z2665 u99 99),(R Z5722 u102 102),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨(R Z3942 u109 109),Z6763,(R Z3942 u109 109),(R Z3942 u109 109)⟩⟩⟩,⟨⟨⟨Z35,Z4304,(R Z6910 u99 99),Z35⟩,⟨Z899,Z4954,Z899,Z899⟩,⟨Z1897,Z5491,Z1897,Z1897⟩,⟨(R u121 Z3058 121),(R (R Z5849 u117 117) u127 127),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4470 u102 102),(R Z7153 u99 99),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z5047 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5574 u93 93),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3428,Z6180,Z3428,Z3428⟩⟩,⟨⟨Z496,(R Z4672 u127 127),Z7418,Z496⟩,⟨(R Z1364 u28 28),(R (R Z5309 u117 117) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2456 46),(R Z5654 u102 102),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3690,Z6580,Z3690,Z3690⟩⟩,⟨⟨Z681,(R (R Z4822 u93 93) u117 117),(R Z7740 u28 28),Z681⟩,⟨Z1633,(R Z5408 u117 117),Z1633,Z1633⟩,⟨(R u126 Z2809 126),(R (R Z5739 u102 102) u117 117),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4004,Z6788,Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4350,Z6962,(R u65 Z69 65)⟩,⟨(R u84 Z947 84),(R (R Z4975 u93 93) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1987 7),(R Z5508 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z5868 u127 127),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4512 u127 127),Z7199,(R u7 Z341 7)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5214 u109 109),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5591,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3505,Z6264,Z3505,Z3505⟩⟩,⟨⟨(R Z544 u79 79),(R Z4712 u117 117),(R Z7461 u99 99),(R Z544 u79 79)⟩,⟨(R u84 Z1422 84),(R (R Z5336 u93 93) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2512 57),(R Z5680 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3801,Z6708,Z3801,Z3801⟩⟩,⟨⟨(R u7 Z716 7),(R Z4845 u117 117),Z7771,(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R Z5426 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2858,(R (R Z5792 u109 109) u117 117),Z2858,Z2858⟩,⟨Z4044,Z6821,Z4044,Z4044⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4392 u93 93) u109 109),Z7041,(R u84 Z181 84)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4995,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2038,(R Z5529 u93 93),Z2038,Z2038⟩,⟨Z3322,(R Z6004 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z415 65),Z4596,(R Z7258 u99 99),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R Z5247 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2286 108),Z5618,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3575,Z6352,Z3575,Z3575⟩⟩,⟨⟨(R u108 Z581 108),Z4748,(R Z7571 u99 99),(R u108 Z581 108)⟩,⟨Z1443,Z5358,Z1443,Z1443⟩,⟨(R (R Z2610 u116 116) u122 122),Z5696,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3862,Z6740,Z3862,Z3862⟩⟩,⟨⟨Z779,(R Z4876 u109 109),Z779,Z779⟩,⟨Z1773,Z5445,Z1773,Z1773⟩,⟨(R u88 Z2924 88),(R Z5811 u117 117),(R u88 Z2924 88),(R u88 Z2924 88)⟩,⟨Z4096,Z6853,Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4260 u93 93),(R Z6891 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z4932,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1859 108),(R Z5477 u117 117),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z3020 57),(R Z5835 u109 109),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z269,Z4442,Z7077,Z269⟩,⟨(R u88 Z1103 88),(R Z5031 u109 109),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R Z2082 u102 102),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3384,Z6112,Z3384,Z3384⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4648 u109 109) u127 127),(R Z7359 u28 28),(R u106 Z476 106)⟩,⟨Z1328,Z5295,Z1328,Z1328⟩,⟨Z2413,Z5641,Z2413,Z2413⟩,⟨Z3647,Z6472,Z3647,Z3647⟩⟩,⟨⟨Z625,Z4801,(R Z7653 u99 99),Z625⟩,⟨Z1571,(R Z5395 u109 109),Z1571,Z1571⟩,⟨(R u52 Z2671 52),(R (R Z5727 u102 102) u109 109),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3976,(R Z6769 u28 28),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4312 u127 127),(R Z6922 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z905 84),Z4961,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5495 u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨Z3071,Z5855,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z322 71),(R Z4484 u109 109),(R Z7178 u28 28),(R u71 Z322 71)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5052 u117 117),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2207,(R Z5578 u93 93),Z2207,Z2207⟩,⟨Z3441,Z6200,Z3441,Z3441⟩⟩,⟨⟨Z503,Z4684,(R Z7444 u28 28),Z503⟩,⟨Z1373,Z5315,Z1373,Z1373⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5658 u102 102),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3719,(R Z6604 u99 99),Z3719,Z3719⟩⟩,⟨⟨Z690,Z4826,(R Z7745 u28 28),Z690⟩,⟨(R u88 Z1643 88),(R Z5413 u117 117),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2825,(R (R Z5743 u102 102) u117 117),Z2825,Z2825⟩,⟨Z4016,(R Z6799 u99 99),Z4016,Z4016⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4360,(R Z6992 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z4979,Z958,Z958⟩,⟨(R u7 Z1995 7),(R Z5514 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z5872 u127 127),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z4528 u102 102),(R Z7220 u99 99),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u88 (R u84 Z1221 84) 88),(R Z5222 u93 93),(R u88 (R u84 Z1221 84) 88),(R u88 (R u84 Z1221 84) 88)⟩,⟨(R u108 Z2274 108),Z5595,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3524,Z6284,Z3524,Z3524⟩⟩,⟨⟨Z548,Z4722,Z7478,Z548⟩,⟨Z1426,Z5343,Z1426,Z1426⟩,⟨(R u121 Z2541 121),(R Z5684 u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3824,Z6716,Z3824,Z3824⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4851 u102 102) u109 109),(R Z7781 u99 99),(R u7 Z723 7)⟩,⟨Z1712,(R (R Z5430 u93 93) u127 127),Z1712,Z1712⟩,⟨(R (R Z2875 u117 117) u127 127),Z5796,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4060,Z6828,Z4060,Z4060⟩⟩⟩,⟨⟨⟨Z194,(R Z4402 u93 93),Z7048,Z194⟩,⟨Z1028,Z4999,Z1028,Z1028⟩,⟨Z2047,(R (R Z5535 u93 93) u102 102),Z2047,Z2047⟩,⟨Z3333,Z6028,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z424 65),Z4604,(R Z7265 u99 99),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),(R Z5257 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2296 46),(R Z5624 u127 127),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3589,(R Z6376 u99 99),Z3589,Z3589⟩⟩,⟨⟨(R u108 Z587 108),Z4772,(R (R Z7590 u28 28) u99 99),(R u108 Z587 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5362 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u52 Z2619 52),Z5700,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3868,Z6748,Z3868,Z3868⟩⟩,⟨⟨Z784,Z4884,Z784,Z784⟩,⟨Z1790,(R Z5450 u117 117),Z1790,Z1790⟩,⟨(R u57 Z2945 57),(R Z5817 u109 109),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4114,Z6858,Z4114,Z4114⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34271 ok34271)
