import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s24991 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16107233392) (lf 90117) (lf 90117)) (node (lf 11342749859) (lf 8855446054063609479208) (lf 11342749859) (lf 11342749859)) (node (lf 50033081294923) (lf 1044925282630533128) (lf 50033081294923) (lf 50033081294923)) (lf 1974507)) (node (node (lf 92368641532038) (lf 112159246549068) (lf 92368641532038) (lf 92368641532038)) (node (lf 96768433094796) (lf 119853479051318) (lf 96768433094796) (lf 96768433094796)) (node (lf 101553310987325458780586000) (lf 6125039689778361270292) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2007277)) (node (node (lf 11879587985) (lf 14362001462) (lf 11879587985) (lf 11879587985)) (node (lf 134152566751396) (lf 1035940071326974024) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332287348809) (lf 7674737338654227218470) (lf 53332287348809) (lf 53332287348809)) (lf 3309873)) (node (node (lf 10478020865789331144716) (lf 15704342628) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11806208975238779502624) (lf 134705744920602) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 123710025179345) (lf 3408231))) (node (node (node (lf 1204359) (lf 98959670804491) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 954862082686779444) (lf 127005338443943) (lf 127005338443943)) (node (lf 8634058123378647646346) (lf 7305793433487435923464) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16175145169)) (node (node (lf 10537279629) (lf 1080992560946429963) (lf 10537279629) (lf 10537279629)) (node (lf 11745452199) (lf 1008908577555415098) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 7231916392896497319958) (lf 6107603027) (lf 6107603027)) (lf 3326217)) (node (node (lf 14161240211) (lf 126456320278586) (lf 14161240211) (lf 14161240211)) (node (lf 8120705077) (lf 1008926169741606984) (lf 8120705077) (lf 8120705077)) (node (lf 136354476007636) (lf 1044949474571059248) (lf 136354476007636) (lf 136354476007636)) (lf 3522881)) (node (node (lf 4228112407) (lf 7527109337371195686940) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 1103500669115629636) (lf 15235342531) (lf 15235342531)) (lf 1603345245797105732) (lf 3424627))) (node (node (node (lf 2483134469) (lf 131950724382774) (lf 2483134469) (lf 2483134469)) (node (lf 3288670217) (lf 864793387331960886) (lf 3288670217) (lf 3288670217)) (node (lf 130306155323589) (lf 5682263784414951669772) (lf 130306155323589) (lf 130306155323589)) (lf 2007267)) (node (node (lf 1187975) (lf 98967321215016) (lf 1187975) (lf 1187975)) (node (lf 106114751783081) (lf 918839882200711232) (lf 106114751783081) (lf 106114751783081)) (node (lf 12544308434414017740820) (lf 6125057707475405668378) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3293463)) (node (node (lf 954862087519248516) (lf 14630469704) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015911276715) (lf 1117019159478976584) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 1044949475913236548) (lf 1826911) (lf 1826911)) (lf 3440973)) (node (node (lf 87046201075363972919820304) (lf 954848888547246108) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 116561924366530) (lf 7305541231908302716936) (lf 116561924366530) (lf 116561924366530)) (lf 15504007367) (lf 3473789))) (node (node (node (lf 581639) (lf 112159246352456) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 116553870278710) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 7305604284502109274124) (lf 14027448519) (lf 14027448519)) (lf 8121147479)) (node (node (lf 2214731789) (lf 105565196386356) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 8265096213702441074752) (lf 3959873587) (lf 3959873587)) (node (lf 65427317907527) (lf 7231871364596804927524) (lf 65427317907527) (lf 65427317907527)) (lf 3195173)) (node (node (lf 102815008792731) (lf 131955623329876) (lf 102815008792731) (lf 102815008792731)) (node (lf 96111964126363120197550110) (lf 16443572347) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 122610245099727) (lf 3490139)) (node (node (lf 2617548835) (lf 981877083783741480) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575395639430) (lf 5903651732698609958920) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1630370142498865226) (lf 12886040640)))) (node (node (node (node (lf 155659) (lf 981870486713761803) (lf 155659) (lf 155659)) (node (lf 11342749829) (lf 963869282075590708) (lf 11342749829) (lf 11342749829)) (node (lf 99740291233317385788735498) (lf 7453232278088559411208) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1925351)) (node (node (lf 221195) (lf 963886877550231636) (lf 221195) (lf 221195)) (node (lf 129754184581260) (lf 131948912345142) (lf 129754184581260) (lf 129754184581260)) (node (lf 132506252353743) (lf 7674593213570546450452) (lf 132506252353743) (lf 132506252353743)) (lf 3162371)) (node (node (lf 1204243) (lf 15435874358) (lf 1204243) (lf 1204243)) (node (lf 3691405335) (lf 981901273039798344) (lf 3691405335) (lf 3691405335)) (node (lf 66526963769429) (lf 1044949473899970598) (lf 66526963769429) (lf 66526963769429)) (lf 3506485)) (node (node (lf 87971467575444) (lf 136355146301546) (lf 87971467575444) (lf 87971467575444)) (node (lf 12953567392) (lf 134705744969760) (lf 12953567392) (lf 12953567392)) (lf 123709958062240) (lf 3391851))) (node (node (node (lf 1335435) (lf 98965375221812) (lf 1335435) (lf 1335435)) (node (lf 1035923583082487942) (lf 98962757976116) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535388921869) (lf 8191237149027105013768) (lf 44535388921869) (lf 44535388921869)) (lf 132507057660081)) (node (node (lf 13758603405) (lf 92369446043676) (lf 13758603405) (lf 13758603405)) (node (lf 1433767) (lf 1080966172667084858) (lf 1433767) (lf 1433767)) (node (lf 14698586323) (lf 7674728322658879438870) (lf 14698586323) (lf 14698586323)) (lf 3260685)) (node (node (lf 10182836931262867980292) (lf 12885491776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1405189058732654632) (lf 1080983764853276744) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 50033349713947) (lf 1044942878440718398) (lf 50033349713947) (lf 50033349713947)) (lf 3211591)) (node (node (lf 10805829783) (lf 837755299309240348) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 972886379418288198) (lf 1613893) (lf 1613893)) (lf 1892455) (lf 3375481))) (node (node (node (lf 9463472261) (lf 1008908577555300363) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289447) (lf 1053944574500094006) (lf 128104984289447) (lf 128104984289447)) (node (lf 936861435992506508) (lf 6272559594774731063308) (lf 936861435992506508) (lf 936861435992506508)) (lf 1859763)) (node (node (lf 1302667) (lf 11274879016) (lf 1302667) (lf 1302667)) (node (lf 16174686377) (lf 1008911876090298432) (lf 16174686377) (lf 16174686377)) (node (lf 117112149942421) (lf 7969885237237047148570) (lf 117112149942421) (lf 117112149942421)) (lf 3244315)) (node (node (lf 10256777044239291965446) (lf 15704342600) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 104466155454618) (lf 9150539935839179931724) (lf 104466155454618) (lf 104466155454618)) (node (lf 12913153249393756454942) (lf 1044949476047454278) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244369)) (node (node (lf 123705863954589) (lf 85768618442780) (lf 123705863954589) (lf 123705863954589)) (node (lf 116561924366468) (lf 7305577260705321746440) (lf 116561924366468) (lf 116561924366468)) (lf 1044962122311188646) (lf 9060286475))) (node (node (node (lf 1630343) (lf 116557561364552) (lf 1630343) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 6711476278) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 7305631306099873546252) (lf 14966972619) (lf 14966972619)) (lf 7986667575)) (node (node (lf 3288473609) (lf 117659824472116) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 8043744292016778559552) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 7305793448880598712356) (lf 122610110881943) (lf 122610110881943)) (lf 3227943)) (node (node (lf 120409073868947) (lf 136353804124246) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405471) (lf 666609718516678668) (lf 106115691405471) (lf 106115691405471)) (lf 14967070879) (lf 3408225)) (node (node (lf 11476967587) (lf 864783492264230952) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 7674539163777948139528) (lf 48933166964805) (lf 48933166964805)) (lf 15906726115) (lf 13691347020)))) (node (node (node (node (lf 548883) (lf 864783491727163403) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 7822257255745224917044) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410282221763) (lf 7674611221371986198536) (lf 120410282221763) (lf 120410282221763)) (lf 1892527)) (node (node (lf 1269899) (lf 1008926169741606923) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 864793389747929146) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353681) (lf 7969885233938512265236) (lf 132506252353681) (lf 132506252353681)) (lf 3326211)) (node (node (lf 10134659219) (lf 105565599039546) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1053958868151468104) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043093) (lf 7674737340853250474026) (lf 136903762043093) (lf 136903762043093)) (lf 3277113)) (node (node (lf 1302559) (lf 7822230220953321111580) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 1103500666968145956) (lf 5033730115) (lf 5033730115)) (lf 6913040483) (lf 3285391))) (node (node (node (lf 1597603) (lf 1116991672695062580) (lf 1597603) (lf 1597603)) (node (lf 2751782949) (lf 8043735278220454035508) (lf 2751782949) (lf 2751782949)) (node (lf 1495239061920104460) (lf 8191246156226359771144) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 974947)) (node (node (lf 647185) (lf 105563585773596) (lf 647185) (lf 647185)) (node (lf 62126769446953) (lf 8634031091878768312378) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430134467) (lf 7969903249436533407766) (lf 14430134467) (lf 14430134467)) (lf 3244303)) (node (node (lf 99516339626117) (lf 12885721152) (lf 99516339626117) (lf 99516339626117)) (node (lf 33539064487963) (lf 1053965465221333064) (lf 33539064487963) (lf 33539064487963)) (node (lf 12765696388194831515674) (lf 1044949475510583358) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3342663)) (node (node (lf 12819095707) (lf 864776895194464284) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 1103500669920936016) (lf 55531042054213) (lf 55531042054213)) (lf 1612353544697692198) (lf 3473785))) (node (node (node (lf 10000375941) (lf 105562444988480) (lf 10000375941) (lf 10000375941)) (node (lf 128104447385737) (lf 963875879145439286) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695823) (lf 7305577262904345001996) (lf 1695823) (lf 1695823)) (lf 991349)) (node (node (lf 1433735) (lf 119858042454056) (lf 1433735) (lf 1433735)) (node (lf 106114751733905) (lf 1080969471201968192) (lf 106114751733905) (lf 106114751733905)) (node (lf 9002984002601856041108) (lf 7969759139746015428640) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3375389)) (node (node (lf 117657878806662) (lf 123158993305676) (lf 117657878806662) (lf 117657878806662)) (node (lf 4362575931) (lf 9150666036628746534988) (lf 4362575931) (lf 4362575931)) (lf 123710025195727) (lf 3424597)) (node (node (lf 123708011454621) (lf 6862999535715749363752) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217785703672605851654) (lf 6051207670890045292552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 136905372803241) (lf 10470121500))) (node (node (node (lf 79791760605864921497911300) (lf 123154631229512) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913991695749628042) (lf 136347495497782) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1827023) (lf 7674593209172499939340) (lf 1827023) (lf 1827023)) (lf 16712106216)) (node (node (lf 5436219409) (lf 128654940913716) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 1080969471202197568) (lf 1482805) (lf 1482805)) (node (lf 999917878962176198) (lf 7231916401692590342182) (lf 999917878962176198) (lf 999917878962176198)) (lf 3162411)) (node (node (lf 8043618171440365453450) (lf 128657491050586) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325103) (lf 1103466581033435156) (lf 12819325103) (lf 12819325103)) (lf 1843297) (lf 3514795)) (node (node (lf 12013854883) (lf 981877083783888936) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 7674566185375712411656) (lf 48933166964745) (lf 48933166964745)) (lf 15772442795) (lf 14630838362)))) (node (node (node (node (lf 1138821) (lf 1035920282600914984) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 8855274923874838855732) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 1044931879700398088) (lf 129207314800843) (lf 129207314800843)) (lf 24696987696)) (node (node (lf 9887580933094851559428) (lf 1053965467436007520) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879702699) (lf 918836583665827898) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898670224) (lf 6125039690877872898070) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3211529)) (node (node (lf 10403111059) (lf 117660227125306) (lf 10403111059) (lf 10403111059)) (node (lf 4362526761) (lf 1008923970718318664) (lf 4362526761) (lf 4362526761)) (node (lf 123159866687700) (lf 7674728336952530599984) (lf 123159866687700) (lf 123159866687700)) (lf 3244351)) (node (node (lf 6375612447) (lf 864776894657511452) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 891803993939427366) (lf 14161584323) (lf 14161584323)) (lf 15504007363) (lf 3482023))) (node (node (node (lf 1409359877) (lf 105557411676171) (lf 1409359877) (lf 1409359877)) (node (lf 2751782921) (lf 8043744285419708792884) (lf 2751782921) (lf 2751782921)) (node (lf 130306155323595) (lf 8191291192222633558024) (lf 130306155323595) (lf 130306155323595)) (lf 1007699)) (node (node (lf 647199) (lf 117658213859356) (lf 647199) (lf 647199)) (node (lf 91882494649641645491159056) (lf 9150566947541339553850) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8043744303020015894674) (lf 6125039693076896153626) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3227925)) (node (node (lf 810733704834072708) (lf 136352327729216) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 32439015923739) (lf 131948912345160) (lf 32439015923739) (lf 32439015923739)) (node (lf 122060489244826) (lf 1044943978355015748) (lf 122060489244826) (lf 122060489244826)) (lf 3162443)) (node (node (lf 14966841503) (lf 864776897073512476) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 134705745477726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 128108608643239) (lf 3375485))) (node (node (node (lf 13221798021) (lf 105559827677195) (lf 13221798021) (lf 13221798021)) (node (lf 8560081976655523119240) (lf 1053947873035026486) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302214727) (lf 8191020978444014092300) (lf 5302214727) (lf 5302214727)) (lf 2040053)) (node (node (lf 1695919) (lf 131952670539816) (lf 1695919) (lf 1695919)) (node (lf 8855301943827497287824) (lf 8633995066380284166208) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 52232775721031) (lf 1044942876427452448) (lf 52232775721031) (lf 52232775721031)) (lf 3211553)) (node (node (lf 50031738740763) (lf 117661971955796) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362575901) (lf 9150666041026793046100) (lf 4362575901) (lf 4362575901)) (lf 15101321431) (lf 3359067)) (node (node (lf 1008911880453079196) (lf 864783491727278120) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127008023044291) (lf 7231799291609604079624) (lf 127008023044291) (lf 127008023044291)) (lf 1117024664621465768) (lf 12080734260))) (node (node (node (lf 756683911430455428) (lf 128652189450312) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11879620749) (lf 1117009263874179126) (lf 11879620749) (lf 11879620749)) (node (lf 53331750395977) (lf 6125012668180596998164) (lf 53331750395977) (lf 53331750395977)) (lf 1007707)) (node (node (lf 14026940557) (lf 12885426230) (lf 14026940557) (lf 14026940557)) (node (lf 3557072917) (lf 963882476215304264) (lf 3557072917) (lf 3557072917)) (node (lf 1777753) (lf 7674701309857208188966) (lf 1777753) (lf 1777753)) (lf 3178801)) (node (node (lf 18143888236557) (lf 126458870415456) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592305) (lf 1103486372377247766) (lf 4362592305) (lf 4362592305)) (lf 1585320401457315920) (lf 3457381)) (node (node (lf 1351717) (lf 918826689671823400) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 7305649318299359805448) (lf 48933703852041) (lf 48933703852041)) (lf 1941739) (lf 1106020))))) (node (node (node (node (node (lf 155653) (lf 16644104312) (lf 155653) (lf 155653)) (node (lf 99517145063587) (lf 1035920280117870632) (lf 99517145063587) (lf 99517145063587)) (node (lf 58829979623499) (lf 6494001586253917896712) (lf 58829979623499) (lf 58829979623499)) (lf 1974503)) (node (node (lf 92368641532036) (lf 112156897542155) (lf 92368641532036) (lf 92368641532036)) (node (lf 129754184630436) (lf 1117012562409111606) (lf 129754184630436) (lf 129754184630436)) (node (lf 101553901283135817486237712) (lf 7231844334202947633172) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1999084)) (node (node (lf 14027071633) (lf 14630469686) (lf 14027071633) (lf 14027071633)) (node (lf 134152566751380) (lf 1053954470104891464) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526963769431) (lf 7969885243834116915238) (lf 66526963769431) (lf 66526963769431)) (lf 3375413)) (node (node (lf 10478020867438799912972) (lf 16107044964) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 106115691323553) (lf 1103472079396962336) (lf 106115691323553) (lf 106115691323553)) (lf 123710025179297) (lf 3424615))) (node (node (node (lf 1335431) (lf 864790093561856052) (lf 1335431) (lf 1335431)) (node (lf 783718705347707014) (lf 963869282075738164) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8634058124478159274122) (lf 7453367386077380771848) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175145137)) (node (node (lf 13758505101) (lf 1080992562758418538) (lf 13758505101) (lf 13758505101)) (node (lf 12819226795) (lf 102261292859450) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 7305703369191469744150) (lf 6107619411) (lf 6107619411)) (lf 3178765)) (node (node (lf 1220629) (lf 128655343566906) (lf 1220629) (lf 1220629)) (node (lf 8120606761) (lf 119853479051336) (lf 8120606761) (lf 8120606761)) (node (lf 1794139) (lf 1044953872617635888) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 6375596055) (lf 7822257242551085383708) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 134705745264708) (lf 14161633475) (lf 14161633475)) (lf 1603345245797105700) (lf 3473779))) (node (node (node (lf 4630618117) (lf 136348502523958) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824421) (lf 102259413696566) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323533) (lf 5903624713299868942348) (lf 130306155323533) (lf 130306155323533)) (lf 2007251)) (node (node (lf 1302673) (lf 11274731560) (lf 1302673) (lf 1302673)) (node (lf 132504104607919) (lf 954868679756546112) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308436063486509076) (lf 7674593216869081333786) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3326231)) (node (node (lf 10256632915856606773254) (lf 15033172040) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911276699) (lf 1080992560946430024) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034775) (lf 1044953873959813188) (lf 53332690034775) (lf 53332690034775)) (lf 3457357)) (node (node (lf 10625756967207516225552) (lf 963856087936204828) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 954875284410613892) (lf 7453115184498247565320) (lf 954875284410613892) (lf 954875284410613892)) (lf 15504007335) (lf 3506557))) (node (node (node (lf 1122439) (lf 116553870278663) (lf 1122439) (lf 1122439)) (node (lf 58827831894059) (lf 117653516124214) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966989007) (lf 7674539165976971395084) (lf 14966989007) (lf 14966989007)) (lf 8121147447)) (node (node (lf 3288473613) (lf 12080185396) (lf 3288473613) (lf 3288473613)) (node (lf 3959840803) (lf 8634031095177303195712) (lf 3959840803) (lf 3959840803)) (node (lf 52232641372183) (lf 7305658340891777351716) (lf 52232641372183) (lf 52232641372183)) (lf 3227941)) (node (node (lf 120407194837147) (lf 136353669906516) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732417495893935570974) (lf 1103472077786349576) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 14967070935) (lf 3277151)) (node (node (lf 2885984291) (lf 1008898681950617640) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575865442438) (lf 6051225685288554807304) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1630370142498865194) (lf 1105992)))) (node (node (node (node (lf 286731) (lf 1008892084880637963) (lf 286731) (lf 286731)) (node (lf 99517145063557) (lf 981883680853508148) (lf 99517145063557) (lf 99517145063557)) (node (lf 113813212455107) (lf 7674593206973476683784) (lf 113813212455107) (lf 113813212455107)) (lf 1925327)) (node (node (lf 352267) (lf 116557293060180) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 864793387868880954) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 7305793440084505690132) (lf 132506252353741) (lf 132506252353741)) (lf 3187075)) (node (node (lf 1543675923) (lf 15704342582) (lf 1543675923) (lf 1543675923)) (node (lf 4228309031) (lf 1008922871206674504) (lf 4228309031) (lf 4228309031)) (node (lf 66526426865737) (lf 1044953871946547238) (lf 66526426865737) (lf 66526426865737)) (lf 3522869)) (node (node (lf 87971467575436) (lf 136355548954736) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115624206496) (lf 1103486373316771876) (lf 106115624206496) (lf 106115624206496)) (lf 123709957996704) (lf 3441003))) (node (node (node (lf 1597579) (lf 918833285130780683) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 1116991671688036404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 1044942874816839688) (lf 42336231399437) (lf 42336231399437)) (lf 132506789224625)) (node (node (lf 7526974222789667537028) (lf 98966515908636) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1564847) (lf 1116994970222919738) (lf 1564847) (lf 1564847)) (node (lf 14295916739) (lf 1044942875756363798) (lf 14295916739) (lf 14295916739)) (lf 3326221)) (node (node (lf 99516339626131) (lf 116561118134336) (lf 99516339626131) (lf 99516339626131)) (node (lf 1531963) (lf 1117012562409111624) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002698) (lf 7674737351848366751806) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227975)) (node (node (lf 12819112095) (lf 8633913981795782049820) (lf 12819112095) (lf 12819112095)) (node (lf 55530505150531) (lf 134705745281094) (lf 55530505150531) (lf 55530505150531)) (lf 56631493189671) (lf 3408249))) (node (node (node (lf 10000343173) (lf 102261292744715) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 105557948629046) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062963875027697804) (lf 6493920523659648335884) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1728691)) (node (node (lf 1433739) (lf 112161460944936) (lf 1433739) (lf 1433739)) (node (lf 12953460881) (lf 105559827742784) (lf 12953460881) (lf 12953460881)) (node (lf 119311307415701) (lf 1044949473094664218) (lf 119311307415701) (lf 119311307415701)) (lf 3277083)) (node (node (lf 84023517546408279781031942) (lf 16107044936) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155389082) (lf 9150548943038434689100) (lf 104466155389082) (lf 104466155389082)) (node (lf 12913153249393488019486) (lf 1044953874094030918) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3342673)) (node (node (lf 123708011454623) (lf 1035913683047874588) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 7674512142180183867400) (lf 1630279) (lf 1630279)) (lf 136905372803303) (lf 123154362793995))) (node (node (node (lf 1122313) (lf 117656804573256) (lf 1122313) (lf 1122313)) (node (lf 12550791339) (lf 126450682888246) (lf 12550791339) (lf 12550791339)) (node (lf 1695947) (lf 7674566187574735667212) (lf 1695947) (lf 1695947)) (lf 2039929)) (node (node (lf 5435957257) (lf 123157382692916) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 9150548936441364922432) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 7674728330355460833316) (lf 119311441649815) (lf 119311441649815)) (lf 3260711)) (node (node (lf 6862900449933387776138) (lf 123159932829786) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575611) (lf 1103463281961631756) (lf 12953575611) (lf 12953575611)) (lf 14967038159) (lf 3440993)) (node (node (lf 12013838499) (lf 8043645199630836695080) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 6125039683181291503624) (lf 40136939708425) (lf 40136939708425)) (lf 15906726091) (lf 14228185172)))) (node (node (node (node (lf 548899) (lf 981877083783626763) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 8043618184630142189620) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206375243971) (lf 7231916385199915925512) (lf 129206375243971) (lf 129206375243971)) (lf 1080992568866095278)) (node (node (lf 1400971) (lf 119853479051275) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 8633941019886220738618) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898670284) (lf 7674755343157132083220) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3416479)) (node (node (lf 10403094675) (lf 12482838586) (lf 10403094675) (lf 10403094675)) (node (lf 4362526773) (lf 1080980466318344264) (lf 4362526773) (lf 4362526773)) (node (lf 136904298930391) (lf 7969885246033140170794) (lf 136904298930391) (lf 136904298930391)) (lf 3309881)) (node (node (lf 2214846491) (lf 8264952078723155656732) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 1103503965503078436) (lf 5033746499) (lf 5033746499)) (lf 7181475939) (lf 3408241))) (node (node (node (lf 7158066364012550996100) (lf 1116991671687872523) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 8265096207105371308084) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495237412451287052) (lf 1044943974328483848) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 974931)) (node (node (lf 385035) (lf 10469572636) (lf 385035) (lf 385035)) (node (lf 11215908654132681310224) (lf 8855392020763685584954) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14430134419) (lf 8191291199919214952470) (lf 14430134419) (lf 14430134419)) (lf 3260687)) (node (node (lf 117108525670533) (lf 126456722931776) (lf 117108525670533) (lf 117108525670533)) (node (lf 33539064422427) (lf 1117015860944044104) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610245066907) (lf 7674737355146901635140) (lf 122610245066907) (lf 122610245066907)) (lf 3408201)) (node (node (lf 14966579355) (lf 7527136358968959959068) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 134705745363024) (lf 55531042086981) (lf 55531042086981)) (lf 13208400238163494748198) (lf 3506553))) (node (node (node (lf 13221601413) (lf 954868683447631936) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289417) (lf 981890277923356726) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465227) (lf 7453151215494289850380) (lf 5436465227) (lf 5436465227)) (lf 958565)) (node (node (lf 1695879) (lf 123156577386536) (lf 1695879) (lf 1695879)) (node (lf 132504104607913) (lf 1116998268757803072) (lf 132504104607913) (lf 132504104607913)) (node (lf 1098995421161226388) (lf 7969849211738563002400) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3490077)) (node (node (lf 117658348609670) (lf 128656551526476) (lf 117658348609670) (lf 117658348609670)) (node (lf 4094124085) (lf 8265105231896812109908) (lf 4094124085) (lf 4094124085)) (lf 15101321435) (lf 3473749)) (node (node (lf 123708011454609) (lf 810740296735686696) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768226848774) (lf 6124994647185017716744) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 136355549880550) (lf 11275395112))) (node (node (node (lf 9740205152082650513412) (lf 9060515912) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879669925) (lf 954875276826345526) (lf 11879669925) (lf 11879669925)) (node (lf 1712209) (lf 7674638245168773726220) (lf 1712209) (lf 1712209)) (lf 16712106200)) (node (node (lf 9731940489) (lf 131953475846196) (lf 9731940489) (lf 9731940489)) (node (lf 4094074931) (lf 8855491103254022799424) (lf 4094074931) (lf 4094074931)) (node (lf 999917878962176150) (lf 7305703377987562766374) (lf 999917878962176150) (lf 999917878962176150)) (lf 3195179)) (node (node (lf 8043618172539877081226) (lf 131956025983066) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 972858891627593748) (lf 12819325087) (lf 12819325087)) (lf 53332690018385) (lf 3375461)) (node (node (lf 15235080355) (lf 92365688209448) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852101) (lf 6125057697579801018376) (lf 48933703852101) (lf 48933703852101)) (lf 15772246187) (lf 14630871130)))) (node (node (node (node (lf 1204357) (lf 1080956278874701864) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 864790089333997620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8043708269824413548682) (lf 7231979435594699227144) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 202317723467824)) (node (node (lf 81000833945388945089052676) (lf 128652189450340) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 954865381221662778) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898653840) (lf 7231862349700968775702) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3227913)) (node (node (lf 12013723795) (lf 119859250413626) (lf 12013723795) (lf 12013723795)) (node (lf 8120705079) (lf 117654455763016) (lf 8120705079) (lf 8120705079)) (node (lf 1117015867454570708) (lf 7674737344151785357360) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3277119)) (node (node (lf 2080595991) (lf 85766739247132) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 1103500667102363686) (lf 15235326147) (lf 15235326147)) (lf 15504007331) (lf 3506545))) (node (node (node (lf 2483101701) (lf 105562444922934) (lf 2483101701) (lf 2483101701)) (node (lf 3288670245) (lf 981883681524891700) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082829) (lf 1044949471886704648) (lf 114912724082829) (lf 114912724082829)) (lf 811091)) (node (node (lf 647215) (lf 10469802012) (lf 647215) (lf 647215)) (node (lf 11879702697) (lf 1053944574500438074) (lf 11879702697) (lf 11879702697)) (node (lf 48933972369477) (lf 7231844337501482516506) (lf 48933972369477) (lf 48933972369477)) (lf 3162391)) (node (node (lf 954848892909928580) (lf 13690830920) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550665770) (lf 136347495727176) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122060489179290) (lf 7674755369545411149892) (lf 122060489179290) (lf 122060489179290)) (lf 3195211)) (node (node (lf 1318945) (lf 8855301932278463594524) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 5460866824533992112136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257863) (lf 3391869))) (node (node (node (lf 73735) (lf 1116998269764829248) (lf 73735) (lf 73735)) (node (lf 1044928033423917192) (lf 1080969471201902646) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6375989323) (lf 1044916486805815308) (lf 6375989323) (lf 6375989323)) (lf 2007253)) (node (node (lf 7600842271574581133446) (lf 136350717116456) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466419) (lf 9150503900445091135552) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 7674737335355692335136) (lf 52232775720983) (lf 52232775720983)) (lf 3244321)) (node (node (lf 85231410240267290920763402) (lf 119860995244116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094074909) (lf 9150566962934502342742) (lf 4094074909) (lf 4094074909)) (lf 123710025162911) (lf 3391835)) (node (node (lf 1008911880453079184) (lf 92363809013800) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127008023109831) (lf 7305586267904576503816) (lf 127008023109831) (lf 127008023109831)) (lf 136355549880488) (lf 1105974))) (node (node (node (lf 79174032212100) (lf 131948912115723) (lf 79174032212100) (lf 79174032212100)) (node (lf 15906250917) (lf 981902372551442486) (lf 15906250917) (lf 15906250917)) (node (lf 62127843418185) (lf 7231817312605183361044) (lf 62127843418185) (lf 62127843418185)) (lf 1007675)) (node (node (lf 10805715081) (lf 589878) (lf 10805715081) (lf 10805715081)) (node (lf 33538661720085) (lf 981896874993221704) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348821) (lf 7305793449980110340134) (lf 53332287348821) (lf 53332287348821)) (lf 3211569)) (node (node (lf 15944730714125) (lf 128657893703776) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592289) (lf 891795197846405142) (lf 4362592289) (lf 4362592289)) (lf 1585320401457315872) (lf 3506533)) (node (node (lf 55528894308389) (lf 8855355982071061905448) (lf 55528894308389) (lf 55528894308389)) (node (lf 12101460473106039095364) (lf 7453223270889304653832) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 16175177933) (lf 1138788))))) (node (node (node (node (node (lf 286725) (lf 16643981323) (lf 286725) (lf 286725)) (node (lf 12148056227) (lf 837768490630168628) (lf 12148056227) (lf 12148056227)) (node (lf 99739700883462732043010058) (lf 7231871349203642138632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1974479)) (node (node (lf 1138699) (lf 1053954470104891403) (lf 1138699) (lf 1138699)) (node (lf 129754184630412) (lf 126450683117622) (lf 129754184630412) (lf 129754184630412)) (node (lf 101553901350691461298487312) (lf 7305631310497920057364) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1827007)) (node (node (lf 14027202705) (lf 15033172022) (lf 14027202705) (lf 14027202705)) (node (lf 1098977826827436180) (lf 1117004865827602504) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882121) (lf 7969903258232626429990) (lf 66526426882121) (lf 66526426882121)) (lf 3424565)) (node (node (lf 88521223397525) (lf 16643981412) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115624206496) (lf 1103500666699710496) (lf 106115624206496) (lf 106115624206496)) (lf 123709622460577) (lf 3457383))) (node (node (node (lf 1597575) (lf 864790088797028363) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 981883680853655604) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 7674728314962298044424) (lf 1679437) (lf 1679437)) (lf 16174948529)) (node (node (lf 10537246853) (lf 1117021359777448042) (lf 10537246853) (lf 10537246853)) (node (lf 1433771) (lf 1035930175722291258) (lf 1433771) (lf 1433771)) (node (lf 6107586579) (lf 7674701301061115166742) (lf 6107586579) (lf 6107586579)) (lf 3195149)) (node (node (lf 46732801122323) (lf 131953878499386) (lf 46732801122323) (lf 46732801122323)) (node (lf 8120705065) (lf 1035947767908483144) (lf 8120705065) (lf 8120705065)) (node (lf 52232909905947) (lf 7305793463174249873470) (lf 52232909905947) (lf 52232909905947)) (lf 3227973)) (node (node (lf 6375858207) (lf 8043618171436002656284) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 936857582399258694) (lf 15235375299) (lf 15235375299)) (lf 13134604253569890156580) (lf 3506547))) (node (node (node (lf 2483200005) (lf 136347495350283) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 963872580610506806) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886822541) (lf 6051198665889813790732) (lf 130305886822541) (lf 130305886822541)) (lf 2007219)) (node (node (lf 1433745) (lf 102265856147496) (lf 1433745) (lf 1433745)) (node (lf 12953460905) (lf 963875879145504832) (lf 12953460905) (lf 12953460905)) (node (lf 119311307530437) (lf 7969759136447480545306) (lf 119311307530437) (lf 119311307530437)) (lf 3162395)) (node (node (lf 10256777031044682629126) (lf 819272) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911211163) (lf 1117021358502264904) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690001951) (lf 7969930297422576746566) (lf 53332690001951) (lf 53332690001951)) (lf 3490125)) (node (node (lf 10625756967207516209168) (lf 981870486714122268) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 112163408068740) (lf 7674476113383164837896) (lf 112163408068740) (lf 112163408068740)) (lf 127008828350631) (lf 3539325))) (node (node (node (lf 1237127) (lf 116557292929096) (lf 1237127) (lf 1237127)) (node (lf 10994520702000933650442) (lf 119852807815222) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1712335) (lf 6125039685380314759180) (lf 1712335) (lf 1712335)) (lf 7986798679)) (node (node (lf 5435957261) (lf 112162266251316) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 8855392024062220468288) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 7674593222366639472676) (lf 119311441748167) (lf 119311441748167)) (lf 3162407)) (node (node (lf 120407060603027) (lf 119861129461846) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732417495893667069982) (lf 1103500665089097736) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 122610245099679) (lf 3318163)) (node (node (lf 2886000675) (lf 92365688061992) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 6125012661583527231496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1630370142498668586) (lf 1138760)))) (node (node (node (node (lf 548875) (lf 1116978478823964700) (lf 548875) (lf 548875)) (node (lf 12148056197) (lf 1008905279020384308) (lf 12148056197) (lf 12148056197)) (node (lf 120410416455883) (lf 8191102041038283653128) (lf 120410416455883) (lf 120410416455883)) (lf 1925295)) (node (node (lf 614411) (lf 1053958870366240852) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 7527136375461634375738) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 7674728321559367811092) (lf 123709085556881) (lf 123709085556881)) (lf 3227907)) (node (node (lf 1812111379) (lf 16107044918) (lf 1812111379) (lf 1812111379)) (node (lf 4228309015) (lf 116554944118856) (lf 4228309015) (lf 4228309015)) (node (lf 66526963769417) (lf 7674728333653995716650) (lf 66526963769417) (lf 66526963769417)) (lf 3178809)) (node (node (lf 86321998758028) (lf 810733698457960476) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953452704) (lf 1103489671851704356) (lf 12953452704) (lf 12953452704)) (lf 123709555343520) (lf 3457387))) (node (node (node (lf 1335443) (lf 98962757812235) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 7822338320538517733428) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 7674737322161552801800) (lf 44535388872717) (lf 44535388872717)) (lf 1085497268139327664)) (node (node (lf 253969) (lf 10469425180) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 8633995063081749282874) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 7674737329858134196246) (lf 14295916691) (lf 14295916691)) (lf 3162383)) (node (node (lf 117108525670547) (lf 117660629778496) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638710399019) (lf 123152013983816) (lf 34638710399019) (lf 34638710399019)) (node (lf 12765696389844703002650) (lf 7969885257028256448574) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260743)) (node (node (lf 14966595743) (lf 8855274910680699322396) (lf 14966595743) (lf 14966595743)) (node (lf 46734412161093) (lf 1103500669518282826) (lf 46734412161093) (lf 46734412161093)) (lf 65427854647335) (lf 3424633))) (node (node (node (lf 11074084997) (lf 102263910334522) (lf 11074084997) (lf 11074084997)) (node (lf 97318121808009) (lf 918839882200645686) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062962225558880396) (lf 7010429357724455305228) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 134155586912434)) (node (node (lf 1695883) (lf 116559507521576) (lf 1695883) (lf 1695883)) (node (lf 16174817457) (lf 1035933474257174592) (lf 16174817457) (lf 16174817457)) (node (lf 1098997070630109380) (lf 6125057710773940551712) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3293467)) (node (node (lf 86871553228934) (lf 16643981384) (lf 86871553228934) (lf 86871553228934)) (node (lf 102816283967642) (lf 9150593979034708475980) (lf 102816283967642) (lf 102816283967642)) (node (lf 12913148743045081579550) (lf 1044953874765119568) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3375445)) (node (node (lf 106113677893777) (lf 1053928081825792028) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687899719) (lf 5682272789415183171592) (lf 56630687899719) (lf 56630687899719)) (lf 132506789404841) (lf 10470088732))) (node (node (node (lf 9740061023700435124228) (lf 119855827861576) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15772016811) (lf 128649974579254) (lf 15772016811) (lf 15772016811)) (node (lf 14966972615) (lf 6125057699778824273932) (lf 14966972615) (lf 14966972615)) (lf 1693419988264583256)) (node (node (lf 3288604689) (lf 12080414772) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 9150566950839874437184) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631495) (lf 7674737337554715590692) (lf 122609976631495) (lf 122609976631495)) (lf 3309863)) (node (node (lf 8043492070650799079562) (lf 14630551642) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575599) (lf 666609718919331852) (lf 12953575599) (lf 12953575599)) (lf 14967038111) (lf 3473761)) (node (node (lf 15235063971) (lf 918826688061177896) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 7231844327605877866504) (lf 48933703852103) (lf 48933703852103)) (lf 15906726059) (lf 14228217940)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008898681950502923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 8264979113515059462196) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314784459) (lf 7305703361494888349704) (lf 129207314784459) (lf 129207314784459)) (lf 1974385)) (node (node (lf 1663115) (lf 1117012563684425818) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 8855301948771138011194) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 1044949472692011028) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3482023)) (node (node (lf 12013707411) (lf 112162668904506) (lf 12013707411) (lf 12013707411)) (node (lf 3691421737) (lf 1117009263874179144) (lf 3691421737) (lf 3691421737)) (node (lf 136904298930389) (lf 1044953872214982698) (lf 136904298930389) (lf 136904298930389)) (lf 3359035)) (node (node (lf 2214846487) (lf 8855247889082935050268) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 134705745002532) (lf 13356277955) (lf 13356277955)) (lf 7181492323) (lf 3441009))) (node (node (node (lf 1089541) (lf 1116991672963498036) (lf 1089541) (lf 1089541)) (node (lf 3288670247) (lf 954862083760619572) (lf 3288670247) (lf 3288670247)) (node (lf 1495239061920055308) (lf 7674755336560062316552) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 974899)) (node (node (lf 385031) (lf 112160655638556) (lf 385031) (lf 385031)) (node (lf 11216124835161333678120) (lf 963872581550260282) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14698569923) (lf 1044949472826228758) (lf 14698569923) (lf 14698569923)) (lf 3293455)) (node (node (lf 117110136348821) (lf 128655746220096) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576115739) (lf 126450683117640) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245001371) (lf 7969885260326791331908) (lf 122610245001371) (lf 122610245001371)) (lf 3457353)) (node (node (lf 12819095703) (lf 7822284264148849655836) (lf 12819095703) (lf 12819095703)) (node (lf 55530505150469) (lf 1103503968992739416) (lf 55530505150469) (lf 55530505150469)) (lf 15638257891) (lf 3187075))) (node (node (node (lf 11074183301) (lf 981890277923356683) (lf 11074183301) (lf 11074183301)) (node (lf 792726454291169416) (lf 105559827677238) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436465223) (lf 7674512144379207122956) (lf 5436465223) (lf 5436465223)) (lf 958549)) (node (node (lf 1433759) (lf 11275108392) (lf 1433759) (lf 1433759)) (node (lf 132503030800529) (lf 7822338327135587500096) (lf 132503030800529) (lf 132503030800529)) (node (lf 1098997070629994644) (lf 7305793446681575456800) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3522845)) (node (node (lf 1269787) (lf 131955086458956) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 9150593983432754987092) (lf 4094124061) (lf 4094124061)) (lf 123710025195679) (lf 3490133)) (node (node (lf 864779649745649808) (lf 8043591156435308150824) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98531217821735768159698950) (lf 6272568599774962565128) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131957033582760) (lf 11275427880))) (node (node (node (lf 9740205152083120300038) (lf 126452897726536) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 15906250923) (lf 112156897542198) (lf 15906250923) (lf 15906250923)) (node (lf 53331750412361) (lf 1044942875085275148) (lf 53331750412361) (lf 53331750412361)) (lf 136905574121688)) (node (node (lf 10805715085) (lf 136351522422836) (lf 10805715085) (lf 10805715085)) (node (lf 4094074917) (lf 9150639008433912496192) (lf 4094074917) (lf 4094074917)) (node (lf 972895731106496662) (lf 7674638259462424887334) (lf 972895731106496662) (lf 972895731106496662)) (lf 3244331)) (node (node (lf 1286173) (lf 136354072559706) (lf 1286173) (lf 1286173)) (node (lf 864796144299262110) (lf 1103472078725873686) (lf 864796144299262110) (lf 864796144299262110)) (lf 53332689952801) (lf 3391845)) (node (node (lf 12013887651) (lf 7822338313941447966760) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 6493992579054663139336) (lf 44535120437257) (lf 44535120437257)) (lf 1062978719843958954) (lf 15033491552)))) (node (node (node (node (lf 1335429) (lf 1116985074618007563) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 8043645206227906461748) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634004080183119200394) (lf 7305766411889671651336) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 202317723467824)) (node (node (lf 9887797105876965343236) (lf 131948912345099) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819243183) (lf 963872580610621498) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 7674593214670058078230) (lf 1728595) (lf 1728595)) (lf 3260681)) (node (node (lf 14161207443) (lf 123157785346106) (lf 14161207443) (lf 14161207443)) (node (lf 8120623145) (lf 1035945568885194824) (lf 8120623145) (lf 8120623145)) (node (lf 136354006221012) (lf 7969885249331675054128) (lf 136354006221012) (lf 136354006221012)) (lf 3309887)) (node (node (lf 4228112411) (lf 85768618295324) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 134705745051690) (lf 13624729795) (lf 13624729795)) (lf 15772442819) (lf 3359091))) (node (node (node (lf 4630585349) (lf 9060286518) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 9150566944242804670516) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871749) (lf 1044953869933281288) (lf 130305886871749) (lf 130305886871749)) (lf 679987)) (node (node (lf 81605370723245044590002182) (lf 128653330300956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 8855491099955487916090) (lf 12953460911) (lf 12953460911)) (node (lf 12544308436063486623812) (lf 7305631313796454940698) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3227927)) (node (node (lf 954862087519248530) (lf 14227767368) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 94905178124558541550665754) (lf 1053968763756265544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410617757850) (lf 7969930296323065118788) (lf 120410617757850) (lf 120410617757850)) (lf 3342667)) (node (node (lf 53330676293661) (lf 9150449837458353291292) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289283) (lf 6124949611188743929864) (lf 117111747289283) (lf 117111747289283)) (lf 15638257831) (lf 3416479))) (node (node (node (lf 188423) (lf 1116998268757737483) (lf 188423) (lf 188423)) (node (lf 1044931881915957384) (lf 1116998268757737526) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6375989319) (lf 6125012663782550487052) (lf 6375989319) (lf 6375989319)) (lf 2007221)) (node (node (lf 1187857) (lf 12080037940) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 7896161332227578953792) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 7969885240535582031904) (lf 48934106488855) (lf 48934106488855)) (lf 3277089)) (node (node (lf 85232590831888008332066826) (lf 123159530176596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 9150593984532266614870) (lf 1564735) (lf 1564735)) (lf 15101321423) (lf 3440987)) (node (node (lf 1008911880453062800) (lf 918826688061030440) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 963883583311200390) (lf 7674521149379438624776) (lf 963883583311200390) (lf 963883583311200390)) (lf 1925227) (lf 1138742))) (node (node (node (lf 756683911430455428) (lf 136348770959432) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15906250893) (lf 117654455762998) (lf 15906250893) (lf 15906250893)) (node (lf 62128917192781) (lf 7305604288900155785236) (lf 62128917192781) (lf 62128917192781)) (lf 1007677)) (node (node (lf 11879456905) (lf 13690830902) (lf 11879456905) (lf 11879456905)) (node (lf 93091568025196665124454420) (lf 1008918473160097864) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106603593) (lf 7674728331454972461094) (lf 48934106603593) (lf 48934106603593)) (lf 3244337)) (node (node (lf 18143888187405) (lf 131956428636256) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 134705744887830) (lf 35738356162593) (lf 35738356162593)) (lf 1585320401457250336) (lf 3539301)) (node (node (lf 55528894275589) (lf 954855486690852904) (lf 55528894275589) (lf 55528894275589)) (node (lf 12101460473106039078920) (lf 7674584199774221926408) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1974509) (lf 15436144742))))) (node (node (node (node (node (lf 548869) (lf 16644137080) (lf 548869) (lf 548869)) (node (lf 12148088997) (lf 98960878780468) (lf 12148088997) (lf 12148088997)) (node (lf 99740291179273090748661770) (lf 7305658325498614562824) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1974447)) (node (node (lf 106507) (lf 1117004867103031372) (lf 106507) (lf 106507)) (node (lf 129753781928076) (lf 128649974808630) (lf 129753781928076) (lf 129753781928076)) (node (lf 123709085573325) (lf 7674566191972782178324) (lf 123709085573325) (lf 123709085573325)) (lf 1818814)) (node (node (lf 7674638256168252833928) (lf 819254) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 134152566636692) (lf 963886874261880904) (lf 134152566636692) (lf 134152566636692)) (node (lf 53332287332425) (lf 8191291208715307974694) (lf 53332287332425) (lf 53332287332425)) (lf 3473717)) (node (node (lf 88521223348365) (lf 136354877866086) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953567408) (lf 1103503965234642976) (lf 12953567408) (lf 12953567408)) (lf 123709958062288) (lf 3359083))) (node (node (node (lf 1204363) (lf 98960878764043) (lf 1204363) (lf 1204363)) (node (lf 1035920284480454790) (lf 1008905279020531764) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388921925) (lf 7969876220142187741192) (lf 44535388921925) (lf 44535388921925)) (lf 132507057856721)) (node (node (lf 13758472325) (lf 1117024658312331376) (lf 13758472325) (lf 13758472325)) (node (lf 12819226791) (lf 1053944574500208698) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 7305793441184017317910) (lf 14430150867) (lf 14430150867)) (lf 3244301)) (node (node (lf 46732801187861) (lf 136351925076026) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405158271735988264) (lf 1053962166686400584) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 52232909840411) (lf 7674728344649111994430) (lf 52232909840411) (lf 52232909840411)) (lf 3162439)) (node (node (lf 10805829787) (lf 8264979100320919928860) (lf 10805829787) (lf 10805829787)) (node (lf 8338874188302428700867) (lf 1103500669249847366) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1603345245796859940) (lf 3252619))) (node (node (node (lf 4630814725) (lf 102263641669690) (lf 4630814725) (lf 4630814725)) (node (lf 97318121824393) (lf 981886979388424246) (lf 97318121824393) (lf 97318121824393)) (node (lf 1062963875027697860) (lf 6124985642184786214924) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1859795)) (node (node (lf 1695889) (lf 105564391079976) (lf 1695889) (lf 1695889)) (node (lf 11879653521) (lf 981890277923422272) (lf 11879653521) (lf 11879653521)) (node (lf 119311307530389) (lf 1044942876024799258) (lf 119311307530389) (lf 119311307530389)) (lf 3195163)) (node (node (lf 10256777044238822162438) (lf 15435874376) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 104466155454634) (lf 1117024657037197384) (lf 104466155454634) (lf 104466155454634)) (node (lf 105784551419033653416149022) (lf 8191291226307494019142) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178833)) (node (node (lf 106113677910173) (lf 1008892084880998428) (lf 106113677910173) (lf 106113677910173)) (node (lf 116561454579844) (lf 7231790284410349322248) (lf 116561454579844) (lf 116561454579844)) (lf 15503777959) (lf 3383707))) (node (node (node (lf 1368199) (lf 116553870278667) (lf 1368199) (lf 1368199)) (node (lf 10994736874783047434250) (lf 123151745351734) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13893198023) (lf 7231844329804901122060) (lf 13893198023) (lf 13893198023)) (lf 7986798647)) (node (node (lf 2214731785) (lf 116560312827956) (lf 2214731785) (lf 2214731785)) (node (lf 12148170915) (lf 9150539929242110165056) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 1044926384021225508) (lf 122610110881991) (lf 122610110881991)) (lf 3211559)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405487) (lf 134705744773128) (lf 106115691405487) (lf 106115691405487)) (lf 14967070927) (lf 3342687)) (node (node (lf 11208532131) (lf 1080956277062287400) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 6272586614173472079880) (lf 44535120453701) (lf 44535120453701)) (lf 13355992207350703931434) (lf 13691314252)))) (node (node (node (node (lf 286739) (lf 92362600939531) (lf 286739) (lf 286739)) (node (lf 810740302977712260) (lf 837768491569725492) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 129206509478091) (lf 1044926382142177288) (lf 129206509478091) (lf 129206509478091)) (lf 1892559)) (node (node (lf 1155211) (lf 1117009265149542484) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 7822284280641524072506) (lf 3288719399) (lf 3288719399)) (node (lf 132505178579089) (lf 7674737328758622568468) (lf 132505178579089) (lf 132505178579089)) (lf 3318163)) (node (node (lf 1812127763) (lf 16643981366) (lf 1812127763) (lf 1812127763)) (node (lf 3691307031) (lf 1035944469373550664) (lf 3691307031) (lf 3691307031)) (node (lf 123709622509781) (lf 1044942877098541098) (lf 123709622509781) (lf 123709622509781)) (lf 3227961)) (node (node (lf 87971467526284) (lf 810733699665920028) (lf 87971467526284) (lf 87971467526284)) (node (lf 4765294659) (lf 1103496268921569316) (lf 4765294659) (lf 4765294659)) (lf 1859683) (lf 3506539))) (node (node (node (lf 1597587) (lf 1053941275965161483) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 918833286741590068) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495239061920104516) (lf 7969885227341442498568) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1007735)) (node (node (lf 385041) (lf 102265050841116) (lf 385041) (lf 385041)) (node (lf 62126769446959) (lf 954865382295502906) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698602707) (lf 7969885235038023893014) (lf 14698602707) (lf 14698602707)) (lf 3211535)) (node (node (lf 117110136283283) (lf 123158187999296) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638710399003) (lf 1035951066443415624) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696389844702937114) (lf 7969903271426765963326) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3293511)) (node (node (lf 10671579287) (lf 9150422815860589019164) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 134705745313866) (lf 55530505183301) (lf 55530505183301)) (lf 1612353544697692230) (lf 3449251))) (node (node (node (lf 13221568645) (lf 105557948629003) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289445) (lf 954868679756480566) (lf 128104984289445) (lf 128104984289445)) (node (lf 1062963875027648652) (lf 7231790286609372577804) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2007157)) (node (node (lf 1302663) (lf 117659019165736) (lf 1302663) (lf 1302663)) (node (lf 16174686353) (lf 1053947873035092032) (lf 16174686353) (lf 16174686353)) (node (lf 1098997070630109332) (lf 7969741125347505913888) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3326235)) (node (node (lf 963857191810515078) (lf 119860458373196) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 855786745484361882) (lf 1117004865827799116) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025195735) (lf 1044957173836922968) (lf 123710025195735) (lf 123710025195735)) (lf 3391829)) (node (node (lf 123705863938193) (lf 1116978477548503068) (lf 123705863938193) (lf 123705863938193)) (node (lf 98530627489893313900199942) (lf 5903633718300100444168) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 136904835915945) (lf 10469212171))) (node (node (node (lf 9740205138888510980100) (lf 119856096297032) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15772115115) (lf 131948912115766) (lf 15772115115) (lf 15772115115)) (node (lf 1695943) (lf 7231862344203410636812) (lf 1695943) (lf 1695943)) (lf 136905574121688)) (node (node (lf 5436088337) (lf 126455917625396) (lf 5436088337) (lf 5436088337)) (node (lf 837768498751226002) (lf 9150593972437638709312) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122609976533143) (lf 1044953871812329508) (lf 122609976533143) (lf 122609976533143)) (lf 3326247)) (node (node (lf 8043618172539944263818) (lf 126458467762266) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575583) (lf 134705744805900) (lf 12953575583) (lf 12953575583)) (lf 8265145767599913156766) (lf 3490145)) (node (node (lf 11476983971) (lf 954855485617012776) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 7305631303900850290696) (lf 44535120453641) (lf 44535120453641)) (lf 15772442827) (lf 14362402902)))) (node (node (node (node (lf 1106053) (lf 92368305684520) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 8486340042399976734772) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416439491) (lf 7674638242969750470664) (lf 120410416439491) (lf 120410416439491)) (lf 24696987728)) (node (node (lf 1155085) (lf 123152013983755) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 9150449853951027707962) (lf 4228243495) (lf 4228243495)) (node (lf 1080978823360118928) (lf 6125012669280108625942) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3178761)) (node (node (lf 14161191059) (lf 116560715481146) (lf 14161191059) (lf 14161191059)) (node (lf 8120623157) (lf 981902372551442504) (lf 8120623157) (lf 8120623157)) (node (lf 1117015867454570708) (lf 7305793455477668479024) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3522875)) (node (node (lf 4228128799) (lf 837755296490635292) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 1103486373450989606) (lf 13624713411) (lf 13624713411)) (lf 15772475619) (lf 3457393))) (node (node (node (lf 872488965) (lf 105562176487478) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 9150539922645040398388) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 7969930263337716285448) (lf 114912724082885) (lf 114912724082885)) (lf 1007715)) (node (node (lf 385055) (lf 116558702215196) (lf 385055) (lf 385055)) (node (lf 11216124826914795094032) (lf 8634058113476532584506) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569875) (lf 1044953870872805398) (lf 14698569875) (lf 14698569875)) (lf 3326223)) (node (node (lf 117110136283269) (lf 131954281152576) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576050203) (lf 128649974808648) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244874) (lf 8191246189211708604484) (lf 122060489244874) (lf 122060489244874)) (lf 3490121)) (node (node (lf 14966579351) (lf 7896071240443822080028) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021381) (lf 134705745428568) (lf 55531042021381) (lf 55531042021381)) (lf 128108608643271) (lf 3219847))) (node (node (node (lf 13221666949) (lf 1008911876090232843) (lf 13221666949) (lf 13221666949)) (node (lf 1044931881915957412) (lf 1035933474257109046) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6376005711) (lf 7969660049559096819724) (lf 6376005711) (lf 6376005711)) (lf 958517)) (node (node (lf 1695903) (lf 128654135607336) (lf 1695903) (lf 1695903)) (node (lf 132504104607889) (lf 918839883811356736) (lf 132504104607889) (lf 132504104607889)) (node (lf 1761367) (lf 7674728328156437577760) (lf 1761367) (lf 1761367)) (lf 3178785)) (node (node (lf 50031738724379) (lf 136353133035596) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575925) (lf 1117009263874310228) (lf 4362575925) (lf 4362575925)) (lf 123710025162959) (lf 3539285)) (node (node (lf 1008894837821505680) (lf 8264952085320225423400) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 118211393151171) (lf 6493929528659879837704) (lf 118211393151171) (lf 118211393151171)) (lf 136355080093864) (lf 12080701492))) (node (node (node (lf 92918464454789) (lf 128651921014856) (lf 92918464454789) (lf 92918464454789)) (node (lf 15906201765) (lf 116554944118838) (lf 15906201765) (lf 15906201765)) (node (lf 62128917192783) (lf 1044953870201716748) (lf 62128917192783) (lf 62128917192783)) (lf 1007723)) (node (node (lf 11879456909) (lf 12482723894) (lf 11879456909) (lf 11879456909)) (node (lf 4094074901) (lf 954875276826345544) (lf 4094074901) (lf 4094074901)) (node (lf 999917328870719638) (lf 1044931881713664038) (lf 999917328870719638) (lf 999917328870719638)) (lf 3309867)) (node (node (lf 18143888236565) (lf 15033204832) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 1103473178237517846) (lf 1581121) (lf 1581121)) (lf 53332287299617) (lf 3424613)) (node (node (lf 15235113123) (lf 8265060171711282511912) (lf 15235113123) (lf 15235113123)) (node (lf 48933166948361) (lf 7231862342004387381256) (lf 48933166948361) (lf 48933166948361)) (lf 15906726093) (lf 15033524320)))) (node (node (node (node (lf 1597573) (lf 98965106638900) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 918833285130944564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058124478226456714) (lf 7674701293364533772296) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16175177961)) (node (node (lf 9731940485) (lf 136348770959460) (lf 9731940485) (lf 9731940485)) (node (lf 1450159) (lf 981886979388538938) (lf 1450159) (lf 1450159)) (node (lf 5839167571) (lf 7969759134248457289750) (lf 5839167571) (lf 5839167571)) (lf 3293449)) (node (node (lf 12013756563) (lf 12483067962) (lf 12013756563) (lf 12013756563)) (node (lf 4362510377) (lf 1117010363385823304) (lf 4362510377) (lf 4362510377)) (node (lf 136354476007638) (lf 8191264192615101841456) (lf 136354476007638) (lf 136354476007638)) (lf 3350935)) (node (node (lf 6375596059) (lf 837755297430192156) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 134705745215550) (lf 14161600707) (lf 14161600707)) (lf 1053968771877191842) (lf 3391859))) (node (node (node (lf 1409392645) (lf 6711328779) (lf 1409392645) (lf 1409392645)) (node (lf 2751766537) (lf 9150593965840568942644) (lf 2751766537) (lf 2751766537)) (node (lf 112713566560397) (lf 5534689831825006821388) (lf 112713566560397) (lf 112713566560397)) (lf 111830139851395718072385586)) (node (node (lf 1187979) (lf 136349911810076) (lf 1187979) (lf 1187979)) (node (lf 16174686383) (lf 9150639005135377612858) (lf 16174686383) (lf 16174686383)) (node (lf 12544308436063486623764) (lf 7674566195271317061658) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3277079)) (node (node (lf 954862087049461892) (lf 14362001480) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178115550791936065562) (lf 1080990361923141704) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 999919527894007962) (lf 8191291225207982391364) (lf 999919527894007962) (lf 999919527894007962)) (lf 3375437)) (node (node (lf 10625612834976808796176) (lf 918820090991411228) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111747289221) (lf 7231754255613330292744) (lf 117111747289221) (lf 117111747289221)) (lf 128108608413863) (lf 3441021))) (node (node (node (lf 319495) (lf 112155286896647) (lf 319495) (lf 319495)) (node (lf 1044931881915941000) (lf 112155286896694) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14027448523) (lf 7231817308207136849932) (lf 14027448523) (lf 14027448523)) (lf 8121147495)) (node (node (lf 1140957193) (lf 102266661453876) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 8043735284817523802176) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470535) (lf 6494001601647080685604) (lf 52232641470535) (lf 52232641470535)) (lf 3178789)) (node (node (lf 85232590957989897410068490) (lf 128657088397396) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 9150666047623862812768) (lf 35738356244535) (lf 35738356244535)) (lf 15101321375) (lf 3473755)) (node (node (lf 1335331) (lf 954855485616865320) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 1044917586049024008) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 58830516477995) (lf 12886007872))) (node (node (node (lf 92368171745412) (lf 954875280248963148) (lf 92368171745412) (lf 92368171745412)) (node (lf 15906152589) (lf 1035945568885194806) (lf 15906152589) (lf 15906152589)) (node (lf 62128917192777) (lf 7674539170375017906196) (lf 62128917192777) (lf 62128917192777)) (lf 208915397509180)) (node (node (lf 14026940553) (lf 14227767350) (lf 14026940553) (lf 14026940553)) (node (lf 99517816152213) (lf 112156897542216) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882133) (lf 1044942876830105638) (lf 66526426882133) (lf 66526426882133)) (lf 3260721)) (node (node (lf 10478020867438799962132) (lf 136354475212896) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362477601) (lf 1103472078994309146) (lf 4362477601) (lf 4362477601)) (lf 1585320401054597152) (lf 3359079)) (node (node (lf 10773132748219717271556) (lf 963862685945610280) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1663051) (lf 8191093033839028895752) (lf 1663051) (lf 1663051)) (lf 1941709) (lf 15704342539))))))
set_option maxRecDepth 524288 in
private def p24991 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a41ef414d80ca05320a9c06502a5020603180808157023c055415180ca05420a7c065029d135632d84d489a3196c26844cd8cb61332269c65b09a50c0e32e8302860f197418346718cb219c20b6c09102d905ae048816a82e302440b843e180d20f821f1c06907c50f7603483dc9b0f19746c34d7f873a35fa738c0ff1ae539be0278d769aab019c6aa4e6d8556382a378c6f104cd387670e806c9cd706a46ebc0651bad39a62fb86829ccf01940d4814c9ccb17fc1414e63852203b41be82b29cc301346bb4143833a017c18881429cbf161424c4e5d835a160c0eb4e5b8b0607621f2c06907c9389611b8e248e331af438c471d8eca1c7272cc19b0ddb0c3c3764e57862203a40d086ec8e7b1c7c39e46c58f6a1b126e2cd951b893956017801b078d0936026824c9ca706a406d46f388e238ea359c6f304d102f635980bc9ca30414727c46301b51a3e347809c80fb094c03e4083809e094c041407b81b6006403d4e4d8b0613d2725c7270d2d392636387289c2b38540e1407580b601d26f8cdf10179391e1498dc49c8b15d40e14e43820a390239dc7b70e753906049829901b5107e04a841e8d5b08e402d80bd0d5a1ed434b8071000a1ef2167c2cf01b538fe08081d69c7b016c71e4df3817a37cc0a24e3d80de001c1e74423812a108a71dc0670536036a71bc19d011238da71cc3110dd938de08783111c0938d606382d89c63114c02d83931c6138ce02d8e3187de0f42358c6b10179372e6e580bc8d631ac434d80708d6f1adc05e4e2f80b60512716c335065e3592715c69b0e9138a619c8d649c4f1ab405e4dc789c2137e26f8d648f7b371c10c479f8f7a1e7c31f4e2581d21bb2711c05b046600ec0364e218d361bf26e1cdc300e937e60738237051e1bb26eac61506ee0b62376c05b1bf21d943768217001e00146ea4df980b61a7c3608df89be337c410e471b8f221c6a37bc7650ded377e0498dde9c3f01940db84e9029d1c963d387248e631c7c398468f8d1e02f2357c6af0179387670381be9c371a6c3534143821e050a132c33704c9386625185430a59364e0338d929c2f022c1324e158d7a1b6a709c74b0e3e1aaa6dfc29b0445364e14d8dbe8eb71ef43ad47ad8f5e1eb235ac6b501791d3e3de874e8de31bc46c982b29c2307441c54e0f809203cc0ee4e0d809a01fa705c46501b53766025807e8de702f46ec86f29c131ed43784d99809a3662374c7a70dd1381e36d869b8f4e1a6a702c05d017a37cc0a547158f8e1c52352c7b70d49359631f867f1aca1e726e7c63f1b9e1dca701cd810b451efe3df867e9bff1edc3794df19be21ba26f6c1d107191b9602f8dfe8d1f1ab43da86a28d171b94376868b0d1e1a5c3978dec9c031ac405e4ded9bda01c2395c7a70e5537fe0f282189bfb0e4c27183d49bf7012c6bb4def80ba37ba6fcc06d0006050a6b9c04d1ae51bee04c82b30d4a1edc37d4079809601e26fbc09508be036a6facdf3017937be6f780bc8d7b1e9c35e4df38d7a37c63d386b09bdf1acc6c681428e031a3c3804ded800e0f4235dc7b50d7537ae02e803b01ce37a60368dc3817a370c34b46cb8f221b2a6cacd95056537466e886e49bcf066c0a14de586fe0aca6f1c7b50dc9378603180788d8f1edc3634ddf83d209c26eec0f507191c9e3da87269bb702f43638dd98f6e1aba6e5cdcb0d6905be048816e9baf04440a646bf8d7e1e443754dd5828601b46e9c6bb1ba31ed434b4dcf8f8e1e726bec0951af9373602e81429b97085c6e4c68f0dd91e263de87889b8f1bb405e868f0d6905ce04881729b8b079410b4173823205ca37cc2b3017a1be46e1c7b50d59370603382a71b7f079c111407f80c601fa6dec067054e079c11247978c321a5634a87969b7702440b946738cb6144433941f383e207cc3264db98cb61a0a6dbc65f0cd905fe0ab817e9b6b19b432886930f551ee63dc867e8f7736cc2bc47058cfe15f438287ba8af715ec6d9c7690d271a4c3dd867e8cdf19643374db18cb2129c2888135099d1c163de876883db19fc0f687049b5f0f641d347a18f4218fa3a8c7af0ea136b608f864c9b5719642e586709b531d343acc7c70eb119be2e5866e9b4f07442c64da59b421932161c2d70586036a6d1c61f0d053686016802f0b3d126e32086828927124c063849a9b3f195427e849f0979367600d802f0785366e1b583489b33018c128807e88370e7420d4d97812a119c1ce8422860319741804d958dca364e3da86f89b23031c06b81d69b1f0fb46194d8d8f221afa6c5c3df1b1316dc3264d8785ca0c026c2c0cd01a600ca6c1c6530b4e360633f877703db1ebc3df41eb83d607b43264d7f80d2119c1ee4d7d88d2108a6bdc47101b535e60d6856e9aef03ec0eec06300f507660ee80c303b119d632c86749aeb1964339424d80c603f4126807c9ae7018c128807c88370254233841a9ae311846b7c069072a0f7a6b6c06301fe01ea6b5c46107b935a62958d678cfe1d646b2c7c70f71358e3d587758f7a1dd26b0c6431abf17fc3414d5d8cf2100c2984d5b8b8e355254ac6470b920aa411149bb93760d441ac89ac937726ec1aa8a949ab312ac25680329aaf19ec170835f06a20cea6aac1ef054208aa6a9c6790a86128c2954d518a0211e41fd466d8ca219b25a6c47b08fe2d321fdc3cd07f5) (q (ReplayFast.packedGroup 6 0x119c7a24df5832a37d40a44f5183620d1415183749d5f02a40c74a8f871a3abc2c649a393460d645474f4f8b22168a7a6c49f09f612fa7a5c7650ee53d2625785388283044c0b5413d8282006c09e4f47895213327a2c39d07bd3d0e2d087710f151cfe02b83c487931cfc21943c18782007c1e44f418f461a5430e4f3f8eaa1e9279ec74308653cee25484ce9e730b941a64f378e9e1dd42d0863b09793cd625484d29e670b9418144d1894e1342798c7a30f0a179a797c4a7099d3cb632e86829e5709bc1a64f2983a20e22793c4150a6d1cfe3b3873e9e4b059c29c4f238ea212fa790c2d307193c7e36a867e9e3b1d9c3dc4f1b8a1212fc25e81230752063c22781bb08e615fa167c4a90a6d0afe15f82ce9e33181c30280db039212442c541cf8c0e036a0e4c1cf0392036a78bc13506093c5615586129e270b341c64f118e2a1b4219fc7b905be1c5419f4f0f8e861d7a786c2df067d3c0e04680871e053c2e046808b1e013c2609a83069e0f1eb43c54f05858a0e1a781c47d08613c062c985e69dff04d42674efd8bf21a0a77dc4a10a611b6604780f501b502660df86d901311ca620f8423072e113a352c6a50e5131ce07580df01d231ca77cc3d11c97392c0384ef785220df41b04ef585220df435a871d06c13bce01e83eb07a23bc6725806e809301240554625853e189423286129ddf04647334eed895e14da775c1af023205aa774c5ff08993b9e1868dcc810703f40414ee583420c446e64ee3895e153c29b41858226069c0c2816a9dc30394021842d01393b7e0b5816f024214da6e5c08900be0a5c0ce8dca9dbb17043264edb8b3e193276cc4ef029d3b5e2ac85869dab0e841cf864c9da71cc41e746b381160a5419b86b29da303f43db4ecf8ec6152a766c2391c8d3b2e25384cc9d9307847118dd1042d3b1e23783de9d8b01940da80da9c371564343409b806e0fd4216806f1c36026a761c1b702993b062fb85f48937126c2fa4ebf861e373275ec0191bc13aee14f80da9d730c2c7234e5380ca394a75bc3950b760f7a75ac6290d053ace13d86829d630cdc0ce815a86d30da406d4eaf853a06e472846b983721ae2756c13b0282045418045978b2e17d2755c0fd03b93aa61c783ce9d4f17ec3414ea58bf20a1a751c03900d939b60da80651cd91b6635286d89d430e6c1e34e1d806e05e470e4d7b872a0f7235cc2ab1af504a604c81290d721a9a715ce2b09013a0e7418e469d3f0c3c6f34e9d85be0cea313c6270d053a6e1ca84e707b93a661ca83c29d2f00c41e24e938e721adc34b87311d253a561fc80749d2701c400383ce9d2319643414e8f89c6052a746c4d70add3a2e0da814c9d131a6c0384e8788de35ba742c38f07a11c86390867e9d071bac38883269d0336042d24e7f9c8e1afc6f34e7d8556036a73dc7590a5539e635d8de69c6f0cac1bb83749c671a6c03a4e2f832605dc01c8e1c9c4f17e414246f18116078c378404d809a37821cdc39b073219326fec27f0d0537e60cf87389be301b46e98de68deb0aac1ba4045808a078c17c826703fe1b8c37a4deb851e08bc07180410df537166e4869f00d9125608184949b1f1d143d24d8b809a07723e3c6e91c8d1f1602f8dc48de30a3437846fb810e1bea347c0870d1d1ef602f87bc8f87017c6f847c180d2362a3dbc04b03b91a2e030868a8f6b06546f54265811609923d7c2971c6d1e9e22d8dfc80fb01a403e47a1832a38ba3ccc1951bf11e4622a8e328f1b0fe46c7407180b601c2036c05b00d901ce02d807280df016c03745e58cee17922f3c6770bcd178e33b85e28bc319dc2f0452f8cf214ba295c6790a55169632985a482b702240ad421780be085a04ec0870139099e045826682bb02240ae415f8112057a1e8c06107a102660438098880f023420343cf80c20f3a1eac06107a90f4e03083d28437017c10d421f80be087a10cc05f0431087602f821c829701740a5414580ba05120a3c05d028d052602e8148880b0234202409b810e026a3c3c47d085d0bf632b82fc8987195426144c18caa130225fc655097d09a6045826888130234204433b8cf60cea298c6790a6114b633c852c867f19ec19f433d8cf60cf225ec6550979169e32985a68b43194c2d045a38ca6168a03cc06500f11e0e3d787a08eef1ebc3c147718f5e1dda346c7a70d191c3e3d3870e8dc71e9c37146b98f4e1ae239cc7b51c4d1a263da86888e471ed439c47218e461c8238bc7230e2d1c2e391870a8dab1c8c36a476f8ee21dba3b0c7710ec11d563b887548e8b1dc43a247378ee21cda369c7710da51e163cc878c8eff1e643c247438f321d0a39ac7990e691de63cc87788d231f1c34847678f8e1e1a3b2c7c70efd1c7e38f87668e971c7c3a547138eca1c4a3b1c7910ec51c463c887108dbb1e4436e46e18f6e1b8233fc7c50cfd1e963e1867e8f471f0433f463f8f4a18fa3cec7a30c7d1a463ce863e802b1a4400a468d8d1a0052344c68900293876073805b1c3939de19b819d052a0d8273ac2a30c020dac1384e4780be391a6f3c10f00ba379a739c0f3009237826dfc0671b7d386633c8e189ad701a46b543058cba0c126adc0671ab5088e0338222883b025420e4421812a1082115c0670455089e0338226844b019c112422980ce08a2138c09304e1133e32d84ce87bf) (ReplayFast.packedGroup 6 0xd441aa89b4936f0d441aa89b6a0cf0ecc2d2506592aa0ecc4b04bef87de2fba818c273069940b6494832111c51e368168c3b0f1a30f24e4ca29161a049c4e4502da06240b24f6c3b3076227b2805c1212015418e35f814881e7078414b8216809303cc0245061895214e282fc1b302814176326839b20b7166c0195059872a35aa82bc391084e101204cc0b7015e05e40208098a0ab16ec763505381f60202828c0e700d9413e0808cd705b141360f3822a8c831904323824903e60a6c112504b8dc21b9a824c04f03b9411e07e9018a08b007c1ee504387ce30e2820c4a1097930d60f08c34887b009400b843d078936ce6d9857e82db14d40b6503f832a03b46f9503d81c2026269cc1a317e3138c0a24bef9a720fd46a44bed97da2fc41f38beea0770f9c5ee503986221e6281bc0e9046e0a3c39c8df30d2e000c03650359a720fdc6a5503387d60fc46a1503187e20fbc6a6502f83ca1ef2372c2930dc93b261198ec899af17f43414c35845e404a445c4cb203d21fe61a842b17892186430887f075e222a66accd507de335a816cd4907f2352a815c72d0e5636347008009028940a614b8e38997b065465c4c6198c232f40bd8c6898c305f40bb8c60a04b1aec6e650238bfe02a42274f7f83363dfa80ec64b09ed3be6653830f19f5338e18c87d28027004c0028ef88c4f35d4313806900ce018c00b8023204a14443f1901d204619c481485cb0fa633e43fc8f2d0fae083c0fd8ce304722fe2812d0250ce1409e2c885a0a04b409431390290fa608e481350298ba240743f150278c4e01a40338025002e1f8c1f783f5078e33ea812c7e30c4e019c0318025002e1fac80e85d10fa60f1c3fc83b1180a08d43118c12a0471fd480e84790bf61f9a5e4c0691792322e1f783f519152f260348063178f2f241f38bc6a0430c3c5ec501f804a005c1e3501d8fea11fc400501b893e12f2779c38f1de5341e0348065094e13d264ec7d3193a1f6a0a5c21f0d7e052a659c1670311327610987fc8c4f19c432c80d3018232743138498993b19c43ed8cb30d0a327267cc7fd0fc60f343f74ca58fb61f4c18a87d6993b019c64e830d061e33e264ec06700ca32741858ca49967019c032901b1a0e0c3c659501b81a603047e1501984a6020280bc2471bc200741114e3d8d3a1cb41f78e3c9def065c77b5015836a053c6aa811d0236170e2e1864ca0270a3c3de468b8d160862808c38f07d20f3a744ce890e91403e027807ea01b36141ef415d821a05ec0ae500b8a6636ea804c5631b75401e0f98222a00b149c0af50038336043c0a543a5874a1932800c115003a0b9c09c4fff8cba357a7fec66312193fee0e9848d0b153fe60c5818f022636ea7fbc46b0bde0e9420e4fbd8a1e3eb47c78e6b1f793fd60e4858a9fe71e8c3c285e09fe31e143af4fef82aa0cf23e6c7cd0fd6049c3eb4fed80ce089401480da9fd71eac3ba85a09fd3129c3264fe787623f962c985a09fc712bc29b8f4509ed3f861d785a09fbf06ac7b04fdd8a0e3f6e1d88f369fb31e4c30e4fd7885e3f563a2877a9fa71e8c3a184349e87164c7a185e09fa30ba409783049b1f363c3c34fcf8b2a17827e6c5ff01520a122cbc0950126165a40bc8171f5e206e2ea8670902f3ebc40d8faf012a023c04988071f9a3f3c2fc85f5102e0a14143858f055a07e430c88410b453f3e06680cb0c253f3618e87dc90831dc43ca481b914e210418e881a9f97023c04982c51f93081c14048358c1208aa406c835024e203264dcc9b061e33827e3c47b0c2d3f162c886531ac938760c98e1c9f87188424c47bb88fa1eea7e0c5191ae93efe2898d749f7b129c2ac84f29f630254047802b003217dc7d84fbb8c760c1c09184c09f730ecc2d04fb78c7e3ed63aa84bc8bc7164c2f14fb38f5619b27d8c3c708991c1e3bc87069f5f023c04982cd1f313e9604780911f493eb62878f2e9f5719fc36a81809f53164c2d14fa7812a02442a9853a9f4b07440c5452b880614aa7d0c09501223e823e8c7d10fb2049c3f647578e161d5a7d1c08f0122062a7d0c4a90a793e7e01b806c9f3b16d43264f9b8f461a5430b449b8bf2126a7ccc5fd05091e5e3cb87a29f2f1e8c3bc85a09f2b1e142f14f93840e0a1a7c8c24d07193e3e2ac85889f1b12642254f8b812a02447c4c4af0a793e1e01380c90299318e0be817718c53e16156861a9e473c8c3df4f839e7e12f24fec6510cda1eac3ba86930c6e168a4fac2a103de08924f7c29b03ce090c11241f793fa27d41d789ee83eb07d40fb864c9f03079c12282248d13017c0f086889eff043c6f94f7d9e92108a7bdc08d08b61ce27bcc297034a38027bbc23303c207fa7bac5730a953dce0d8834502d53dc60808f6f8356036a7b6c101035a036a7b4c46f07c533de0d5829d07060dd260ccf69183208e467b4f6b81f601327b4c2350482303a77fc4af1e493a8628784a71dfd16962c985a49103016475048619ed221841d888809ed30ecc1d688729ecf10a42138c4e9de3186434a87b09c973bc41e745c1820603d462a43d388aa0fbc72583d287430e842e083de9ecb015409f4f638b8e08aa7b0c0930546036a7afc10b021e31027aec11f1b7537ce02e8df29eb701640194267851a078c1334f59844a00746f04f57835e3d5608c814e9ea7139c23683e29e8b))) (q (ReplayFast.packedGroup 6 0x41dc2d35103876642ea880c47b085d3cf679e875ea1ff014409f50fd8552401a87dc3ff1f9d43e618e88f88f371e6c2bc50f788d2107a6b3c4b10c9934366b38d0ca1eb1d64296479b8ede1e6a879c47d08f22c4a878c053031943be234841ca1531d0c3a94d0d894214b2570c4a11ab928fe284850b128528de8778ae0946728cc5158a3f0a0e28da519ca331a1a42a2519ca270a1628ca877c50d158540b6816894ca1070c8419188c69f1b25fc5dac94d0a0e258a5c3c31f11b520c6841883096bb143449e4b55811e025405f80cd1f192d4e5a98bb5170d2d4e5a990ef16b92d4e5a98b550a0a2c2a877c4ff0a162c6272bc2971cad2d7659984fd16b943b628688e2a1d711ac20f4a098cc6198450450e985ca04d418150e791d6140c47450e583560622871c27d0719438628f84cca1bf0244049834aa1bb11c46bc49678a06143449f41db817e03240ed8fa285db250c282896685d70bac1768032a1b70244047818ca1af23e418a88c6a1ab198c3308a50a107435c86a4d979b2e107c84184f6a1b30dac1c450d786ee431c189890ea1ab431c49c50d38312063407a81da90b7216c22650d1920a0c4c49750cf8f721d646ae50cd862e2412865c1cd071543262e490b388de0f726a3c679216534fe1cb8420987334fc6a383eb18712a0e5418aeca18f0c8418b88f8a18b14342d18d639ac619b2861c649068d430625484cd1e760e5c39f50bf80b201542694ff38ca63fca85ec5fb1d2142ee7da8fe4a1730ec47f38fb59f6a1dea5adc4a1093e2d6a7b8c3b31ee142de27c8f82a16b0ecc1d88b02897b141c1d884bca16712847c150b187663cda857c4e318b142b61d78a20a15730d4623509ba1361dea7f9c3ff1fe542a62868a209f0719547c150a7862e242a852c48b0b15428e161838ca143122c2c34fd58ca63fca3a0c7410ee216821d2c4331faa3f921d1c3a30749427e2e88670a0cf1dc4833509d8b1e193284dc755098542662398586a12f14842785095896e05a429c509388be1072848c2c90c593cfe79f84c2a11f127c791508d8766406a845c39d08ce1072844c6770d252a0e1898a82a10f19dc2c98e029fe719dc2c98ff2a10b117c24c4f0786aa263a50dcfcf1e0e36da42dc42308be113a41bc837141e0d4450d483786ae0d4c545481f95960c6c5344721903e1c8442d8317106d420e06b814ca1031e147804af1803e083a544caf106362a22529c31714a541fe1628288a0fb12c40194a0b8636282a83dc02f003e04fa78dc7ab0f661d3c3b78f1aa0f3130483bc7550ef541d623582a504e200c421150738a1225ea82bc103093140d62398616a06716447cb50178f12402e3c986169d37165474d500583ae0e327f4c10505b13de614b86ec9eef053427b4f75896619327b8c4a11df636a425e4f6387623cdc3d54f3180b20f1a19fc657067d27464e8831d14093c361a98f0c90870b2c144472186420c4c42143818e420e0278ec2a504e13c2e1e685ae9b3f0ec46cf4f0389f235d2773c657024e3c8a4d3c35306b6269a6fac05d1be93a6e33b8f30943306f46d94995932a0d5450c4e59863a237271ec3170646230a712c50709f62b126f2c2cd070d37160f782a104e1344606280c304e200b40b54bb58a0e142427d8b1e970f258c2818958970b2e142b98577170d20c647a882391c20c6c46e433f86a619ec19f481f904620c418d881e970b2e142ba8bb49a1b142447a46b3833a1aca683c2391cb11bee07186fa98230fac6e24bef81d638f2376c2390dd9228602f8f78913b115c7ba43d381d60f4a44bc0ed1bc9224e1478e24912311cc5f7417f86aa05fa442c29b202d220e819903490f7067c80248598cb63fa242bc03b1eed215614e8f70909f0684773409b81ca026a132c29504c91e9e03087a69097114c82b416d836605b2424c2a91ec501f607e807c8c8306cc80545b98b721902417c5111a0d20ae02c83c4902b344468683eb182102162fc80849027107c20e84a9072e134a405c46b08391ffe0b3853a8bcb11c41e4c2a501b502161e480850bc9179e2368e9a8bcb1794415808d010e17f444e8f0b0f1e1d1421983af10f517962fe88a08a6311f42bc4085879202142fc87fe810b220c1a9835706b620ac0468087011614c42f3878b0f1e1dc43a287611e0610c4239847b010a179442b884910130dac34347cf83a2162a3e5c16720c117962c5884f03a21f3a042c35306ae0d6c044808d0a8214bc442882f010a11c434285e50f96215c4058849112220542b48167058a0d2c1c581cd04d6036a2f2c5531012215440982c51c2114c6044808d011618ec2c9884b10b20dac34385e50f1e1d143b08f030a62221644288969107023404585e50cee195c78e482b905617fc44148858aa6224a417c1fb0b4520ae2fc85ff0cae221433b8f0b0b261e2c3c287710f460bd42d148278a2a35d21e4c827011a021c2fc85ff105a20bc41583af07923c2a838c5cf0ce141be14d82289e5f044400d802f1e5e0f1a836c1e7044d37161c7803d04720c3c03986970e4e378c1e880bb043902b61878239021600e48368dcd016e02b46e2821ca0db00e411c86c11b1a372434e821d015e01b26c9cdd300dd090e1218d928d1711ac15285f30c25004e009868aa0d707841188216a0d312bc2b184f0936b158c7a449a39346) (q (ReplayFast.packedGroup 6 0x3eb4287923980ae1332295c4a30a550d1e2fc826f06960d1c324811f02da17d291bc6550cae239a91ac6230d1548ce08981170a7148c604982a5236148be45888bf063622b262ec17d02ee3172916d1110c2532ee23083e2990b46943434c838b0e040c2c44c818a2a19d262fcc5f02f605dc6334c5f98be05f465d4c7d98fa314263ccc79188d31ee63d8179190531f6642817918f931e663c81791901487e01d921ea45700ec0375229846e392a913c02b0789489608a8138a44706c41a28edea44316f41124e219c420aca703ce0700d9487e11e806ca43b1a0c2208eb52437041424b52198cc6198453152178186035c24b521582d6484e00d9208a4230b8419e520f862e23ca906c1b302d5482e0db81528de3312c62286f11891482601783c4a40b00c40179204a40f03f41c6520585de0e6a70ac1951c2a3732901c5f91d21399e733801b00fd48060f782a1044547fe07e829b05b1434e86981a9031147f6025813ea3f7119c1ce83e4a3f30e5c87751f79c1e09528fac5fd050547ce2a98538a3e304440a851ef855208a28f6c1b502a5380e229848293fb194c4fe86310c5e380a8f5c1351e7547a623d83af23cf185c42085a0a39b358c2d346f981e2115c37c50178b261de43c291cd0b453bb680b85e08f0f158c77644fb89f61e1c854901aa3cb069c0b546b180b61ac28f1c1f3044d3b361878ecca303068c26d9180a02311748084e4f81fe018c0dc8e4ea3c3024c15080daa3ab11641c983ce9d1f068c74751d186aa36d2068cca50fde1f5c3fa80d301a2474440186590c4e19c46ba90710ba215042a187f10a32184c25491d4a3bf03a403851dd86361f6a70cc1571c31476e16f8353067947662ee8612a3af0fac6a051d58a6e474e2f586828987049c26151d1862e1f6a8e7c2db0d2147362f181f904c20a0a8e5c0ab0511224e1878892a39302a477450758be641d277ac1971de9471e13187c4a057017481551c5861603ca8e1c3f5007a01ba725c6eb0d3a01b4002821897df2fbc1f78d8d0f4200440018e4aa38302247bf51bf85960af406d4d9d80ae367409d51bd85561a1a8ddc207060146e6082838ca36f18941c243c380ae0f0a8dac2e9060546ce2af858aa363040c70551af83a646928d6c67b06aa1a4a0e7c605039d46ae1038d86a35346943438389234f0e1c7b6c29f1ed946961b7836d01b5468e1b6829f1c2146862a9858aa33f0a2414382bd04e1467647383231199210e0508842a337024404a853c9107220c61e47f78fee14343f251998d8e1a628cbc50b127d46560e8818ea32712842605191839a0e328c7c4a9095a36ea8c6c1a71b753d960c7818b02263d928c5c057027d45d67c5916f0065457625883a6a10733bc61e82331a152e1e5c39175210645728c4d0f9118d275e2a78f4893a7274c28689d6a3070244049834ca29302548c1416582ca45228c3c1af023205328c2c1b11b75460e1cb8032a303042c0a2517f859a0a228bec46f09ed3a761a98e9ca2f70a8c138517989a645de3258302a2eb420c470517388da0f7a8b8c4e31efd346e19b88c49a33305c68c83eb1a3545be25b816522de43bc29e516f8a6e14e420e81651b0945b60b1853892cf0e548b342ed92ce0bb28b5c11d0c9945a60958032a2cf0b9c1748032a2cb24f42848942a06f017c81b5163855208aa8a9d15321a544fe89f8938a2c302a4225515f91f614144804a37946e2b4c573850715dd28de51b850b0a122b221fdc47b07f52e1e47a8b871271457619288c0a2b724e48acc90f0632236a8abc31b064a230a8aac31f1181045608a81170c99454e0d68188a2a3044c0c5514f83ca1aca8a3c479228d4536050818aa297072406d80a11ff1452625b8538a28f0eb42838d3c86d30d9c1b4513fa27e13fc4964f259e4a1ffc6bec4b508391ca62258729081635f28a2c8ff0626239a8a1c95f0a1625228a0c50b12b144fe561850515b910e621c8682995312743cf4ca792c6253427e896897b332a45ec83ef194d44f6487831511b53b0e27a8ec309e1431e2c98fe09047431c411513b82ce14f289cc5870b1a15740e45137872a0f8289ac5930bc144ce12e8d8b04ad44c650e830095d3128424f8ae8a24723fc3359122a2570ecc895512f86d6386a516d0ad145943d687a87b8a25b0c045104a79a24629e2895c3b116091d762c9875ca2530ecc1d88afa86e30dc41528346891b123424380daa1ef241c18b88ec94770c5c51d4d97a1ee365a7f8c5e11fe214ba867c677219d416e3268a838b32416a53dc3bd09a5294e330866314f52876101820b006527ae4f5831b13c1282e50e8321141528765298a1c947b2a0c51e4f958ca619dc7ca5127863624aa88dca7922462b9a3aed11b0eb9419e329867720cd449624f9102a22f1dd43a78fa9222e12fa891c31b12c5181e30382c32197432c06d512189f21d54820511f8766447a73dce7b0ee5447e1d88afca23b194c701511b85ba19a43c147378e6e1dea3b5c7710ed5446627d908ca22f048c0fc8304a22b11f46d950d78ca6360218fd0d706260c7c4614d818cee36047f2511390821872805c47f1fba402a7cac7a30b263e52109c2130b6144462388686897300c425c510f88063f52833d0670f7d44361d88a1ea21707e46c3510987360f12843c653210d441e1d99041220b) (ReplayFast.packedGroup 6 0xf9c5dd8e6f189d2e6e6f38c408f7b022c817421d9c961b7437681bf187e05d410e830b189a1ef404580891892310408c8f728f7b1ce43de8697000a414210ec21d0f86378c000925a972f116422a8c5318aa02547274893912630fa5cace39187d2e4e5b58682972308f46224b8f9ada2eea5c6ce4d09ed2e2e050818e956f2adc61383ef1a792ade1f383eb186d28fe33b8ab692bb3e348b28a3f0a1a2572327c5fd0592193a272c4e50c9913b627681f295bf2b7c56a852b15b92ade33c867b156d10ae5c58c93085631525c5c42d084e314a5c3c0eb1d122e1a5c4c23900e92e1e2138e029707013c6f04b7f85920b3432c865d170d28661ac8a1896fb37cc8158011079d2de6673823f181d2dde406864c96eb047c0b5499f86b20d444cf4b6f81fa41225b3c3ef07ce30aa5b2c13521b52d8e19088288aff11f42bf4b61893e13fc25f4b5d811e024c7c9438186a20e020bfcf1f02fd165e2fc8596946b023c0498f98945f05ec6324a2d98c231f23d3c0bf1d79043e0cd810f09c61e9c3968d8d028925e604980911e71215e3d38e4910f52036018802f05dd1e5e2fe8e908e4300bc25a86e18a7a483429b46999ac63f92340c40d0aa214da07bc0f70155193e103828287a719443cb41c59c0e071201cc3d30072193a22fc65f11dd00e6340865d007222e432e8039055a1a041e9845f0cb220c446e8f210cc623cc085cef10cd901ae1bb883080731a041e982f9007201ac0858b771729042e12686e080d70c8c17c81230cb619748ce81271152063c739872080731a0419183d30246196c32e803900d646740938279031e22a2035c0390d020c8c190831707a6093c34c4039807201ac340832306420c5c17c83d308be2e0c5c88b8f1c5e039c8288b7f02161a747ab84e90dba2e4c2ba819903851a6601c8b891c5e41445c086970d7625e48c38b7c8d030f4c09186590cba23d417c8857031e1a04707880d0d3209e45c7480d8246197432c88f510ae063c390c27916c51b861278b668d330f4c32e865911ea0be434086590d320fd44a646998cba196447a865b0246215c0c78eaf04f20f045c6468187a6193e32e8659071a20c21e9c6590cba193c47a864f0d020f4c42b880d0cb2196c32186e1070e06ac0e881cd0a42469c34c872101b5215e32c9253024e22fa34cc0d901aa1a62340c64f16c9042e5b1810b16e9193e37083d308be193c1c386590cb60db4516885703a207342908680945b0e1c1b5865d21ee06ac32c865b0cc60c5c47188e711be0ec433d8685145a14840e891d1115528b63218ba109e63cbc0a648578cb6197446e88ff024e22b2390c46f22211a668d38e7c8d03190c34284f309e23e1c2378e528c9f19745ae88e887a70f4c22f869910ae1a045db82f90cb2196c32e864f0e4213a44b185211062049c3e788be8e431c8451a824316ea0c345c5464f87a6193a085cea30216374c0a3464f8cb2243a1e9c6990d020be41e9824d17290f4e3408323062e117c34c8857176e0bdc3278b6117662d9c01c80eb1d461a5c35d897916fa13ac5d583ef07a6498c4a246818d32117c5db86991766215c5bc822d0cb2196c340865d0a42160c5dc8b9716ce39bc7078ba316de113c516842d221a28ba5cbc65d01d63a8c471869707de1aec5d584eb16fa042c0d1814496f3495c32e88b99cb2230242bc69908be196432d88b910ae074428d8bb696cb19644b446998d32196432e88e912d22d7618b890090af196432e88e912d20c8449641538352054a34ccbb50492117c129824f0d32196442b865b1c36148242bc3830dc3197432c88308d332ec45cd8b65172203ac71182f90d321b8442b4a3596ba2e5c1878b788e43040432c865d0c8606ac1c18a35053a1c8406d856b22f92ed632c86230bb52dde8238b6296bb0c341858b7692f3042c0a3488983c208cc10d47d1a37e432a22fc8890fa2117c28591970fa213e48d3865b24aa45924acc97712f1117e32c865b176a196427c8969100649544bf443b887603e422f84969113196c32e88e71112196432d8b5d12c5222627c88890cb625644ae48898cb6469c4444959a4c2196c4ac526189f2196432d926112c5495670d8ed71f1e0aac92a91b0a4cb07442c452638f461de417c8f4ea4c31f4432d832124be24aa6e7cdcf0b41497e70d8ed71f1e0db41b791b0a4bb2c2c09389c6a4b71a5c036525981d6470a8c1c6590cb6197458a8a2b024e273a51ac6450196460c1ba4a2d8cb619745168a34a4af196432e88f4a4ab190c0d681a909e5494e32c865b12c51f46091865b0cba1f42447c14d005a08aa406c1230cb2196c32e90db101a223a8d3c64300ca01a427a511188e213c23e8d0db0fa122e632d865d11d222e409389589fe3100c7f842138cce084a86cc36b22221a1c8d390d8a4a30b1c144524f855a405a29fc53f1dd613da926c4e71afd25de926897f0cb225da926d2470cba25de4bb8682a4970b14924c36b070d417e29e905f0a6d25de2ff89769a773cdc7d944218bba100c2108d3a9d2f164c8f4497b803a3a5a4bbc9770c0625f42fc897b0b2625448f48942a48f4334475524587120e1c7b6c4711ed9490e11f82412227444c2d352418ada1a1a91fc19b03262f3a0e0c575038148f690f823d1c4139ee2508593076616842018e7aa4773f9c2858d629f5b)))) (q (q (ReplayFast.packedGroup 6 0x30fa0efc3e318a105160a28e4d177505161a781450352310c07381af188206d46268de701aa01b434b8e09044648040ef826518910d3e06a803b188a079c11141459a36030c00e8de1069e051461f434f9a36310c0d58c4d034e31046f381f103de0d3c62441459776379c0738d1b03ce311401d806d0d2e1a7c35d8701028a3134731872c828b06440d886d11ebe0512746c03b188939fe06b80c3208a37825dbcbb718b5379e6f3822d1c9b030c0404de781aa2eec62d8e2f1f02099a68dc0d51c0d0d3e1a78d1a8e5b316c6f38c4a89b31364808854b0ec61cb2722c6970d76213a70bc30d1899379e06b80d50c4616f430989f51d49303e0dd8c4d0486312c1c2837d061a23e2447cd7b189d1c4e3688c3e8de737845dd46d19c5e135c01883e11ca631421b1c28d189638bc7264267847e31120dfc22d055211cc1258249048a16f45dd8c4b18e6311401d81bf18a20fbc5d986970d3a382436e826701ae223c2388c4318b206641bf8e4484cf312c15486130bba099c17acd55189106fe01d85bd08e611bc6b78181189e17741fa8bb30d2e3824391826718921a2c629842b08a60e442034181855211bc309414980f6310c0778063029216a462d808318a6060407e8c4b051e0dfc8358c0f0dd50606235809505561ae406d8c590362138c62080891cfe3dfc624828f246a312a0a4c1e100f6310c0ca806304361bac6c68c0f029237341bf84e31ebe312c62c809101fa1ae20a9c07b18860654030815318aa11540778885188e0604116823b18b6312c07e829b1bc20074910418180c201ec621819508aa03bc4428c47061a0dec60786f30d821af438e87130db60a5419381bf18920bd40f78181011202f41488c4b048e36fa0c0c1810da21c5478683628de701ec621819500c205246e684e300123d7c62c80bd012206cc1488c4b01fa1bca607c07b188603bc0ca8b6916da363436e87111bce06fc193835b1f55221618681e104620a5c10b86eb0dd2363470080091b99054e186807b18860dec0ca8885188e07841188297042e054c375488581fe0c3403d8c4306f60d7444249d98b7a27d2442c07b110a312c1c2823b1cfa276238dc30d187d054e38d836480f7316c6078c5100f6054c6264c0f81f6415415ac01f03b9054e6078c47056a414a03dce17188e414c1298c4b00f611940a98c549d1341ac6224e1781f6385c73e8de09c2f385c73ec24b18b5385e00e82a71c0f38bc1124bb588de3142196cf4518a50ad607d8d73188a08b48e286e90dfa1bac6c686e71bfe094c625837906160a5c0f082b51892024c152832d01ae069c0d48bb51c0e3102196c2a5012603ec031923118aa054c06d42b596d22db470b82b505660cb40788f9a80f703ec03181ab055601ea0a5c1a100ba0c440058e011c0a1ba4007821e80170024005814a809b022c0f28c35202631141168237009a2eea739cc3f0b52135c0f28e7305563132739c28b03420c44831821e9cdf07745dd4e598b8e3142729c4e318f9393e0a7811b22d508ce0f18293046608626e8cdd100e1393607e8bbb0202310c0828c5501ba03147268c471ca6393c1154e5381ba03f45dd81011886393462380c51cb23144729822a9cb3040462180fd1776065402d810518aa03741f78bef09c648ac62c869b052a3192729c031018e0f7a727cb6b08a6115422b8c5318a2316427691fa9c9b065414986ec9c6f0a3491e8e371c2d392626b84e3184d390e0d1819f033230fc6208eef188538e66aa8e2f8b7a316a703d003187d380e2778c589af31bb46234d778b8a19326b1c5dd04e1339e00782189927018c07e80da852b022c14a8e0093d31774378484b851e0a4c6258e431891065e1cd8f5a81070184229808d01de065c1f383ed009e313c62b8c590106312c61b89e91c021ce4357872b0dd21cec42549e9832206540c98c3f188213a47aa419781de0184229808d208e312c61b89e91c02065c0cc8c4d18fb1a1462c49e988a61cac8ea84d701de01840468c3713d231640cc857509c602f461f87631eae3104293854893d327a46cc8c4493d30ab437481bb18fa0dfc11d89e90d0a0e12425c453011a36646228ce718a2324c63e8571201e020462780c3018e0f9c42591d50a463a32673cf530b5216fc8554c939b323114229874718fa403c6278f6707ce120263ec22d0496311c8e28c658d0a313261bc28b051a0a3c6248c4703de092c910404f9762310c2ba8199011a0f9c6278c5b0106312c02780ef08aa018403f8d99045a092c6228c4703c20a3c80980bd079a3b3a0a9c28f08aa018407880c708e211ac62c8c53011a054c62181990aea1ce43a38c3707ce41246274c6186fe070a61bc455090241247b34153811a11540308bb102a61cac70081a3033e30fc7778c40911f2ec40308c4b01e208f401d80710d2e1c9c4478c47051e11c42358c5918a63dec8ea81a3033e135c61f8f571881223e5d88c4b01e208f401d80710d2e1c9c61b85a908e211ac62c8c5323aa138c4478c3e986f38c42358c52984f053c61f4b9788ba2e5c62c4c0f81f60aa42de824b1eb12ede8238c4a82a7475426b8bb7181e054c61f4c0f89ae13742718c5718b239bc2c18d791e6a14625dbc4d701ae11c462c84e3187e053c00d8d76976b03ec0318e5301b630fc0d690ae976703ac0384bb187de) (q (ReplayFast.packedGroup 6 0x4742bbc5c3045511d6077884f189a0dd4799867110610f8e0d0869b00ba03ac14a8c490d2e1c9c00480110e720a5c1488c47189611d45dd83e31aa911d61238e2f13e911260758b6b2386313c1cd806f07de0fe46288c5b18ae16e42df84e507c110ae0d08007000600ec6e68c450d8627bc39883e38b521e4472c42b580be079404580eb04720c2c6e58e4718821ba4450829518b2068461f81191c3e0ace74a8c56843708dc8ef41b7820a40620d4c29f1c1506463778de30e621a5c1e8800700e5050e07785a90286311c14d824908e23fb20a1c143177616a422a80eb00c203bc238829f0c261a142ee8c4d0296390406d8c49012207943598c4082970a5c0328c3f03421bb20a1c0ef00f6094c62187a70106314c234829f192503b681583ce80fb050c00f8c5b1ada007c03e8c4b186e01ec62180ed073a314c0468395189e00bc0778c55089210ac229814b18ae15dc1f9848110be1d1c39c81951db230fa0a5c5bb1ea505162e38c46828745cc2dd8c5a81e7047c80440ef8322051462380f318aa03ac07781a9177601ec621814318b206dc0dc81b3187e31346208f5f052e0c440448def08ea052a0a1c1a9177603cc62a80eb028631440a28c470322035c06184571b160774622801f07be16a41598c35176d06a607780f318aa050c62880d707ea313c75b8c5a82a7415462d40ef81e63154077845318a6115c62c814318a2054c9268c5682a7051462380f318aa03bc22b8c59037231340db8c3f062206b462181b31ebe03ac2bb814b86f63852077c0f318aa03ac0a980ef188606a45dd814b189a06d461f81b918b215d40d88f5f18820514623830f1d3e3854360837f1b92312c1268c4503c208c410d414b81e63154075815303522eec15980ef18860514623805f03220a5c05e86dd029630fc0db8c590aea0dec0e1414b828a311c0798c5501d60acc0c8829702863144188814b0f86135c1168e7e856703cc62a80eb028631440a28c4701ae023404480b318a631041ce81af036230fc626814b09ae0f720d4c0f318aa03ac0a28c47035202240008009188206bc0d88c3f189a364c77241a998b603bc62180f318aa03ac0a18c51028a311c06b85bb1ade313c0d4829705260a3c6268c49189606e491a8c59238610ac2ba8e2a835303cc62a80eb02a6051462381910d5903be0798c5501d60514623819100f606a40d58bbb187e3de462640eb81d603bc368421580f6310a0a9c5a902a62eec0a18c5101ae030c15a83de82a716a40a18c51028a311c0c880d702a60f7c7a2839518a6313c046803d04721ac20a9c145188e0a5c10a8211189a379c1f140138472004a0a1c143187e06d40db868682930f9c754414381e6315422a8145188e06440a18c4301de05242718c59037206cc6268c411ebe0a5c18880891bdd05260798c550286310c077845502a631340d88c4123820514623828f1896054c62680f318aa050c621845501de2fbc5dd8145188e09346228231061e05220a9c0f318aa050c621845501de2fbc5dd80c318b635cc0a98c44828703cc62a8455028a311c03d81a7035a06ac5dd8c4118b2313407584e30f5d03ce62d80f3177601ec6218145188e2dac1598c4b051e03b40a142b38c56357c90b4143828a311c0a18c59069e1b5c0448009188206bc0d88c3f189a0acc18886be8287050c0db8c3e828706cc62081b9189a0514623831102861afe35f8884869f11741a78c50910b051462380f3177639c474446d781e62eec7388c45028a311c02f8191017a1ad46c68dc9110a1b5c61f4885828a311c0da8c4d061641aa36bc0f3177639c46228145188e017c0c882b31ebe06c44428c4c8567051462381911d7d03ce0a28c4701e631340da81b1187e31041598d8d1d3d0ace62d80f3189a06e462c81b10356310c07382b318a20d3c6208089028a311c02f81910d3a388c62286d701790d3e22d834f18a51b5e0a28c4705260a3c73e42b381e631340d88c41011206ac62180e7037231640da8c3f1ebe0514623819108ba138c69c903722e2363462582930d3a31247118273188903ce62d8145188e064406b80c3052e03cc61f81af036e06a46208c591886022407382b3189618ac1bd8e4b0dae070c2b884989c970514623805f03223dec39c8c5308ba31441a7c39d20a90ace0798c3f0352310c0738c5b028a311c0c880d7018608dc1be82b3038615c47e142b381e630fc0d48c4301ce06bc6208089036e31640a28c47052e017c0c886d70dba1ce4725845d0b520acc62840f3828a311c1888297032203cc1a78c4301ce1bb2079c145188e1b046e48239028a311c1888191205203cc72380e9188a39f66248e4d84e6312a6f3cdd300e90cb60fa82708567116c1964145828a0acc6258d1b8492316a44bc0d701861262159c2b30e5b03b407486d1988601ec5dd42b385660dfc1bc8c4303563132159c14505661bf434d86d11cfa2eea159c2ad028a379c44b872d18a22e6c12f85bf1aaa312414682b29737079c424472d8e5a1aec6f38b9b189a0a441594bf1848a316a44bc72d0d76379c03d8c43112e31246ad8c511736398c6264b9b832206d40d881b9187e3d7c5f88c588e5b1a5c368872d1775225e14688968e5b39f40a246d1828a316c124824518963114074921e869f06a40d3834e87c706d40d8834f9736) (ReplayFast.packedGroup 6 0x312c08c815b188e002c62880bd187e008401380ef016631340a2845108aa2e5c06d85c117761e646214145989602cc626872d017a30fc0cd80890016314405781091ca63812059c1190e5a056c62380bd187e066c044800b18a20174057802d01de057c35786b50f5e05140a386c70e761c7426b84e309ba31241958c5918ae02cc13885dd0be6314c1c984090a4615bc2c1836506fa310a0afc00b18a202f461f8021004e03bc228845501b6315407f85c1177640e462141198e5a056c62380bd187e066c0058c51021200bc06c82ab054a31346248311066e04640a2815f08b2148c629860d084506a606e80eb0e5a31540d48c4a84cb118c2c0856e82b738bc0169162828f002c62880bd187e02240cd8109015e381426e8c5709c6316402e86b50e3a1abc3638ef506c2056c621837702ea396a0a2c00b18a202f461f8089033604240578e0509ba315c2718c5900ba1ad438e86af0d8e3ac419b8e7702ea3bd41bb8e5b1885002e0a38145017a30fc187800a833b08e46234147805e0f7c00580bd187e00b406c822b016b0c3c623400b801611b462c80bd187e11440d1846118aa03ac08480af08ce314c0468dee8017006c0058c55171e02d4625872d005e0f7c2d483dd015e051c6c69229028902d60058c550042009c077807d820a06a2005c02f07be16a41ee80af01d6002c62c84e718ae01f45dd814707f21b046c680b51b921a74623806f000a087a005c0eb005e0f7c2d483dd0966135c05e8c3f015e04245b581a308ae3814044800b1882311c08f8d76828f02f461f810909ae051a08ec0bd0e35046636686f704c902f60578109005e2dac08c811b023a310404480bd033a0a7c15582a50552312c6268c49188e1cb419b805f069209a462885b918b20f84629887b08b6376a134c0bd053e312c1548c47046a0aac62682a518923ae405e82a9188e017c08c8c41055631341528c49066e079414f8c4b0e5a067406c8089015e042401786e70dd237fc3638e0104d2057c22c85dd05d50d2608e811b0a910bae291842318a50afe11682370de5067605e80c5023231040108027033e067462c86b9189902f61a4811d023600bc5b58c5b017a1f0462840bd98b62dac05e8c49023604747ce802f005a1ac476d40bd805e046408d811d0692009c01080ef01b62dac15f8c4718b63e7424780dd05d6313402f8c41011202bc084864d0d0a31640cf80bd0d6e1b2c3b1873d09be314c2f786b289bf067c5b48b6d0726149c43d840906660ce42ef8dc70a990d261758c4d057e311c02f81191882022405781090036009c5b48b6d018e114416a8547189211bc6288e6d08e211ac62a8c5918a6067c0278393017a3804365872b10f60d248ea8333067216ac2d684de8aef08e45dd4547823231042a3819f08e231622a3c451057e311c02f81191882022405780bd0d6e1b2c39e80b28693031c3c88e6e81671144084802d08de11c42358c5118b2314c293887b072602ca175c2bf188e017c08c8c410112046c0578109005a0d740ce82d50aee1b2c175845108de11c423586b718a23164629873d0a4e21ec1c9833706921022175c11d02362dac2a3802f05aa04646208089015e067415f8c4700be046c08e8027004203bc06d848f0d6a1bdc1ae802d0be20bac624826583ca09922f8c05f16d6177432685f10d591ace29c84228d5b453c624448f96d6123c62c845d08b6314462983e187c21ab4326448f96d616e4628845518aa123c22c8c52891f1acc247860121dd16e627783e08aef0b5408c8c41033a0afc623805f0112047408d80af005e2dac05e85b918b215dc22a845318a2314c2778edd23f515de017811b023a0464620819d011202bc15f8c4700be0b5405e8027004203bc22880db0b72316437f86eb06ba00b45b58c550b82394407f8c4318962eec1be8237057218542bb8c5108b2314c35985a90dca31242f982ea8d67184c346c5ef0c9915de5b585768b732dac22e8c510aef3b7476342d58042009c07782d48693177462482eb869209c216ac0dd01d6036c2328c54857f2dac2dc40b388120cac6b140af851602cc0168835015d02d60168848816702bc145802d016608aa027c3ef009e2eea059c60f015e0a2c0108027005a03bc06d80b304e231241468c4b1c5e02d210ac243188902d630982d5044902ce013828b004202bc017801b005a2dac1758577005e009c010801b05d60cac057828b021200b408e84b7024230fc2118c4118a608ac2d485c718a20d2442b8c7c815f02bc1458109005e006c010802701de311c14b828f052631346258c490166324c5dd80b506560bac1a28c41042a40c415f8c450d0a184c62c8549096e108c6298e23233221ea2a4cb6b0a8f3e7462d4215988e0a5c6268c7d188e0a4c62485f318a6177414b8c4d016a0d14620832b051e312c01380b30042215462186b318aa02ec05b8109005e15d4293887b0d9e1cf438f84090a8e0e4c26b90b318a102d6623828f189603bc013828b01660a5c626802101b60b2c1ba40b3988e11ac629846f18a20e4c2388c5900421acc62a829318920a3c6258297189a02ec05b80b501660a2c084802d0c1609c4139832b068a311462081e10a4e21ec36486cf0d1a1c7c01d8549177615d410a46b381de119442546b18be21932356c46b0bde3df22dcc02d0236))) (q (q (ReplayFast.packedGroup 6 0x2eec71887310d420fbc0758b8880f7004c6298c5118aa023462d80ef00f6311c124810880f701fc0068bbb1c621cbc6e482390dc9004e6288c5508aa00345dd83ef01d6023403f80ef012a38ec6238143029601ec0098c4880f701fc0068bbb01de0a6472082d900ca09cc1168c3f188a0c3c03d414b811a03bc04a8e3b188e3144075807f001a2eec14f80db004605b462485f304e20dac0a58c4c82db11540068bbb07de03ac009c2930025050e3118c5a81db00342bb408d811a00345dd8b9304f6099a046c07f18a200345dd8b6b009a31542358c531c621cc4350808300763acc622408387de2eca03fcc5b001a2eec00580ef011a08b41278c45007601fc628804d0c4631541f781431766316434b8727010611ac6298e4923a9020e14f85a916d63bf4309407f98b616a403f8c550c56118465d84991f7e174a03fc46f001a2eec62d808d049e311401d807f188e08b42d480ef1ade313c1fa8bb30d2e378c8e28c4d053a020a05ac46f0105023662d86230b52175462d408380d2036c01583de80ff16a40af407b911200ec6e840119c0630fa006cc5b00f6310c0598c3f00ba06540268c5501d600341168253049609446258c47188a30dc1bf830f20d61bac3748dc91b1a1b7437e8dcd03de0ae400484770d6900360068c5120aa007c03f400d809a315403d8c430106314c0598c3f001600342718c5900220224620818f02d9004603d8c43016630fc0268c5501d602046258c3708aa065402e8e010e560044464808d1b32311c1178c448023013410e8c54801b01ec62180b3187e013462a80eb0102312c61b8455032a40ac0068b7d207e37d41f38011189e0f545c185a9018a08a405a400d8102312c61b80b3187e013462a845500f6310c0ca80eb001a03b410ec3e7201e313a040c0fd010107be3968c60836f002c077814e828b11541f38e84811b1154040900f00fe0314627801d07ce0e3c11285a907a1013e6288c47051e01840758451001603bc235847118a631640468393009e05120d4c46b18a611c462c804f0726023403080eb08a2002c07781ef18920a340a2ce431c021cac72483ce80e311b45b5807107ca13b48b14071806201c4116822680e30e54627803d073a314c7a98c5707f211b40758071055205120c8c23f0429057e68d906e82b708dc3968e3282a70e540a94147987e06845ca41458d2e1c8c2298d6f189e3d9c01e8b870722101c30a91d8823316ec2e94109855216f47f640b1820618842328e5e809b0424625847318b601342e08c4301fe2eec23286210162311c08c80b3187d046618787988167002c077814c8163312c1208c4306fe031439685bd1f02184c2ee8d550de10136625862108ca03bc0268119028a036c0498c490166311c2de80b0828b315c0318069177631441f887e2816708d462b872d0c42051c6f181450d2e0dfc621807b0165051e37285a90161051611a828f0e5a365208cc72d05160aac15282a9189a3124623830b06f208d43e240b3977601d41fb83f1189e31441ca9054809b18842328499092e312c39680ef0b02161462c8c43069e06641bf8119188e017c11a804d0b52051405982ab054a3134624830b0f8e0a52059c6130166036a0a2c06300ca224c5dd411998961cb40778067055216f47f691e1048a184c11689e8809b0dfc39680ef00be0a3c11a804d043a31245dd8093054a018c06d410998b618842328b6b020a04242d481b70b7a16ec5dd8c4718a2125c24c811918ae16042c28c5918860d3c0738ef3243a313a08cc23907e20464627843718a611641c983d103221cc437286a1189201cc08ec2731d19046601e838f01de08e46088073187e1a5c032872700fa02f41e8410998b6119408286250c422dac734849681673ec428a85d2816335d42e940af977602c405c80bb016602f407780af053e394205ec00b00520064015809518a6316c22c8c510b764032059c0671af102be6218bbb189602bc6238685189a0df45dd80b10176303c91e8c44815f02c405c80bb0dd9002e5b5802f001631440598c41023e0484057845108ba116462c8c530a6a1a3421140af82323164057872d023a0a7c62540af817a30fc08c8c59028e02f461f815b188e0c3c05e8c3f015e04240af81451bdd057e0af808b054a31220afc29f189603140ad8c47017a30fc02e80af0036380437482a518920afc72341478342319208ec021004e03bc06e80eb01b6118c62a41198166310408e802d0232311c153822b16d6048408f85c2823b008401380ef035231340058c51021202f461f811d1d1e1b0c39886bd0232311c0d184e300ba02bc0168e05052a003462483d5054216a411541198232312c14f8147028b02cc620802f005a022c0468c49028a314a0a3c11918960a7c16a80bd187e068c0058c5109c602bc0848df2823302f461f81a30016314427180af02121cb408c8bbb00f6310c6f9802d011602346248c53028e17cc78e4147816631040058c51017a30fc084832b068a31341888e8f0e323bda08cc72d0231051623585f304e205a42114119817a30fc05781a30dd902ce059815b188e02f461f819b015e009c077829f05aa046464986ed1775046605e8c3f033602240058c5100ba02bc228846b08e2119435b8c5318b23154398839309c6013c1e740b3817a30fc0ad8c47061e) (ReplayFast.packedGroup 6 0xa5c1498c4d1892003c620818f1ee5003e0598c3f061e00041498c49000e0a3c6258005001a2eec06e8009823a37c2002c00d17760674000800d1776001462682910322312a002c00101760042001c001000e0404625828d18920a3c71c8c46800302cc61f800701ba00345dd800101720014001805b0b8100160378c4b001a2eec11b8005188d000e000800d00de001c083800918a6310c0278c51016630fc5dd800f188e000c34b86bb1bc635fc7a284d70b52339c3d04009816630fc006845b0011000e621800f188e02cc61f800d177601bc0038107189600040278c5101ba01b40098003189e35c482c85a909ae48a46c687a0801f00040278c51001e2e6c622400f801a2eec0378c4b000e037406280ef243e1a5c34f8e090e0201c46248e63001e3132038c001009e356c628400580de312c0068bbb000a2e42037c001017202cc61f800701ba00345dd810518aa016e6bc804f18a200345dd845718b2171c038404f816630fc003800d08aa117462a85c1001302bc62c400583ce001c062822d1c0d00060048001188e0014008c22d016630fc00380dd018a00345dd822304523704622823d1896316c08281010b7e31546218c510e262fba002c0750009003e0f18e36800b00240008c47000a001c06e800d1776016c0378de8800b2dac0458089189231041a28efd1b890006076800701ba003c625801106ee3884076800701ba00345dd806d009e00040024011801202cc61f801101d6001203ac0b3187e068c62c86850011013e00380b3187e065462185c10346316406e800d1776470c03a8c4f17620fe462885e718ad00160078c4b01da02cc61f800701ba031c0068bbb00b61ce47008de9206e1a5c374800509ae01d410c83cd0b52077a008c08b011231247a88c40801f02cc61f800701ba00345dd8101188606543764009816630fc00380dd018e00345dd805b189a06840088c4b020a31540048c4706223b240078c44801302cc61f800d1776001c0088c4b0202310c62680dd0486311401d804f0f6a01b40048e44809f00345dd8243188a00ec00380b3187e041462a81a101ba016c1168dbf240207c462482950d361122008c00d1776004411e8237009e31140f38c468023001c06e800d177602cc61f8c4d034200448148c46802300345dd801100df00ec62281e7000e03145f88222802302cc61f8c4d034200345dd805b000e03740088de8802700345dd803d0025004662680b3187e022c00080091892004462281e9009e3914009404f800e03140068bbb045a08dc1118c468027001c06e800d00da2eea008cc4d001a2eec00480b3187e068400380dd061a37346e9921e801f004439c8e011bde1a5c3748003001e470c037821f189e0fbc2d48d6f18a1004604582731891001e00580ef000e3144046801108da31640d18c3f029e02340038c51002211b462c81a3187e0f6c0274011800e31440068bbb00fe311c0468011187e068462680ef00d23d8462480130d2e378c7664011802206da009c011009a31540038c51001a2eec009807f188e08dc041888e8023013462a800718a201a40068bbb002601fc62382370e5a03bc0088c4d1ec2312405a85a90dca378c34b80bd09d60aca05ec07f188e03bc0038c5100d200446268f61189202d40468c3f033631040488e7301b502d60088c4d011a013c0758c3e809f013462a804f000e314403f8c4700261cb40068bbb09d613bc62b8c5907f215cc7a2815b18a61d2424081531ecd0046046800718a206840d28010811b02346248093000e314403480ef0792001c5da408d809a3154027800718a2004c03f8c47051e00345dd82370e5a016c04587bd1c0216a434d80831d0e313a041c03d07ea2eca027c04f18b2004c03f8c47051e1cb40068bbb046e02cc0a38c4d000e314403480bd0d71013e009807f188e0a3c396800d177608dc0598147189a001c628806901de115c22d8c5518a60aac6fb400781060f2c009807f188e0a3c0068bbb046e1cb4077804f07de11540038c4901260a9406d8065187e02d43e4808c816b06840758c4c800f01fc00983cb009e001c62682ab016a03ac61f8ec5012231040cf8c7c81d7068c63e40b580fe311c0458455001a2eec1f78013051e08dc396808d80b6370a003c07f188e07940458455001a2eec1f78013051e08dc396805b001603bc0038e011d261ba426b82170622309a003c455001a2eec1f7801300fe311c1478237001603bc0d08c3f011a085c3778de30d2e086c003814f09ae3b4a046c07f0616311a03fc2a900fe020e0268c5480ff316c2de807f18a2004c0778083044a06a47f6408380fe31440098f81188a00345dd823d0076020c34f87010e5a06fc30a82f5051a0ada03fc5bf01de02d2009cc4b18b6004c03f8c470b7e057a03fc00d177608e4625801300d203bc084807f18a6025475d407f811a31147268c49189601fc3728de30d2e0424075804d18aa004c0348c5b001a2eec0778453056a313414e80db0b762062084cc4b08de004a046c04d18aa312c009806900fe00345dd80ef011903ae0268c551896004c034807f18b600345dd80ef049e09246228c47011b023434b8de3046631242378e40811b00345dd80eb1c45004e026801280f7357c24b4013811a314403f80ef18aa004c629807b1892024c71d8c47001a)) (q (ReplayFast.packedGroup 6 0x192c26746b980d2019480e420f863a1f6a011c0170046083a35bc06700c6188e12086228d6b0fac66d46ada13e32922e5c06900ce009400b86591f7e1ab475383c50fa61fe43f383af0d6e172c35a46b78c2e019c03182cd18311ad667c8c9d19f51a3630b806700c60b1434646b1893e42e2117c3b10b2208ba357cf210c2d1ab630b80c100ce0b4c2e891328d4b04d4269445588aa0f3a350c64b09a51a7e09a84d48d2f02a4045468d840e0952315c13522f1185e30b87df23ba200a30bc7db0ce218ac2e888010ff235d4338862b0b9e1f8c034806700ca009400b86171f7e145467c83c70fd60ec477c46178fbe19c431585cf0fc60c4c06787f50c4e11fc2a081090c2e1e4c3ba87fd0fae442c7a7462d8a2a20bc068462b8fbe338c3ed4623846a302a2fac23517e917c62fe8f2c8bcf07348a645e580ae43c22efc653206517761b590df21b108962a182248b87170c61d91d71a911726324864b21fa1722151c2a30739171e1ae81b68b8722445b38c328b83067c8f6868687970d6c1e544e989d2185a0bdce8709e90236093808c82ef05dc0bd8179190d05de000817718d516e66e28282898703ec1c64485849a3dac1c64225894608921e5c4c3024e0f2a04ec09d090916b62018f708b57194c32a8b56813b384c04e459d9ab2134a19bc3b31fa5022604483368aef3fa406c84de8ae713e42a085308adf1a1c2c481030b0d159633c90328a9f0ebc880454d9aaa09520cdc51f2181064e2a68193033632622a6ccbd192d065691f8be1032a2f322a4c1a30df1151e1378e268a6b081c183414982921a94770453381261792277c0891bf10d0e0d8834316e913b6315810508ca01ea274c4270bc104a618b88e6821b23fc48784ff120100fe01f80e3021a05ec09444e79eda1a1a26fc10509311376176894c891f0e1c8d7838c88ef192c25584ad143a3c5a23ac3b321363ee2233c0751025116e23991a088b316447f044538aa61a1a228c541213210ba227c6790cf6284a046c5090ca2023405b4449812e0a0221fc1ab248110de00c9226885715643438f8f085306ac0844423811e0a02104c201041200ca208c0df1f3d0f961f288de881310a4229868e880f258c45f812711e90fc61af921087db2dd46d2816a87d3122c31643e5915e049c48b43d58a9e0f521e8c4af0ac60f421f1c563136a0f8634381b102110f7e1248dc505010f5625783d19e923bac27943cb8eae0bf21e4cfe3073f13a47758f48873b1914325832c872726541a9835b13590e46506850d140d0e0632581f583ea3c721bec9a71326269c1aa8a1484370d4c34941038206086a1bcc31503410d968d3925486c71044390436192f24362195c02d065501e607e8078829311540a441818b8e0602123c24723fd0d3e16691f4830f17f48bf40eb830e03aa0d7c4a71f5905ce0d78172869319547db433788ba45c2195c01b22dd079e0f38ca68623455c8ac430d872a0e7c26942f5941628f203cc25300f10bae0298397087e0f1216ac345230a044c5c5407180e22adc1f883ed07d23092038c07105aa0fdc1f98c2c85ab34cc1fc8c2080e301c469a42bf8a2a161a15cc5ff249d099e2c884ff04cd0ade33d8380856b0ecc2848d3a856719443df8db50ee218c47f042af855e1862154c7371aa10a9e34a80b4854311fc7cd42958c9620242998d9a85270b448c84273839a428a134c65f1b69099e10c901a84a336d433686371fd508de32a8f2284671454267422f8432367a114ca8f1e5108960ab90f4844717fc6dc421f9f0a0e3210ec5910425086e2328004843341dc2d0407180e2351210bcc83092e161a10ac5a30e0e07920fbc60b01b615a464241f18aca45b20f7c6530caa2c320f3c1e70a0a45020f3c93d09fe24fa088c4f502223b0a0f2c2df06a60bf20efc255037f0a9c11541b7a48a1a1a0d4c67b05c21e7a0d2c563095e3c9a0d0c31911c1067e274920a833b01d42cf8da1003a04e20c8d1a52482073a0bfc5bd23dd05b6034896682bf195479f415b82d605c40d98536823b30942148c22822f045c08e89f882a723ec18c8928808300dc020804317ed052e76a83dc828f0074016813a828728a450f83b3144104760fb8117075a27ca08bc9ed03ed042637a8686820f045c83e40ef8bfa36e2076c35502fd03ae07a80dd80a202aa05ec3af0b263f5c7f040bb96f208e41188c00817315548b640b78a1236d205ac47d0c2d02ce2fe82cd0c5902be1df84d2811b18cc3178f22811717fc144407f86b20d444d24075805e007c09c4071956e0fd4617406f8b3a359a036c5fd0bfe125a02dc59123cd013e27f908c809b0ea40fc85a480270b141c640118bf209bc2fa400f882a3b02006c20d026e0c12005c6551a1900262ff9160800f115c0d28738800b0aac7b740038bfe113a000c0b3187e002470b800f188e00140598c3f001a2eec0018001000e0374062800b0026090c622803b06c601b4624869724021aec008824905a23d7c23a4013801a000c00980068013003400180070012004e02681068013003c6238001016630fc003800918920d8c10a40098026313400280b3187e00345dd8003000e0374005801100123102009c007020a31540078c47000a02cc61f800d1776000405d80b701ba10ac036869707c64092008cb8b1ee5003e00180010016) (ReplayFast.packedGroup 6 0x283c8c2811306050e3e01684b882fb2a8c0be8a9a80bf017c3218efc866b01a4819417d87662a7c0be8aa486630b8452f432f884e3e6a0aec0690b22409c2ef877300d20cc4348865f0cce29c202fc15d00be19648e9417da04e1dec3aa8f032081017e0ae83ff03de05f457d8b0515322bdc02f865f0c122c0202fc05f052317e4148405f894201a405b805f1b6a085e57e854109f2182c10b429186a61a0c32e8a1e82fb18240ae841b078201a42e9817d153e2c8c5848b252252331c2ef83330be6343a0bec17d127908462fc829082fb17cc2e983c103de01a4250817d15522d1c59f8b3920ca197c2c88cc71a1e0ce46e7417d894217cc2e983ff078207bc034832f0766331c68782110666363c0be8b2f0f4a351c02f874509f21142108c3b315562a941088267204e2a743bd912109e10cbe25085d3078207bc0348aa316762cd432f85f90d062e745c08ba317560ccc0ac80b704d2017c7cd845709b10a5e18d8a6085230d4c7968a208517005c8d482d1091d05760ae849a84230ecc5558aa50cbe0ad41338aa10ab22a72107c3510bbd05760ae86590bda1a0a0bec0690bbd05760ae817c83831594552417d8bf218242e981ef00d205f457d8b0515322bdc57f8b010942197c2c88683170238b45cf417d8c12174c1e0806902fa2a7c5918b09164a44a46948cc7065e177a0bec5f90c12174c1e0817d0bf21824034819915362c54587865f0d062e045d78b9f0a520cd41978fc4833317e41d98ba30d0505f62e981ef00d22a8c59c868317022ebc5d18b9f084e0cbc7cd415d8bf23a441e086830d0a18242e98baf17022ee45d18527164644a4584401184de430c00841498c9644ea007c415001e488c29d4145962a44ac59d41258aa6191c2f78536823b12a432d868720c20b3c2f783430c99034e32d8efc81a31454067c0170aa63e9c2b740698cee252403492030045030600b913080d301a4494409d802e1772034c0170bba01a2043c51d1e92461c7f140838ac60f441cf86091fc5020618b8a4280f3158c27940698cf6244a032d18d031d01862a9894280bf19e46b44043868a05ba003c0430a82021c22b8ee1085a039435386a30d561cac37187250d8a1c8c3a58065000e01840a483e7028a0e3c27083b90902120c1dd85750a8615142c884050e72017c30c87930f2a1dd43a787771e9e3d342d881e10d12084409281fe80bf18542d484d7051e0a4414685b10f021d3c7a6815d00d2017c5c28ccf19a64054668406999621a2c64f405f80be1a2c6828bad202a34ba02fceef1989001e6a58065195e3b8435486dd0d4e1a6c35180e5085a115c021808700d2340c003805f1a3a020403c825301fa32447338cdd033215d40be809d1baa0702040cc2f0472020a02fc0691a06017c0328caf1dc21a8c072842d08ae010c147868f09de06646648eef19b9001e02f828b000e0aac69640699dc21a9c34d80c102fd019677086ab0e961a9c34d86a301ca10b422b808700ba068c032873900d2340c6a580c10102347414689d91a25020621680e51dc21a9c34d86ab0e96019435181a3010e115c02e873900d2340c6a580cf01820202067d259185d0306116824b010630ba034c28b052e0a3c6968d1d075201a41168083185e094c6a54069974e115c239806719ba15d4240808100e1019e1c1904e80cb138c0a44063802e04c48b440259252008e4a6831b11f5008608e8bbe802f005c30b820f0cb2008c0108025060e35d428a8ead0d9619c40e88f290d0a13b42c540258046185c0338063194a0b1412a4021841e185c01080230602189c2a0806507121ae46ba83070a3204d41a1906100490196107802100460c0431385410d7235d418380cf0182222c28c862b03ad009610786270fea1fbc2a187f08043083c338820f0046034c060806700ca00940108017194a174424c80d1105e04fc1e387e30d8e1fac3eb87db0ff20ec417c8c9a8047083c01180691f7e1fba034c43d00461b440fc820f00d2019431385410c5a1a342e584f70d72127418181230d5e21843f584bf0ea61de42d387f88d5f083c356c6591abd1a36107882f0fdd18b610786270a8210f401186d103f2185c0348065107a21ac41784f70d72219424e84af060619544368123097e19e43a9874d0ef2202442382e10c5a21d433386910b2221ca316c60910e63ea443b443d8fc6008c3f78069041e01947df86270a8213dc257882f002e008409f901f01a6030465286ad20e2126436387cd20461f5c91b87f10ffa1fe443082f70ac9008e30b862d0046083c06780210d1a14543fa86270a82150c3f8868706d636e41679061087a18ac0b5468d9aea083a316c023041e18b46ba40238d1a008c3f1468d89ae172e7e0820e8047083c2e58023041e1a3432c80d3018201ec3e9820f0cb23cb475985ff0d6e200423d87e68047135c06887e30046083c30b8e9103a237b413e8f648047083c80f8d75002e008409f865901a603043e686c70d9a008c357807a8daf0fac67e46d19e06083a367c5951e150ee61c783b88d9b033c060858503ad083e40186cd0d1a083c3e946cd8fb60c5c3eb46cb8c2e008400b8ded02751b2629080708d8f01a40318bc9191e32341f58bca8d6f1adc033806319ea1b0611c8c16841f083c40146a18d420c1235fc1350d423c5a35ec1351e2e))))) (q (q (q (ReplayFast.packedGroup 6 0xc6c532401583de002c00a8913128a047c0ac8b45210e07e456980690cfe1c5c5388d5707e209840ab89cf03c317fc0548286823f047c494415d8d2a493c30c41598bfe056208fc1a3122607bc0058015128a0d4418d8a6d00d21e8c34a82b90c3100560f780151226047c5948b2b158e05743048b2482bb01a40ae865f06a2083c25d8db482bb0c6c034865f0b220d443d1820f07a63f143bc877f076e0ac416f82e31e9e05742d841a3863629ba08fc1ef0016005408f891282e7408c8e48697020a42120aec7a30d2a0abc835904b03fd047e2fb811f02ba05cc3048acc82e70c6c3048b4082bb1824535411f894201a42c8811f05c2199c6b281599e5a20da08fc069149629c41a8865f016e36d453384f909fe10ac5314015959600543048b34802b2ce459d865f15460d4403480b71b6a3e6c59684f909fe11cc76b8b1a801707bc005801502e6180408f8b0315f62a6457b8aff14be12840ac8dab1601056619885930cce056208fc93d002a002c30081ef0346047c0ae8b270b26427c4f883b314ca36ac59290270ee61d94109415d8766017c53684a100d205746d58b3c83472c8c5518b370942100c0348603166a29a42ca81a282e724ec0b9893c83470b8433387830f1617820b9c015001607bc4a28601023e25041d980690942017c567835102e62cf485b866e82e70d4419a415d8b220b843338dce823f047c54f4015802a24ea0acc0690f061a443c587730bc63ea413081f9069d0056005815902e6180c00a412185c2198c3c140159282068c0f78601052e2c54587865f002e2c442c9840310c621a443383770c0a048489a841f07560ed43c5878f0ee21ddc3a28f4f0b5e16c40f0815d09461294583801503221cc406182d7079e115422e84311fe2055c4e08deb0c0e1a1468f415d80d2057214bc4a1052e2d145a08593080601a489a878b14e20b843338782852f128402f83b300d22cf42c8865f1b9e0b8453641a383de2c8c5868601166e068c3018b348347128459d85950cbe100c03485e10f161e0c1708a6882e7056400581ef02e62c8c5849129158e0d443008d81164d05f63018b2482e70564005817303460a4430183b303de0a5c0be42f38b26100c25083b30b5a42341a487530672420214bc35107660484034903316790a4658a82971585085e3018b0e83471804005417382b2002c0f78069161a2cec56584a106a2180459b8403219e180c59a865f0b2a38a474d415980162a8c54d8a9f0c02047e02f8aa68017002c49d4091802e06dc1b791a9237e4642005c00b023e43ac1e081ef012225140ac8b0922522c9c6c080170b2621bc32c8353144a35d433884f908ea42ec091849d093e14d41838303162e17540f5820d0c920ba46d7803282bb1e0c1708a6082b325140ac805f127905664a2800b023e02441e08b11216a12840ac80691e063e0a0acc017162242d443c90eb0cb20d441a98355159e23c44e68d75036e13e41b79107208207e43a9830706021de4098864b0c923d748139167167a0e9c0d183d90a3102465538aa301222a6a08fc93b0016047c5848a9b16222c342018fd500d207bc5848b1116262c3458a840302ba2c3c0b98ac30b260d544e08a6105c2198c10b8f4305220ed40ac429188062c4c7768ff108e643cc2a087cf161505664348ac306a6288432e83551382100c0aa852502b20ccc0d18f0116161e3c23e87450ede10c481e857c842f164c201879d0c7e1e143b08f01066635720b9c40306a23f520aec0171626164c4348a1b1faa3bb427c835121e62b0c0b98b0a823f002c4a2811f1652017c5a1411f83de002c1e0815d023e25141d9821710de2cac5938d811fca0d543bd8775138a1d543c9804f14ca2c5c33182b51642099e2ac8198842f07bc00583c102ba047c4a28267042e0a4425083b31b020ecc0348b4522863e0a148c35306aa0ecc090801710f22d1447889cd0cba29b433182b51662183c0d191a32296030c0d98c8484cf12841d981ef00d20d443d18f830ef20ecc7f291431689085e1d9817c8383081c162830704be37ec1c641a3802e183c34181d10bce062c8d2827d0715066600b860f0d0e0aac81a8ff482bb174c08f8945002e0ecc0cc815d10de2cac5928b270cbe0ad434c8b2109f205ce0db86850add05761d981990942057459e8b411cf6440c6c085090a8213e41aa8b2f24ca272a0aec4a10766409c0ae8cc7034605cc655419980d207041078199158d070659e8acd06a236020ccc069041e05f6567812188063d0a08fcaa71546024654f805f88060ecc7a1400b927624f44a080910766017c005865902aa12846ba84f920821d343ac852d0a821a1c8c2811f024219342f48e90812305f402f800b02aa07bc5918b39012235d427c80690f72351c3ac832f1df505f6005860902fa2a62005c609001502461a98efd0cba28a2005c05f02aa024457d8b0515322bdc580865f00d20a440058db5016e085a048c05f03de07040cc8b0d162a2c3c108801702aa024403487a30f721de438a8f4f03f20a5c56182670b8e0cf2133c2db05be44b20ccc5d3078206644a241a38ef61d543b9875909423bec820852d0982100426d81a323021b0c38f854b113a15c42498d40838307bc0348aa315362a7c5558aa50766128432f859104ce070415a8dcf153a2a8416d82f31c36) (q (ReplayFast.packedGroup 6 0x32120a1c00b008a020c30081ef122608445a989450a2e0f0403485fd0be21a0c5d08145216a0ecc0a1859315f20cc41a9849f0cc23592108c0170aa63e9c3e782110d0618a42488489234a3842041c0451226002c0f78083051a0a9c15782978ac6180c14b42af80d20b8c3df87510f5a2d4c15c8db70c060aba171c35106aa26c215ccb05163e446459942af96022cbc88c8b1c854f207c59d428d8106011400585530c060a3414bc3c907a10a3628e80ce8107002c0228159051a25142fe85f10d06190c04185630f0e422c84b408387822d4c28b808317410a36022800b19ae084600b8fa70aa6190c05c8f1882b318040224083828a0ecc0a183211581011602286ad008a002c0ac8297051a2c4c0ac8b0b15ee43cc04180451226002c0f780691aea3e6c1aa89c10422146214bc5631f810a3649d8045128a05646ba84f912860ae44a54211895e1a1c1b781650f0e3a440a685eb211613da0acc083008a002c49e80cf09f2251449d8fa705c624fc1d985530d0e0dbc7d3908d0ea61d0c0ac853b023e3b7a0acc0170aa61a1c7d383ff08d610bc8d7845a823f005c3e7807d1bd9020e041894a816b005c06b92171fe9020e4a280451226002c0f78069010615042a98563016a1a4c3b4811f15ee2c2c7818530823f244c02289450016020c2a985630a8207bc7818069016a1efc3a886930ed224ec8468531163102d61a88ac315822b2471282b8810725140228913001607bc0348083023e1a4c3c9815915ee02d45854159808a3c0c0058913008a25140f78083023e07bc49d80690f7e1dc41d98f830c763ee208fc65906a22b0c5608ac907661a0c2fc8acf0b26168442080b48107033c27c8513010624f4343835d00d21ee438a811f1f060ecc49d411f893a18f47f791f2810719641a8868315862b0456285f90766127c85d8ace808b244c00581ef00d225140418045162a0a5c08f85410aa6158c5998b53163e15ec24f81bb1e46048c6af8eaf2305047e14b8d5f0c863c9c1a440459296020c4a289130016011408f85410ac62d4c0ac8353055e084490c866d0f561ecc79b876f075215e42398fff20460b5a08fc95d023e01a46da81590cc612bc0d285371fe629b208fc353055e047c3318fff140d047e1a982110cda3ffc16b85ff023d08467ff8a2682b301a490c8db4823f02a43d58f1b0eea3cdc24e863b075214dc2d19023081a07e426f8288808b005c00580830aa63e9c0228ffb0672021c2438c84810f154c0438586808b020c0228ac31ffe047a022c00b008a13e406740458016244c0418159128a07bc03485530f721e8c4fe8db50e2a1a5431986351e461a1c1ae8619067a0cec146823b02aa01147f9853a8107020c5898af7162a0844585895d14c2198c10fc66d054e1ec2108c083162a2c4c4a28af71226002c03480cf09f229843318db50cda1ec434a87ab0f120844588859309d21a62041c3c1043e124c0418b05168e0514599847d0a42257469e4083843e020c4a28913001607bc034836509f214245a99069223e11bc1cf8d810bbe41cc3048b2e873f142443883550122271a1b2c17d1275087e4a5800b019e13e42a9894503de087c148814500d2177c7c18b41093a18241a4c5371fe62d12148c0690f7e36d43b886310cc60d2210fc00b0aa6020c4a2891306a60d5410f8b051456273c79685f9168a164c93284f90f9e440c23a849d024614dc21d9194843f005c7d38553043e13e427f925f24ca270a10fc55302fa297c4df866303a21f3c33684730f621a5410f417d876605f4040408381060a42107cdb303470dfc7a04083928a020c107836503462d1a1b2c91306a2002c0f780690f7e1d441b28b05028a2ccc6c7911907fe1e1c58f436583de0c6c4ae80690f7e1dc46da863106933ee452f420f95822b4c51b82171591020e4a5800b128a244c0f783490106002c48981ef00d22c140a28ad3041e1efc5a087510c12033c5a284f91faa42341ff8ee3163d020e03487bf0ea2020c5608a4b009e198c562808109f210aa041c06906361e8c34a87bf0ea23e9c2a98a5f0766013c1078d8114c629ac536819901050d267d3855306a220dc1aa8ac115a63cb44d883b30bf22b3c7f287730ef61dd43b387550f26013c0cc8ac5159a43ec7714339802e183c642432f8482301215cc3b31e6e1e4c05a42b58aa6180c04390a0842f0ecc15a817d8c6218cc7da85a0810342c47d9400b8572002a00acf2d14420c5c530400b802a002c0f7832f01022a6c58a82af042d02060058015065e0ccc0f7806901020ce459589c506aa05f2197c32f12b90ce64a6894503de3ffc16b84a10c0201a43df87ad1b6e180c5358b3d0b26048219ac8e3062e23ea040c00b002a2aac2fd8f2d0102283a10bc0690f7e1eb46db82168667357c5bf86971f9a07a43008f1c82fb1efc3d68db702f90cbe24584f91dae079a171c0170a26497a16bc3531e0d005600a82b98d5a002a00ac01512790abe1a98fff1441005600a894c852f0d4c7ff8a2a802b002c00a8fff00d217fc47d8663062e02dc6da8829144e13e427f868306ca288a00ac00b002a244c1a982971ffe289214bc35506a6002c2508fff1052263c2ff80a90426289c5198f1b0cda198c5034213802e07447fc80c301ae157c6424015802a0a4208fc3211441005600a8b2b158e) (ReplayFast.packedGroup 6 0x27400340a59e76133c2568064800f001c35680071aea002c079812d03463e8c26381a703160e341c48685059602920d3c00b034603cc32d90e30d05068e07981d1000e002c09681bb026a35d427c81a28043008443f8427085a2f0a096c0f3001604b425484ad034e084c0c441a7801603cc003812d002e131428a84f9037618ac0d1c069122625144a5894311c624ec329813386a64452096c65b0d0604b4871818e825b134c90990db0cb60734096818d014a46342b383ce814b196c1b4846b0c16183c0528da11b5904b6341805304fe0f141cd83071019001e005865b1abe001a052c1a30d0d020e8c28dbb0abe1a1a037c60f0c22036a032c0650319005e79d84cf09aa12b425583c5076e014c03240078016029400b865b0d0617e4041800709523e8409685630f0e01bc405412d8016001c254801701060a2a003c00b014a04b4041849301e604cc25384ab098e132426e81a70fca001c0c58213a30a19043434007839a001c86e8686800f0cf434290b30c1e174c6a18d4d18ee001c6a741a7834e002a099c00b014a04b400b808301e6084c145838b03160bac15f813285d7002c32d82c5057a0baa1c5d185248236ea175c0670fca0ee215fc00b025a03cc15f818b230a0e2a15fc0f3038e0734005812d0cb6375c15f856b0fca024215fc4f708de0e84272836900520bba145c51f0265084e00580a5034f03cc32d868301d6438a0d1c2cf23090296005865b0d0617e404180a5034e3cea052c0830016029426981a309a90296052818d031e484c8c640a5802e002c32d80a5077d005e005865b0d0617e40418017026a47ac0d3c51f0f0e11ac4094017801604d4109818d031e069c8c68f5d002e3f42109c00b026a196c341827f060d033e307828a810703cc1098fa503a2020c0679265071615742af82af86da0aba109c00b042603ca119c3491bd9084e119865b0d0617e47d281d1057e131c17582130aa6468416784651fee2ddc20e42eb84fa37b215fc1d10cb61a0c8ca8189014a09f41c5836f231e0efc26942339f4a074432d8683026a46540c48b8b04fe09f47e886bf07160bac19e91850aba0b3a079c929024e03cc874800a8347129c28f40f39252252c4a282bf0ca608cc41b80f30016196c0348d5f1aea250c49d84f9034504ce32d84cf099a04cc1dfd20507890afe0798827001508ce079800b0cb604d43418233128a194c15f854122a6190426784d309f20ea41df8401026a133c27c8069128624ec3dd894a8803357c2fc891306a22b445608ac9159e14c43b58fe4857f1a1c2008108846704d428a82330d7a13542558059078a110422282bf0c820632079c00b01e6214443e8b6516c50ede2f283c481e740b40058135080a0edc181864b099e454c28f81b301e5068e23e81a322291016202902c883706d427b41ef84b63aac12b406f826604b432d9205101a3b5487084f7075601bc6eb80d503dd103612d8b6f04ad10161db800b026a18ac181830700b2192c0b684cf080a13dc28f4405a30e434a1f6c13522ed0ede1f6902c816b032406a80d7036206ac05a83b70886062a200c1b121c90fb6005865b026a1a0c1f686870aa6157c8bb84cf09a6160c0c78189088a014c9048dba87db002c1f685530abe04d432d8307060637f47ae818c802f2d9409a865b1abe08341029109002d0fb60058b65026a0c0c3258305077f04d42698b6514f60efc15c8302860b0aac05a810883df035c3094191828e0c1205bc6050321020e93280830b1a15740628496810749940f780828017002c04e80b683df157c0f743d38aa6202200bc0170b390f4600b8532879f005c8d443c9802e15ba1ddc01708ed0ee600b84e68413005c1044103802e040a114c017045107de00b81f6836f005c0db4107802e041a1dbc0171fe90ed600b8a828757005c82d4191802e06420cbc017032d01f600b807c800b005c002439f802e1f421b4c01719090d8600b836086cb005c9184349802e46fa19ec01723490cce00b91ae8663005c8d841cf802e073a170c01722e90b5e00b91488587005c1b442b9802e459a15ac01709190abe00b914a854f005c8514297802e2872148c01720b90a3600b8fde84e7005c42a4211802e1b620e4c017039107be00b8e5082e7005c16140db802e036a019c0170065056600b8d5882a7005c54a41439fca3ea41d481f902e502de49480b7024f238c18988fa816f002c17291bb02a62322046c0170ab2144c2b74087814e0a1a041c0172271013e32e8efc808b06c40b584b707d900562a991f31afa14ea005c0450f2e002c022804f162a17ec00a400b8016011404182970016011402780830c0217ec79682b5122607bc03480b7010e2c7c5998b45139e28ac24f859305be049c7a6874d0d2219a453840878286023416b8086811b0b5c03489c3011a288a0a1c06916322cc4513849f0cc2164c16f925d0c7e1d545b040b78016011402782b516a617ec796891301060b5c0f7806916362724847408780d2198405b4083809e0ccc022404f927a01140058143052e020c0ac8143122607bc5a98945009e0a445828b1f224a2d12027c06906aa273c4df89c3139a127c02786610b26266c3a682e10d21020e00b8083008a002c2a98fa70c06021c24884891909050e00b8083008a002c0a184af0ac63e2c302916d04e6))) (q (q (ReplayFast.packedGroup 6 0x28c928400d840e19ac0068007021614d416281ff0496078e1038535058a07fc7e580ab07823ab46f6852103c507fe028804b07be0952055c2c50a6a081c784813703020f7c6ee80aa8217042c0ff80a78bfe081c29a91bb05ce0e7475680a7050f0a241b48286873b078434b8369857609c2125c2071cca37140c041ff8446042e00691bb021607fc20085bb08cd07fe085866b000e079c1b484ee83c746ec324864b0a6a081c23a8131030217341ef85bf04960e9c21d8070821746ec17482e70c92192c29a800d026e042c0ff839d07c6078c51f8d970b76132c8ae8527052d0e768dd82e905ce13e43fb846707b20a5a0ffc50f03c70ba432584cd08ce10dc1d5410b8a6a04dc00685cd0b7a060415680070a5613840858448830346ec10382551c1e07747e480c5073905061f8841d01ae05041f6400d840e1974006853506020b1424d83811f9203ac1c640878c9611148f9404783920622006c00d040e197402385ff16ba14d48dd8381010e078400f8eac810f17fc32e8381010e0ae2023c20704b219ac003800d0cba0bc411685a9078246ec213864b070210ac16382bb09c6100423383db008e25742858e1b0fda1222023cd4319de345402381e303fe1b7c6f186e50302342a200c66b09f2148470d86f50362275c51f84ac801b070432e8d5f001909662fe82c904b2383c144424781ae1002006c007040e1974301800d0a6a46ec09b838103de10ac16382470c1e125c0c085c2801b001c32e800d070225ec21b8603040e3f4429a840d052e132c1ca860f08560b1c12384970f1910ae103842b1f91003632e800d2211151612f838100923f222a1c60f079d14f61d88a7289c713bc33584e28a67141449644318b3610c21d5c65d02da0eaa298c64b14f602ba296c4a90aa60f848f9452b8a0a240418d892c857f2d9409a82be86d319ec317867706d219b47b18ab0852f0e6c14b8306814b12bc4da8563014914a61ec84668a4f36d433187dc815f0b9c1cd80af0571149668a8e831a1513c618d893489df13846da44e78aa64684214c4290d0d139633d86771245138e89f831b0219109e33d8677084e0c6c52444ad8ca21efc3b886930f5619b43188663095a23fc7dc88fc895b198c48344ab8c9612b425580c089c31984331890089b707448a8919489b3122c18144d589aa26a41ac8a9086e30dc41cf449b8bfe126a26ac35106aa26e2264c677121512fe33d8677149112ee30785531e4a00540b181088973243418e88d8894b05448f884ad099d126e32e8207058a46ac8dd83810505123e2a0852a891b3c5470d41b5836a1a1a12cc5b904b1080600e82012395122e32285c88913036c762856d09e5121e2b482ce854f1814153448395be2b8a240cc7918ba28bc65c42a7816e030c0e682a688af197c22b4477868606c40a0830288eb1174105820300c511a60f884af02ca3dda233c64b05d23b0a22ec301060e04c415c40638572018c181445b8396106215bc1bd056d0646173819088af19843318a7e88ab42a42194451863624ca09cc3f11e75018603081391e751126486831b126d11162a983430d0d110e907890c824f196c0934169918e0c6c461406182d2018221ec2b908630e6c18140618952418429e855100c110be04181630aa60422216c31b126110ae707825e822b045409d44278cf619dc549441f858a37b220cc5550b1502ce05981031bc9105e1ad8ee686d319ec1b44405894e13da1f6d06108d20fc20f8c4af03e104e61f6813888033cd490a906087e312a482f43e98a0a233a1cdc137073506be0d783e887db48e426743e9878a3b2a1dcc8e709fe23a20b8c11302e10ede2ac83c8873704bc019438b8aa214dc34087cf082e106484943698cee2aea19dc4b107550cd60e982e385a20e3215fc3bb099d0a2e0918534845317ec1f442258a1e3b2a0d3c13507da133a052c521230e13ca00bc017015202920cec1d11f4a08a4932406188ce43ba005c6531f2d001e005865b19ae001a022c05902b1001e4a588fb0016008c17180070cb601a403083350516251432988e312860d6c3dc87590ce202743398913127e38644a084a9062a232483889470bbe0ea42698f050d5a480c03a819d022a011487786e080c3002c01182e3000e01a41b08d750ce213e44a286530516069c1aa82251f4206dc022854100c21eec7ff893a844b0d543298d750a2a19cc034893f128208944a140458952196c08e9061057e011219ac00b104e0b8e171833512990b8e171894c85d7084414042e385d60b8c8d5891285c7008c4a280690ca60b8c175867f0daa1ee438a833b05150bae17588fa86770b1410383011e0a14d41c682db06ba048c0dd833b0306098422442eb863a2322171c28b06b6238c1458355034f008c1b089128047008c4944127894e0eaa011c1271aea008a093c929034e001c005865b00d2251432988b306b21e8c093877905ca361c79981f9098e42742d141a7834e24a215fc3431f39069e00580250a2a144427c89450016001c4598653034e01a44a181bd0af61ee42a087150d0e150408481b120c20afc17183f102ae2502171ca630a86299215fca9d0a862a7a145c0071165084e26986a1095a12ac10682050065069e4cf82e31515068e2c592170211058606380d703a904b60b0834881e715ac06d400781e6) (ReplayFast.packedGroup 6 0x702236c25d037e0e1a222c30700963ab2208c3f507d632b20e1c3290e221a7482884110889038607081c283bf077c1c3443188621a74388832888cf015c02c830688a3305c5f4803f1795112601e8c6e888b31ac1f78c6888772f3c5f58e9f17c110c663984111d460002216c5870f1a11b46bd442b9b16077409b830680470ef401140c192fe14044b440af8956133426783bd025e02bc06044279bb238341834421848636fc1809001060d103632e897905ca3ccc14cc3ed053110061c48687070e040472e43ed8c92166421843e3a3da482c34343db92d21ac44c243bb8762426c7f3438188ca0e021d0c47916a10e0626f905707190da63cd861c86830a7c309432b876244146cf4311808e176a14cc4c70c99050e0a18306851719543d187790762168431d8f8283ff426c81341e1858a14d48d5820703fe3ab20d4c02f02d5066634b81e105320cb20a8c1510331032e049808f017e032c16c828480f312bc03c418187523cd2076c6770b26373a011c0af06050036006802312150036006802301da23fc28588fa81db008c47c800d09f2241c0d48181115a0d6441180ed05160892076c8ad06b2194448281bd21ae421c1d481f91e8e13446c38903024603b447b428b8752435a0d4c02322be00320c0c1a71045008e18d8181004600320c0c31b03023ef40d44181830200320f7c16d08cd06a6006853312510606497850d1251005e2988302801b003400b915711f1005e006801682bb0f64079c5211d85005e3358311002d029e81182d70011005e18e88c6801b03cc48580f3014e208c00680170cee060452a8a5714b6164c32f8db70d321eac3d8815d0f121a542ff84e91499060619583590681029e411800d01e607bc07980171046029c3d586770ca21a4c1ac81811339029e0068a5714aa06046db40178516005c41180a7001a081c0d4428b8be2208a053c28b01e6208c8d588ff014e241c482821711f90cae134890885170f8c41141ef9b6e2422079c0f309e106a62ac848d01ae361c08440f3885a198c33687ab01e61dd47f3800681e7449c411800d0cd6081c8dd853505ce04dc07981ef1aaa08ac15d842a83031ec416485fd202d03ce0d485d2804b15b40794017802e242c27880179046005c22b866d0f621dfc0c0802508ae001c195923b11fd06a62fe82c906d1060618d90d5004a19b43d5877521aa19dc3288823002e06045278a5114ae127c2ca879f05b60c040fc8f4f14a906063ba865108a21654495892d093e06a44888d8703f23d3c216415186b20d444cb402582a2115c33687ab0eea19ac0c0802510463c24315828b03f20ea42d3842c851706040a884570cda1ec43bf87ab0eea0a2c09a84d30752242c7f2832a86d30a0c1448d5523ed06060a884570cda1eac0c08341104619448dd82e506d229640cc908886d319441ac908912150606335802508ae19b43d8877f0636114449a818112590d06335922e86572a14543818114f90c1623783a0815f192c05742178a12085a151c6450701010e0d8804285172d941dd42678cee23c212cc02f0655092e32885aa83c70d0415140ed8cf603b20e2c5230841039e07381c48303199436741518156208a0a1c0571d5902f68f891b502a102ae00682c5040e02ac34b91ab0cd6001c0f181c0815746ac1628535040e02ac0ff80471d5902ae8d582c52376081c32e849b0a89011e29a813723560b1412581810156371421540239256142c494400d8cd602f4133895d051624c41458267004602f48d58207001a001c12c80470f5619b433188f8808f1dd47ed8047218e050c56a426787c6008a05ed1ab002e00347de80bd060a099c1a8892a860b245c133c50b000d02f6011801723563ef41038259051624c4133839d0179099e3c987ab0cda198c7fe883b04cd02f642980bc851700348d58351063623da05ece1b0ab23ffc1824023801a46ac040401780460bb414589310516008c00691ab002e0da433687ab0f5219f432883db126a02f449543db801a0da433687ab15ba0e767ed80068517003401191ab002e0da433687ab0e9e0d441ce8aaf156a0a2c5b0439d86d219b43d487ab0cfa19441ce83db224602f62c980bc87b70d44491439d86a2246200bc66b010204d428f8016833329041aa8998817b127c8e791168047003432e91ab017a357c01140bd8cd613e404081a7227e0d4448b84ff12310206040891106aa22c2040c35906a222ba011c00d2356081c12c8023017a020454484d50976066448a835115ad066626a83690cda1ec434a87ab0eb606641a889308333213455a891b091e0662040c3690b2602021b4c6610cc643541a88a448103194433687ab0f621d6c34a836909760e74040891506a2293457481a8873b12ec1f6891706a2214c241854103310da61b48081134502f64858663008e02f4040842c817b2b641a88aac808f2ac41a88ae28047003410391ab04b23f442968083073a011c26a80bd0045011e307813516ca184402340bd93760da423d83af017a1a642018a5286d30da4546835513650e7648583db0cc619b43d88695073a04d40d38b650332160c0c443ed95660d4457243e3840e3c221edcabd06a22bca1cec39d126909662e68258874f26dc48c439d86b20d444d5436986b20d444d0422184420aec12a400d840e361c006410b8bfe)) (q (ReplayFast.packedGroup 6 0xde010803f060e04dc18082e706c2361c02380371ffe010428a83110546023c1c680eb0501023e32482cb1b7e43240158542806f008401f8307026e0d841808047011e17fc020803701330e341c380eb03c60a02020c64b1aea13342ed843702da122a01bc2cb006e02542a140378802001c165803f0602008404780471b0e192c25d83831fa2056c183851f0ce219ac2658275026e17fc07b82e71b7e0d8424980bd06ee0bc401b804101320f74015833c81330bc434280e0808308c404d8c0b177a2f4c5f28c0903262fac02080e500ba0264204403787060ddc2dd8037007509de255803a811f0c04173864b1b0e19748cf808f0506078c196815989be0e12047c08f01570b2c2a1403f804203bc01080ab007e083410281f9008e0ddc32e82f10baa32043418fff04ee09ec1c38dbd1832001c1768159094a11220acc5d518320084148815885db0fa446d42918752175464084f9000e236c25c84570cda1ec48e6873513fe280c1fd89f882b30e340108291099a205c0ac42918baa161400382139ed2170a055c2050156084616685fd1e2637940d584df1b22084473a8284815700fc10682050042011c2ea80ab02a644dc003878d092617fc10941538cea054a109c3bd16aa10f20a9c007007a10b2055c6710a3d00fe01080ef041a081401080470cba02ac79685ff086e484c1e28159072a00fc0a984cf05fe0a420a9c5150996176c26c403f81563cb40108047041a17fc1e28395092600fc6ba85db061100fe27080ab1e5a17fc2498021008e01cc1c3827f0b520ddc178851f099619ac7998477000e2564060803f086211445e240c188f211fc4aa403f807e08d4360403f991231c467a803f198502ae270820d040a0084023865d070e0e340d580ab22f204bc17f80c11aea13342ed81c302a503060109179071a14542c285db0cba04bc17f80070386170a055c20d040a19740eb80bf07da084c0ac82ff0c9900f617680c0804319740108485015500860108601088a00f425684850322097c19485d2898f182c06d44ad888a00f4242849b84be16f412a448f8bf241fa242c20700791116162803c865341c40ef40e1811200dc194848f17da120425680e10aea0c3c5ee424188ca125a01ec4270079050e5a68b5116b2451c5af403d807a1804010403d888a09040c8848503ce147401e8143000e350c46683b111a9121622286708483090401082e51e66015409d81131e55120661490431861090e29e8a748483111433881e70a3a07e461e8481048208e469182431a15120646d88c5115223541aa89fc88c3170c0034445804218242ea443b9bf60c1a1c0c05702290d861a78de503c60c02184c78d000d00861b08309016600821b0c0210687187c79643099e26008213cccd9198e31d470e8c2a81673ebc059419586020b9c0ef40e1832a1c3438786bb0db6038421d41e199e20fac679402180420784103844483c300841a18485004300840e081e10041022624d8088847b115c6da403d987a33bc841823d1b7e348a010c03d004209e433a898911ae0c7448542798bb635d4010c51d0ce2175420082790a3a19c4335802084f300f44a4851d0ce2197418484e304f10c2632e8eb3070d09e61b084f9007a07e428c847704f2160c18483030c9614e47ff832792be26044b8910712a50c2628c827903a6160c2ea820d0276009c19c427988ee00f42ea8073041a02f41c68279061222f44af88d71302242c24083b104724082184c2cb0276009c2a1410f9132226c446900b114501ce1218dc1070d00f632e803d00e6081c055c301060e1924025811480e7109c01ec10f0cd6079c28e837705e2131c1c0822d015602f465b803d040e050a01ec66b03ce147461e86510cee350c01e842d128e01cc49f893d0cbe16546db869d093e1eac388879f06120c9a216cd43187a220c1fa8cbb1a990e06263810f0cd614740f38381000e1184216810f0cd6079c28e84c7187a19746a1888307ea353465d8d6b0b32007c08a830688c313a40038c3d0cba350c44183f51a9a35ac230802b1ffe01ec0db8117020a370460c442d87823cb4220842c89d33ffc1e04381821e19ac0f3851d098e001c32e838109c7357c1e04381987a350c1fa83811a99137e06280d503ad131e241810e895b0c9c741870d17aa39e45f344838cd6174c05585da889332dc685830f0a490f6e7308f90821f043c0f3894d07b6258a1a1c307009637ec9038de083873b546c2814a821f120c21386710906043c2ea4179848208fc11c8cde813708fc11c8ccd18da33946708cc102f2026a01dcbf917fa0f9c5fb40378956070c01b803b0891043e2568d75090600842004089898e302a010c3010b7616f41838ead00a2015c01a801f003202f46ba85190b52192c1bb865d05e20d0c34280070c1e0ccc7ff86b3071a13b426f8021021e232c118808889bf12ac0e1408981122f945de809917d5043e5e88be317f22fec0878bfe895b19742568d750a3213841c6838703a6160c10685b5022a3ccc18184770c9614e47ff84de89c309ec79644df8a8613563fd87ed0fd2017c3f944c7980a0f9c60344bb819a150a256c4830ba912ae11c849b89360fd41f78cfa89371b5c680448f977e2f141f38bc081132ef460580e50111123660983e7182902265e98be5180e0224606448383c2) (ReplayFast.packedGroup 6 0x3962878225072a06ba05ec0ad04f102560228021017a3f2c180864b060e0e340ca8e6b012a2e3205ec2c1008a00847e58fbf019e03a205ac50f054501167ff8044812b197404a805505fe080c01985b70b8a097204ac25f0b7e0952023c3d90179011602380450ce2025405a85d50b7619c205ac045012a081c01086710ce60c1c756801f20a902ce059823f04723392055c30f118502560108045008e025405580b5071a0e1c0d582e300e619cc24983c1000e0224020803f061e279c4f189e52016277a05ac27b1d2102ae1038095808a00843388047012a1754180864b060e02ac1c683871cd60392055c3070ce63ab400c80aa812b19cc1838ead00320c0432581911aea0ca41688401079e0dbc2b58dd709ed01160238493008a025416080b5020e03a4105824f0a42078c0034107808a02547e582d1020e008408f8203041610f41eb83ce823f02d402280950582011c074c5d301d1041e0238493020e02ec05a80470ba5041e04a8045058202d402385d301d2080c7e5820b087a00bc0108159036d03a6180825b05ce08aa05ec3ed10b20ba4173829681770f0423040b5812a3f2c02282d10a8502ce5fe82311815025604a80e8815b0c0405d82e71b7d025604a8107060d025602380ad0bb2011421084930042054c17382ff102e001c1cd80bb023e0e5404a80b51a1230ec6a084eb017a0c3c05941538602041e2708044815b01142108047004216a408383030bb6122c1818493000e02b4233843702d902b626884eb033a026c64a8d09015a30ea083c0450042129c02384930cba04dc097810705fe049c21b85db0223001c76e85c2820f1084010830105ce176c08c80bb0faa0e6a022c047008a041c24983c10ba60afc003410782223f2c02280470926008408383070606082c1e0800705720f6436441079f96008432e817100aa0bfc10181070a4225740f3815282e30084180825f04aa192c2df838d0a4239ac27a4111808a03a602380658a42257414d4045808e00840228111060e080c074830704163f2c03241598d0a3a2c202406586060e1c15c82e91d160192088c045008e044417382ff04aa05c40df8159045505c6023804502220bfc24d414787d633b2088c12f026e3f2c0108301024e080c074c5d308d90116023849300420ddc022830706060b9c10681110bb6001c21e811920da306404a8d211a1230ec64a828f01d23884751411987b2122a022c111008a0bfc17382e5008e124c010839b0232176411380bb023e3d141ca83f102e2001c04a80b51a42342461d8ccb09d60a3c0748d070339047e09784a71d86132c08f411987b2176c2454045825e04dc02384930042197418082050bb60444093839b20da30640038095008a35342658ed5023d044605f80c92009011e02381190605011e02380210ce6051c1084047859a00841c381110a420e340d582e3094e197402383050c9a0466173821082230e1c1c681ab03ae02fc01082e30232119c08881ef060504466ce84a7025e04441d5817a823300841c3838d03560b8c6c8849505da257479680070c3e0462176c4a70d0a13ca171ce6b236a0532148c291057f148405a41739d6a05cc3e742a38b1a16240828eb508c6125a14dc5db02a50a4625386a484fb260c1d8896084f3045c13c42758536401a0b9c55b0aae05ca0f3cd890221078e3c68e99016900de0f1803707d60fd469541e39a4e306c1f78d24833b02f45ef415389260f040a940339eea0cec0194193991632341f58c8e82b70fd41f78d1682632f1c5e5411f8bae124c23040e58d0a13da05ac119016a0fdc1f98c3a816b30ac1fc8d40815f025461d8d311a4232d472b8d08812b025423c847f13f50256500847b13ed01961ec80478d0a1012022c8db0a1a234a011ce6108750086010802307b60c1a010c023004204c46fd8dd905c6077201ec1b90169008e7ff8021007a008c6f6865d1d663ca46f68fa503a2361c1808e9104fa062c0d88f5d0aa6047a011c0210046146409a862b1e1243a4909897b012a3cb413f8065059e3cb4784827b0d0a0e1a01ec0230042197428f81d11bda147409a818f04fa1a0a011cd75008e039402c8021008a008c1e38395007a02bc003402396ca04d401140e5808e119c01086bd007a01141e38007072a02be3c684411e5901160238021078210dc4bd81350d7a0114267403d82b600840ce803d01ca176c10385db1f9602bc183800702463cb42fb8483131226141dd896282b7008402380e50bb60afc1e040479ffe0084072804703a249946d384632372125a023c0210d3e079c0728493008e054e08c8006808f039424980e5008d04666a18d4d07ea30f207bcb47160a11f459940e58686023a070c33d236d03064a5893b08fa250a05eccb507ea32aa059c9e5075e277201bcc1d07ce307a010c021006e10ac21382d1098502562338095072e10f204dc0c112fa11ec4a8408f81663c4a01bc04f006d01c6187804197b210440204047800e04640384041a0762f6a01ec03d09b900fe04482350956305468c83e7182500de01083770cba0bc4023803f06020c1c1b080bd05ce00dc11380410d063ffc2ea86710176001c176809904ea112426582bd245a0e0c312858b1ea6170a020c30105ce0c1c09b8817087a01046ba85d902a6001c89b83bd09261e32020c81b0a3d)))) (q (q (ReplayFast.packedGroup 6 0x57618b88fc821b19ac1dc8317021904a609488fe82b738f445c41218ca2048202ec05d0a91054632a8336828710940e241218cf60482033c29d00cd050612283de826f05d41f2404385aa010a030c4a900c104b60d49092821722ac1aa88de81730d1c34340af9f4a0e2c05c4075895201d4057810a824f0d6c1a988ae802309bc008834b08d604b2088c3af000d043e40683a2821701d479a4107a3f23d1a07bd0ed11d503b633c867b148d03962b1880881bb26448d68a10817b02f433c844f146244bc27f8a3881830d6c1a98996817f03041918317017d03064e9831d072102fe4f1850d13b501d603a8140817b13e47d380bb876e0ee2056d0a711e1029e7ce8110812b0e3c0f9407b92ea100c4ab4079a2ae4622039c60d098d018e010804e80a3241c18e88d4809f008c8ad804f064a43e2027c02302d1011e0ab8974808b12bc2b186870556184c237846b0a7d00f61d99032806f0dbc0b54023a356013c8388022805304dc093402380460084014805100f214842b18f8b009e011c05d84048053013c011800d2376192c0148037007a201c04a8474807b00dc0148021001a011406e8072806f008402786030046386c2ac86f503563ffc0d140298042013c8dd86490c060ba4173864b040e14d4006804500463ef409a8007005203740ec8807131626141108297008e194c29487a509961d148ae83ff0a9e255c085840b01b6126401e80e5015a00da028ce1b13ae06c437a4023809e41c4027807b00c60034010865d014e008c0ed8475096a180c1038609033202f2011c0a7009e018c00680210cba081c8dd85350c96092c75680510096088401188bf1272249c4bf80c1055a0ada053c063017e01ec7d08063040e46ec29a8fd105ce03dc14b8363033501ee010800d00c6029c03d898922362d6c5a989852172001a053c063009e180c05380bf8a3e069a053c021001a018c03d89850ca60374022898b0f721d6405f89bd15d6029c54b40bf8a6a048c8dd82e7040e0084006806301ba01144c286530cfe1b5407685ff050e025c05f88be81db00340228021131203744c286530f4a1d144ab89750806153c00340a795de3864576407b8c12013a031cfff0042013c0068207237614d416d81230c1201ec0ad8f09049626140ae80a7021e1ee43d287551312164c53c8b5b00c6050c348810d076619a45a540dd820e26f41aa8a9680f700348dd808700420b6c32e8683130a17e40038957075e05b432983a702a201ec06e8669094603b20b6d0d71311056e307815a82bb043c52e8adb15d62a5c5768af5227e2b9c33482f282b7154c1f0801482b3056403888f882b3054c1bf80e482a734640ad848c828b0ad4225414396b61302039c98500e6001a09cd1bd0c2502f67e080bc809f46ac02740af815e484c370409981320512092c6531d01013e8dd82e7009e049478e864e824b013c8dd82e70c96081c01091630052095415d922d06ea035c1a040bd8782001c5a98517092602f208fc02522f904662598da48003317c63d8000822f160c214410f8cf619dc55f40bf817e060a083c35906a226ba07ec16f036206cc34340c1924e0d7c487400d8cba008477e800c8137026c06040798ac601e40da810881ef12a409a905e81e719e433d891a801f154c092800f0d0d03a6860813881cb2fb466a83f50d69037e1d990791f71037657a8351157d02e605c80da817f06f44bf40bd8286026469e40bba30e067c83040b58c5e0942039c95d00e502be69f91f9048e204a056c37b1271029e49c8351124d00ce019851880e301c404440998132029c5ab40ab80921532053c3ad07622d3a04cc3af07622d2203fcb4d01ed01ee03f8aec80e70a2c4b140658b224472014c65d0052383c07e80c50045018e5ad8236808b19e433d8ab8807b192c0dc841a8053362c0ee804b060d008e14082890bf20cb2010c02900420934011838c805300841838dfb071a008476883068043011401080291d423ca46f68fbf1f4a19743418173007a01947ff806305960d242ed83d7048202ea032c045005237b4794829d00423e9423a8335005e12c406d814d0aae0f5c27b4029808a00840148faf054d00a60398fcb102e165c01480210056011432e80651abe00641708db1000e13540874073808a00840328db10cba357c1e0867100c601cc017801f0baa0ed41ec915d08d60242032c045004219740328019005602fc0668fcb16ca01ec2ed8007078e0a42032c04500c601cc04c80650719018e22e8205041a018a032c045038e0b8c0038021006200bc00f80651f9a0d9405340658962176c32e849300ca04d418683030232478c2028c190d0a02ba04cc073008a19746af80651e1209ec6dc4073808a008423a8207058a0704018802f09623c240394095805e0572039c32904aa03cc2df85d2808b01140108073012a28d41c681d3016d02561668073808a00847df80951ffe081c03985db01320e3460c81cb05c63ef41e0811719fe02ac655409989c2025618383011ffe02541c680eb051217e404c4095808a3ffc04a83071b0e00847df865d059603740568477070602d41bb85db078202f2056c04506020e243258021060e39ac5c68d87030a3ffc16580dd0cba025413a86491f7e176c05680e5022a0e0408b803518ea331c6558c2b1a5233fc18580df1be1) (q (ReplayFast.packedGroup 6 0x3e9c3e7816308ca08ca007c3d3001e357a017c55307a6066401b8537083a00bc0b591e50186116c19c80e0806f12dc01b86868333154c8f9853b0c8612d46b0846b1dfa10720cac2fd05ba243a0c2c025009d00360b4800d11e905a63358184801b238c32c800d11de41c40b48198801b00342d48659032a0662006c8f3001a427c0b488e48333357c4724169918223b446e8169033223bc301860911e6238c74b88f0833308747a59026830b0614027419591de11ec47683af00b504b60968ede8327143c2c4407b80f626220c8c04f004205f20c7c319121d061e0769154829305241a64185804a43da0abc671009e243c012890681fb17fc4038d5f013a36e4007892701fa101c09e897502ae2dc2005c6531b061e9400581f90eaa3eea0bec15b227a23d2027c04f106102e670780b8829b05f4486411b84d60d9c1a54119829a046c08c400d91e6003441888dd06f2427c460400da17a23d400688ec80a3008c0284113863e044a0c1c1c902f7154c8de413b827a04ec02a8d86824312a4090403d8cae00f2051c901119e05ec18c80211259024e2de906c801f003c2a985ff0c8614e434381b10556024c15a80a31a224684080828482fb23cc189893682f7233c18a88e882f313141e3407d80fa11c42c54017826a005a0bbc2c302ce179a089c8dd0342230205cc18f0316044c8fe401186d6004405c40bf817e456a0b9c5931f7105c66bf8cbb226e111a0b7c0c501860dd20b6c5bb1ed105761c781ea826f06ac0d6868681ab035406182d88267036471a4131912e0994084412f80461752000c001145a0f9c0bb8cbf02ee318c63f4129825230e208fc11f04ed04a624083ef07ea34da093c2090501048620a86e0823f08c4044410d85ae112a014c12f0051042e0fd908681ef1ccc92183fc81db03740bc85f517e5037611d8231047e300a069c5f901a607940fc82890506025c13081831e223a72069c7030e121c543698e9d0306098404b8e26819f064c09840c19c9e36840a740bd875e0aa422c40bb84520f042e140b5893e13f485c40698c6e18e40348219097902b66748ceb07de00ea03fc07f16be0e845a340a58c8a357a049d19b0d02036a047c093084501860548eaf011e062a012c021001b00340128ded058a056a012c00d00c2029432d815b058a491c66b92490d063c141c68293088617e41b6836f037602b405a84f90a0602ec18b90e70fb2129c012848881770dbc1b687dd1202009419e40b58cee194c05a88e50afe1da43ba90c7000d02d618b815d026623da030c15b001a0b1434b8fcd03d2024c9248f05071a01848bd40ab8c160f3a052d247014a057410b8128814b05cc92340258cb6009203cc4a7023d0096012846f080a053408d8078811f044c8c540798c1e0462030c1cd038e0b147e6826d01b6103c1988008802300442a34049a0f6462c42d404588260f1a018c03115e100f633d821a801b0034335806310450036010803d062e003402280f7062e3ef44748505000d0116006803d062e19ac51987d909f202ea006c09d001a088c01e83170cc6194c33680790f5500f604e8045120a023c022800d044600f403080ed0091018601e866b00c212fc6da80a50169018609e803d001a19ac0d2851b016a36d433d8b73026e265a022c09d008a01847de915e80c31f740304045808a03b401e80ab1f7a36d405ac661120102ae02280ed007a01266da86330252237420b88ac808b012405584c9007a00342a98fa71ff60ce411e80b7008902ae007800c811f143447d4079873a0372024c4f907aa457a01ec0c1021500363358063007a00340ae403d91ca0036411807902b600f4006835b021a4332006c31706b600340fc82c50fba49240678048807b00f41aa808f013a2742047c03d06aa02f400681f9011e0b14924837d0726281433180ab043d023e169924906fa28140478663142e16448628006807b02f401e80bd001a07e41629249000e0ebc05a8d830cf6285205ec0bd02b60b140b740bd82b602f406982c5024102f600681f913fa02f46c183b32159023e2e6808e821b02d4003407991560c5c456400d801a01e4006866b017f008c41840b58a1a02d201ec0bf02f5003601e800d02b500f601e816c821728141aa898c80cb049c085403d858a00f49248065062e0302032c0230215012647b89090cf6019201ec049015600f40248171015714340034049809205ec0ae4049804604343358049058a0d3c055818682f702d4003403d807a4332086c10d00462394159800682e7239410b88e682e300f401188ea82db008c87b40498ba60b1412f82570092355414040b585660ebc05a4169875e238a01ec03d0042056a090c8f104ce435c1d48225141204846da410d8c12099a01ec03d058a3c1419a838d0396183c308828d05d5018627c83b7021900f6010815b00460b140b484f921ee0cd40b6803d00c205c418b88ad121623f4481835b221d05c601e826711e205bc090c59309f2194486b87bf0752133424e924911ba048446f403d8ca204a40b88317115a132447e890906b600f20b8c65104ce23bc472803d02df4924085416d858a17e424782010092077a030c06100e905a60118f0502d2034c0b6816f062e0d6c456416f86d6042a0b6c16d062e2424264826882db117c1338db482d343dc094817d11ca) (ReplayFast.packedGroup 6 0xfe028804b007e0c8419288210046203a028c03f0636012e0258021007e009441f83171059012e01f804b1072209418e80231021012e01f8317107100fe0258845007e012c42e80511066008c0c7881c80a300fc025831310b900fe4028021007d013e005800c8097002c01fc0851d2100ee12a81df003a02ec0f940378cb63bf43398019802a013c01b80190cb600ec0e681c700de046404880d900f100ee00c80ef1f7a196c01580cd1f4221f47d18895114a436c45390571abe1cfc5a6889f110e0ebc0a140199f7a129c32d804f044600ec00c803f03ea012c24985fd059a02dc04f82848097129c027803f00760074005801b05de196c0fa804b094e014402984d280a3129c02890bf0501014616281908097193400f801d00ae012c053859e807f0274027403b809e088c7de800b094e196c04e81f5006e10fc71f81d701ea0a040fc83bf09a6048c912858f001a00b410a8984806f004c0c8403384aa0382017c349071900a6056803b07ea051a00bc0371dfe15840bb4015812601440b4400b807e020c4bc80330016005417f805500c6197400b8fbf104e003c0ae81f900463764010814907c617c409581c3032e001c7ff80d102420444014802f056209f2041c00b002a018c32e8017004235d408b803f0256020c6fe818a807f002c00a8055002e018c01188270ce217c432e81150b6a1752019c4e1002b005c03180230016376401081491f7e209c33885f11ffe00cc00a816d000e0f0408f40338046002c6ec814901c1002e1838063002e3efc0108f33000e003c079802d104e07e47ff802f06a2001c01180d10632241c47f8111001500be08089308053042c08e812c802f008c068813b00c619c40978007004617c4010814b08fe0524099816509f2197400b82ad0aee0354059827b040a083406583690a8204242da82e5081a00ca00bc03f00c600840a481330ce2059406e813b000e008c2f8814b08fe13e4016867b0052005c498802f12560ec47ed80f6805f04ec0318671000e11fc0a481650be200bc3118fff092500be03181330a2204ec338800708fe00840a481650be2008c0719113030204c200bc47f09f2008c158831901c61f7448384930ca600bc50c88ff002e22b2014c03f005a19ec09d8007004617c4010814b08fe04cc27c802905620c644838653005e286447f8135115900a609980630ce204bc0b28021029203b417f865d0fc200a414c85188053018c01089310fc203b417f80070b52197426b8511005222041d88120807f018c0978149026619c40b280ed000e17c432e82e5081a22042dd803f1abe124a0a4c14900c505960118d991bb20c1a0a5c8d9121a0c6449b40e381c6305a0a4c02302fe19c209dc977025f018c33885f1025d04ce6ba8062823f008c08f80d08223090c08883ad14ed04b61878ca082430484609823919e1048611a832e823b042c1878bd707d6328a085c1e1180503c62fe85d1212103a60b3814881c733d411c80d0810331cc07880e3178901961e68006805f11fc7ee8fd8805b00b448e811b005e3efc48c402f800e00bc48b811b123e480c05a8922805f00b448e8827023500b609d802f0216249401684e50542001a017c12d00c900b60968065123e042c4928653000e00bc48a82a10bee001c09680f3034a182448c81711242140411783cd122e2ea408e8121005a23dc0cf916316f60c3c5cc402f800e042c4928653025a10941d7802f0eda1e8c0798069122e04742b980e880cb019401080808217046c84f812d02660204300892301a2247c08585f1001904ce08d8601124604b4010909f001a0194068810b123d04b609689232406046a096c12d0266248209dc653123d04b648f811b025a1ab448a412d825a24942c991e9000d04ce09d8133123104ee0a5891b0236247c09d891500be19cc48b414b8b5204cc48c87870ac63d142344133923e04cc48a813b8d5a046a099c0bd000d04b66d5811b924e040c47b4029926624ac014892c82070c5c18e800d00460342080c92d065624aa070c0ed01a3235446481910d5a480c3cb88cb11ae3a5c46c40bb873205e2041c00f0105024e3358184810f0914049403783e23bfc2b0816702360e7a017c6951f8d0056099921a801f003c027802f0c1e3e9c0468659002a060c043814b0c2200dc06d80fb0aa61a1c08180e101a2003c05d84e70cb219c479985bd0b9e3e7400384b502023cc40c34101807e455200acfa7005e183c308803701a2154c304800f23420ad400a86710b9e0404043812d212a04ec1818112820300bc01b8fa70c22468415a860f0aa6182400a800f02ca059c21740e1820204148d04037805e154c34381b10a7604dc20c8603242e196421c402f9f4e154c01b91a108ca1a1c0178491039e06c4070402f805e00dc2a991a108ca058e901813881c3154c30090a5002902ee2a99233001e034409b813b021100de7d38553006e00bc32c83c901a2181404686871ed216140028273000e03ec6d180ba806f114c070800f0aa600dc06380f502de151c09c40378356003c7d38553000a0aac235803706e903867d3810108a633dc13981ab001e154c23580378ffe0752017c04f001f154c1e9819901c200dc29b846b0aa60f4c0cc80e1006e14dc7d3800f005e1a1c0bd81f7066617cc16591a101f2389a070c1990aa6))) (q (q (ReplayFast.packedGroup 6 0x1a1c67b80490cb2002c00d801d240a20ac01d401d80921a1c67b8d750ce202c4023909f027211bc00d8007237a04dc32c83770252001c0a9822d001600b4006801d0082007c8268ddf1bfa02240388081051e242c8e380391029007e12a802902820be407580ce803b0464060401b8092011c84f8139018e03343438cf703ba383c00e801b003e3c740934049a0e200fa023d203002b005400440178ce2005a01fc01101a100f6283828a807300fc02e4011801608b40ad800d00720c54483822d063e07ec0038d75045a196418a803d1b56242400885150ce6241448080bd1d4e23f2008c01106d623dc16f8dab12123ebc6ba84f911fe0ec411783cb01460a9c456403d845a001c33885d5045a00441b581fb1aea13e418a865711ee243433d8353007a23fc28a82a1120900f61b588f705be1f741b7900b07620f2c48288ad001e183c1574039862a243a01ac32d071e09c2017c797005e25cc0058035001a0c54481403592b6001c805896b01a23efc8388965045e25ba017c037009e001c4b2882712d6088c481894f062a02f4468907112dd0066191831713c1005e0ab81030011004600581130016034400683150fba06da004c051001a004401a8009002e0064254802f06b60d4c45f811b006e1f2c89d851f020d00be01a897f0072014400686570022262400b86770012006403f80531272201c01e83ff059e121c2a085670e0a06ec017403d80a624e401a897f002e255c00889890cee00e44c58051001a195c3d187850012006432d8d8f1f9e0ea44c38f470c1e147c0728787021e107200cc0111312005c01a897f12ea01ec004867700a2003432b801912d2261448784a30eba354a01cc0ef0011005e111800980a2003400488bf06b6101c00889890cee195c01c80170bfe014c49c8051001a002445f835b080e00444c486770cae261433f870b032a07ec46d82c5050609847ca403983f201aa00bc011002e01ec4c48051001a002445f835b080e0ffc01a89630cee02640af878716a50026029893900720144054801707fe3ba403081c703760024239803512fe00444c48677001a195c01e802d06a625746d9403d8012014c49c880706d602942328370807300d401c898b130a014c49c801707fe258c008898900a200344ab807f00f60ecc01e804702360a5489d4047802e0ffc01a896312fe00444c4867700a2003432b8353067e1efc0aa87511f1244644b4403d8b2605d41ff86770cae0984074802d06a6098c01e81251fa61e4c0fe81fb0df6186a01cc98500a624e400b83ff006a258c4bf801100a200342fe82cd008e1dec3be87450eaa1c2c02482611f9a47d4142895700f607e404b83b322321a0c0748435005a11cc01c81e48093261402387730ece00442f18988808f014c49c82cd002e0ffc4b18011131205cc4ab80a90d2e013477440178022262400b826112c6011c3c58771130a3f9c4a64047802226247808984802f014c49c8963006a25fc00889890cee01440068807008e07e41a7898b130a07ec46d82c51cca0a044ab807f012e0ecc0a884fb06b60d4c17d8969117e046c00b8062808f014c49c8051001a261402a82c500920d4c023811a809300444c489630cee014400686570cfe419c3858957032a3f34203404780a624e49258054806b0044024800f00f6255c4c48035130a164c6dc85fd1316001c1d787410a9d00d64c2800f12ea258c250803500a2101c0248957002226242c980de806b01244ab898500ae003c0088989130a014c49c81d10092255c03d80350316025c1d240358022012403d8035130a014c49c81d113120554023875f0f0a44d2023c011009201ec4ba89571312357429784a30a82064c4b440358096048c4c28053127207440248957002226244b183b3006a025c0c58155001e25d48c98da915c100d6025804900a241ec1e1898512ae258c1d9812300a624e40e88175008e15c4008800d00c6096487f91fd027e319c5df8c6f006a07ec073406392ae00444ba807b08aa464a025c01113122614029893903a201244ab91950312025c0aa806312c6003c4ba807b0095018e029893903a206240aa9195012e01244ab803700ae25a400780111312255c4ba807b094610cc7878d5c80970ecc79e8ae08093011c02989390022014402581d10d2e17fc6b080a910863abc15e84db015e088c024404b80a624e402880fd117d011e029893900a2012c09180470bfe018c054919480c736e420340478096014c49c801100a2003403187730e2a01bc016817d1e0a107c1ae88bf080e476c03a804680df012c029893900a201bc2038db904f64922037c0630ee61d644ab804b0246014c49c8011131207448ca8189196609fc0aa89751b722b844b1404b83f2014c49c8051001a012c031877d0e1606541ad88bf121e0c5420f88da8097014c49c8011131207e433b8051001a195c02588bf06b601ae0f68194809707440258eae80c72614008898903f216944ab8057875e2532008c0531272004404e811a802301440be8053127217e41628f0500260d740dd8db900ae22fc0088051001a101c069405780a200340298939100e243c18a88db052602aa008c05312720144006880706b60d4c45f811b06d60044137868701420d2c0d9807280ab01440be405380d6014601080be8097088c09e80a91ec9) (ReplayFast.packedGroup 5 0x23fc016805a80030054008800b007e005c2e7800d000624cc004892b005a00046ba90d109f2004c03482f7000d002600a8d7500220054005803f002e173c4998037125a019447c8667001a000c2c882dd0cae3da42e08ba5195a0c3c2d98d010f0232a400440038022000a009c02d03fd004601f8013002a1ab400d4007807a001a007c797002900260109162800b000400a4003920e0c4c49840019aea00040018d990ce1000e00080030b0a00642c084650ce218840119217092e04141c681090a8e007409c40038002144c0018f690c1e002c1ee90710061000e0028001003204dc00785130a2a00e400384f903f2002400880470bfe000c00d85c3004a021c017801f064e01c425090b9120d001600080190002003c28985150072001c0028003004b170c00ec5cf007d0016000800f0a26145401c80070006170c01f8013003a093c2e0815880070f0402c8e550bfe0432000c00100060b1c01f40039aea000400180cd0aba0012001c025004600fc015851307ba009c064814f058a0b2424b80470005009614f80db0abe00168de8687002217fc023802501b6001403691b2804b1a1c28980d70c1e01f4232846f005e006c01280038006094c33840038a2a0f04003851308c20924038801f1216241c05a89008003003c047803b05020234000800307921a1c8de80070a2a00cc30786050c16119423780350b16022c404834502c206341e087b7009200a2019c08f00760a04046800100060f2428a91bd0d0e003c025828d23660dcc036803520ea18043048497003a113482480328007157c1e84001807e00ec047800f1aea010407f80fb0b1601140018d75001e023c01d804101fe03ec2c5804501e2023414080110bf219c407d80c50a2a003c00580b9027a03fc00380090b9e3da491680430002013a00fc515003e24aa022c0ff00ee14541e080c3018a17fc0a280450e5101066ba8515011e00ec0468041009a022c1e0404d811e02346ba8515213e001c00780490b0241c4026404f917a22ec45b805f11690136063816280970a9406d403b807e427c6ba80230a2a023c046803f001e00ec0038e0f07820104024c5c30b9e007412a4041a0e23da201dc0f9048100a600385d504250076014801c806b00a401a403980520572017c029018100960148066804700a46af4021805207ca00cc0291bf900460148682801325b40178009007200440128a808023004401180251475004600880190042275201cc01100120bd401189ea805b0ec400340298cba19640b48008803f002c8a2401d812a458a00dc09d007e006c3428f04803719c400d80490cb2368c2ea401b9aea)) (q (ReplayFast.packedGroup 1 0x1401184930136003c00a8d7500220054005803f002e173c0068001062624240a68003000e00dc480806506ae195c27c851521a23da45d2820e800f) (ReplayFast.packedGroup 0 0x1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24991 : (runProg 6 (evenMask 217) (s24991,get4 s24991 0) p24991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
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
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h46 h52 h54 h64 h76 h86 h91 h94 h100 h110 h114 h119 h123 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u92 := (R u28 Z1394 28)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s24991 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4038 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z891 86),Z5175,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1873,(R Z6804 u52 52),Z1873,Z1873⟩,(R u127 (R u119 Z2853 119) 127)⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4530 u114 114),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R Z5482 u91 91) u114 114),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2052,Z7069,Z2052,Z2052⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4804 u12 12) u76 76) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5658 u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2247,Z7613,Z2247,Z2247⟩,Z3550⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4890 u12 12) u76 76) u114 114),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1630 u64 64),(R Z6286 u52 52),(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2485,Z3786⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4255 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z950,(R Z5353 u100 100),Z950,Z950⟩,⟨Z1922,Z6856,Z1922,Z1922⟩,(R u119 Z2910 119)⟩,⟨⟨(R u86 Z287 86),Z4711,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u71 Z1167 71),(R Z5525 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z7240,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3359⟩,⟨⟨(R u65 Z431 65),(R (R Z4821 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1407 28),(R Z5680 u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z7725 u52 52),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3619⟩,⟨⟨(R u7 Z722 7),Z4968,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),Z6614,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2581 u52 52) u54 54),Z3837⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4360 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z987 28),(R Z5418 u91 91),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1962,Z6885,Z1962,Z1962⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z319 71),(R (R Z4752 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1213,(R Z5587 u100 100),Z1213,Z1213⟩,⟨(R Z2161 u46 46),Z7307,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3428⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4841 u12 12) u76 76) u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1484,(R Z5700 u100 100),Z1484,Z1484⟩,⟨Z2401,(R Z7810 u52 52),Z2401,Z2401⟩,Z3674⟩,⟨⟨Z782,(R Z4992 u100 100),Z782,Z782⟩,⟨(R (R Z1759 u100 100) u114 114),Z6724,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u119 Z2651 119),Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4470 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z5444 u91 91) u100 100),Z1023,Z1023⟩,⟨(R u71 Z2010 71),Z6925,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z336 7),(R (R Z4786 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),Z5610,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2206,Z7493,Z2206,Z2206⟩,Z3489⟩,⟨⟨Z628,(R (R Z4865 u12 12) u76 76),Z628,Z628⟩,⟨Z1574,(R Z5947 u52 52),Z1574,Z1574⟩,Z2438,Z3739⟩,⟨⟨(R u1 Z814 1),(R Z5094 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u100 100),Z6764,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z2740 u54 54) u55 55),(R (R Z4000 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4091,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z902 86),(R Z5318 u91 91),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z1897,Z6812,Z1897,Z1897⟩,(R u127 (R u119 Z2862 119) 127)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4554,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u86 Z1128 86) u94 94),(R (R Z5496 u91 91) u114 114),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2064,Z7102,Z2064,Z2064⟩,Z3317⟩,⟨⟨Z387,(R (R (R Z4808 u12 12) u76 76) u91 91),Z387,Z387⟩,⟨(R u28 Z1344 28),(R Z5664 u100 100),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2254,(R Z7625 u52 52),Z2254,Z2254⟩,Z3569⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4899 u12 12) u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z6342 u52 52),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R (R Z2503 u110 110) u128 128),Z3803⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4268 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u91 91),(R (R Z5357 u100 100) u114 114),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1928,Z6860,Z1928,Z1928⟩,Z2920⟩,⟨⟨(R u86 Z293 86),(R (R Z4733 u12 12) u76 76),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5529 u100 100),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u121 Z2115 121),Z7267,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3376⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4826 u12 12) u76 76) u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5684 u100 100),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2313,(R Z7774 u52 52),Z2313,Z2313⟩,Z3644⟩,⟨⟨(R u71 Z736 71),(R Z4973 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,Z6639,Z1712,Z1712⟩,Z2613,Z3858⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4395,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1003,(R Z5427 u91 91),Z1003,Z1003⟩,⟨(R Z1972 u110 110),Z6889,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4756 u12 12) u76 76) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u86 Z1221 86),(R Z5591 u100 100),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2171,Z7379,Z2171,Z2171⟩,Z3445⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4845 u12 12) u76 76) u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5715,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2425 u63 63),(R Z7825 u52 52),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3691⟩,⟨⟨Z788,(R (R Z4996 u100 100) u114 114),Z788,Z788⟩,⟨(R (R Z1764 u100 100) u114 114),Z6741,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R Z2663 u123 123),(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4476 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,(R (R (R Z5448 u91 91) u100 100) u114 114),Z1049,Z1049⟩,⟨(R u71 Z2018 71),Z6939,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z340 7),(R (R Z4790 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),Z5617,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,Z7539,Z2222,Z2222⟩,Z3501⟩,⟨⟨Z644,(R (R Z4874 u12 12) u76 76),Z644,Z644⟩,⟨Z1582,Z6029,Z1582,Z1582⟩,(R u127 Z2443 127),Z3759⟩,⟨⟨(R u65 Z843 65),(R Z5115 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,Z6774,Z1820,Z1820⟩,(R u119 Z2746 119),(R (R Z4008 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4139,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,Z5330,Z924,Z924⟩,⟨Z1902,Z6824,Z1902,Z1902⟩,(R u127 (R u119 Z2869 119) 127)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4623,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5515 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2076,Z7154,Z2076,Z2076⟩,Z3327⟩,⟨⟨(R u65 Z415 65),(R (R Z4813 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R Z5668 u100 100),Z1358,Z1358⟩,⟨Z2271,Z7668,Z2271,Z2271⟩,Z3585⟩,⟨⟨Z705,Z4942,Z705,Z705⟩,⟨(R u1 Z1666 1),Z6386,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2509 57),Z3823⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4306,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z972 28),Z5374,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6866,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z306 7),(R (R Z4738 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1200,Z5547,Z1200,Z1200⟩,⟨(R u121 Z2123 121),Z7279,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3385⟩,⟨⟨Z483,(R (R (R Z4832 u12 12) u76 76) u114 114),Z483,Z483⟩,⟨Z1453,(R Z5689 u100 100),Z1453,Z1453⟩,⟨(R Z2320 u46 46),(R Z7789 u52 52),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3651⟩,⟨⟨(R u71 Z745 71),(R Z4979 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,Z6674,Z1726,Z1726⟩,(R (R Z2635 u52 52) u55 55),Z3862⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4424 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1012,(R Z5434 u91 91),Z1012,Z1012⟩,⟨Z1977,Z6894,Z1977,Z1977⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z328 71),(R (R Z4760 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1225,(R Z5595 u100 100),Z1225,Z1225⟩,⟨Z2186,Z7430,Z2186,Z2186⟩,Z3451⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R Z4852 u12 12) u76 76),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u62 Z1504 62),Z5750,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2429,Z3710⟩,⟨⟨Z800,Z5074,Z800,Z800⟩,⟨Z1788,Z6750,Z1788,Z1788⟩,Z2710,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R Z4488 u100 100),Z164,Z164⟩,⟨Z1075,(R (R Z5452 u91 91) u100 100),Z1075,Z1075⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6966,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R u7 Z344 7),(R (R Z4795 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1288,(R Z5640 u114 114),Z1288,Z1288⟩,⟨(R Z2236 u123 123),Z7580,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3517⟩,⟨⟨Z650,(R (R Z4879 u12 12) u76 76),Z650,Z650⟩,⟨(R u127 Z1594 127),Z6106,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2454,Z3763⟩,⟨⟨(R u65 Z851 65),(R Z5130 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,Z6788,Z1827,Z1827⟩,(R u119 Z2758 119),(R (R Z4018 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4172,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,Z5337,Z940,Z940⟩,⟨Z1911,(R Z6837 u52 52),Z1911,Z1911⟩,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩,⟨⟨(R Z268 u22 22),Z4660,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u71 Z1158 71),(R Z5521 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2081 u100 100),Z7189,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3352⟩,⟨⟨(R u65 Z424 65),(R (R Z4817 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1399 28),(R Z5673 u100 100),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z7707,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3609⟩,⟨⟨(R u7 Z714 7),(R Z4953 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),Z6423,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2547 121),Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4319 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z978 28),Z5382,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1953,Z6875,Z1953,Z1953⟩,(R u57 Z2943 57)⟩,⟨⟨(R u7 Z315 7),(R (R Z4742 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1207,Z5564,Z1207,Z1207⟩,⟨Z2131,Z7294,Z2131,Z2131⟩,Z3415⟩,⟨⟨(R Z487 u76 76),(R (R Z4836 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1464,(R (R Z5695 u100 100) u114 114),Z1464,Z1464⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7801 u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3661⟩,⟨⟨(R u71 Z751 71),(R Z4985 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,(R Z6702 u52 52),Z1734,Z1734⟩,Z2643,Z3873⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4447 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1019,(R Z5439 u91 91),Z1019,Z1019⟩,⟨(R u7 Z1990 7),Z6898,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z332 71),(R (R Z4765 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1233,Z5604,Z1233,Z1233⟩,⟨Z2194,(R Z7466 u52 52),Z2194,Z2194⟩,Z3470⟩,⟨⟨Z615,(R (R Z4859 u12 12) u76 76),Z615,Z615⟩,⟨(R u62 Z1516 62),Z5786,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u127 Z2433 127),Z3733⟩,⟨⟨(R Z807 u76 76),(R Z5089 u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1805,Z6756,Z1805,Z1805⟩,(R Z2717 u100 100),(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4500 u100 100),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u86 Z1114 86),(R Z5471 u91 91),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2041,Z7055,Z2041,Z2041⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4800 u12 12) u76 76) u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1302 28),(R Z5654 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2242,Z7600,Z2242,Z2242⟩,Z3545⟩,⟨⟨Z654,(R (R Z4884 u12 12) u76 76),Z654,Z654⟩,⟨(R u28 Z1611 28),Z6198,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R (R Z2475 u46 46) u64 64),Z3780⟩,⟨⟨Z864,(R Z5142 u114 114),Z864,Z864⟩,⟨Z1836,Z6799,Z1836,Z1836⟩,(R u126 (R u86 Z2807 86) 126),(R (R (R Z4026 u12 12) u76 76) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4042 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z892,(R Z5178 u114 114),Z892,Z892⟩,⟨Z1879,Z6807,Z1879,Z1879⟩,(R u127 (R u119 Z2856 119) 127)⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4531 u114 114),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5486 u91 91),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2053,Z7074,Z2053,Z2053⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4805 u12 12) u76 76) u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5659 u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2248,Z7614,Z2248,Z2248⟩,Z3563⟩,⟨⟨(R Z678 u46 46),(R (R (R Z4891 u12 12) u76 76) u114 114),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1640,Z6294,Z1640,Z1640⟩,Z2487,Z3787⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4262,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u91 91),(R Z5354 u100 100),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1923,Z6857,Z1923,Z1923⟩,(R u119 Z2911 119)⟩,⟨⟨(R u86 Z289 86),Z4712,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u71 Z1169 71),(R (R Z5526 u100 100) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),Z7241,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3372⟩,⟨⟨Z440,(R (R Z4822 u12 12) u76 76),Z440,Z440⟩,⟨(R u28 Z1409 28),(R (R Z5681 u100 100) u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2295,(R Z7728 u52 52),Z2295,Z2295⟩,Z3620⟩,⟨⟨(R u7 Z723 7),Z4969,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),(R Z6622 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2582 u52 52) u54 54),Z3839⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4362 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z997,(R (R Z5419 u91 91) u100 100),Z997,Z997⟩,⟨Z1966,Z6886,Z1966,Z1966⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4753 u12 12) u76 76) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1217,(R Z5588 u100 100),Z1217,Z1217⟩,⟨(R Z2162 u46 46),Z7327,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3430⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4842 u12 12) u76 76) u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1485,(R Z5702 u100 100),Z1485,Z1485⟩,⟨Z2402,(R Z7813 u52 52),Z2402,Z2402⟩,Z3675⟩,⟨⟨(R Z783 u12 12),(R Z4993 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1760 u100 100),Z6725,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u119 Z2652 119),Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4473 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1038,(R (R Z5445 u91 91) u100 100),Z1038,Z1038⟩,⟨(R u71 Z2012 71),Z6927,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1253 57),Z5613,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2207,Z7494,Z2207,Z2207⟩,Z3491⟩,⟨⟨Z629,(R (R Z4866 u12 12) u76 76),Z629,Z629⟩,⟨(R Z1576 u63 63),Z5974,(R Z1576 u63 63),(R Z1576 u63 63)⟩,(R u127 Z2439 127),Z3754⟩,⟨⟨(R u1 Z817 1),(R Z5095 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u100 100),Z6765,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R Z2741 u54 54) u55 55),(R (R (R Z4002 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4095,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z904,(R Z5319 u91 91),Z904,Z904⟩,⟨Z1898,Z6813,Z1898,Z1898⟩,(R u127 (R u119 Z2865 119) 127)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4566 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z5509 u100 100),Z1129,Z1129⟩,⟨Z2070,Z7145,Z2070,Z2070⟩,Z3318⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4809 u12 12) u76 76) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1346 28),(R Z5665 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2256,(R Z7628 u52 52),Z2256,Z2256⟩,Z3570⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4901 u12 12) u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6366,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R Z2504 u110 110) u128 128),Z3805⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4271,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z969 u91 91),(R Z5361 u100 100),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1931,(R Z6861 u52 52),Z1931,Z1931⟩,Z2923⟩,⟨⟨Z295,(R (R Z4735 u12 12) u76 76),Z295,Z295⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5530 u100 100),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u121 Z2117 121),(R Z7270 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3380⟩,⟨⟨Z472,(R (R Z4828 u12 12) u76 76),Z472,Z472⟩,⟨Z1447,(R Z5685 u100 100),Z1447,Z1447⟩,⟨(R Z2316 u46 46),Z7777,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3645⟩,⟨⟨(R u71 Z739 71),Z4975,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1718,(R Z6646 u52 52),Z1718,Z1718⟩,Z2629,Z3859⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4399 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1006,(R (R Z5431 u91 91) u100 100),Z1006,Z1006⟩,⟨(R Z1974 u110 110),Z6890,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z325 71),(R (R Z4757 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u86 Z1222 86),(R (R Z5592 u100 100) u114 114),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z2177,(R Z7390 u52 52),Z2177,Z2177⟩,Z3446⟩,⟨⟨Z519,(R (R (R Z4846 u12 12) u76 76) u100 100),Z519,Z519⟩,⟨(R (R Z1497 u94 94) u125 125),Z5723,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2426 u63 63),(R Z7828 u52 52),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3696⟩,⟨⟨Z794,(R Z4997 u100 100),Z794,Z794⟩,⟨Z1765,Z6743,Z1765,Z1765⟩,Z2697,Z3947⟩⟩,⟨⟨⟨Z141,(R Z4478 u100 100),Z141,Z141⟩,⟨(R u86 Z1051 86),(R (R Z5449 u91 91) u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6941,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,Z3071⟩,⟨⟨(R u7 Z341 7),(R (R Z4792 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),Z5623,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z7541,Z2224,Z2224⟩,Z3503⟩,⟨⟨Z646,(R (R Z4876 u12 12) u76 76),Z646,Z646⟩,⟨(R u127 Z1583 127),Z6030,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u127 Z2444 127),Z3760⟩,⟨⟨(R u65 Z845 65),Z5119,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,Z6780,Z1822,Z1822⟩,(R u119 Z2748 119),(R (R Z4010 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4159,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,Z5332,Z926,Z926⟩,⟨Z1903,Z6831,Z1903,Z1903⟩,(R u119 Z2874 119)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4627 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),Z5517,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2077 u100 100),Z7158,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3331⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1395 28),(R Z5669 u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2274,Z7669,Z2274,Z2274⟩,Z3586⟩,⟨⟨(R u7 Z707 7),Z4945,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),Z6390,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2512 57),Z3827⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4307,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,Z5375,Z973,Z973⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6867 u52 52),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1203 u22 22),Z5548,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u121 Z2125 121),Z7284,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3386⟩,⟨⟨Z484,(R (R Z4833 u12 12) u76 76),Z484,Z484⟩,⟨Z1455,(R Z5691 u100 100),Z1455,Z1455⟩,⟨Z2334,Z7798,Z2334,Z2334⟩,Z3653⟩,⟨⟨(R u71 Z746 71),Z4980,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,(R Z6682 u52 52),Z1729,Z1729⟩,(R Z2637 u52 52),Z3863⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4432,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1015,(R Z5435 u91 91),Z1015,Z1015⟩,⟨(R u7 Z1981 7),Z6895,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z329 71),(R (R Z4761 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1226,(R Z5596 u100 100),Z1226,Z1226⟩,⟨(R Z2187 u110 110),Z7457,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3456⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R Z4855 u12 12) u76 76),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u62 Z1507 62),Z5754,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u127 Z2430 127),Z3712⟩,⟨⟨Z804,(R Z5076 u100 100),Z804,Z804⟩,⟨Z1790,Z6751,Z1790,Z1790⟩,(R (R Z2713 u100 100) u114 114),(R (R Z3978 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4490 u100 100) u114 114),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u86 Z1103 86),(R Z5454 u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2030,Z6987,Z2030,Z2030⟩,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R u71 Z361 71),(R (R Z4796 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1289 28),Z5647,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R Z2238 u123 123),Z7581,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3519⟩,⟨⟨Z651,(R (R Z4880 u12 12) u76 76),Z651,Z651⟩,⟨(R u127 Z1595 127),Z6155,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2459,Z3775⟩,⟨⟨(R u65 Z853 65),(R (R Z5132 u100 100) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1829,Z6793,Z1829,Z1829⟩,(R u119 Z2761 119),(R (R Z4020 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4180,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,(R Z5340 u100 100),Z941,Z941⟩,⟨Z1919,Z6848,Z1919,Z1919⟩,(R (R (R Z2902 u54 54) u55 55) u64 64)⟩,⟨⟨Z269,(R Z4680 u114 114),Z269,Z269⟩,⟨(R u71 Z1161 71),(R Z5522 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2082 u100 100),Z7207,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3353⟩,⟨⟨(R u65 Z427 65),(R (R Z4818 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1401 28),(R (R Z5674 u100 100) u114 114),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2291 u76 76),Z7713,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3610⟩,⟨⟨(R u7 Z716 7),(R (R Z4954 u91 91) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z6434,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2548 121),Z3831⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4320 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z981 28),(R Z5391 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1954,(R Z6876 u52 52),Z1954,Z1954⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4745 u12 12) u76 76) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u86 Z1209 86),(R Z5573 u114 114),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2138,Z7299,Z2138,Z2138⟩,Z3422⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4838 u12 12) u76 76) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1469,(R (R Z5696 u100 100) u114 114),Z1469,Z1469⟩,⟨(R (R Z2345 u110 110) u125 125),Z7803,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3663⟩,⟨⟨Z758,Z4988,Z758,Z758⟩,⟨Z1735,Z6713,Z1735,Z1735⟩,(R u119 Z2645 119),Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4462,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1020 u92 92),(R Z5440 u91 91),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1992 7),(R Z6899 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z333 71),(R (R Z4766 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1235,Z5606,Z1235,Z1235⟩,⟨Z2196,Z7469,Z2196,Z2196⟩,Z3471⟩,⟨⟨Z620,(R (R Z4860 u12 12) u76 76),Z620,Z620⟩,⟨(R u62 Z1519 62),Z5794,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2434,Z3735⟩,⟨⟨(R Z809 u76 76),(R (R Z5090 u91 91) u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1808,Z6757,Z1808,Z1808⟩,(R (R Z2718 u100 100) u114 114),(R (R (R Z3990 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4503 u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1115 86),(R Z5473 u91 91),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2042,Z7060,Z2042,Z2042⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z365 71),(R (R (R (R Z4801 u12 12) u76 76) u91 91) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1305,(R Z5655 u100 100),Z1305,Z1305⟩,⟨Z2243,Z7605,Z2243,Z2243⟩,Z3546⟩,⟨⟨Z657,(R (R Z4885 u12 12) u76 76),Z657,Z657⟩,⟨(R u28 Z1612 28),Z6207,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R (R Z2477 u46 46) u64 64),Z3782⟩,⟨⟨Z879,Z5145,Z879,Z879⟩,⟨(R Z1839 u52 52),Z6800,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u126 Z2812 126),(R (R (R Z4028 u12 12) u76 76) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4043 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u86 Z895 86),(R Z5313 u91 91),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1893,Z6810,Z1893,Z1893⟩,(R u127 (R u119 Z2859 119) 127)⟩,⟨⟨Z194,Z4539,Z194,Z194⟩,⟨(R (R u86 Z1126 86) u94 94),(R (R Z5494 u91 91) u114 114),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2054,Z7075,Z2054,Z2054⟩,(R u127 (R u119 Z3257 119) 127)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1339 u94 94),(R Z5661 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2250,Z7619,Z2250,Z2250⟩,Z3566⟩,⟨⟨Z679,(R (R (R Z4892 u12 12) u76 76) u114 114),Z679,Z679⟩,⟨(R (R Z1653 u92 92) u94 94),Z6334,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,Z2498,Z3789⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4263,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,(R Z5355 u100 100),Z966,Z966⟩,⟨Z1924,Z6858,Z1924,Z1924⟩,(R u119 Z2914 119)⟩,⟨⟨(R u86 Z290 86),Z4716,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5527 u100 100),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u57 Z2102 57),Z7260,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3373⟩,⟨⟨Z450,(R (R Z4823 u12 12) u76 76),Z450,Z450⟩,⟨(R u28 Z1412 28),(R Z5682 u100 100),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2308,Z7769,Z2308,Z2308⟩,Z3635⟩,⟨⟨(R u7 Z725 7),Z4971,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),Z6635,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2585 u54 54),Z3840⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4363 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1000,(R Z5422 u91 91),Z1000,Z1000⟩,⟨Z1969,Z6887,Z1969,Z1969⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z321 71),(R (R Z4754 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u86 Z1219 86),(R Z5589 u100 100),(R u86 Z1219 86),(R u86 Z1219 86)⟩,⟨Z2164,Z7339,Z2164,Z2164⟩,Z3441⟩,⟨⟨(R Z515 u12 12),(R (R (R (R Z4843 u12 12) u76 76) u100 100) u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1487,(R Z5703 u100 100),Z1487,Z1487⟩,⟨Z2408,Z7823,Z2408,Z2408⟩,Z3677⟩,⟨⟨(R Z784 u12 12),(R Z4994 u100 100),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6726,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z2655,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4474 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1044 u22 22),(R (R Z5446 u91 91) u100 100),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z6933,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z338 7),(R (R Z4788 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1268 121),Z5614,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,Z7496,Z2217,Z2217⟩,Z3498⟩,⟨⟨Z632,(R (R Z4868 u12 12) u76 76),Z632,Z632⟩,⟨(R Z1578 u63 63),Z6014,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2440,Z3756⟩,⟨⟨(R u1 Z823 1),(R (R Z5096 u91 91) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,Z6766,Z1817,Z1817⟩,(R (R Z2743 u54 54) u55 55),(R (R (R Z4004 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4116,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z907 86),(R Z5320 u91 91),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z1899,Z6815,Z1899,Z1899⟩,(R u127 (R u119 Z2866 119) 127)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4576,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),Z5510,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,Z7147,Z2071,Z2071⟩,Z3321⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1347 28),(R (R Z5666 u100 100) u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2259,Z7662,Z2259,Z2259⟩,Z3581⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4937 u91 91),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6370,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R (R Z2506 u110 110) u128 128),Z3806⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4291 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,Z5363,Z970,Z970⟩,⟨Z1937,Z6864,Z1937,Z1937⟩,(R Z2930 u128 128)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4736 u12 12) u76 76) u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,Z5538,Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z7273,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3382⟩,⟨⟨Z473,(R (R Z4829 u12 12) u76 76),Z473,Z473⟩,⟨Z1449,(R (R Z5687 u100 100) u114 114),Z1449,Z1449⟩,⟨(R Z2318 u46 46),Z7778,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3647⟩,⟨⟨(R u71 Z740 71),Z4976,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1723,Z6658,Z1723,Z1723⟩,Z2633,Z3860⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4400 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1008,(R Z5432 u91 91),Z1008,Z1008⟩,⟨(R Z1975 u110 110),Z6892,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u71 Z326 71),(R (R Z4758 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u86 Z1223 86),(R Z5593 u100 100),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R Z2183 u110 110),Z7398,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3447⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R (R Z4847 u12 12) u76 76) u100 100),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5736,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2427 u63 63),(R Z7844 u52 52),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3707⟩,⟨⟨Z798,(R Z4998 u100 100),Z798,Z798⟩,⟨Z1773,Z6748,Z1773,Z1773⟩,Z2699,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4482 u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u86 Z1053 86),(R (R Z5450 u91 91) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u71 Z2021 71),Z6946,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4793 u12 12) u76 76) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),Z5630,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2226,Z7547,Z2226,Z2226⟩,Z3505⟩,⟨⟨Z647,(R (R (R Z4877 u12 12) u76 76) u114 114),Z647,Z647⟩,⟨(R u127 Z1588 127),Z6031,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u127 Z2446 127),Z3761⟩,⟨⟨(R u65 Z847 65),(R Z5127 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,Z6785,Z1823,Z1823⟩,(R u119 Z2749 119),(R (R Z4012 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4163,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,Z5333,Z935,Z935⟩,⟨Z1905,Z6832,Z1905,Z1905⟩,Z2878⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4644,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),Z5518,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2078 u100 100),(R Z7165 u52 52),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3335⟩,⟨⟨(R u65 Z421 65),(R (R Z4815 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1396 28),(R Z5670 u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2280,(R Z7683 u52 52),Z2280,Z2280⟩,Z3589⟩,⟨⟨(R u7 Z710 7),Z4949,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),(R Z6394 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2518 57),Z3828⟩⟩,⟨⟨⟨Z35,Z4308,Z35,Z35⟩,⟨(R u28 Z975 28),(R Z5376 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6869,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z312 7),(R (R Z4740 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1204 u22 22),(R Z5553 u114 114),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u121 Z2126 121),(R Z7285 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3388⟩,⟨⟨Z485,(R (R Z4834 u12 12) u76 76),Z485,Z485⟩,⟨Z1459,(R (R Z5693 u100 100) u114 114),Z1459,Z1459⟩,⟨Z2336,Z7799,Z2336,Z2336⟩,Z3656⟩,⟨⟨(R u71 Z748 71),Z4981,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1731,Z6690,Z1731,Z1731⟩,(R u119 Z2640 119),Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4439,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1017 u92 92),(R (R Z5437 u91 91) u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1984 7),Z6896,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4762 u12 12) u76 76) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1227,Z5598,Z1227,Z1227⟩,⟨(R Z2188 u110 110),Z7461,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3458⟩,⟨⟨Z599,(R (R Z4856 u12 12) u76 76),Z599,Z599⟩,⟨(R u62 Z1510 62),Z5772,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2431,Z3713⟩,⟨⟨(R Z805 u76 76),Z5080,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1791,Z6752,Z1791,Z1791⟩,(R (R Z2715 u100 100) u114 114),(R (R Z3980 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4494 u100 100),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u86 Z1106 86),(R (R Z5458 u91 91) u114 114),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨Z2035,(R Z7014 u52 52),Z2035,Z2035⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u71 Z362 71),(R (R Z4797 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1299 28),Z5648,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2239 u123 123),Z7583,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3521⟩,⟨⟨Z652,(R (R Z4881 u12 12) u76 76),Z652,Z652⟩,⟨(R Z1600 u91 91),Z6178,(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2463,Z3776⟩,⟨⟨(R u65 Z854 65),Z5138,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,Z6795,Z1831,Z1831⟩,(R Z2770 u125 125),(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4183,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z942,Z5344,Z942,Z942⟩,⟨Z1920,Z6849,Z1920,Z1920⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R Z270 u22 22),(R Z4683 u114 114),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u71 Z1163 71),(R Z5523 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,Z7222,Z2083,Z2083⟩,Z3355⟩,⟨⟨(R u65 Z428 65),(R (R Z4819 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1403 28),(R Z5675 u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2292 u76 76) u100 100),Z7714,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3611⟩,⟨⟨(R u7 Z719 7),(R (R Z4960 u91 91) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R Z6486 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2550 121),Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4322 u91 91) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z982,Z5395,Z982,Z982⟩,⟨Z1956,(R Z6879 u52 52),Z1956,Z1956⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z317 7),(R (R Z4747 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u86 Z1210 86),Z5581,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R Z2157 u46 46),Z7300,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3425⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4839 u12 12) u76 76) u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1470,(R Z5698 u100 100),Z1470,Z1470⟩,⟨(R (R Z2346 u110 110) u125 125),Z7808,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3670⟩,⟨⟨Z774,Z4989,Z774,Z774⟩,⟨Z1743,Z6718,Z1743,Z1743⟩,(R u119 Z2646 119),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4463,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1021 u92 92),(R Z5441 u91 91),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1995 7),Z6919,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z334,(R (R (R Z4784 u12 12) u76 76) u91 91),Z334,Z334⟩,⟨(R u57 Z1239 57),Z5608,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z7470,Z2198,Z2198⟩,Z3472⟩,⟨⟨Z621,(R (R Z4861 u12 12) u76 76),Z621,Z621⟩,⟨Z1553,Z5800,Z1553,Z1553⟩,(R u127 Z2435 127),Z3737⟩,⟨⟨(R Z810 u76 76),(R Z5091 u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1813 u100 100),Z6759,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2719,(R (R (R Z3992 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4508 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u86 Z1118 86),(R (R Z5475 u91 91) u114 114),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2044,Z7061,Z2044,Z2044⟩,(R u62 Z3183 62)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4802 u12 12) u76 76) u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1313,(R Z5656 u100 100),Z1313,Z1313⟩,⟨Z2244,Z7607,Z2244,Z2244⟩,Z3547⟩,⟨⟨Z663,(R (R Z4886 u12 12) u76 76),Z663,Z663⟩,⟨Z1614,(R Z6226 u52 52),Z1614,Z1614⟩,(R (R Z2478 u46 46) u64 64),Z3783⟩,⟨⟨Z884,(R Z5151 u114 114),Z884,Z884⟩,⟨(R Z1844 u52 52),Z6801,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u126 (R u86 Z2813 86) 126),(R (R Z4030 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4044 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u86 Z901 86),(R (R Z5315 u91 91) u100 100),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1894,Z6811,Z1894,Z1894⟩,(R u127 (R u119 Z2860 119) 127)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4548,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R Z5495 u91 91) u114 114),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2058,Z7077,Z2058,Z2058⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z386,(R (R (R (R Z4807 u12 12) u76 76) u91 91) u114 114),Z386,Z386⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5663 u100 100),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2253,Z7624,Z2253,Z2253⟩,Z3568⟩,⟨⟨Z689,(R (R Z4896 u12 12) u76 76),Z689,Z689⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6338,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R (R Z2501 u110 110) u128 128),Z3801⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4267 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u91 91),(R Z5356 u100 100),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1925,Z6859,Z1925,Z1925⟩,Z2916⟩,⟨⟨(R u86 Z292 86),Z4724,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u71 Z1172 71),(R Z5528 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),Z7265,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3375⟩,⟨⟨Z459,(R (R Z4824 u12 12) u76 76),Z459,Z459⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5683 u100 100),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2310,Z7771,Z2310,Z2310⟩,Z3642⟩,⟨⟨(R u71 Z733 71),Z4972,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1706,Z6638,Z1706,Z1706⟩,(R (R Z2586 u52 52) u54 54),Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4374 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1002,(R Z5423 u91 91),Z1002,Z1002⟩,⟨(R Z1971 u110 110),Z6888,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z322 71),(R (R Z4755 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u86 Z1220 86),(R Z5590 u100 100),(R u86 Z1220 86),(R u86 Z1220 86)⟩,⟨Z2166,(R Z7375 u52 52),Z2166,Z2166⟩,Z3443⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4844 u12 12) u76 76) u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5705 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2423,Z7824,Z2423,Z2423⟩,Z3689⟩,⟨⟨Z787,(R Z4995 u100 100),Z787,Z787⟩,⟨(R (R Z1762 u100 100) u114 114),Z6740,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u119 Z2658 119),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4475 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1046 u22 22),(R (R Z5447 u91 91) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u71 Z2016 71),Z6938,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z339 7),(R (R Z4789 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),Z5615,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,(R Z7499 u52 52),Z2220,Z2220⟩,Z3500⟩,⟨⟨Z635,(R (R Z4869 u12 12) u76 76),Z635,Z635⟩,⟨Z1581,(R Z6022 u52 52),Z1581,Z1581⟩,(R u127 Z2441 127),Z3757⟩,⟨⟨(R u65 Z840 65),(R Z5099 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,Z6767,Z1819,Z1819⟩,(R Z2744 u54 54),(R (R Z4006 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4131 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z914 u114 114),(R Z5328 u100 100),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1900,(R Z6816 u52 52),Z1900,Z1900⟩,(R u127 (R u119 Z2868 119) 127)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4584,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),Z5511,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2072,Z7153,Z2072,Z2072⟩,Z3326⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1349 28),(R Z5667 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2269,(R Z7665 u52 52),Z2269,Z2269⟩,Z3583⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4940 u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u1 Z1663 1),Z6382,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2507,Z3808⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4299,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,(R Z5367 u114 114),Z971,Z971⟩,⟨(R (R Z1945 u46 46) u54 54),Z6865,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u7 Z305 7),(R (R Z4737 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1191,(R Z5545 u114 114),Z1191,Z1191⟩,⟨(R u121 Z2121 121),Z7274,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3384⟩,⟨⟨Z476,(R (R Z4831 u12 12) u76 76),Z476,Z476⟩,⟨Z1450,(R Z5688 u100 100),Z1450,Z1450⟩,⟨(R Z2319 u46 46),Z7783,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3649⟩,⟨⟨(R u71 Z742 71),Z4977,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,(R Z6666 u52 52),Z1724,Z1724⟩,(R (R Z2634 u52 52) u55 55),Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4423 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1009,(R Z5433 u91 91),Z1009,Z1009⟩,⟨(R Z1976 u110 110),Z6893,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z2965⟩,⟨⟨(R u71 Z327 71),(R (R Z4759 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u86 Z1224 86),(R Z5594 u100 100),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2185 u110 110),Z7419,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3449⟩,⟨⟨(R Z541 u76 76),(R (R Z4851 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1499 u125 125),(R Z5741 u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2428,(R Z7849 u52 52),Z2428,Z2428⟩,Z3708⟩,⟨⟨Z799,(R Z5000 u100 100),Z799,Z799⟩,⟨Z1787,Z6749,Z1787,Z1787⟩,Z2701,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4484 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u86 Z1058 86),(R (R Z5451 u91 91) u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6951,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u7 Z343 7),(R (R Z4794 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1282 u91 91),Z5636,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2233,(R Z7562 u52 52),Z2233,Z2233⟩,Z3506⟩,⟨⟨Z649,(R (R Z4878 u12 12) u76 76),Z649,Z649⟩,⟨(R u127 Z1589 127),(R Z6094 u52 52),(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2449,Z3762⟩,⟨⟨(R u65 Z849 65),(R Z5128 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,Z6786,Z1825,Z1825⟩,(R u119 Z2757 119),(R (R Z4014 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4168 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z938,Z5335,Z938,Z938⟩,⟨Z1908,Z6834,Z1908,Z1908⟩,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩,⟨⟨Z247,(R Z4651 u114 114),Z247,Z247⟩,⟨(R u7 Z1146 7),Z5519,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u100 100),Z7175,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3351⟩,⟨⟨(R u65 Z422 65),(R (R Z4816 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1398 28),(R Z5672 u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2289 u100 100),Z7705,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3596⟩,⟨⟨(R u7 Z713 7),(R Z4952 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),Z6414,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2544 121),Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4318 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z976,Z5380,Z976,Z976⟩,⟨Z1951,Z6874,Z1951,Z1951⟩,(R u57 Z2942 57)⟩,⟨⟨(R u7 Z314 7),(R (R Z4741 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1205 u22 22),Z5562,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u121 Z2128 121),(R Z7288 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3390⟩,⟨⟨Z486,(R (R Z4835 u12 12) u76 76),Z486,Z486⟩,⟨Z1461,(R (R Z5694 u100 100) u114 114),Z1461,Z1461⟩,⟨(R (R Z2342 u110 110) u125 125),Z7800,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3658⟩,⟨⟨(R u71 Z749 71),Z4982,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1732,(R Z6694 u52 52),Z1732,Z1732⟩,Z2642,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4443,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1018 u92 92),(R Z5438 u91 91),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1986 7),Z6897,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z331 71),(R (R Z4764 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1228,(R Z5602 u114 114),Z1228,Z1228⟩,⟨Z2189,Z7463,Z2189,Z2189⟩,Z3469⟩,⟨⟨Z609,(R (R Z4857 u12 12) u76 76),Z609,Z609⟩,⟨(R u62 Z1513 62),(R Z5777 u114 114),(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2432,Z3715⟩,⟨⟨(R Z806 u76 76),Z5081,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1802,Z6753,Z1802,Z1802⟩,(R (R Z2716 u100 100) u114 114),(R (R Z3986 u12 12) u76 76)⟩⟩,⟨⟨⟨Z179,(R Z4498 u100 100),Z179,Z179⟩,⟨(R u86 Z1109 86),(R (R Z5467 u91 91) u114 114),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2038,(R Z7032 u52 52),Z2038,Z2038⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1300 28),(R Z5653 u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2241 u123 123),(R Z7586 u52 52),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3524⟩,⟨⟨Z653,(R (R (R Z4883 u12 12) u76 76) u114 114),Z653,Z653⟩,⟨Z1606,Z6182,Z1606,Z1606⟩,Z2472,Z3778⟩,⟨⟨(R u65 Z856 65),Z5141,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1833,Z6798,Z1833,Z1833⟩,(R u126 Z2806 126),(R (R Z4024 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4254 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R Z5352 u100 100),Z943,Z943⟩,⟨Z1921,Z6851,Z1921,Z1921⟩,(R u119 Z2905 119)⟩,⟨⟨(R u86 Z285 86),(R Z4688 u114 114),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5524 u100 100),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u57 Z2086 57),Z7234,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3357⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4820 u12 12) u76 76) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1405 28),(R Z5678 u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z7720,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3613⟩,⟨⟨(R u7 Z720 7),(R Z4967 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),(R Z6594 u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2556 u114 114),Z3835⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4347 u91 91) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z984 28),Z5401,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1957,Z6884,Z1957,Z1957⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z318 71),(R (R Z4749 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u86 Z1212 86),Z5582,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R Z2159 u46 46),Z7302,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3427⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4840 u12 12) u76 76) u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1472,(R Z5699 u100 100),Z1472,Z1472⟩,⟨(R Z2347 u125 125),Z7809,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3671⟩,⟨⟨(R Z779 u12 12),(R Z4991 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1756,Z6723,Z1756,Z1756⟩,Z2649,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4469 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1022 u92 92),(R (R Z5443 u91 91) u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2007 71),Z6924,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z4785 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),Z5609,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2200,Z7490,Z2200,Z2200⟩,Z3488⟩,⟨⟨Z625,(R (R Z4864 u12 12) u76 76),Z625,Z625⟩,⟨Z1554,Z5850,Z1554,Z1554⟩,(R u127 Z2437 127),Z3738⟩,⟨⟨Z811,(R Z5092 u91 91),Z811,Z811⟩,⟨(R Z1814 u100 100),(R Z6762 u52 52),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2738,(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4514,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1121 86),(R Z5476 u91 91),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2047,Z7063,Z2047,Z2047⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1322,(R (R Z5657 u100 100) u114 114),Z1322,Z1322⟩,⟨Z2245,(R Z7610 u52 52),Z2245,Z2245⟩,Z3548⟩,⟨⟨(R Z675 u46 46),(R (R Z4887 u12 12) u76 76),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1623 28),Z6238,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R (R Z2480 u46 46) u64 64),Z3784⟩,⟨⟨(R Z885 u22 22),(R Z5159 u114 114),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1871,Z6803,Z1871,Z1871⟩,(R u126 (R u86 Z2818 86) 126),(R (R Z4035 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24991 ok24991)
