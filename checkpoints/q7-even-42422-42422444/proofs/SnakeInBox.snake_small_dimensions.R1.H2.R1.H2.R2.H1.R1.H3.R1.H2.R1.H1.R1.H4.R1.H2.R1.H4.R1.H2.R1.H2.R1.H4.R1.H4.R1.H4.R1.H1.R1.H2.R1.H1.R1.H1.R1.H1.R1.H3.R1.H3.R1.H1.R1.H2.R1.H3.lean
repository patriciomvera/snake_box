import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s27549 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080949681536499740) (lf 90117) (lf 90117)) (node (lf 810742502000967812) (lf 123155772080156) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12175202411205714526218) (lf 15435874362) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1657386792662138928) (lf 6494001593950499291158) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 614411) (lf 98965375451188) (lf 614411) (lf 614411)) (node (lf 33538393350187) (lf 116559507521576) (lf 33538393350187) (lf 33538393350187)) (node (lf 1080987069898653840) (lf 131955086458956) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 136905574121688) (lf 8781442903887011250214) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 7748434236364146507923) (lf 15033491552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 123156845821996) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 1080987063388291168) (lf 16711950553) (lf 16711950553)) (lf 3211569)) (node (node (lf 14832345237) (lf 1117024658312331376) (lf 14832345237) (lf 14832345237)) (node (lf 4094074909) (lf 9150503893848021368884) (lf 4094074909) (lf 4094074909)) (node (lf 108203214782563847118798886) (lf 8781442887394336833544) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424615))) (node (node (node (lf 1597575) (lf 954855489039663144) (lf 1597575) (lf 1597575)) (node (lf 1035927981128999046) (lf 8486511165991677591580) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 121509793849485) (lf 1117015860944044090) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 7674728322658879438870) (lf 811091) (lf 811091))) (node (node (lf 112711552966797) (lf 963870384875814966) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693907620) (lf 8855392010868080934952) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972254741) (lf 126458870415456) (lf 48933972254741) (lf 48933972254741)) (node (lf 3318163) (lf 8560262121186212380714) (lf 3318163) (lf 3318163))) (node (node (lf 12147990677) (lf 16644137080) (lf 12147990677) (lf 12147990677)) (node (lf 4228309043) (lf 9150593961442522431532) (lf 4228309043) (lf 4228309043)) (node (lf 14832804045) (lf 855768599447978010) (lf 14832804045) (lf 14832804045)) (lf 3391803)) (node (node (lf 14966579355) (lf 7084324429206577840156) (lf 14966579355) (lf 14966579355)) (node (lf 4362575921) (lf 1035926877187637300) (lf 4362575921) (lf 4362575921)) (node (lf 1908841) (lf 6272568601973985820684) (lf 1908841) (lf 1908841)) (lf 3391859))) (node (node (node (lf 4630683653) (lf 94561892663307) (lf 4630683653) (lf 4630683653)) (node (lf 2751766537) (lf 6715425583125804515368) (lf 2751766537) (lf 2751766537)) (node (lf 7449747535) (lf 7896125303430559924288) (lf 7449747535) (lf 7449747535)) (node (lf 958565) (lf 7969849208440028119066) (lf 958565) (lf 958565))) (node (node (lf 1695879) (lf 112159514787898) (lf 1695879) (lf 1695879)) (node (lf 62125695672361) (lf 1116985074618499112) (lf 62125695672361) (lf 62125695672361)) (node (lf 47834326425623) (lf 1117004865827848268) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211535) (lf 8781695118660283990078) (lf 3211535) (lf 3211535))) (node (node (lf 14429905047) (lf 116557561495636) (lf 14429905047) (lf 14429905047)) (node (lf 1107986125593821334) (lf 963869282075623476) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843297) (lf 6124994647185017716744) (lf 1843297) (lf 1843297)) (lf 3162443)) (node (node (lf 2617548835) (lf 810733701947621404) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 117659958689846) (lf 15235375299) (lf 15235375299)) (node (lf 1117024664621465768) (lf 7969759128750899150860) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3441021))) (node (node (node (lf 581639) (lf 94564711235595) (lf 581639) (lf 581639)) (node (lf 128104447385737) (lf 11274764328) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297862) (lf 9150548936441364922432) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986667575) (lf 8781505953182282924068) (lf 7986667575) (lf 7986667575))) (node (node (lf 1450129) (lf 963875882702389312) (lf 1450129) (lf 1450129)) (node (lf 132503030800529) (lf 11543199788) (lf 132503030800529) (lf 132503030800529)) (node (lf 9076770979996205891734) (lf 1008923970986836054) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3490077) (lf 8781650096957661364312) (lf 3490077) (lf 3490077))) (node (node (lf 32437673631771) (lf 123152013983755) (lf 32437673631771) (lf 32437673631771)) (node (lf 1405189058732671016) (lf 9150449850652492824628) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 6913024035) (lf 7010510420318724866056) (lf 6913024035) (lf 6913024035)) (lf 3424599)) (node (node (lf 55528357437477) (lf 1008892084880883740) (lf 55528357437477) (lf 55528357437477)) (node (lf 116561924366468) (lf 1035927976699265078) (lf 116561924366468) (lf 116561924366468)) (node (lf 7584211051) (lf 6272568606372032331796) (lf 7584211051) (lf 7584211051)) (lf 819740903416971292)))) (node (node (node (node (lf 286731) (lf 774711497837576203) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 131951865233436) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 112156897542202) (lf 13758980291) (lf 13758980291)) (node (lf 132507057856721) (lf 7453232285785140805654) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1663115) (lf 100064886734902) (lf 1663115) (lf 1663115)) (node (lf 33538393350181) (lf 126455112319016) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839151123) (lf 14227898452) (lf 5839151123) (lf 5839151123)) (node (lf 2007261) (lf 8191210143922015158310) (lf 2007261) (lf 2007261))) (node (node (lf 46732801122323) (lf 1106020) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187605) (lf 131952938975276) (lf 3557187605) (lf 3557187605)) (node (lf 122060556353738) (lf 1117019159478976612) (lf 122060556353738) (lf 122060556353738)) (lf 3473717)) (node (node (lf 4228112411) (lf 756690503197851676) (lf 4228112411) (lf 4228112411)) (node (lf 4362592315) (lf 8486457135990288580660) (lf 4362592315) (lf 4362592315)) (node (lf 128108608413863) (lf 7305793433487435923464) (lf 128108608413863) (lf 128108608413863)) (lf 3441003))) (node (node (node (lf 1335443) (lf 92368305684520) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 1035913683316555804) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301325) (lf 1117019159478976570) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023669) (lf 8191327228716233981974) (lf 2023669) (lf 2023669))) (node (node (lf 7527046286980976582794) (lf 100064887078966) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719403) (lf 8486466136592473571368) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486509076) (lf 15435874404) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3514795) (lf 7969930285327948841008) (lf 3514795) (lf 3514795))) (node (node (lf 14295670933) (lf 1008918476045942860) (lf 14295670933) (lf 14295670933)) (node (lf 4228309015) (lf 9150620983040286703660) (lf 4228309015) (lf 4228309015)) (node (lf 6510338135) (lf 909831586185822270) (lf 6510338135) (lf 6510338135)) (lf 3522881)) (node (node (lf 1581215) (lf 774704904928591900) (lf 1581215) (lf 1581215)) (node (lf 1597507) (lf 9150666023434607001652) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 7969687071156861091852) (lf 66528037642343) (lf 66528037642343)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 11543085063) (lf 11074084997) (lf 11074084997)) (node (lf 7046832169) (lf 7527082322370501181480) (lf 7046832169) (lf 7046832169)) (node (lf 7449731143) (lf 7896161332227578953792) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 7969930273233320935450) (lf 2007253) (lf 2007253))) (node (node (lf 3288473613) (lf 9329000506) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446929) (lf 1116985074618548264) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511405016791359471638) (lf 1008922871475208276) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227925) (lf 8560262135479863541828) (lf 3227925) (lf 3227925))) (node (node (lf 1237141) (lf 1117009264881107028) (lf 1237141) (lf 1237141)) (node (lf 8120623157) (lf 98963160514612) (lf 8120623157) (lf 8120623157)) (node (lf 193520556818512) (lf 8191029983444245594120) (lf 193520556818512) (lf 193520556818512)) (lf 3490125)) (node (node (lf 11476967587) (lf 7084369465202851627036) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021443) (lf 12214681654) (lf 55531042021443) (lf 55531042021443)) (node (lf 136355549880488) (lf 7674638245168773726220) (lf 136355549880488) (lf 136355549880488)) (lf 3359103))) (node (node (node (lf 1630343) (lf 98965375107124) (lf 1630343) (lf 1630343)) (node (lf 1044931881915957384) (lf 1008898681950650408) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62128917192721) (lf 9150593972437638709312) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781975) (lf 8560226089090658467876) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 105562445267008) (lf 1543675923) (lf 1543675923)) (node (lf 1080961228892078224) (lf 94564711350316) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 53332287348821) (lf 1117010363385938006) (lf 53332287348821) (lf 53332287348821)) (lf 3195173)) (node (node (lf 10537361555) (lf 1117015860944044043) (lf 10537361555) (lf 10537361555)) (node (lf 11584834534455804051498) (lf 123157382692916) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 57731139264581) (lf 7674593206973476683784) (lf 57731139264581) (lf 57731139264581)) (lf 3408225)) (node (node (lf 55528894275589) (lf 1080949679992553500) (lf 55528894275589) (lf 55528894275589)) (node (lf 12027736546106338197510) (lf 918839882200645690) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507192058063) (lf 7453250299084138692628) (lf 132507192058063) (lf 132507192058063)) (lf 10469212171)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819747500486737960) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 954848889621086236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 1035944469373550650) (lf 44535388921925) (lf 44535388921925)) (node (lf 1085498367919587504) (lf 8781397859094644441110) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 81000833945388945089052676) (lf 12214255623) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068316686594672508940) (lf 8265060171711282511912) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14295916691) (lf 136353669906516) (lf 14295916691) (lf 14295916691)) (node (lf 210014640652382) (lf 8191246172719034187814) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10182836931262867980292) (lf 15436177510) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33538661720085) (lf 954857685714108460) (lf 33538661720085) (lf 33538661720085)) (node (lf 122059885199514) (lf 1117019159479009382) (lf 122059885199514) (lf 122059885199514)) (lf 3522871)) (node (node (lf 6375858207) (lf 7822176177757792567324) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372703) (lf 963869283015376948) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407143297191) (lf 7969930263337716285448) (lf 131407143297191) (lf 131407143297191)) (lf 3285391))) (node (node (node (lf 1089541) (lf 1080956278874701864) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 6641602578033813061672) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707800064226900869260) (lf 116561118134336) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023651) (lf 8781695096670051434518) (lf 2023651) (lf 2023651))) (node (node (lf 385055) (lf 1080963975456096310) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 1008898682219397160) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 15435907174) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211529) (lf 8560289146082511536176) (lf 3211529) (lf 3211529))) (node (node (lf 117110136283269) (lf 112159515033676) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307581975) (lf 819754092120686644) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321431) (lf 5534653800828964536328) (lf 15101321431) (lf 15101321431)) (lf 3227973)) (node (node (lf 1843357) (lf 7084360458003596869660) (lf 1843357) (lf 1843357)) (node (lf 13356277955) (lf 100062269489206) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227497) (lf 7674584201973245181964) (lf 62129454227497) (lf 62129454227497)) (lf 3449251))) (node (node (node (lf 13221601413) (lf 918828891312324652) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824421) (lf 810740299017388072) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966989007) (lf 954868681233039424) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 6494001601647080685604) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 12885426187) (lf 5436219409) (lf 5436219409)) (node (lf 91882494649641645491159056) (lf 98967589650476) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804250415303) (lf 116555346903124) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227927) (lf 8781650087062056714310) (lf 3227927) (lf 3227927))) (node (node (lf 1777815) (lf 117656804687958) (lf 1777815) (lf 1777815)) (node (lf 4362510377) (lf 7527136372163099492404) (lf 4362510377) (lf 4362510377)) (node (lf 1013431976714764496) (lf 7674539163777948139528) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375445)) (node (node (lf 12013854883) (lf 8264961085922410414108) (lf 12013854883) (lf 12013854883)) (node (lf 11953940561512599404548) (lf 7896161326730020814902) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1630363545428901930) (lf 8781505939988143390732) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3473791))) (node (node (node (lf 1188972292932182022) (lf 12080021515) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 90068884478223274941366282) (lf 105564391079976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353741) (lf 1116998268758081600) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147497) (lf 8781695104366632828964) (lf 8121147497) (lf 8121147497))) (node (node (lf 10134659219) (lf 13690830859) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 7896071249239915102252) (lf 3691421747) (lf 3691421747)) (node (lf 136903762043093) (lf 1117010363385987158) (lf 136903762043093) (lf 136903762043093)) (lf 3260711)) (node (node (lf 1279055281468424212) (lf 131948912345099) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4362575931) (lf 131953475846196) (lf 4362575931) (lf 4362575931)) (node (lf 107598678058756990325784612) (lf 8781397851398063046664) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3375461)) (node (node (lf 99517413499043) (lf 7822284264148849655836) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023044291) (lf 105559827677242) (lf 127008023044291) (lf 127008023044291)) (node (lf 131957436235982) (lf 8560172037099036901396) (lf 131957436235982) (lf 131957436235982)) (lf 954848891969896476)))) (node (node (node (node (lf 1335429) (lf 11275395112) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 963856088875843612) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920104460) (lf 117654455763002) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 958563) (lf 7453340372176197894166) (lf 958563) (lf 958563))) (node (node (lf 112711552868493) (lf 918834384642424843) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 8265096200508301541416) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 14362165334) (lf 1728707) (lf 1728707)) (node (lf 3162371) (lf 7969786166841337839658) (lf 3162371) (lf 3162371))) (node (node (lf 14295408787) (lf 16107044875) (lf 14295408787) (lf 14295408787)) (node (lf 134152566751380) (lf 963864885371519020) (lf 134152566751380) (lf 134152566751380)) (node (lf 1810589) (lf 765688910319009804) (lf 1810589) (lf 1810589)) (lf 3277113)) (node (node (lf 1564831) (lf 8855193845887406506012) (lf 1564831) (lf 1564831)) (node (lf 12819284126) (lf 1008905279289163828) (lf 12819284126) (lf 12819284126)) (node (lf 8781695141208057757862) (lf 8781623031379431981064) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457393))) (node (node (node (lf 4630585349) (lf 810742494416699403) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 7822194198753371848744) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 126456722931776) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 6494019610548032061466) (lf 1859763) (lf 1859763))) (node (node (lf 1695889) (lf 105557411708939) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 9150593959243499175976) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 16643981418) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178765) (lf 8781532989073698357310) (lf 3178765) (lf 3178765))) (node (node (lf 10256777031044682629126) (lf 963886877818667092) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642742935) (lf 864790088797077556) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025162911) (lf 6051198663690790535176) (lf 123710025162911) (lf 123710025162911)) (lf 3227975)) (node (node (lf 1843345) (lf 7896017197248293535772) (lf 1843345) (lf 1843345)) (node (lf 13624729795) (lf 864791190724673590) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404841) (lf 7010510422517748121612) (lf 132506789404841) (lf 132506789404841)) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 963864887317676076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104984289447) (lf 7084369471799921393704) (lf 128104984289447) (lf 128104984289447)) (node (lf 16040714443) (lf 963875880085143616) (lf 16040714443) (lf 16040714443)) (node (lf 974935) (lf 8560054952304818077732) (lf 974935) (lf 974935))) (node (node (lf 14026940557) (lf 918839886428602432) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 8486313016404165951532) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804116066455) (lf 9150621005030519259220) (lf 135804116066455) (lf 135804116066455)) (node (lf 3375389) (lf 8560262142076933308496) (lf 3375389) (lf 3375389))) (node (node (lf 14563844233) (lf 1080981567373705302) (lf 14563844233) (lf 14563844233)) (node (lf 1405158271735988264) (lf 864790091213045812) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 6778806339) (lf 7231862342004387381256) (lf 6778806339) (lf 6778806339)) (lf 3490133)) (node (node (lf 8338730055520019054755) (lf 10469457948) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 116561924366530) (lf 8855392018564662329398) (lf 116561924366530) (lf 116561924366530)) (node (lf 15906480301) (lf 8560226075896518934540) (lf 15906480301) (lf 15906480301)) (lf 774704900767711243))) (node (node (node (lf 1138699) (lf 954862086377865268) (lf 1138699) (lf 1138699)) (node (lf 94569476931722) (lf 8265006128515753967656) (lf 94569476931722) (lf 94569476931722)) (node (lf 1008921229322190992) (lf 123158993305676) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905775456473) (lf 7231916401692590342182) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013723795) (lf 14227767307) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 9150449846254446313516) (lf 12282405043) (lf 12282405043)) (node (lf 16711885015) (lf 1080987063388242016) (lf 16711885015) (lf 16711885015)) (lf 3457325)) (node (node (lf 10537361557) (lf 1117019160754192486) (lf 10537361557) (lf 10537361557)) (node (lf 4362575925) (lf 8265060178308352278580) (lf 4362575925) (lf 4362575925)) (node (lf 57731273482311) (lf 7453277314084833198088) (lf 57731273482311) (lf 57731273482311)) (lf 3506533)) (node (node (lf 99517413499013) (lf 8855301932278463594524) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 14227767354) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856913457) (lf 7010456384819777716246) (lf 62129856913457) (lf 62129856913457)) (lf 1008892087766876188))))) (node (node (node (node (node (lf 155653) (lf 1080949679992307723) (lf 155653) (lf 155653)) (node (lf 810742502202318980) (lf 10469802012) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12175328513094859710474) (lf 868410) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1657386792259289136) (lf 7010510428015306260502) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1155211) (lf 1116991671687872523) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 117659019165736) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 136353133035596) (lf 1728595) (lf 1728595)) (node (lf 958525) (lf 7305766428382346068006) (lf 958525) (lf 958525))) (node (node (lf 1220629) (lf 15033171979) (lf 1220629) (lf 1220629)) (node (lf 819754100241744018) (lf 11543543852) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1117015867454570708) (lf 1117015860944126048) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3244337)) (node (node (lf 14832345229) (lf 6346436651858344083484) (lf 14832345229) (lf 14832345229)) (node (lf 4094009373) (lf 7896161325630509187124) (lf 4094009373) (lf 4094009373)) (node (lf 108203214755541699262988326) (lf 7969849198544423469064) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457383))) (node (node (node (lf 1204363) (lf 954855489308098600) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 85769021325340) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871693) (lf 126450683117626) (lf 130305886871693) (lf 130305886871693)) (node (lf 811059) (lf 8560172038198548529174) (lf 811059) (lf 811059))) (node (node (lf 6346382602072256233604) (lf 1008906381418037302) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693907596) (lf 9150539916047970631720) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308436063486623812) (lf 15033253984) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3350935) (lf 8781695107665167712298) (lf 3350935) (lf 3350935))) (node (node (lf 14295474325) (lf 954875280517398604) (lf 14295474325) (lf 14295474325)) (node (lf 3691405351) (lf 1080958476085919788) (lf 3691405351) (lf 3691405351)) (node (lf 14832803997) (lf 1103500666968145956) (lf 14832803997) (lf 14832803997)) (lf 3522875)) (node (node (lf 12819095703) (lf 94568469331996) (lf 12819095703) (lf 12819095703)) (node (lf 1441187619047702576) (lf 1080962874132430900) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 62129454243941) (lf 7969669056758351577100) (lf 62129454243941) (lf 62129454243941)) (lf 3424627))) (node (node (node (lf 4630814725) (lf 94567328596012) (lf 4630814725) (lf 4630814725)) (node (lf 7046766629) (lf 810740295796162600) (lf 7046766629) (lf 7046766629)) (node (lf 5302214727) (lf 8486421113790339317824) (lf 5302214727) (lf 5302214727)) (node (lf 958549) (lf 8191210137324945391642) (lf 958549) (lf 958549))) (node (node (lf 1695903) (lf 116557292929082) (lf 1695903) (lf 1695903)) (node (lf 35737416605713) (lf 1035920280386322472) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641372183) (lf 8486466160781729382484) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244303) (lf 7969930296323065118788) (lf 3244303) (lf 3244303))) (node (node (lf 118209782145171) (lf 1035944471588290644) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220062870) (lf 1008905279020417076) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332690018385) (lf 6493929528659879837704) (lf 53332690018385) (lf 53332690018385)) (lf 3195211)) (node (node (lf 2885984291) (lf 8855247889082935050268) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 123157516910646) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131957033582760) (lf 8191120057635816423436) (lf 131957033582760) (lf 131957033582760)) (lf 3473789))) (node (node (node (lf 1122439) (lf 94567328940076) (lf 1122439) (lf 1122439)) (node (lf 792726454291169416) (lf 918826688061063208) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1712209) (lf 1008911876358930496) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 7969876235535350530084) (lf 16712130791) (lf 16712130791))) (node (node (lf 1712273) (lf 1008911876090232843) (lf 1712273) (lf 1712273)) (node (lf 132504104607889) (lf 954857684640153644) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002144061472918) (lf 8855446079352376918102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3522845) (lf 8781695132953935151192) (lf 3522845) (lf 3522845))) (node (node (lf 32437539397651) (lf 1035951068926492768) (lf 32437539397651) (lf 32437539397651)) (node (lf 1405189058732654632) (lf 112162266251316) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15504007363) (lf 7231871349203642138632) (lf 15504007363) (lf 15504007363)) (lf 3490135)) (node (node (lf 55528894308389) (lf 85768618328092) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 1080963973644058678) (lf 1630279) (lf 1630279)) (node (lf 7584211047) (lf 8559964871516177481748) (lf 7584211047) (lf 7584211047)) (lf 85771235573788)))) (node (node (node (node (lf 548875) (lf 774711504212951080) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 136349911810076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198019) (lf 963886874261880890) (lf 13893198019) (lf 13893198019)) (node (lf 132507057856689) (lf 7674593214670058078230) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1155085) (lf 864791193073483830) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 11275157544) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 126458065109076) (lf 14430150867) (lf 14430150867)) (node (lf 1941725) (lf 8560145025396877279270) (lf 1941725) (lf 1941725))) (node (node (lf 46731190509573) (lf 819211) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094074917) (lf 136350985551916) (lf 4094074917) (lf 4094074917)) (node (lf 122060556353690) (lf 131948912394340) (lf 122060556353690) (lf 122060556353690)) (lf 3522869)) (node (node (lf 6375596059) (lf 7084306414808068325404) (lf 6375596059) (lf 6375596059)) (node (lf 4362592311) (lf 8855392017465150701620) (lf 4362592311) (lf 4362592311)) (node (lf 131407143526567) (lf 8781532959386884407304) (lf 131407143526567) (lf 131407143526567)) (lf 3457387))) (node (node (node (lf 1597587) (lf 1035920282600914984) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 8855473069064303984668) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793800333) (lf 136347495776314) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 8560262110191096102934) (lf 2007267) (lf 2007267))) (node (node (lf 7527046286980775231620) (lf 1035927979182309430) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719399) (lf 963862686348263464) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 868452) (lf 119311307415701) (lf 119311307415701)) (node (lf 3547567) (lf 8560226095687728234544) (lf 3547567) (lf 3547567))) (node (node (lf 99516339626117) (lf 112156897542155) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691307031) (lf 1080958476085968940) (lf 3691307031) (lf 3691307031)) (node (lf 6376054863) (lf 936853183950094398) (lf 6376054863) (lf 6376054863)) (lf 3547567)) (node (node (lf 1843359) (lf 9150359765465805717532) (lf 1843359) (lf 1843359)) (node (lf 4765294659) (lf 864791188308705334) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243881) (lf 6272631652368769122316) (lf 62129454243881) (lf 62129454243881)) (lf 3375481))) (node (node (node (lf 13221568645) (lf 11543830572) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128457) (lf 7822230227550390878248) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449862223) (lf 8265096213702441074752) (lf 7449862223) (lf 7449862223)) (node (lf 2007221) (lf 8191327230915257237530) (lf 2007221) (lf 2007221))) (node (node (lf 5435957261) (lf 136347495383051) (lf 5435957261) (lf 5435957261)) (node (lf 91880723694654925561987088) (lf 9150666016837537234984) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441748167) (lf 8486511196778003169364) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293461) (lf 8781623064364780814404) (lf 3293461) (lf 3293461))) (node (node (lf 10134659209) (lf 1117009265149542484) (lf 10134659209) (lf 10134659209)) (node (lf 4362526761) (lf 1080962874132086836) (lf 4362526761) (lf 4362526761)) (node (lf 193520556769360) (lf 6125012661583527231496) (lf 193520556769360) (lf 193520556769360)) (lf 3539277)) (node (node (lf 12013838499) (lf 100066027552796) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 131953610063926) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 7969786150348663422988) (lf 61030076604459) (lf 61030076604459)) (lf 3383707))) (node (node (node (lf 9740061023700435124228) (lf 864790093830291508) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1044931881915941000) (lf 92365688094760) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12396716465226540220432) (lf 1116998268758032448) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16577781943) (lf 8191327236412815376420) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 1116998268757737483) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564863632) (lf 94565114003500) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526426882133) (lf 8855473100950141190230) (lf 66526426882133) (lf 66526426882133)) (lf 3162407)) (node (node (lf 711654513434574986) (lf 1117015862219309152) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 11584834534455804051482) (lf 12080414772) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 57731139018789) (lf 7969741112153366380552) (lf 57731139018789) (lf 57731139018789)) (lf 3440993)) (node (node (lf 88253503491431971867082756) (lf 1116978477548388380) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736550504384708614) (lf 954868679756480570) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16108085478) (lf 7969759133148945661972) (lf 16108085478) (lf 16108085478)) (lf 10470121500)))) (node (node (node (node (lf 1106053) (lf 92362869374987) (lf 1106053) (lf 1106053)) (node (lf 100616656707747) (lf 8486457122796149047324) (lf 100616656707747) (lf 100616656707747)) (node (lf 44535388921869) (lf 1080980466318344250) (lf 44535388921869) (lf 44535388921869)) (node (lf 1085498367919390896) (lf 7969759134248457289750) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 81000834017446539126980612) (lf 12214919222) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068316684945203691532) (lf 918826690074476584) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1761491) (lf 123159664394326) (lf 1761491) (lf 1761491)) (node (lf 210014640652350) (lf 8191327237512327004198) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10182981059645083369476) (lf 1106026) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93091568025196665124454420) (lf 8486457131592242069548) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1843421) (lf 9150666050922397696102) (lf 1843421) (lf 1843421)) (lf 3178809)) (node (node (lf 10551960982613777399830) (lf 8264898035527627112476) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12886466742) (lf 8486466143189543338036) (lf 12886466742) (lf 12886466742)) (node (lf 135805189808295) (lf 8781587002582412951560) (lf 135805189808295) (lf 135805189808295)) (lf 3375473))) (node (node (node (lf 872488965) (lf 1116985074618007559) (lf 872488965) (lf 872488965)) (node (lf 57727649128487) (lf 774711498777133096) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854109071898132620) (lf 117660629778496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023635) (lf 6272631660065350516762) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 1116992772206690358) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 8486511172588747358248) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 131956831289446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227913) (lf 8781695110963702595632) (lf 3227913) (lf 3227913))) (node (node (lf 7822230220957683957892) (lf 1117004867103031372) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730988573316399126) (lf 7084369478396991160372) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101321423) (lf 5682227753418909384712) (lf 15101321423) (lf 15101321423)) (lf 3293509)) (node (node (lf 12953297041) (lf 98966515908636) (lf 12953297041) (lf 12953297041)) (node (lf 13624713411) (lf 1035927976698921014) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738601) (lf 7969732107153134878732) (lf 66527500738601) (lf 66527500738601)) (lf 3473785))) (node (node (node (lf 11074183301) (lf 954857688062918700) (lf 11074183301) (lf 11074183301)) (node (lf 92919941079177) (lf 8855247895680004816936) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040730831) (lf 8855392024062220468288) (lf 16040730831) (lf 16040730831)) (node (lf 8121147479) (lf 8560036937906308562980) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 12886040640) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766697) (lf 7896017206044386557996) (lf 106114751766697) (lf 106114751766697)) (node (lf 118211661586583) (lf 1080980466318475348) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277079) (lf 8781695123058330501190) (lf 3277079) (lf 3277079))) (node (node (lf 14563860617) (lf 1035945571099918422) (lf 14563860617) (lf 14563860617)) (node (lf 8120705077) (lf 7822284277342989189172) (lf 8120705077) (lf 8120705077)) (node (lf 1859683) (lf 8781343808202534502408) (lf 1859683) (lf 1859683)) (lf 3391829)) (node (node (lf 15235080355) (lf 819740900799725596) (lf 15235080355) (lf 15235080355)) (node (lf 11953940565910645915652) (lf 8265096208204882935862) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1630361895557480490) (lf 7969876222341210996748) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506559))) (node (node (node (lf 11342520453) (lf 12080734260) (lf 11342520453) (lf 11342520453)) (node (lf 94569476931722) (lf 7527136365566029725736) (lf 94569476931722) (lf 94569476931722)) (node (lf 132505178579089) (lf 9150666030031676768320) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147481) (lf 6494019617145101828134) (lf 8121147481) (lf 8121147481))) (node (node (lf 10403094675) (lf 13691347020) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 8265006130714777223212) (lf 3959857203) (lf 3959857203)) (node (lf 14564384981) (lf 9150666042126304673878) (lf 14564384981) (lf 14564384981)) (lf 3309863)) (node (node (lf 1279055281468424204) (lf 131950724382820) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4094124085) (lf 136351522422836) (lf 4094124085) (lf 4094124085)) (node (lf 13134604253569890156580) (lf 6494019600652427411464) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3391845)) (node (node (lf 99517413531813) (lf 7896071240443822080028) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023109831) (lf 1080969471201902650) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040902862) (lf 8560262109091584475156) (lf 16040902862) (lf 16040902862)) (lf 954848892238331932)))) (node (node (node (node (lf 1597573) (lf 11274616843) (lf 1597573) (lf 1597573)) (node (lf 819747502366670982) (lf 8486466129995403804700) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1495237412451287052) (lf 1080981565829988410) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974947) (lf 7969849206241004863510) (lf 974947) (lf 974947))) (node (node (lf 95118293049477) (lf 918834388870463542) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577765) (lf 954855486690852904) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728659) (lf 131955757547606) (lf 1728659) (lf 1728659)) (node (lf 3195139) (lf 8560081977201117233194) (lf 3195139) (lf 3195139))) (node (node (lf 99516339626131) (lf 16107266160) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098977826827436180) (lf 9150548925446248644652) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305045) (lf 855760902866583564) (lf 15101305045) (lf 15101305045)) (lf 3309881)) (node (node (lf 1826975) (lf 9150341751067296202780) (lf 1826975) (lf 1826975)) (node (lf 1581121) (lf 8486511179185817124916) (lf 1581121) (lf 1581121)) (node (lf 9076843046387410583718) (lf 8781695088973470040072) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 810742500255236140) (lf 1409392645) (lf 1409392645)) (node (lf 3288670245) (lf 7895981175048344272936) (lf 3288670245) (lf 3288670245)) (node (lf 5436465227) (lf 12885770304) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 7305676349792728727578) (lf 1728691) (lf 1728691))) (node (node (lf 1302667) (lf 105562444922938) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 1035920280117870632) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 136355548954736) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195149) (lf 8781541996272953114686) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546408279781031942) (lf 1008922873824018516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855784546461073558) (lf 12080070708) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14967038159) (lf 6272559592575707807752) (lf 14967038159) (lf 14967038159)) (lf 3260743)) (node (node (lf 1843393) (lf 8264952078723155656732) (lf 1843393) (lf 1843393)) (node (lf 14161600707) (lf 9150449851752004452406) (lf 14161600707) (lf 14161600707)) (node (lf 136904835915945) (lf 7010528436916257636364) (lf 136904835915945) (lf 136904835915945)) (lf 3375485))) (node (node (node (lf 73735) (lf 963864887586111532) (lf 73735) (lf 73735)) (node (lf 128104447402121) (lf 100066832859176) (lf 128104447402121) (lf 128104447402121)) (node (lf 14966972615) (lf 8486466149786613104704) (lf 14966972615) (lf 14966972615)) (node (lf 974903) (lf 7969786163542802956324) (lf 974903) (lf 974903))) (node (node (lf 1187977) (lf 954868683447631936) (lf 1187977) (lf 1187977)) (node (lf 132504104607917) (lf 9150395803058917769260) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061571270) (lf 1080980466318524500) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3391773) (lf 8781623070961850581072) (lf 3391773) (lf 3391773))) (node (node (lf 1777801) (lf 1117010364392734806) (lf 1777801) (lf 1777801)) (node (lf 11511308769138041061416) (lf 8486367063997741006900) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 6778806307) (lf 8560027915313891016712) (lf 6778806307) (lf 6778806307)) (lf 3539285)) (node (node (lf 1351717) (lf 918820090991296540) (lf 1351717) (lf 1351717)) (node (lf 112163408068740) (lf 963870382527004726) (lf 112163408068740) (lf 112163408068740)) (node (lf 131957301805228) (lf 8191327223218675843084) (lf 131957301805228) (lf 131957301805228)) (lf 774704907143184412))) (node (node (node (lf 106507) (lf 963869285364187188) (lf 106507) (lf 106507)) (node (lf 11476942986) (lf 864783494545932328) (lf 11476942986) (lf 11476942986)) (node (lf 1080978823360118928) (lf 13691027532) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 136905708437736) (lf 7453277330577507614758) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14161207443) (lf 14228217940) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 112161729380396) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930389) (lf 1117015860944076896) (lf 136904298930389) (lf 136904298930389)) (lf 3506477)) (node (node (lf 10537361549) (lf 131948912394251) (lf 10537361549) (lf 10537361549)) (node (lf 4362575917) (lf 918833286741590068) (lf 4362575917) (lf 4362575917)) (node (lf 61029942616135) (lf 7674638242969750470664) (lf 61029942616135) (lf 61029942616135)) (lf 3539301)) (node (node (lf 810742502202319010) (lf 9150449837458353291292) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1035945575865442438) (lf 14362001466) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 62129856716849) (lf 8191048005539336503318) (lf 62129856716849) (lf 62129856716849)) (lf 85768618082315))))) (node (node (node (node (node (lf 286725) (lf 1116978477548142603) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 126454307012636) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 16107044922) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192107185) (lf 7231871356900223533078) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269899) (lf 1116991672963498036) (lf 1269899) (lf 1269899)) (node (lf 33538124898341) (lf 123156577386536) (lf 33538124898341) (lf 33538124898341)) (node (lf 5839167571) (lf 117661971955796) (lf 5839167571) (lf 5839167571)) (node (lf 25502318652) (lf 7453340380972290916390) (lf 25502318652) (lf 25502318652))) (node (node (lf 29139004465171) (lf 15033524320) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 126455380754476) (lf 1482805) (lf 1482805)) (node (lf 14966939803) (lf 9150666047623862812768) (lf 14966939803) (lf 14966939803)) (lf 3309873)) (node (node (lf 990878240020267148) (lf 6641584557038233780252) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564735) (lf 8265096207105371308084) (lf 1564735) (lf 1564735)) (node (lf 128108608643239) (lf 8560145008904202862600) (lf 128108608643239) (lf 128108608643239)) (lf 3359083))) (node (node (node (lf 1335435) (lf 963862688294420520) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 1080949679992897564) (lf 1384489) (lf 1384489)) (node (lf 121510062301381) (lf 131948912345146) (lf 121510062301381) (lf 121510062301381)) (node (lf 679987) (lf 7969930271034297679894) (lf 679987) (lf 679987))) (node (node (lf 7526974222789667537028) (lf 100064618643510) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062944631225090188) (lf 8265105207707556298792) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486623764) (lf 131956428636256) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3416479) (lf 7969849220534656024624) (lf 3416479) (lf 3416479))) (node (node (lf 12147925125) (lf 963882479772155980) (lf 12147925125) (lf 12147925125)) (node (lf 3691405335) (lf 1116987273641754668) (lf 3691405335) (lf 3691405335)) (node (lf 14832738461) (lf 855777395541000234) (lf 14832738461) (lf 14832738461)) (lf 3350935)) (node (node (lf 14966841503) (lf 7822194192156302082076) (lf 14966841503) (lf 14966841503)) (node (lf 12953575601) (lf 9150620987438333214772) (lf 12953575601) (lf 12953575601)) (node (lf 66527500755045) (lf 8559964867118130970636) (lf 66527500755045) (lf 66527500755045)) (lf 3473779))) (node (node (node (lf 9463472261) (lf 864785690750451723) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 7084360464600666636328) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731147) (lf 8855355995265201438784) (lf 7449731147) (lf 7449731147)) (node (lf 958517) (lf 7969876230037792391194) (lf 958517) (lf 958517))) (node (node (lf 927828394321723526) (lf 6711361547) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 62126769446957) (lf 8855473075661373751336) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215151174) (lf 963886875604074580) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293455) (lf 8560226106682844512324) (lf 3293455) (lf 3293455))) (node (node (lf 118209782210711) (lf 116555346771979) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362526773) (lf 98962757861428) (lf 4362526773) (lf 4362526773)) (node (lf 1585320401457315920) (lf 7010438362724686807048) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375437)) (node (node (lf 2886000675) (lf 9150395794262824747036) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 12214632502) (lf 1613893) (lf 1613893)) (node (lf 136355080093864) (lf 8560054939110678544396) (lf 136355080093864) (lf 136355080093864)) (lf 3506557))) (node (node (node (lf 1237127) (lf 1116987274916986924) (lf 1237127) (lf 1237127)) (node (lf 1044931881915957412) (lf 954855485616898088) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 62128917192783) (lf 1008911876761583680) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130775) (lf 7969903257133114802212) (lf 16712130775) (lf 16712130775))) (node (node (lf 14027202705) (lf 105559827677195) (lf 14027202705) (lf 14027202705)) (node (lf 864788446778294416) (lf 963864884029112364) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 9076798001593970114710) (lf 1035945568885309526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522847)) (node (node (lf 10404098780955983101962) (lf 123152416636939) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 34638710399027) (lf 116560312827956) (lf 34638710399027) (lf 34638710399027)) (node (lf 15504007331) (lf 7305658325498614562824) (lf 15504007331) (lf 15504007331)) (lf 3244383)) (node (node (lf 55528894341157) (lf 1035913683047759900) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687883331) (lf 9150620988537844842550) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856897071) (lf 6493992585651732906004) (lf 62129856897071) (lf 62129856897071)) (lf 864776899690758172)))) (node (node (node (node (lf 286739) (lf 810740301231980584) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 7896161312436369653788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 927853687049044106) (lf 1008922871206674490) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132506789224625) (lf 7969741119849947774998) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 42334217805837) (lf 864791188308672523) (lf 42334217805837) (lf 42334217805837)) (node (lf 90671650296583557193433100) (lf 131952670539816) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1745107) (lf 14227947604) (lf 1745107) (lf 1745107)) (node (lf 16376496348) (lf 8781505954281794551846) (lf 16376496348) (lf 16376496348))) (node (node (lf 46732801187861) (lf 1138788) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074901) (lf 918828888695078956) (lf 4094074901) (lf 4094074901)) (node (lf 122060556288154) (lf 136347495776356) (lf 122060556288154) (lf 122060556288154)) (lf 3408183)) (node (node (lf 4228112407) (lf 92369446043676) (lf 4228112407) (lf 4228112407)) (node (lf 4362592287) (lf 9150539922645040398388) (lf 4362592287) (lf 4362592287)) (node (lf 127008828350631) (lf 8191246156226359771144) (lf 127008828350631) (lf 127008828350631)) (lf 3506539))) (node (node (node (lf 1597603) (lf 92366090600459) (lf 1597603) (lf 1597603)) (node (lf 57727112241189) (lf 1116978477548781596) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132676) (lf 1117024657037197370) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007251) (lf 8560289131788860375062) (lf 2007251) (lf 2007251))) (node (node (lf 139275) (lf 100062672109579) (lf 139275) (lf 139275)) (node (lf 4228259887) (lf 8855401018067335692328) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406084) (lf 16107044964) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3383707) (lf 8560262124484747264048) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670533) (lf 112159514984524) (lf 117108525670533) (lf 117108525670533)) (node (lf 7986405415) (lf 1116987273641803820) (lf 7986405415) (lf 7986405415)) (node (lf 6376054815) (lf 1103509466550960216) (lf 6376054815) (lf 6376054815)) (lf 3178821)) (node (node (lf 1286289) (lf 6715425576528734748700) (lf 1286289) (lf 1286289)) (node (lf 5033730115) (lf 12214288438) (lf 5033730115) (lf 5033730115)) (node (lf 66527500754985) (lf 7231862344203410636812) (lf 66527500754985) (lf 66527500754985)) (lf 3408249))) (node (node (node (lf 10000375941) (lf 11543085067) (lf 10000375941) (lf 10000375941)) (node (lf 7046766601) (lf 8264952085320225423400) (lf 7046766601) (lf 7046766601)) (node (lf 14027448523) (lf 954868680830386240) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 8560262112390119358490) (lf 2023543) (lf 2023543))) (node (node (lf 3288473609) (lf 136348770959418) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645491191848) (lf 810742494819418156) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 122610110881991) (lf 8855446078252865290324) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326229) (lf 8781560015069509140550) (lf 3326229) (lf 3326229))) (node (node (lf 14563860629) (lf 1008923973335646294) (lf 14563860629) (lf 14563860629)) (node (lf 8120705079) (lf 1116991671687921716) (lf 8120705079) (lf 8120705079)) (node (lf 15101321433) (lf 6272586614173472079880) (lf 15101321433) (lf 15101321433)) (lf 3178833)) (node (node (lf 15235063971) (lf 7822239228152575868956) (lf 15235063971) (lf 15235063971)) (node (lf 55531042021381) (lf 136351656640566) (lf 55531042021381) (lf 55531042021381)) (node (lf 1630363545429098570) (lf 8560081960708442816524) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3408255))) (node (node (node (lf 1188959098322862084) (lf 12080021511) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1400875) (lf 1080956277062320168) (lf 1400875) (lf 1400875)) (node (lf 132505178595533) (lf 1035933474525855808) (lf 132505178595533) (lf 132505178595533)) (node (lf 16577650871) (lf 8560262117887677497380) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812127763) (lf 1116998270033264704) (lf 1812127763) (lf 1812127763)) (node (lf 1080969475564830864) (lf 1116987273641410604) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 66526963769431) (lf 9150621006130030886998) (lf 66526963769431) (lf 66526963769431)) (lf 3211559)) (node (node (lf 1286173) (lf 7114358795) (lf 1286173) (lf 1286173)) (node (lf 11584834534455803985946) (lf 126455917625396) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 13134604255219359170628) (lf 8191102041038283653128) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3490145)) (node (node (lf 95119098552483) (lf 105563585773596) (lf 95119098552483) (lf 95119098552483)) (node (lf 118211393151171) (lf 963875879145439290) (lf 118211393151171) (lf 118211393151171)) (node (lf 131957436235982) (lf 8560081965106489327636) (lf 131957436235982) (lf 131957436235982)) (lf 918820090991050763)))) (node (node (node (node (lf 1138821) (lf 864783496760524840) (lf 1138821) (lf 1138821)) (node (lf 127004935774371) (lf 8855392004271011168284) (lf 127004935774371) (lf 127004935774371)) (node (lf 42336231399437) (lf 1117009263874179130) (lf 42336231399437) (lf 42336231399437)) (node (lf 1085498367650955440) (lf 8560081966206000955414) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 81000834017453136398098442) (lf 12214255627) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11068316686594672459788) (lf 9150503887250951602216) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14430134467) (lf 14362116182) (lf 14430134467) (lf 14430134467)) (node (lf 210014640521278) (lf 8560262118987189125158) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10182981059645553156100) (lf 868363) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 99517816152213) (lf 8855392013067104190508) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810645) (lf 1117024657037197418) (lf 1810645) (lf 1810645)) (lf 3211577)) (node (node (lf 1302683) (lf 756690506016423964) (lf 1302683) (lf 1302683)) (node (lf 12886466718) (lf 8855401024664405458996) (lf 12886466718) (lf 12886466718)) (node (lf 9076870068535266394310) (lf 8191327221019652587528) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408241))) (node (node (node (lf 1409359877) (lf 1116985074618007563) (lf 1409359877) (lf 1409359877)) (node (lf 2751782921) (lf 7084324435803647606824) (lf 2751782921) (lf 2751782921)) (node (lf 8707854107422429315212) (lf 123158187999296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023603) (lf 7969732114849716273178) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 1116992771199516683) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 1008898682622050344) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834291348) (lf 136354877866086) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260681) (lf 7969876249829001691198) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 963886877550231636) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 100067638165556) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321375) (lf 6124949611188743929864) (lf 15101321375) (lf 15101321375)) (lf 3342661)) (node (node (lf 15101075613) (lf 7527082315773431414812) (lf 15101075613) (lf 15101075613)) (node (lf 14161584323) (lf 1116992771199549494) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642281) (lf 8560027917512914272268) (lf 66528037642281) (lf 66528037642281)) (lf 3506553))) (node (node (node (lf 13221666949) (lf 954857684640038923) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402149) (lf 9150395800859894513704) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893198023) (lf 9150539929242110165056) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 7453250307880231714852) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187981) (lf 918839882200645639) (lf 1187981) (lf 1187981)) (node (lf 97318390276241) (lf 8264952087519248678956) (lf 97318390276241) (lf 97318390276241)) (node (lf 135804653068487) (lf 1117009263874310228) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293463) (lf 8560262138778398425162) (lf 3293463) (lf 3293463))) (node (node (lf 1220745) (lf 1035945571368353878) (lf 1220745) (lf 1220745)) (node (lf 8120606761) (lf 7896071253637961613364) (lf 8120606761) (lf 8120606761)) (node (lf 6913040483) (lf 6125057697579801018376) (lf 6913040483) (lf 6913040483)) (lf 3424597)) (node (node (lf 12013887651) (lf 8486322014807327686684) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 954863183272247350) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177933) (lf 7969903243938975268876) (lf 16175177933) (lf 16175177933)) (lf 3539327))) (node (node (node (lf 11342585993) (lf 918833289358835764) (lf 11342585993) (lf 11342585993)) (node (lf 94569476931722) (lf 7822284270745919422504) (lf 94569476931722) (lf 94569476931722)) (node (lf 132506252353681) (lf 116561923440716) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121032793) (lf 7010528451209908797478) (lf 8121032793) (lf 8121032793))) (node (node (lf 14161191059) (lf 14227767303) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 864785693166534700) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930391) (lf 1035951066443448416) (lf 136904298930391) (lf 136904298930391)) (lf 3408169)) (node (node (lf 10478020865789331144716) (lf 136348770959460) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094124077) (lf 7822338320538517733428) (lf 4094124077) (lf 4094124077)) (node (lf 13134604255219358924836) (lf 7674611221371986198536) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3424613)) (node (node (lf 95119098552453) (lf 864776897073512476) (lf 95119098552453) (lf 95119098552453)) (node (lf 963883583311200390) (lf 1116998268757737530) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1974385) (lf 8781695095570539806740) (lf 1974385) (lf 1974385)) (lf 963856091224653852)))) (node (node (node (node (lf 1204359) (lf 11275427880) (lf 1204359) (lf 1204359)) (node (lf 1035920284480454790) (lf 963856089278496796) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1495239061920055308) (lf 1117010363385823290) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 974931) (lf 8191210135125922136086) (lf 974931) (lf 974931))) (node (node (lf 112710479093893) (lf 954863185621057590) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577741) (lf 8486457129393218813992) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 136353804124246) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 8781505956480817807402) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670547) (lf 16644104312) (lf 117108525670547) (lf 117108525670547)) (node (lf 134152566636692) (lf 1008900881242652716) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101305037) (lf 855765300913094676) (lf 15101305037) (lf 15101305037)) (lf 3326265)) (node (node (lf 10671579287) (lf 6641602571436743295004) (lf 10671579287) (lf 10671579287)) (node (lf 4362592317) (lf 8855446060660679245876) (lf 4362592317) (lf 4362592317)) (node (lf 9076870068535266164902) (lf 6272559594774731063308) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506545))) (node (node (node (lf 4630618117) (lf 819749693805658123) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 8264916056523206393896) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 131954281152576) (lf 5436465223) (lf 5436465223)) (node (lf 1108019663920054450) (lf 7453250302382673575962) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695883) (lf 1105978) (lf 1695883) (lf 1695883)) (node (lf 62126769446959) (lf 92366091092008) (lf 62126769446959) (lf 62126769446959)) (node (lf 48934106488855) (lf 954875277900152908) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244301) (lf 8781587032269226901566) (lf 3244301) (lf 3244301))) (node (node (lf 12282159251) (lf 1008922871206674443) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161190) (lf 918833285130829876) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14967038111) (lf 6493920521460625080328) (lf 14967038111) (lf 14967038111)) (lf 3293511)) (node (node (lf 1008911880251736208) (lf 810733701544968220) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15235342531) (lf 112162400469046) (lf 15235342531) (lf 15235342531)) (node (lf 136905372803241) (lf 7305676342096147333132) (lf 136905372803241) (lf 136905372803241)) (lf 3391869))) (node (node (node (lf 188423) (lf 1008900883859898412) (lf 188423) (lf 188423)) (node (lf 97318121808009) (lf 9150404808059149271080) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040714439) (lf 963875880487796800) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 8560081973902582349860) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456905) (lf 963875882433953856) (lf 11879456905) (lf 11879456905)) (node (lf 106114751733905) (lf 100067101294636) (lf 106114751733905) (lf 106114751733905)) (node (lf 8191327264458147414166) (lf 1117009263874359380) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3440925) (lf 8781695128555888640080) (lf 3440925) (lf 3440925))) (node (node (lf 118757323341960) (lf 1117010363385823243) (lf 118757323341960) (lf 118757323341960)) (node (lf 1405189058732671028) (lf 864790091615698996) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 7181492323) (lf 6272640657369000624136) (lf 7181492323) (lf 7181492323)) (lf 3359063)) (node (node (lf 55528894275619) (lf 954848888547131420) (lf 55528894275619) (lf 55528894275619)) (node (lf 116561454579844) (lf 9150548930943806783542) (lf 116561454579844) (lf 116561454579844)) (node (lf 1957999) (lf 8560262104693537964044) (lf 1957999) (lf 1957999)) (lf 810733704162213916))) (node (node (node (lf 221195) (lf 963869285632622644) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 9150449844055423057960) (lf 1417261) (lf 1417261)) (node (lf 8855446076609906966672) (lf 126457528238156) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 136905708437720) (lf 7969786164642314584102) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12013756563) (lf 14362402902) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 116559775957036) (lf 12148170899) (lf 12148170899)) (node (lf 15101272277) (lf 8855473106447699329120) (lf 15101272277) (lf 15101272277)) (lf 3522861)) (node (node (lf 86322065875085) (lf 131950724382826) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575901) (lf 8486421107193269551156) (lf 4362575901) (lf 4362575901)) (node (lf 61029808136231) (lf 7969786148149640167432) (lf 61029808136231) (lf 61029808136231)) (lf 3359079)) (node (node (lf 774711505958748292) (lf 116558702215196) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8486466157489704943750) (lf 15033172026) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454063665) (lf 8559982887014198624278) (lf 62129454063665) (lf 62129454063665)) (lf 85769020735499))))) (node (node (node (node (node (lf 155659) (lf 1116978478823964700) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 10469851164) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893214411) (lf 16643981370) (lf 13893214411) (lf 13893214411)) (node (lf 132507192074417) (lf 7305658333195195957270) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1400971) (lf 100059450884107) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 11275108392) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151171) (lf 123159530176596) (lf 5839151171) (lf 5839151171)) (node (lf 2007277) (lf 7969849215037097885734) (lf 2007277) (lf 2007277))) (node (node (lf 46731190509587) (lf 819207) (lf 46731190509587) (lf 46731190509587)) (node (lf 3557187621) (lf 11543593004) (lf 3557187621) (lf 3557187621)) (node (lf 14161633435) (lf 1080990361923141732) (lf 14161633435) (lf 14161633435)) (lf 3424565)) (node (node (lf 2080595991) (lf 6715371533333206204444) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244535) (lf 954862083760619572) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407277777063) (lf 8781505937789120135176) (lf 131407277777063) (lf 131407277777063)) (lf 3391851))) (node (node (node (lf 1597579) (lf 963862688562855976) (lf 1597579) (lf 1597579)) (node (lf 26940786663461) (lf 1116978477548732444) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323589) (lf 136347495727162) (lf 130306155323589) (lf 130306155323589)) (node (lf 13651122103079349665842) (lf 8560226081394077073430) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7527046280383705464964) (lf 100062269456395) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693858444) (lf 963862685945610280) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308434414017740820) (lf 136354475212896) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3482023) (lf 7969876242132420296752) (lf 3482023) (lf 3482023))) (node (node (lf 14295408773) (lf 1008918473160097803) (lf 14295408773) (lf 14295408773)) (node (lf 4228309031) (lf 1035922479409578028) (lf 4228309031) (lf 4228309031)) (node (lf 1826911) (lf 1071950177655177258) (lf 1826911) (lf 1826911)) (lf 3408193)) (node (node (lf 1302685) (lf 774704904525938716) (lf 1302685) (lf 1302685)) (node (lf 12953567408) (lf 1116991671688314932) (lf 12953567408) (lf 12953567408)) (node (lf 57731273498665) (lf 6272586616372495335436) (lf 57731273498665) (lf 57731273498665)) (lf 3539315))) (node (node (node (lf 10000343173) (lf 864785695783780396) (lf 10000343173) (lf 10000343173)) (node (lf 3288670217) (lf 98967321215016) (lf 3288670217) (lf 3288670217)) (node (lf 6375989319) (lf 9150503900445091135552) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 7969903251635556663322) (lf 2040053) (lf 2040053))) (node (node (lf 1140957193) (lf 7114014731) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446953) (lf 9150620980841263448104) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511432038939215151126) (lf 8855401042256591503444) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326223) (lf 8191327254005001420868) (lf 3326223) (lf 3326223))) (node (node (lf 7896026205551422750854) (lf 116557561544788) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691421737) (lf 1035926877187293236) (lf 3691421737) (lf 3691421737)) (node (lf 193520556818520) (lf 7969669054559328321544) (lf 193520556818520) (lf 193520556818520)) (lf 3457357)) (node (node (lf 11208532131) (lf 819740897981153308) (lf 11208532131) (lf 11208532131)) (node (lf 46734412128323) (lf 126456051843126) (lf 46734412128323) (lf 46734412128323)) (node (lf 1117024664621465768) (lf 8781415867995595816972) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3539325))) (node (node (node (lf 1368199) (lf 819754097556504628) (lf 1368199) (lf 1368199)) (node (lf 1044928033423917192) (lf 963862685005856808) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192781) (lf 8855446067257749012544) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130743) (lf 7969930278730879074340) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 105562445217856) (lf 1204243) (lf 1204243)) (node (lf 1080969475564863656) (lf 1008900880973905964) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1777753) (lf 1080981565830103126) (lf 1777753) (lf 1777753)) (lf 3178789)) (node (node (lf 10671595675) (lf 1117015861950873696) (lf 10671595675) (lf 10671595675)) (node (lf 34638576050203) (lf 117659824472116) (lf 34638576050203) (lf 34638576050203)) (node (lf 126459072495778) (lf 7453232278088559411208) (lf 126459072495778) (lf 126459072495778)) (lf 3318163)) (node (node (lf 55528357404677) (lf 85769020981276) (lf 55528357404677) (lf 55528357404677)) (node (lf 12027664488512300269574) (lf 12885426234) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449960551) (lf 7969732111551181389844) (lf 7449960551) (lf 7449960551)) (lf 10470088732)))) (node (node (node (node (lf 548883) (lf 819747494782369803) (lf 548883) (lf 548883)) (node (lf 88859811120682653817520134) (lf 8265096193911231774748) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 116554944118842) (lf 1679437) (lf 1679437)) (node (lf 1085498367919587536) (lf 8191102048734865047574) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 80999653353768227677749252) (lf 864791193341919286) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068316686594672508964) (lf 136350717116456) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14295916739) (lf 131955623329876) (lf 14295916739) (lf 14295916739)) (node (lf 7449862207) (lf 7674728331454972461094) (lf 7449862207) (lf 7449862207))) (node (node (lf 46732801122309) (lf 15436144742) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557072917) (lf 8265096202707324796972) (lf 3557072917) (lf 3557072917)) (node (lf 120960373571738) (lf 1117024657037197412) (lf 120960373571738) (lf 120960373571738)) (lf 3473719)) (node (node (lf 6375596055) (lf 7527028272577902870556) (lf 6375596055) (lf 6375596055)) (node (lf 4228341815) (lf 8265105214304626065460) (lf 4228341815) (lf 4228341815)) (node (lf 135805726941351) (lf 7674755336560062316552) (lf 135805726941351) (lf 135805726941351)) (lf 3539307))) (node (node (node (lf 7158066364012550996100) (lf 92368305733672) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 9150666010240467468316) (lf 3288670247) (lf 3288670247)) (node (lf 8117504253868195217548) (lf 112163071557696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007219) (lf 8781650060673777647638) (lf 2007219) (lf 2007219))) (node (node (lf 647179) (lf 100064887128118) (lf 647179) (lf 647179)) (node (lf 7449485359) (lf 9150548923247225389096) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406036) (lf 16643981412) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178761) (lf 8781623053369664536624) (lf 3178761) (lf 3178761))) (node (node (lf 117110136348821) (lf 112157300195339) (lf 117110136348821) (lf 117110136348821)) (node (lf 7986405399) (lf 9150666019036560490540) (lf 7986405399) (lf 7986405399)) (node (lf 12913153249393488019486) (lf 1071984262515638376) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3195205)) (node (node (lf 1581213) (lf 810733698726395932) (lf 1581213) (lf 1581213)) (node (lf 5033746499) (lf 1008906378532044854) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642341) (lf 7453223273088327909388) (lf 66528037642341) (lf 66528037642341)) (lf 3424633))) (node (node (node (lf 11074117765) (lf 11543863340) (lf 11074117765) (lf 11074117765)) (node (lf 89464347790445215167578120) (lf 810740298614734888) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 14027448519) (lf 8486457142587358347328) (lf 14027448519) (lf 14027448519)) (node (lf 991351) (lf 8781623041275036631066) (lf 991351) (lf 991351))) (node (node (lf 5435957257) (lf 12886007872) (lf 5435957257) (lf 5435957257)) (node (lf 91882494582086001678942224) (lf 7084360466799689891884) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881943) (lf 9150593983432754987092) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162391) (lf 8191327255104513048646) (lf 3162391) (lf 3162391))) (node (node (lf 1237129) (lf 1008923973604081750) (lf 1237129) (lf 1237129)) (node (lf 8120623145) (lf 105565196386356) (lf 8120623145) (lf 8120623145)) (node (lf 15101321425) (lf 6493947543058389352456) (lf 15101321425) (lf 15101321425)) (lf 3342673)) (node (node (lf 11476983971) (lf 7896026204447548293148) (lf 11476983971) (lf 11476983971)) (node (lf 11953868503918561476612) (lf 918834386253217846) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1630363545429098538) (lf 7231979437793722482700) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3441023))) (node (node (node (lf 1188972292462395396) (lf 12080701492) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 58827831877675) (lf 1116985074618155048) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353743) (lf 9150620994035402981440) (lf 132506252353743) (lf 132506252353743)) (node (lf 2039929) (lf 8781623046772594769956) (lf 2039929) (lf 2039929))) (node (node (lf 5570256915) (lf 13691314252) (lf 5570256915) (lf 5570256915)) (node (lf 1466419) (lf 105564659515436) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 1080981565830152278) (lf 66526963769429) (lf 66526963769429)) (lf 3227943)) (node (node (lf 15944730714125) (lf 9329000548) (lf 15944730714125) (lf 15944730714125)) (node (lf 11584825526706189451290) (lf 12080463924) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 13134604255219359170596) (lf 8560036922513145774088) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3514795)) (node (node (lf 99517145063587) (lf 7527136358968959959068) (lf 99517145063587) (lf 99517145063587)) (node (lf 127007486173379) (lf 1008911876090232890) (lf 127007486173379) (lf 127007486173379)) (node (lf 16108085454) (lf 7969876226739257507860) (lf 16108085454) (lf 16108085454)) (lf 918820095219302428)))) (node (node (node (node (lf 1204357) (lf 11274616839) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 8265105201110486532124) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388872717) (lf 1008923970718318650) (lf 44535388872717) (lf 44535388872717)) (node (lf 1085497268139327664) (lf 7231979443291280621590) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 95118293082253) (lf 12214951990) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 7896161319033439420456) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 126458199326806) (lf 14430134419) (lf 14430134419)) (node (lf 210014103650366) (lf 8781695105466144456742) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12147925139) (lf 16107233392) (lf 12147925139) (lf 12147925139)) (node (lf 134152566751396) (lf 9150539918246993887276) (lf 134152566751396) (lf 134152566751396)) (node (lf 1810637) (lf 1103509461182251016) (lf 1810637) (lf 1810637)) (lf 3227961)) (node (node (lf 1302679) (lf 8486258964412544385052) (lf 1302679) (lf 1302679)) (node (lf 105565935550622) (lf 9150548929844295155764) (lf 105565935550622) (lf 105565935550622)) (node (lf 9076870068535266394278) (lf 8560262102494514708488) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3441009))) (node (node (node (lf 2483101701) (lf 1116985075893731368) (lf 2483101701) (lf 2483101701)) (node (lf 7046766631) (lf 94569274638376) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898083468) (lf 12885721152) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859795) (lf 8560036932408750424090) (lf 1859795) (lf 1859795))) (node (node (lf 1302673) (lf 1116992772475125814) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 8855446054063609479208) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 16107044970) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 8560172060188781084734) (lf 3293449) (lf 3293449))) (node (node (lf 10256632915856606773254) (lf 963886874261880843) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 100617327796375) (lf 9150404814656219037748) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025162959) (lf 6272523563778688778248) (lf 123710025162959) (lf 123710025162959)) (lf 3162439)) (node (node (lf 1581201) (lf 7822230220953321111580) (lf 1581201) (lf 1581201)) (node (lf 15235326147) (lf 105565330604086) (lf 15235326147) (lf 15235326147)) (node (lf 136905372803303) (lf 6272640659568023879692) (lf 136905372803303) (lf 136905372803303)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 954857688331354156) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824393) (lf 819747495050919976) (lf 97318121824393) (lf 97318121824393)) (node (lf 14966972619) (lf 8265105220901695832128) (lf 14966972619) (lf 14966972619)) (node (lf 974951) (lf 7969759141945038684196) (lf 974951) (lf 974951))) (node (node (lf 11879456909) (lf 918839882200645643) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833321) (lf 810742497637990444) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609976533143) (lf 8855473099850629562452) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162395) (lf 8781695125257353756746) (lf 3162395) (lf 3162395))) (node (node (lf 1777813) (lf 117657073172566) (lf 1777813) (lf 1777813)) (node (lf 8120705065) (lf 8265006135112823734324) (lf 8120705065) (lf 8120705065)) (node (lf 7181475939) (lf 6493992579054663139336) (lf 7181475939) (lf 7181475939)) (lf 3473749)) (node (node (lf 15235113123) (lf 864776894657544220) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 8486457137089800208438) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177901) (lf 7969930265536739541004) (lf 16175177901) (lf 16175177901)) (lf 756690508633669660))) (node (node (node (lf 756683911430455428) (lf 954862086109429812) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11544125578) (lf 7896071247040891846696) (lf 11544125578) (lf 11544125578)) (node (lf 1080987069898670284) (lf 117661435084876) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 13872496543863466164312) (lf 8560054953404329705510) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403111059) (lf 14228185172) (lf 10403111059) (lf 10403111059)) (node (lf 3959840803) (lf 8486367059599694495788) (lf 3959840803) (lf 3959840803)) (node (lf 15101272279) (lf 123152416669792) (lf 15101272279) (lf 15101272279)) (lf 3195179)) (node (node (lf 1279055281468375052) (lf 1117019160485757030) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4094124061) (lf 7896125296833490157620) (lf 4094124061) (lf 4094124061)) (node (lf 1892455) (lf 7231916385199915925512) (lf 1892455) (lf 1892455)) (lf 3457381)) (node (node (lf 99517145063557) (lf 8486367050803601473564) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035941177349128326) (lf 13690830906) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856913489) (lf 6125012669280108625942) (lf 62129856913489) (lf 62129856913489)) (lf 963856091493089308)))) (node (node (node (node (lf 1335431) (lf 918826692289069096) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 1008892085149630492) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130305886871749) (lf 123152013983802) (lf 130305886871749) (lf 130305886871749)) (node (lf 974899) (lf 8781505945485701529622) (lf 974899) (lf 974899))) (node (node (lf 112711552835717) (lf 954863185889493046) (lf 112711552835717) (lf 112711552835717)) (node (lf 792728653582860428) (lf 954855487093506088) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734814781461) (lf 15033204832) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260675) (lf 8560226092389193351210) (lf 3260675) (lf 3260675))) (node (node (lf 117110136283283) (lf 16643981323) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 1008900881645305900) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 1103500665894404116) (lf 15101304989) (lf 15101304989)) (lf 3359035)) (node (node (lf 12819095707) (lf 774704901707366428) (lf 12819095707) (lf 12819095707)) (node (lf 4362592305) (lf 9150593965840568942644) (lf 4362592305) (lf 4362592305)) (node (lf 9076870067985174806694) (lf 6124994649384040972300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359091))) (node (node (node (lf 2483200005) (lf 819749699509993516) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128485) (lf 9150359772062875484200) (lf 57727649128485) (lf 57727649128485)) (node (lf 6376005711) (lf 136352327729216) (lf 6376005711) (lf 6376005711)) (node (lf 991349) (lf 7969759136447480545306) (lf 991349) (lf 991349))) (node (node (lf 1302663) (lf 1138746) (lf 1302663) (lf 1302663)) (node (lf 35737416605737) (lf 1080956277062664232) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641470535) (lf 112157300392012) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162383) (lf 8560262132181328658494) (lf 3162383) (lf 3162383))) (node (node (lf 12282224791) (lf 1008922874092453972) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220161174) (lf 954862082686664756) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1008928926440472734) (lf 7674512142180183867400) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3342663)) (node (node (lf 1335331) (lf 8486313007608072929308) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 116560447045686) (lf 14161633475) (lf 14161633475)) (node (lf 136355549880550) (lf 7453250294686092181516) (lf 136355549880550) (lf 136355549880550)) (lf 3416479))) (node (node (node (lf 319495) (lf 94567060504620) (lf 319495) (lf 319495)) (node (lf 128104984289445) (lf 864783491727310888) (lf 128104984289445) (lf 128104984289445)) (node (lf 16040845519) (lf 8855401031261475225664) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 7969849213937586257956) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940553) (lf 963875879145439243) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607913) (lf 864785690750566444) (lf 132504104607913) (lf 132504104607913)) (node (lf 9076798002144061571222) (lf 9150666041026793046100) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3473693) (lf 8560289168072744091736) (lf 3473693) (lf 3473693))) (node (node (lf 1269787) (lf 1117010364661170262) (lf 1269787) (lf 1269787)) (node (lf 1405189058061565992) (lf 8855301945472603127860) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 6913024067) (lf 6494001586253917896712) (lf 6913024067) (lf 6913024067)) (lf 3408215)) (node (node (lf 29140078370853) (lf 963856087936090140) (lf 29140078370853) (lf 29140078370853)) (node (lf 954875284410613892) (lf 1008906378800791606) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129856929895) (lf 8781623033578455236620) (lf 62129856929895) (lf 62129856929895)) (lf 819740897712504843))) (node (node (node (lf 352267) (lf 1008905281906409524) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 112161460944936) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898670224) (lf 13691076684) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1121531563521933528) (lf 8560081975002093977638) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14161240211) (lf 14362435670) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 117659287601196) (lf 12282388643) (lf 12282388643)) (node (lf 16711885013) (lf 9150621011627589025888) (lf 16711885013) (lf 16711885013)) (lf 3178801)) (node (node (lf 10537312397) (lf 136348770959466) (lf 10537312397) (lf 10537312397)) (node (lf 4094074925) (lf 8855355988668131672116) (lf 4094074925) (lf 4094074925)) (node (lf 108203214782563847118798918) (lf 8560081958509419560968) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408231)) (node (node (lf 810740302977712260) (lf 117658213859356) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1663051) (lf 819258) (lf 1663051) (lf 1663051)) (node (lf 1657386792662138960) (lf 6272640665065582018582) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 85771235967004))))))
set_option maxRecDepth 524288 in
private def p27549 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x129a252c6430949128e32184a28aeb19042ba456d8c8215b22b7c6410add1e063d887a28eeb1ec43c047618f621d823b7c7b10ee91b6e3df86da8d3b1ea434e47178f521c5a364c7a90d911d063db8f768d331edc34c472b8f6e1d020c9c72b03251ca639587288e471cac391470b8e561c2a37ec72b0df91b8e39586e28edb1dbc3b647598ede1d623a4c76f0e911b863b786e08f071e6c3c5477d8f361e0a3a3c79b0e8d1dde3cd87768d3f1f2c34f47678f961e123a7c7cb0ef91c96392874e8e6b1c9439a471b8ece1c6a38cc7910e311a6e3dc869a8e5f1ee439746e98f721ba2342c7c70d091e963e286848f3f1f0c34246278f4e189a372c7a50c4d1a7e3cf862683271b940c940118d3e004234ec69d00211a6e34d80108d331a640084f6980be3da27bfc0ed00ba3dfa33ec6650cf93c5e3238f169e0f01a47834f1181c63c42055c0830155029e04180a68637192c18d421b80ce086a206c0890819088e0338222843f019c10f421d80ce0872110c067044109ce043827284f3021c13c44af8c9212ba1fbc06907ed051e0328146814b020c05240a38106028a054c083015112d632484b48963192425844ad8c9212b2259c64909650c663258318863b192c18e467b8c8e19ea33fc6470cfd05ae042816a87f301a41fc43fb80d20fea1fac06907e909ee043827a9e3b0ee478e4ee980ce3ba237cc79b0df13ede2ec82a09f6b176421641378312017c198813687fb01a41fe4a578462295a7d9c53f1f63124c2874d79845e35e2006c187065600326bcc2351af1382619383291c111b5e35c87b70dad01de03180769e1f01247874faf827a04027d6c1c703f93eae22f85ee8de71bcc52c473f8e7e024a7d4c5fb08d53e9e39b86ae9ed30ac47b447438f721d0a382c087018902ce059870502711d3601980928d7f02cc35f87b70e9a11aa7bbc6bf016501c602d80708f431efc3d0862694af033400646f38712295a36ac6b30e0501b602d806c8d6f016c01c806c801b016c00187670de6082c00680051eed000e02d86b70daa000a7d2c38f11711b0600880b30d821a6a398c7a90e611cfe39f80b29f03021c7c04fa38d661af209bc0ed026d1c863df87208def067c1ca42998106035c14c86f69f4317742cf46a98d521d623d7c7b10f5d1b1636280b28ec71d8c3b787d28ea71efc3a94f9f86e60bcc1b54f9d842e0cf27cdc6590a521a527ccc19f07313d9617a838f06d51c7e06a8f648d5b1ab438f47c98f961f247ab4f9788a60312363c0d30d8d1bbe3d486ee8d671ea43594f958f961c7a37fc0c307311aee3dc86ba859f1bfc1674f038c4e1a14781879e9f273e3c34a4f918c7e3d5c7c7c6851e061f227c6cef30ee13dce2b786271ee61dc27c4cf1f0add1f063e086848def013c051427180fe017c0e28f8904e21bb43dc86f69f17017c7c4473f8d7e1edc35c46c78106011405146a38e7e02cc35186c68d871b0c05947398f521ce239ec6f30ece1cf27c4c1c50419000e0358003026d3e1e35d87b90e013e16044844d01891b463d486d08e0b1b443d486c28d431a843824f65810605fc7b246cf8f6e1b3a7c1c19901893e060e7827a9eff061c09b46eb8f6e1baa7bec2a3054e3dee04381c904f51cde3db87368d831ee43604f7983320e941ca46d38da61e443784f77826e01ac7bac6cf0f6e1aba7b9c7cb0f3d09de04382769ee306641ca4f6f80ba04da7b6c30f007e07aa7b5c6a10de51e1e3df87868407068c1ca41fb83f600641014f69838a082a7b3c2cb0dff02cc37f87b70d7d3d9602680a29ec7019c0e3821a9ec3019c0e3821c8f331804353c6a70f313d7e32786931deb3bd433b47118cda050417f833e8d571aac388467d8c9213c433e41d383a2074c31e4f5d89fe3cfa354c6a90f693d6e324868c9eb305041a04f578c9e1a527aac6770c7e1a943d64f5382423d0e3258f428d5b1ab43ddc7bb0d093d467a585449e870be418c47bd834a0e522a4c6850a923d0c3de4f4f8cce3cfa7a6c5471e971da4352c6a50f7a1a127a2cf450a8d3d260e5802e9e8f196c34a4f458ea63d0e3df87688e0f192424584f30a46048c25741cd8d0a07343834f418cca13e479fc6470cf91e8e3d186269e7b1b743aac7b10ea93cee22880e301893ce632385b70cc619ea79bc0e105c91d763e5875c9e6b1b74799c7b10e0d3cc617180c49e5f0f3c008872d0f6e1a62796c6910bfe3cae3e487cb0f253ca62a284818f5e1ec43b5447788ee02e42404f279ba60a2c7534275810e072413a43178c960c5a792c7910da53c8e05e80c1005d3c8632085751e3f1a143ba81cd8f621f020e5c1cb039a18f226ec66909ba01a422a83f69e3b01a422a83f49e37117c0624f198c6218dc26f4f178cc619fa78ac51d086d3c4e2ec868c8d03191c3404f118a9e114423f4f0f80c6037412e80769e1b03841754f0b822e07c401744e389c618cc26e4f0980d20ec41fb4f07889e0fd2782c5250d193c0e3e587ba84e7073c1394f018f5a1dce3df87729dff0a3c77ec6850df21e6c3e14efb8c5a176477cc51d0d193bde31d8633042e0d0277ac7ab1de71f2c3e44ef18c6618b4280867c99c73bc466684eb19c53bc627684ef198d3bbe2478491005d3bb617a83871dd70dc41b44ee9839e088a773cc3309da30d2772cbc109da2f0a33bc63f0ced) (q (ReplayFast.packedGroup 6 0xdec1be8acd135e175c091868d167e147c4e98b42a0d3267c7a2862907020dfc1bc89d715be175c833c5190d193d160d7899f143a2b961c089d894cf14043404a1d8642267c59d49ad8bc62b924cfc32120ca199c332837706e6267c50e812309fe26e44d68681071e16840dd89bb1f361f343b9851514cd2b962338f2c94cf18cc25683c5138226f42ae856c943b0c844cf837306ee040c3338665143a26e44d689b7071e274c0dd89ba943b0c840d7899f86e60ddc1b881030cce199459989b116aa0e3c0918b5313a61a0e0d88b568643419433386650c9a18d48318129062e076c190899f06e20ddc1ba89f1139227cc4d082f5090a07cc4c589f50b4e1a0a4cfca1d13ae271c1bd899f03e60d2c4c44a1d86fa2f9a1b2c9dd06fa2faa190c635062e04a483281030cca19341b2838306ee0c8450e8a6713a22b92706cf4515cd299e326866520ca04a431a831706ca0e0c1bb8321143a076c333866303e607c410f8a6718330e9c605c1a90731299e08182bb05b638344e98a671832169c6058c169c1b040c0a481570d0216846058c17176230642748c1b040e29aa60dc3291c19305e2aa856e98171de43b987590f2a2b9c60d8baf8bc61802573c48509d2129250ec1db18162b8c0f9852914ca303c2d385550ade1dc47798f9b0d220e142f183a705b6304a190c36506ee04a419081bb18190c86326866720ca18d418b836506ee0e0c5738a1d0cca0c840dd8c16943b06ec5d74321890a07cc0ed8103143a06ec5348c1f0b4e0c843414ae783762b9a50ec48503b607cc0dd8a69183e081c2d385550ade1dc43bc8ef30e9e1d6434a85830972129250cc5550bc615bc2c08a118e9e1dc24e9c48520cd0d96094863520c6419408186650376055c34085a106ca277c4ee89e113a3121427485291e8a12921b2c635062e076c09490630cce19941b28a0d139a283c1c78f9b14221f342aa89cf8ee615ba1b2c635062e076c83186670cca19341b289cf071e28642aa856f0ee23bcc34985e714390d9624281db20d2274483989d306ca1a0a834c48503b60e3c17a9073143e1a0e3418f738aaa3dca832c6670cca198c31a906506e20ddc8349063025227544fb8a1b14260e3c0dd8a2120e713a4838c52920df3e6c836c54720d71db43e9506986e60ddc1b88b5b035e26fa833c4e91f3612943aa87cea0cb198c600506382420c62801c5232005418631a905ca0bf16cc33b505d82520c6282dc6350631416628d84aca0af124c285505581e605aa829c5e10d253cf679e84a4a0a31234256436d86e20db2827c3b907ed4136321879ea09715b4824c76f0f11411e3219045a07e12a21f0c05507b50f661ec801b07c1410e3cf90418d4e180a81fc7590f4940f63328f3ea0771d1c20c50398a2a1234257503783b60c7281ac7530ee615b431084a2a06712143a984a2a0631234259436d87120db2817c141205b19b4272502b85f2406a814c66d067d409e16f8610a04b122c25850239dfa0a4a810c79f0f06174a80fc48b095d407617c831aa03719b40a0833ea033192c34650178a4e142a2e8c5e10ba140563b38744a02719b40a084f309bd40463aa84a4a01f1b8c342500d83e63f4a096c12d0965402e3b387baa01313bc25183c5086e118c2a55007891a1422802c12f0635400e09184aea00304340ba4fff8dfa0a4a7fec7bb05e63e541b74ffb85b6184a7fcc2f306dd3fde040807b1d093fd6040807f1fdd3fce097831c9fe30b4c1d34e8588ce106270cc07d00f60df40b94e099c3238241958e849fdf155c2e94e438e8e1b7a6fdc5170a1d1b962c0877d0dc937e602880a4831306240c38fee831306246fc818f1c8506260c68189032237ea7f7c18b031238726e4c0cf018e03346e44f3b83363cea7f6c045014938667048e18833b14ec249850881ef067407b816a9fd7176421a4fe9817217ba7f3c3291edd3f9607e816a9fc7124c28985310a113f86079819502f205aa7efc1fb03fa0bec18c4093819600f420b80929fbb05ac07f85089eb714847ad4fdb8a461a32369c3bd077618f209bc331026e1b4c02f4fd9889e0fda7ebc04b07b53f5622e83f69fa70be418b41cd839a0c4a7e8c065034603127e7c033082e01b47d180909f9b060c3464fcb818e00cc0364fc98a421a327e3c5d705493f160d28f1a9f870eac1f34fc1806a016a088c04900ed00fe01f830f02213efe1da83dc9f7b1ab41b44fbb811e044436486bc8f7f1efc7b44fb98e321bc27bbc32b1efd3dd617983689e17105c04847cb8a4212ba3e3c44f08f11826304868c8f8b00b41ed47c38c8e1a320e5c1cb04011ca639486848f7f1bc438c83588f733c7c10547b7805203e418c82008f63034c03b47a987620f6a3d3c3b107b90ed61db83b50c791e8e02d8f751efd1e6e214868c8f233e3c348478b8eda15123c2c0e308f10d0e0a7833b867618d41a1473f80f61cfa26ec4dd09bd1d360928f0a8ae70384176427180f61d32035c2b104e1016e02d806a80df016c03745718c8215c2105c6410ae5017e02f820a812701ec049416580fa05921f5c06107d50fa603083e8811f01ec04743e780c20f9a107c05f041d084602f8210841b017c106413b80ba04ea09cc05d02711006040840088070204201409180f6024204ac07b01290c4e32283128953190c25444a78c86) (ReplayFast.packedGroup 6 0x6bc18148638cc619ea3f7ce1d06563a22181c089010a1f5c181850f0c761fbc427485188ce3d423f7c8fb06ea248c4824303920a145c25b90ab1e7e139c3eb889706061f6c42b885106ee190c24287a50eb2218c2514303896e42ac79f84e70fae198417a847d0106021c1ba87ef060618ec49187f3128e02341378d191bc1248e321903f21511fbe28b83750fae248c32187a50eb21fbc573430386ea1f5c47d8f3f09ce191c01180250c86121478187a50aa61d6431e8ae70606040c84950ab817a02ec04480850c6614fc28850938112021418c863b0a22149c7a647ef86ea190c28b87a50eda1fbc086909310e942a65738103063221cc08687eaa14f40fc57350a58a023cfa27ac4f52079346e28e8d1a928325040dd8904a1473bcc3494683871e1a0a850c38f03ad427e1e5856ca137076c79050958eb2128a4a0c1af12821faa82fc525086525be0d787e09283225c4b7884f0c7e250417a86550fae0dd434286fd0f760224042894704de155c0eb869f070a120c6fd8923074e023415d829092831f5c4a0497d8bba1a4a4b7c84f12de195444b496f89de0dd431f80bb12de22a435287ad0cee417c2d788111c2622c24b7c47d09de18fc041808712fa25bc6f0c3750d5a37824bec34f09de0dd431f847d0176020c04386850d4a1c8c3d68de10cee16bc417897d1c270b7c1cc83a69bc30bd41ba826f03ae0dbc1948da11c2605bc0ab8de090c70f2c43150938112021408183190a8e18ec2938510a117422c3424d1b8baa346a846c7770e113486041808705b6391a68ecd1d03be07944144d1d901a07844404d1b8112020c23884329147155c2b748678b6215ba3ebc089010a14543eb475b8e161d6a3ebc48d0a1d11f605d88bf114611f43eb839910cd2216019805a90cf008c05d814710ce3d044038885100e0ddc7c78089010a124c28885271e8d221604180850c86191468d8d21129622140b781291a39219e01180bb028e3d0445b47d788fa22fc01180bb028e219c27c87d690cf22fc05d8023028e11f44334e4f8f3e1a9c2ff4e478bae0a8a6f5c7990f3d219e81e87d7871e22da267c79f0eee15b223ec47d117e228c84687d721260ddc0a488671bd60e3c2674deb8176008c0a38089010a37aa267c63f107e1a14391836f04de133a71fc1e1182d227e3c185ce88fb1f5c84688bf08fa426c447c38f0712223a23ec083211a1a2c04382a3117e1f5c84a847c899f0e3c457447d810e022405e85ef0176008c0a38083010a124c7f185170a22227c23e84cf1c8e36a471f8e4f1c92172c2098930a12b02ec0118147117e228c84687d72126022404281491bd7227c6f58493099e144244fc0891fc614541c7889ea1270e3c3f05089a016173a3ebd08d114622fc84a90930fc21a2c31f8083010e42243ed82a305a60d3c3eb50898fc20bd4844509d9f1e1a4a84dc68b0106021c16d82a283af0dd40eb50998b6616bc418509783e60a9284ac0bb1146008c0a380b501123f8c0de5093817622fc0118147011202141bb84930a2242462938f90a11f02ec05a81bc90cf0bbc17a82f30632219a846c0bb00463e8c0a34deb8106021c1b38dc102de37aa845c7231ec942261ba81d70ffd421e23f84329f4702240428fb080db00cc0368fa304e1228e8439089035e228a844c083010a1a2c0a48184914742243259066913f227c27788a2a1134224447835310cd42261a6834910d5421e01180bb02a2051c38388bf035e052481e88b7129623b4321838706e20bd41a2834b110a20dc18e81f310ca075c4bf50858d521292808d0110f81420e81f84a2a103073c10e507f848a15ac543507d84a23eb283dc051014d3c260a0848b095a137c270845b1e113ef62f386a50f9a413a0ebc26f1f7907560ea81d70c7941e60e38255043941de2a6853e88fb039423e506981da02ca832c1250639413e32b86929e8b03847c14bef81c22fa60cd80c496b311741fd4b39967235fc11a8e7e9673092411782471add2cc62d78cb28f9316a42d28cac8e571f243d544d5892a13541de863c888b019422246b98aae082a222c06909c5100e22285cb0196104c04886b90e56100a047cfa3011d2b7e28c8184816701740594acd8ac619ac31e457b889215ec1f44a1d817208744ebc01900ed0b462fd82d0933f116c1fd475188aa413a14ec29d01ae029a341c26f0bc23a72190c63506420c643a8837706e6267c34181bb035e26ea341c37306ee0dc431a83190d0626c24cfc3210c6a0c643a8837106ee0dcc1ba86650cc6193431489ad16b62d544d88acf0a52146434685d70bb22d7c5a8899f16b126b61bb8373035e26ca3a8c9ad07021d440d789d8935b0c8431a831916751d463318321180218d418c86650c9a18a43a8837b06fa0de456689af168226b45a1852920ce175c2ec8b4b167a267c5a249ad8c6a0c8418c875106f20df40d889ae8ea318d41908319167226b43a88bee935b0dfc56f838113ae19945f686631802193431485290a321a342eb85d917e62fa45f8899f8b4626b23a8c63506420c645988b3886431994326810320ca267c7a28321143a0e041bc89d717da2fcc09185e317d61d448348bee8ea32b9c294875120eb3bcc3485069933e3d1450e837916630e040d889d686430c844cf8f450206199c332862920d22d045988b390716))) (q (q (ReplayFast.packedGroup 6 0x13f42a8493d86e60dfc42048e580f601fc46287fb10811f661c0837f0fb120161bf87fb83ca0a4a3efc92b0d16020403d90f707020de487a87890f1a1ebc3a48ff7083610641e284630fbe1fec1e588d1100a24f482884e721e623944b448058d1615440da84e720762014472c5af12a91f7e49590f706f243d43c687491fee1e0c3e885270fbe178434888e30cb214c446f47df925643dc1c0808100f61e343c187490fa23fdc20d85e11206149c34890690cb6196447290f31e9e06d43ef48e58a6225723fdc7fb11ca06d44b050f7810201fc2e88645201543ce481903b89f6242c1e588f892db40ec3cf492ba1e6191449585d90baa21844b8896d06fe402c87ac08100fe1742879d0f3109a1764478486783c6219a879c64500f601fc0f2837f204543c62dd8862a1df1e543004e3f8b4e38fa876c029002e07fa875c3dd215e0f6a10fc1c7043d43a631c859aa1cf18ec1a043eb84a23d8a108c3ab07d5036606c80a8838b071410850e580a604ca1b2c36506e20ddc4f850e386e20ddc4f950e187961ae2264c4eb090a132286fc38107062b6a86ec51b095d436e336866b07f143662f185e1196116ae2d585a90b6a2a222d5ca8f0b5632d286bc0dd05d943565b58c89021a280a869c10d13a5135e33684d70681434665785b5150d433e1e58a7ea19b168c2d78cb48f9332bc3e48ca8811f00cc04750cb92ea1802864c1c1056a017a7f6c0d31fd907260e481fca18f123428550c583424152861c565005d3bd63278ef50d2143062778f5488030eb42088400811f031c047805aa17f010c2b583d0929b0b942eb82ec806b00d4066805a9277071c11146a383a608720c5c0510145018603e80610972062c3518fc2926b253449d84ed1269253627784eb12990ade2be82b6a17b1484259441f8042004c20f83da9e973d2c2a541658082059285dc1c100bd42e61378eeca16b178c2bf4f8b8bc60e2c82746a98d5219da784c63b0c6a1392158c2b11f151cee3368f088e031ba438047398e761ce479286c3000e04e2858c6370c6213826bfcd7f1add16763258f048b3316743188598a15f148480f50698c9e1a4221bc5d9014210da770c3891ead0ebe1d784009c5f061c834479d83ca15d21cbce2f072e42bc2738ee11126233c48090b50ef21e7485890b786962062858c5bb0b7a42c448b4ee19c5e3b8485784e7119e2404437864506f23d321cbd0af1c5e030405f806700ca424c1cb8893119e0e2c27c853f0fdd42d63b68546a15f38bc27f90aea16715542b650b1921217d42d0806700c6243c2e18c1703b6098c15d8baea15f38bc27381af120223dc3f38643117a0ddc7a650ad8a2e4062854c6af0e6e0f9a850c6650cf538be717806700ca42847148e9306563d3c4494e91890a128a717ce911032428479f806500d2138c06086630d0216f42f888fd1c5e245c2f1890e9dc3199c8254e9180d2019c03290a109c63b8474890ad1c1d3b86032806909c608d46a488fc9da3030405f806900ca42a429f4d8d80d2019424584e09a9301a403280631b2a352425e8d8c9c5f01a40328ee11da212f471750ad897a23f2854c49309c1428606080bf207a14fa3c5c6950f161f4a849c6670cf535fe1138d7ea097019c03282f906811b5e00c821a82cb032c0c5816f1e161b5c0b242b7856e08327f3cf2307ed23262e588c89ea3162483c4ef1817217ca0b2c0eb02de05920c6c1d3043504ee0c380ed027503a60c680e91fcd084615882109d13145c203819c9d03192c7894e778f3e1e0c2e64e378ca219da70ec48b1c2319b431e496f891e0f6a4b1c5570ad9255e0a0866d092614243a884e492ab193c33b48ab8c42127c105441d870602343cf8747083920c62ab904b0b9920762ab87710ece1732408c5df0aba17322f6c5d901420a8a23ec8bf060611f405e80bb11562074408882b10620e642f985ed071e178c1958e1e906320c433d83031a42170a40ec81d112d22de1d388b18576180240ec81d1062009410d88bf08fa02f405d8f4112aa06ec1cc853f12c60e3c29487ee903b081c1818831116217b61818d21017a17b445f881d106222ac012821b08fa02ec013866507fa0e6445b8679071e380c7468e831d0e177c25e8956916f021c0428e771c6e0d9c74548b19a4222a2455cd21123522a62e1867a90630c0c69085c106063484418881d004a086c1818d2108fa22dc4548811105602f441785ed0bbe38c41958e96915322a41a788aa9153207445f88b1069e25bc45449758ede1e5a4b7c97506ee25ba4bac63f0452244678f8c169163009410d881d117e02ec0438085116122de40e8025043622fc05d8087010a25e445b8837040e22c673b8e3706ce0e64745481d8606348448d88b1103a16ac48848b1860634844588663106238744ba48b18b420c0c690867b1c2220c64c088b1069e20c2708ce111c3b16bc2da88289c23168433d8975906e16c44ba4de18106021c16981f3053d373e1c186a49a33055418e494b8b963a02181c303117d250670f83271c210c0e18189410a2602240428ef10a1d250618181b5112e250405e80bb010e2194403894b1a3626041cc85ef0d0625fa4a5c933011a25d449980bb0106009c00a87d712960f7c1cc83cb071e373a4a3c64305ea4282181c94112420c0c7a088fe924715543208f028607) (ReplayFast.packedGroup 6 0x45b606a80a29693139c5a451578a3a455a89ad1350ef144de2759136a2d714a4348516985e2197c34f516785be0e9a8b2c4ef1401458e3358340a2c3199433f50838c86420a8afc66d0282137a8aec2df0c25456e3339148a2b30e0c568515788e215428aac4710c1d454e17080c4a28b19ac8a251518bba183a8a7c04f0155453631a867aa29719ec2db8ca8a29316f433d51478aba179c2e651458b6e19ea8a1c5a112fa183a567c38306fa2b3a8a0c76f21c1408e0469022a27f02343d28749083544f602780a48833118c20c4a7986aa29e288ec353223944ee1a98b6ea2730aec1d151378ada3c044aa51358eb212a2899c3c10acd44c61a78a4493830d4c4e0512f84d63fb41534a9586a22a52896c15f20ad29ce1aa8a7294930d5c5244de9889a37a2895c08b054d44a62758c98a24f1214808512587963a42891c5291e9944861dc84550819447e22c85f2a23b0d4455c4b3794aa0d2c59b4a1789d6285a88dc64f0cae342288cc3511335445e2ab8f889cef155c73b5115889a11fa889c61305ae1712888c3771365443e2d78b70a21b1dbc35c4e339c6631c2240c547090219da885c5af197144168828b3b06e22d3a096c52107ae04b2884c7890ede258a883c4ff095944161bc837317cd440e61b834d17892fce1b98bf2a2030de41b98bf4a1ff31cc1a88acaa1fb0d5c52550fb803607fa87cc495005d43de25484a3061e22aa87ac65b07161a4a804c1a7018934de29287ad0f6a1d4c3b690088d5f34dc35750f38452160285ac4a721571d643bc507b8cd60cf283cc9bf06fa2d6a83bc5a91c6d41be2778ca4a093178c2d48f5ea0770d4c627500b81c611fa7ffc38106f227ea7fec5af0c013fe64e2837d16c13fde22c85ee9f9f15542d184ce9e17195c2f1869090cf155c4334ef58cc616524fcc38106f227e272ac5e10bce32ca721c4ed190938f624b863c9c773bcc7cd4e3986a632ba719c35106a62b2270ec46d1bd3116430947df8c8a1f7a394c7290745371e29485469b8714a4274838920dd36fe3ac87b512a936f686c8cb69b6f17847af4daf8c8a04348084dab86a631626d0c35318b9270e4e1837d16bd28be517810d19bd36762f1904e9a9b340c1a98c6498c70d4c63149e186e60e044f047b789da1eda69bc3730702279a5a4c6a50f5a2552598c9c306ee2d2a53dd0490add295e5058a198b5e28224f8c4ef195d27061aa8a7a935f1eb433b4971821a28b24b6c96d07020de44f8496d936e0df45a949698c821f6249ec4e9186524ae2748b6692330b6c1d348e5803209ea430c4ef09d2327242ac195037921364a483491139200e1b9838113b91f7e1b98ffc8fb3155c81047b78bc614a477a47b1968a0ddc4de474b86fa0dc44d74745874e06f239dc4ef16e51abe5a48377138115ee59a834d16e5003611a800c81e303c43db45078b462862030c44700c1141632b90b485a3034416842b589e61cea09bc2b5026d13261558a56886f194c26444018c9238721dfc5a516610ade0658f0a853b066c83b427181963f3a12ec43b080105f6292843681a7199485540af8b46305a056c38b1e8d025e0638270808b01143d840098fbe246404b800900f601fc0408dbf0bae21c405682751b5d02b62eb8504801321c43ef892b081e25a42ed88710fbe25a404b80ad0016002400080af00f601fc0698277077e05f4226845908aa371c6de829d1b56097469b805b0d5e1cdc37583e90af60adc2bb8dc520f236da14ec07b00fe01f46d3830f02f236720bec09700fe01ec438892b081e1f7c4b48277081a00b400d874481a721c43ef89690fb221c44958645010201ec0be80d308c625b2069c871012e1f7c0698969077e01ec03f8dc31256103c283801b081a11546de829d1a6e01240238dab061e3672283c09700f601fc43887df01a625a41df807d1b4e370c495840f0d161d2c22c84551b7a0a7469b825d1b560c3c6ce80f302b204cc283840b07b612b212ec1fb04c2097430a429d815a000414e805a8e9701ec03f8871081a00b43a2c2011b56141648581e510990efe03d807f044a1d2c0fd8daa853b002c057807b00fe1abc39b83e7098612e46d081511b8105f63ef896904ed025e43887df012e03544b4892b081e02a403e808100fe0a740bd8e3c812f21c43ef80d3122a24ac207868b10aa02e4206802d00360ecc1df850b012e1414055817d096621c4495840f015624f41008744812f19142eb809710060e044b848559256103c345896920f602a40538019009e353413c893d0e8b24ac03e807f0e8a21540bd8e3290ab242c0f288548e97078c0ef88608e8b020403d841b0e8a1d2c7ca86fd11ca01f403f8ff89a9b01348184505817209e4016840c81a7245443887df1fee191403d807f01a614146a681db0d0a3ffc7214d4d80fe020472a807b1b7e19144958971081e37a4055804d1a9937a6040807f00fa38f403d8dbf02fa35361878de88a0b21c43ef86451fee25c413b429d881e029c00c827881a721c43ef864512563fdc4b8840f015a002c00080af00fa020403d807f08ae1034016801b0772141410082791b4e38cc71d80a7053a034c71c8d4d047a016c357873707d2157481049718bae25c48058ff49fef0dfc721c84d12d3175c48c47df8fbe21c242ac3cb10a925867fb8e431c311f7e3ef891492bb)) (q (ReplayFast.packedGroup 6 0x397c93d8e6ea503148c09191aaa4d33e8c934802ea4ff12541e151d78cda475a92fc27b05492e065c0835724bd2e065a7835514e12a5654a8b8094e729cc5a85277838e47f2763c2f915990a3e137828e9d3330c42758c329cb714c482b4e3d8cd238f272bcec71d69370604492769b6736cc74c8dcb050e396a6d9cdb304fe0a2c6e04db39b660a0c72b527d87120daa93dc68f1cd53ece7d8850d1d97114429f42e5816a0b92763cec70d1e3b2a396c6330e5929760b48a5c9c23124c70842b79f66143201ec03d056d49e61ba8f54a4ef0ecc017527597fa13bc5fc527385b60a9a938c3ed07853dd61b98f74a4df193c7aa522f8c760c62768c659245d11167688444a4db08748fe51bba376143a7ecc45b07ed38be2618e2e9fab3f647ea8614a4d3146424d816924d249ae8c5850ea4d31464634850b081a05a4791416782ce142a933ca8113a62a12932cbbf178613bc5e652638c2e11e43084bbb8cd6494431e4bb5976a2eea930c3891759497e1a98a46a4970ec47f351bd87624962379d24b0de53186557835118c129de1aa8a76a1fb46f487e8b52a4bb02dc1ca525b8cda38f208dc11b005d496617d82fd005d494617f9250a4af019c59b5255892631a2929cee31d7e1a3c76f447988a611e2928c301005d493e2288478a49b17cc30a524b87160e3c52f43679d423afc1b38e4c97772fd41c78bbaa47730ac2f38c2894f329e491d492b92562d9208ec5231dde00bc08e84aea4931cec1a9923ca0bf028482f524782820cea922c1210639490e31d833ca48340bc281523f86a60d145e6523d987e30c42778c349dd70e247754b8d95460d445c64bb587160e245da511d828a40b259ccb39049a092411b8d5ea01306b48044feb8a4a3faa634c5190a1129e688e8a7918d148ee5cf8a4d06ae2d5a8dfc3891b392cde03280bf072a0cea52ec49b0a1529065208a5d166d29068df8a40a4732bbc1a98ad0a46f0d4c5b8513ba27630ea894d129191948d61a985af187948ce2d78b089c6709b471952318c6612b228fc51f0d1948be32b8cec9c670ffc2e94ba79c662e9a916c1e503c628fa915c6351e7d48a61d883f8a44f155c2e652258b6616bc54652238c9e47da8a1c64f0f5a1f348a18676a44319ac2cb521f8ca63d5290ed1ff062d486e1e58c82a433176c346510984da442290bc5e90c253c9e7938e62a42b1964900869097bb196432d8bdca4270e2c908cf8f1b39483e2d185df0501474e29491d2850b0a144aa517d8c8245f2906c637091e4682905c6690c7a430e2b190c2a4134624017520787aa12ca902c05707b6480e01681fca4031d8c26351178bc2445a7abd06d1ead3d9e15680d11ecd47fe0f781f7005d47f63368f58a3f70f2c89a90e0a3f312545664c6398c62e6288bc5af05010a168ba87ac8503190414086a50f76445c3ca87670c0209fc2e7428185021e543b9878711460a142e75109a212173a167c2af059d45063209140a3ef19dc78088a2a3eb0f2c64051f3879631e2851d0a30f2547c68368694a3df17842d8869123db3e3445151eb89d244928cbc525232d47a61bf8aee94f7040c0ed831a8513095433d42818aae1804140828914f6173a8f3c3c504152f6e32c865b17b5478632091e0a3cb048c27f84ae8b9f155c2e751e386f224f28f0cf1f12c5227e3cf8557113d081e1038580a3bf2d9c0f28afea28345043e04e438796390a8b7c64122dd477632091169e33149c78c51db817214fa8ecc7970c01475e24a863ca3ab0ffc1e2842ca3a70dec7a651d18a523c2a8e7c467191d47362f090f4a3971b4c2cd51c98cae325a8e3c2c50c0147163a78792a38713bc7a6518b88ae1032396c49323410f4634c872d07a144c60c280d5014d2cce8c58b6106f62b6a520ca41069a44c2520ca4106ae2cca8e0c2c1051d1cee5b4873b16c9297652e8345068e29f28dfc35306aa0d2452c51bd86a60d5453a51bb88ae14fa843c083011202d405e90869c8712148414861a37621847218c90a377321c65384eb192546e6032806302b9466e291812309fe466c25751b788ce2d8a8dac4ed16cd46ce2ae85df0b9d46c6568837b169d46be32a8f54966f2cdc5b051ad948a0dec51851ab810a020c0c24a5d94ba0d445dd51a989fe1a027cec66b1f39469e33384ff0cfd4696229847ea347178c2d485fea343166c2cb845d07e9467e2dd8f16a33b07941bf8f20a0ef155405787710eee3bcc3a787b31e16141425c9076a33718cc7ae50758f76195c2f1852920e9466665b85af1955465e2ea87c2a32b0dfc4d4519389da326257bc37f15ed45f61bf81e522f946460f281e31479463e7998623062546361bf89aaa3170de41bf8af8a31319ac2b2863ca303013406b80a296b718dc319918095b32d6c1bd8ad8a30f0e041bf89a6a30b148c09184b2a3073c0433b51818432167a8bfc4e71ea945f63e08f330ede0c4c8be820a87c3145424684ad20720ecc1f0517d878a040c25947898f121dd42c050958a2a123402b805309653fee2eb8ffa9e533ca44aa4f03868a2f4a567c2d7054d26c684a8778933b2b3c4ce837b136126861bc838106fe268263fc3cb18fd15a62b48f02a2f7193c86051798796420a8bbc5e70cae1a428bac3cb206945be1bf916ea2e71f043b7830911563c0a8b8c08b04da0a928b7c1e5222d) (ReplayFast.packedGroup 6 0x35c297ec2170b3618e419e52fb804e00543eb83dea5f3124c28851e7890618848f392d2a5ef07cc92252f58bae1f0a979c02b093237ec0d0c1a10a114bc68c18962a5df0a9406b80a4a5db07cc15045a98c7e16a46f54efd9dfa0a52975c3cb12c54ba678f80aea5cf076c13552e5815e16040ed820504c54a9e1c292a6a5c7167c2df4f019a420c0a630cf01015d29de630835314ed464608689ca95ab29345cc81e115a9077e8c88b1d03be2ac2488c30d061e24427d3cfa700dd133e2aa84ce8d6f033c35b52e187123e42201c16f08054b2e0868a0a92b70d4c5b34935926a256a4f8cc9f13e232223d3c6490f4d496e1bf8b0aa3db32242d78c8e846308c4307436f85e609bc1b74e4b8cb60e3c1bb909c902347b482942078cbe081a2efc5df1c9620422e7c2bb0b9d3f6e3248fdaa18b167c0c683350c7907467b1821b03a20c5a73fc1e1114535fe8628508851f0dd414747c5a06a26ba380c0190f8908f692d802e8463117c5f7422b845635fc6ad422b847a08c41158e5c847b394c11e8e7e8387033415481c3006e09fc11e82cb0e0207aa36ad2cb047a1b5296fc48b25bb19b40a084e0a55f19249575201890a19647cd852909d2480296dc68b0545404e2459012a5b3015425652d7871e0bd41b452d582820572969c52309653cb62d185e30cae3cb2921c63324854b4622783fa9a0f085c1324ac58a4212d255fc5bd0d012aee32186a48b5716ac6838ac5157e16a455d4ac58b4a16bc5624d078b5a16cc2da8d068b5716ac65d52cf8942322a965c037259503b60768138a59b0a0c15482ca83ab075413c46d58daa0b2a965c23d00b54b261a38adca58f19543298bc081f703ec0a352c582d64b0e00b92c286d70bd41b541a1834205aa6d3c07f00fa369a961c02b07b5367e1938d9ea58339d42e58e8c839f073c10d43fd88aa0ee41fe52bf83f63eb495ec2f900a60c6295dc0e504ae01da8c5c3b3231509762ff825d244d160e2d28582a573175c15052b789121a6a95ad2ab24a247f2959c05704014ac62f48596a55b4964017811706314aae2b183f10b354a8e24284eb1b7f36fc252527785f249b693b926ca18f16bc83bc6411eaa186c7c44fb983b63f4a7d4c5190f853e3631d863509bd3b1e3258ec6916f178c60b888b0ee60e143ca88b692eb17fc4ba856c86b70c9c1068fb906b53b3e094831c9d27227c8294e4b882217fa714c5e3015e376e4ba8ffc9a93085c19d4b378b5241da0c8c43f03223d9a4b3c385040a0cf246ec77d0fa1227e1c28966911736747c680ae8b9f155c3bb87830b9e15ba43dc7690f9a15142fb86908f47190444f43118ee61d4c35285750622129a0cac19502d51a560688fa88c53021c041829f1015107e16b8200872f1454863417986ee3d52019c8fd02f200cc00f886f00ce0d4c1a48397166e222a1cbc90106920d54449852909ce01a4033806506764a8c1c2872b0b42166c7674179920205e44ad92ad072d05e631492b081831a54480403380ca018c0ae80c1017e14fc480801d002625dc099841f0a5235241cb894900ca38a40338e93046a0cac0bc817f1c96376c06380330f45107e00e801312ee04cc480801f10f64aac46e841ea5570e5c4ad88dd86a606bc46e4977818202fc29f848d0a2a142c05f801d200605aa20fcf3f2565007e20f801f119e0d4c437401f92ee007c437841f06aa0d24449866b104a0e1439585a11d9f019c031890f1032412413482df122d25de480841f255613b447e482580ce019419d401fa556007c314c5291201007e293886f083e18cc0328063003a004c1a488a106aa209400f815d035e3f8409985150a15007e033806506760e14955866b12a6107c33786290c6601a40318013003e139c824895905be098c92082010a2a175c34648b3890a131234ac529072d107e480841f256a4aac95980c1017e14fc4ad894900d2019c03292b71d2638a4767906d0c9a1a5434883310afa22cc3358976a56f107c95a92ab0a054ad6955839712024ab629488fca20f0e94134441fa55618cc48080c1017e14fc956868b25624acc284841f220d4ace294895aa5630e5c48e52ada55a2472957c5150d194ab628a87c29c1f0ca41938e0ea557199448e886f0cda0d24449504b8cda412a954d02f254f149c39552a58bba3d7a951c06700ca4a8631c863106814a7e179869ea10b421433b529d8ee61e1c60b85cf8b9e076c13682a0a537175c16d8610a533029415352978cd6412a4b3c2bb074d252625b8935129213a44b351e583aa09ea7ffcf4303fd05c61be81709ff33ffc7fc45078cae141a168c2af05a1132619584c89fd702847f549a18a4647924cec9a11339396e2898e5a94bb146452e50518a2a4142864c66721491ce63208f4c8863017439c442f88621a2c217420d864e4322002c05b000a08327a4c0491e914116321837120894a5632086a485b30b64062529383e60c5a948c37d21054a3e0a382fd06313e5e0718f96a51b13f486e528b86ee1a92395c72b12a910d604180890869050e0a184e11fb2137a92dd25124b54a2609e8340a2bf05048af863b20514a1e335821723414a161c48f92833b14640ce5283969e0d245db527b8c7218c419f5269827e0e52768c51924d131a63278ed08b1f163c31e419d98d2143c0ce81a1018939be335859a9cbf)))) (q (q (q (ReplayFast.packedGroup 6 0x37ae2d885e3219638fa6e6c4670bfd37162ea8ef8959f175c0fa8ace9b2b122c24792869adf175c16d861698ab0f5c85e4beba57a3f4a5dcc2f9024a0c6a5d8c14109ee287410b82191fa62ec424a83f109c12ec656f8a7a96b7158c1f8859495bf014c024815c94f700bc08b8ffe943b0be48fe49d78c7e37aa4bac5d9054d25ce17c8fd31e860e9c19e805320f91f26044845717d109fe3e48dcd1b6a09fc6e2494f8c6618ec19f4789a28e15743c4493f9b2a36643478d828ff7168c2aa897486df0bcc1c081e506de09bc3fd816f062524e6279901e92630e0c89f492d8706408a494c26f05ea0e3c1ba8368924b13ac89248e78c6a418a470c37b2529236e0178eef07aa4b4a46cc5d920bd232631c863106791116019801f08891f263e48e9b050e39723e4c28b050639621dfc7c9077e433465d48c189da13bc62448bb8dde0712457d2bf07d50fde03480c5004e0fda3f9c077143a1fca23dc47b0a3a11fa44dc3a51e6d223e2238e2e81ff03f407f858d8b1a164c31e458f8b16163a2bec2ff16b646221f4c4490afa0fa2218c43107cd222615d82649103030c05b847e90fb21cc43ac58904390a5e14b82e8853b117c14e41a38346051a266c4cd053921ce06d89d680b7033c02d46d784ae1b5c03b48698baa184242ec4af2006415242dc37906e62faa42bc5d705ae4bb2423cc4d0712303a268c4d117720e3c5f844d187160e245d844cb89a2132c31e45838aaa160a421cc5513f604345b04829a4a240a20a2c145103f19b426f41678a32059a3ffc37923d11fe62e2860e8d7f020420886be8fef3c1c00d92ba8fe7006c1fb406d818e01b23f7ca8109de2a1209bc1c1026d1f9667685b315511f8e0258076848b0ecc1ee40b386fa3d2a007c0b30862003c1f342398472394c1268d54847309041218d6e8467383c3f7422d856e0312115c22b045a08e4119822b045a08e46ab423f87164982116c22b047e09141168d5e846708cc6aa47e186fa0dc44ec47db8cb247223a3c37b06fa268a2dac02d07b915361ab88e88a930d4c4064181825e060220cc92d10d20dd441d41bd821a129a0c0c5232355034e3eb81810106021c2a4930d037a175c84b930f054a207c0ed80d30b6a0dc43ee87e281a7034c31f87c10ede0d5c414882321c220ba0dec18101a602ec05a87db0fba153420c88470fe606f220cc0b50fb6034c0c085490fba153420c82bb01761f843a381bc8fc3034c31f87bb0f3e3e5437c87f70fc202343f247e18fc61ffc1a6828f1f721f823fbc931118242641478eed03b63f4c44d47e581a618fc3cf86f9052a076c1488fd3069a22bc13788888fbb048456f44198fb6034c04480850fba1d1c3f984190fca1f8a3f9c089010a210c3f2c5130a1a0e2484847478c7e02ec044808511b622ec72d8513072a2384286850f0f82193c24284eb0a4e18cc31d8761098e3e4409a833f111d106698687dd0a920604069863f011202142d086a50f3e1e943e686f90e8e1b84289850d0a1e149c31d87f3011a1f947c890690712177446484190c291fce97088c08fcb0a4c53d81768fbb423c3edc181261a034c2d089731ea615343ed83a7070a18fc35287cd011202143278f910d26149c2ee86110d1614323edc18112e64c347e98015004a0b7c0fe454d8b6a1f8c1ba87da8a934c5c98643df86a621ca0c0c3df0a9206c40c082b6883f378420f8e468a930f7c01180150fae04ca1efc0d30c7e022404287d71e224c341ef854d15be1f743fb84930a22149c3f9854910f2470c43f45498112021424985110a4e3e8c34587d701a618fc2d087f90fca13bc42b8dcf0a921f34231915120d11fe63eb80d30c7e24fc494887d10b91fce3f987e50ff11f763ee83811f8d1f763ee838310751fde06987d71e220f7c986854d15be4c6443a88730fae1fdc42d88811271216e31f810d10b6429c49247f78fee220629487e490b7043481f8ae710b621f6807931290eb21fc49f894f12521fe442e8485021a3cf498947e58c7e3d322a6c0bb016a348498d43df9e22034c0448085037606c472d85130a1a153404280890a1e120c3eb83df0fba21e4440887d10ea21ac1e584eb25210f7e00a87d7004e0f7c1a988db11ce238446c87e5079613ac0868deea63706f456fc083010a2b7a98cd31909d613bc4a75319927213b449f530d81a6246c2d7890c9e234c5c04280890a2e14343eb8083004e0054788930ca62f145c68d82b6a62b119c2a5531386fe023408681768fe71f5c3f9808509d613bc3fb8e5b0ff14c4624284eb09494c3e0698d21212e20542d988e6a04309bc81050978106021c2eb9096a133230413789308b6b0df41c18377117616d44214fc786fe1f6a496c37306fe210a40fc0d3125a16cc40f4de18106021c7e3441f802a009420f81fe8e530dc439445b581a634846f085b492e7034c18193091a4216d684c88290b6a25ca84cd09901a54c361ee842e856f02f405d8089010a0ada73bc6411ced3c162ec8f04a6170e2484e53099bc20c0a983c6350c721652982c21704d1391e04180871c8d034e06989208497199c33f40d38b42034c33d42398472092c1228e50a607020c00a8087004a07fc14f46c182c2058c36050e98c6a43a2980c68102b2416e82d867a81a70224042863301a6144c28752ff82b20c626aecd5d0b96) (ReplayFast.packedGroup 6 0x88c2da815509e642bc7eb411d88621b5c02583b110fa094c03183dd107e02f405c80c300ee085477792bb257a047486e83990e8920fe1d883dd0b261e9c1fa848b09e63c5c87581290232074c01780870106034c14f827f107621941a4883e8863012c06d807704261e9c1d882171fce0c049148fd921b6404c7df425384a60442007c00f001610c2766c0bb072938b633684e1216218ec11e4b2f857e0b1c5974e278c82190c66a44139bba3b8c75f8df31daa032c15c84129c473bbc259423da3ae08f2447c07d111d37f63358da49bc74aec2584da585f20cfa623c63d0937126c24c802e81d7032401d80ea954b388c7138da51bfa378c0b28e2c882700ec2094a95952a311a220c4eb09de2a9221dc43d088210ec7664fc3959628fc1628a7c81c303841d282ea9f77199c7ae49ef9f760de41c089ee9f772d441be89b49a0b0ddc1b989c499e733cc61e447588ea184a679d2371975338e6718d0519e613a466f4ce799f214a46734f1b83e60c72080c49b020121f612d887c9d3f021c78d45cd833e3f92208c4110b992c062778b009bb3124c26f4ae387062b8a141ce9f1bb20a0c75545f99db617e475445338a2614cc28646c38076032414180eb81d605bc7dd42a980fe0aa43614fa781ca11fa01ccfc300723e9a993c51d08e2185c21980d7031540168078170892318ec247849123fe401289ac3cb226a427a992c6350c72165a0c5c433031610b288cd11913f54c8e82f859e9f5f0c047d753218bba45aa98fc4670c054c76245893909e649cc95d83b1095914e6045829e8223036c08841458a72051298dc083053d4c5e2d98c36910b07b40fa802e8e7f031c4424413882610ec39f461f87121eec7c98f950c3e48aa1c3c38706d54c4e8878b72a61f178c6e64a739de6413a524ca7306a62922681ccff22ee340a986c4710c2d02b683680aca5e714c48ab44dd89261374284512d9eca149c89652ed84b236367c0829e803f007c6c644dd8926415c07b84dc8eb71d6c1894e39986e38e45b5501782be405a4f0c6350c5e2782972ca1914492cc659889e986e60e044f44b438b5e2ffc1bb8a0296830e041bb8b4093c318ec8f249bb93c22d0c4dd52e18342143a5a1c9e106ee2d0a96fc38f1f354b361b986a4a59313fc65352bd89e60fd478e845b200d4aee08c8127005d454607191509113168c44450998b7a42628b5c65922d54ae620492f28e5b032496645838ca2160a34ac4410d29110e31b872c875f110c1d752ab887a3f0a948c5d921592d6e3348b5a8daf037436b44cd88b61332903c521240d435e12b90d6a4fb0b6c95c527389e64b7a930c66925550836114820ca4bb175c93950078a2a401a79bc17f1e6d369e03d8da69e93018c7a4419d89260672396c4990e5940061c0900081e3005c078522b86e249f28c4c2ff231138762ea8e1ca26f0ec41dd84b29faf0ec47eb815c9bf303546fc40ed830e03b2873c63321cd34de2aa85a5226d1f161e584ef0f8917962428d36857b0af42f28600a4230aec2318602a41315548f585a32156427a3c5c5290f153f6e2eb8fda87a315542b083d0a3eb14a41c78f92a3d3178c3fd51c98baa4aba8e1c21903b1404632190108f330e7c3cc51b3873e36728a8c4531f0544fe3318f3ea11b0e0c3e04f458cd64bf25d3cab506ae340a5aec1e5182d29462b7908d09f527065d389c114a20d5c5ae4d139e8a344c2f38d149e8b17842f18d1081fb03f40ca47f78cd213823f9c44f01be018c12b92bb0fee1fcc36b80150cd23d1479d894f09bd3bf65f592ac82cf14f40b34deb8706023477e48dd858237aa458c6410c863222444c5551e16237428247fba14617fa387c5e30ff508c611886168d57148425644bf897e13c2313c205111113c60ab8680897f46cc51b915115a213c456e82f1227e16842de85bb16122c0c58285550cbe22c438786ab0efa1f547a08aff0bc6141434884bf0c4d22c62788add236628dc2dd8b05160616f458485a122a22b448e1855505e244fc1a28aef0bc622dc18588b1064e4842458c65f066616041c28775074e1e5c45851c389e22b748d98a370b762c1432f8b030aaa16f458485a106520cac8dec5e31b3a23742c051b3a2a22b4496484f1a2a213c227dc2f306e60c4a278cf4f09ce2b448d984f109f62c04570837315fe14a489f8f4ca367040c57e90c91e822c044e88afea2a33d048a851ab8446098a8a8c12915fa2bfc2428103227e451c2738ae1248a268c1bb9010a28f48ac18b513f8c822c0a87cc2f50f4143362aa90cca1c3150c78550cfa4ee3f4a866c7cd0f9e1dcc3ba92e4a1973d0c7e981251f5942a646485969cb30e247cd423984723962853d1f5191d1a5e30087931de61a5a302c6050d19426616b8610a12f155432e8626a1230e0c1bb8aeca11f01a48de505f8da60fd281fc4170ad631ea814ca87219e2a02811c5bb21253ffe06a80a880a301447df405b80b610f4854418580a6013c0c24fc784de46ca07ac0f521f13e8e28d8129095e18ec247849123fe0c6a7acc2f91d8e482279ec5d7255d35fe6bf8fb09e6f0354788c04d0149069633482171eb2491c0a0863b09be138492e845b034a031277cca890b462a1a11cc23704713a6e61f8bcd068a2dca72cc239046a08a46ad4e2f805a09e2304c4290c11383e014801703f9)) (q (ReplayFast.packedGroup 6 0xb1e92b88cf0a96224c16385bd216d0b1e449854b0b42233c031865b122e24242a790f50fa21a9c30082bb058e20642dd90cd121d153e2f089128a97233c449838b0d0219ec33288fd09fe140447b90731201150e1178d568a6744fc2e144bb8bae40621e8c55f07a10eb62aa85a30ad90dbe3208fce8607461c56b8383137905e63b8877b1f2a1bf4385836e817f00848dc81bb09e600ca010c64920ba0c74010845506063d0c78d863b0c6a18e417e81db09ce13f427f84f3075a47fc7a492bd035e240448e8067097602fc2998e1302f114ce2a7867700ce14cc2a18fa10a95153e32986551141152e3d687b30ee61a9c2ba8dcd078a42f4477417992b2200432981788a8714cc2a18e370cee194c4a945438f5a1dcc60b890e8a67229442f89510cc249e225dc5a104d2166c16f83be875b115427984fd09ce008482e863b1e86481c0d783ad0a6612ec31f8543168616bc63d8c9f0f4a119c3b6854a8a874b941bb863f1796329464d84df8cc247d225dcf4308aa13fc78d81af004211f426f864108aa13cc27f8bcd193a198425d45339e86095a26fc45509fe32ba1d6c45509e613fc7a183ad17ba32bc22a84ff09e63d0c5e68c9d0c82008478d845509fe06bc23e84bb88aa13fc27e8021096747d4653447d86ea0ddc4d543ad88aa13cc7a192c71e3606bc22a84e700420eb47aa40df81be417431d8129063a1454259833980ae3f7a073c5290901037e094905d05fa0c0c06f831d03f200bc0738515226d06366898ec081cf04a418e80e705364aba073c64920ba18ec31a86391eba0c0c094831d1e36039c23e8f43031a087c17e80df03f200840db81af02222ce431d802f240e44f494d81db13c24b6c71183c503a60ce4547447d82523d0c78d864920ba18ec31a86391eba0c0c0738c0b08f90ce619c8a8688fb19240c689190bd5063631c86350c7606342cd40e78b92171448c81b701ce4312181c45520ba18d47ae86390c7604a47a18649004e4c2418192bd031a11f469085c90b35115609490388827095497143ad86ea0ddc4d143399e420ddc4c6834f13950a2e605891884af302c8b340218252417431d80210a2a12ca10acbf708ce3012010d05d0c6a3d7460381291e86008478d80eb94c20d3c5d6402197fe417431a8f5d180e04a418e8057117e41741e281db05fa037c075802115c206bc4ec83830cea3c82075c8bd005d0086094831d01be3d0c82e88bf00ae07f484781db00422eb45708655035e27641c190c71eaa30142d085a522ce30040db930701cf17a47c140df85f64172023c523096900fe20885fe802f00fc00b804701be0fcc2c9887d04a6053c0ad87f301ce009400a808301d5039e01f801707e6056c023814f04ae037c2c98063051616d4039821501cd0a2e7c1915e84af056c023814f0fe6037c2c8887d0a9e21a492740dd8b6649ba023c3f30b2221f4031861501ba095c03b801517de164443e86150dae056c0234273948e0d5c5a740479ef2457a00bc03f1e0e0fd405c80c308b621f400b85910c1e1a2c02341df83be2b52023cf1d0a19005e2c8887d0c2a095c03b801702d6185430781af129900fe14583f508b6011c12b806300e6085401f8083005e297413942cf8bee17f4757428b808e00fc12b83f30106018c804827384a63fb436385d903373e04150403f8b26011c039825310fa095c01f83f5042a01d4075416581fa4c4c2d780ff86922f2a07ecb6b01f70d245e240f9a33234348858d1481d7018c0a7815b01ce021c069829f04fe213a073c02f018a125c0cd84de807f011c10a825700e608942c880f910fa094c03180bd089e116c1f98f2301ce05540ad8f1701fa00fc07f864b0d0e150c153886104e6347c691830f01f500fe0ad8155029e116c22a844f087203ac01f40fd9dde378a075c15b1e2e11541f9853310c100fe217803f1c8a3c9c7538def1ba6398c18780ea807f00fc6eb8dcb1bba368c6ef8dd51b5217f4068805d030e0abc35f403f807e393471a903f1c9100fe07e803f1be640fc6f340fd80f638947548ed91db6399c2fc805d030e032414582ce807f05bc01e86bd0d9203f401f8e6481fb05bc01e86bd0e62105c0b283ad1dbe42fc735404790fa01142da833901ba435c17480772126005402381d302b609f403180fd03520b6207ec87d0b26164407c844f08aa116c1f99093029e0e940dd81af067e253c07e84b103122a94430805d08250ce62da804504a603e443e80630e8a0ce419a80db02aa056c0cc807706363c5c00a80c5089e115422d83f30976144c2a845438d12154225dc1d3107e37b470a8e5d1d5a3aac758830f0a8612ec5c7483f885e074c82888611cda3b2411d90288f4f19244308d2c8487090c81447458b6a018c06d815b00ee00543a283f317d2457a3a2c0f910fa056c78b81d302aa16d40a7894f0962164c19f85911e3a0fd422d925310c206c407e85108827104c76c45b590e6086a0e8c1d11481136627c8f1688631bf414741d383a648948688cac83a732ec86885b1151d04765808b0a81f736cc56840f98762012c031811d03a603e410b821900ee02d409e802e81f3012c1d8811d03a61e9c21883f50186051c07c80fb0b1910c636b811d03a6012c43e825300c60fcc41f41d380961e9c91484d909a605040e98222823b012c218811d2452) (ReplayFast.packedGroup 6 0x2c1c5848f0519012c1e1c789550f5a40d41ba864b1b6e31fc7828b06900305b44008dd69c4732b45e2838f1b6e32aa072cbff17f203940d8927481cb2eb432a8c0512aa214c3d68bf70ee6388c0da8c03222e03945704e23847e36dc6014e1590322d0c1bb8a089c2706ec5004def837649d26f6cbad06ee272a6f3c1b524c9378e8298cb89ba7374c43b4ddf8ef62f126ebcbbf17960a145de4aa5954a27f26eac34d1d31365640c8c4706e21d1211fc23f1b2a2eda6e9c34d0e89365611f838f17cd20fe6ca883f1675372e1a88b6a8b5b16b4654453986922dc216ec2dd0189037e7728f54804304a401080de86d30b4c0f983171fe23c6c177838502060da40bb826d0a7137061a78a87025200826d9c129203936a60948f4290d3315401747e18fc221a45f34da393da4a2c5f3457b8af63a6a69bcd37148d36561b9837f15c1355e176829e9a8f48440be4d3783ca28da2bdc57b250504b609688da9a472c140f28b6c9a3f057c1c34c4797fe0dc461b4befa36a2da25f4c3e1200d2c065808b7297bb32842768c968bfb17f45f3837b15c1206640c8c06977718dc6ca4bb18c6e18ec9914b0183ca2c2a56ac5b30b4a2a22552ca0b09d627fa53dc38122b1297606b80a88027004c7114a4180263a7a4d8c0131c5926be0098c468937004c24d423d802608f24bbc0131bc5037e00980de92eb004c98e449180261242442c0131109256600992ba92a7004c8a8495180263bf2118c0130461253600991529293004c7d1494380262ec249ac01314f51f2600987c881eb004c07a491d8026430a48bc0132415069600981a49227004c95a490f80263d62484c0131f09236e00988da9053004c414490180262eea116c01304590b6600982d891fb004c7cb48f780264ab2477c0131da10676009819c919f004c6e048c38026496245ec01324a122de00991fe8e0b004c38248a580263cea450c0131f8922760098f308e9b004c3a640c580260312017c013005d224e0098eee8af70d4c2bd40e592c6228c1e281db01c91d2e1bc874a90fb0de45b44877a20632ba3a3c74713da0e0c5774873987e0de45b9486fa46e30f2434c37106ee27b2432c3cb1a6d14367ee850c8ad3194c24282f50ad2487a142c5af05091afe35f8c2e90bf091c6b148598c42427a3e2c5d90f85187632582f920bd186e1e587c50c3618744d8856c90a745d44d7484f8c8e3712426cc171511212e0348bac8a97152c61b483f86ea0dcc568482586e64442410c1571e3510c621888a290332ffc2d78c0490032b7478289ca8feb0d4c5b247f38bb2028415245cf8d4e173c30047f1870a491a3f3c21714391dee5e585af17991d1661e85af187d1cc61a98b6c81cb05f47f5859b01ca4452218c4310ef51b5e0ed927c8d930d245b246c7a39e321a35fc35316c51a1e0f982d3063a055413545fd86ea0dc457745939922486c657454b86a62daa222d2cb19210f3e2799038858f004c90e411ba13e42ac89240c1879630c2034c3491675019e1ea86aa80cb004c095811a80c708649104033806630fc5db834902422d3a019c033024215ea019c30506a63a6a00fc5a3116d004e0098f4111fa17f40608012803b0eac1e740138d9220642fe801f123a018c2d0801304be019c3438065003a00ca032c5fd003e139c4bb86c6803b25543d6863f003a01943f840678026018c12f82c705a617f400f891d0b421a1c48084ef12aa1eb43a987af00ce040c019c31d0065019e31f8ae710b242343fa4065a516230a00fc5fd003e240448e80630b42004c36482c700ce2084169825f10a6019443b854b0b262132032c01f00d20194343904b062e1fc444e863b0c6a0e0c32a917f09c1019e48e80630b42240427786870c9e19dc3d6863f0fce4a2c45e4063923a019c222868708aa17f4480854b00c5111622280678d0e139c031c0130d920b1c033806310321f9c16f82d304ce245c42581db0706431c484454f890a0ddc80844458bfa11122a5c4ef11ed02fe8c18574802717f42a580130d92206405f82c68a97004c00f8013003b04a401940138d92247435f8103002617f4480854f00ce018c40c88f711fa09a4329854b15cd004e2fe891d0d7e1b2403380631202004c40c88f704d2098c82584ef0b42076c48488930caa47dc4894013858e007400981af02651afe48e86c900ce019403185fd120205742738503103209a42d085931126195424085270d7e0c641a4886e8b27019c032833b254e164a364c91d058e06ec39886c9096e25242818653096e2404033806300660d3c8dc81030dae2b9c3ac87b50cee093411b8d6a8daf22744129297070a1b5a364c731058e019c3a285030a9e0d3c36488a1048e08d441283a51cf91d161a7889306aa019c50e886e8e631cc42fe801f00660d3c0948f431141007e279801f20711cc62fe84b700660d3c0948f4311251b5e29489d30e5616b44a146c980c6019c6b580651a8e0b1c117832b1afa22841d288248d8f252449a46bf80d2019478446898cb22042343c1af058d17f60dd82c68bef169c85945c18a2a40c22dac43d07cd08ae2e0822a8b3702844ba400f8986003a00fc129003d15a62b490828b2701a4033806521ce40b22c8c12f245e4b4a2a8c643224d0b1e92b82c68a9f23f427588f6858f0b1c467891d069a224a2a5c5a10d51))) (q (q (ReplayFast.packedGroup 6 0x3ac6538c3f195e19046038bcd06e20e3c32d91f50f763e4c64e8f950a4e146468f905681d715ec01980dd180e32bc3208bcd05ea0e3c28984bb01cb2c2c0eb8cb881bb00cc31f80e501fa03741a4834f096603ac59d8b6b1366291c41280df0e762d9431f856916ce0e3c31f926f1c9612442d085dd0d16409a075c4b301ba0d3c07e80e50066008409c80eb08f2112c12b87ee88970ddc12b8a810896059453f447984ae2632075c25701d504e601980fd01ba0d3c12b8a8681bb03f40728033178a2eb425980dd00422cd4179848d1e7a145456e917d0aae2f2206ec9cb1bda2eb45df926501ba2cd4086863f24de1f048238f330ad613ea06ecded175a04e41c2916701ba296a09ccbc30c7e04e43458517177a186c2d085b31576296c8a181b708f2409a09cd01909762f242ea813915b912ce0dd80fc82732ef40eb862522f103f6072863f047e1f842bd887701fa04e41a68be701be2f9c3f0863f186248f42b48c33089630bc28b84918c7e1eec7c88f952259112e31f83cb22f21e7c8238777020640dc455413981fa21dc2bd80e50fc208fc1c9863f175a272c5db8bc306ae296c09c81291e360f3c56e8ee523a62f0209ccbc30c9e18fc5df926520e647c45e0852708960f645de813907963ad2225c4930a2e415c284815f07fe112c80281031e35112e5e4855720422b7209ccbbf0c7e2ef430d83cb22f216843cf8729208a1ddc15d88ab02b64b9a07ec8770af603943f080fd069a0d3c5f388d314e20da409c84e715c2375209cc63f0272422a07ec57b112e2edc1ab8a5b01fa0da627e894881fb03945d688770af61f8411f839300662efc07e84eb17ed03f65df863f0a2612ec56e80fd0f821d541b483d9177a0f2c4928eb509ee2f021b4c5d508e2450a199c5d526190ac62988dd882cb17548564163a2ca27f209cc15f0c7e30c42b48e5b186503960d780e481fb0dd494a40e58af6418c177823f0c7e03941a6834f17ce29c497b8aef03ae30ea072c57b20c60bbc11f863f175a2edc1ab8a5b25ee2b740eb8bc880d317542ce403381ca01a46578bcd180e19040198a0b06ee037e07b87ba806706bc07e81d301ca01a460380df195e19045e6865b124215ec01984910e0e4a342598c9c81fb06bc07e40f7871e3bcc7ca8f470a4e03dc1b540fd8af603940978069180e037c6578591063a0f1484d40f782be0e5a06fc37106e630fc0108b7280d303dc0b280df01ee01a431f80e50272212c07e8655071e0d242468515037649bc7c984e717de149c25790511afe0ecc26e40fd81fa18fc93787c109ce1dbc82883c512c62f2206fc0f702ca039407b80690272212c06f838f06921c1c0dd8b6716d22fbc0b140df8c9e06d438380de82c714a439541398af603de072802102c6374c072802101ca04e40b1865501ee19dc3d6863f069a368a0b1c06901ca2f143bd926f0273139c22a40f781ca03dc09c8163069a00843a2416382720394097806906d246ba09cc0e500d203dc3bd926f025e148c273901f03623b9207bcbc51b8221da034c06901ee20945728b3a81ef01a43f0802101c901a609c80e501ee01a41b98b6b16e24c4c0b184e7024640e20b1c38f066501a607b8069027103de0728139025e058c158837101ee0da6273903881ef03dc0108c3c81ef04bc2d780f68563039409c8163025e206415884e701ef25543d68773091a4b4c1e280f6856306040978523095e124407541639b82311a09cc0e5175a0dc41b98bb700422cd207bd0370ae9039607280f71976301c5b98373179a22c40b140f781ca112c1b480e501fa14bc34380e506d203f42978539116203941b480f7056203f4297813924dd14be327877b21822f0c0dd857a88971b245df42b181ca14bc22582b10d0f0d2498942b181ca0da4297926f06920ac42bd452f889603941b4877b24de379c2bd444b81ca03f21b4c0e5220a03dc412837316d62dc459a9313071e0ac4199cdb716dd0ac60da873a81ef212c072c8b101ca03dc65d8bcd180e058e1c7865b02c31eec7798de281ef03943438161077e20648f6864f02c616bc158906f09ce13ac64d86691cb614c407b8dd8856305848f6868701ca2064327816314ae16bc6ef81d311620d34400856919360e3c3dd86851f263e5437185271eca057c82b92f90a2e0ffc1b490a7190224c458441639bbe0e3c6568a070f9a414c07c41618d0e0394458926f160e05845df89fd191e392c2f08c8c82c31a1c072926f160e139c45884eb17ee04e48378ae1193504e6356838f05ea13ac277864f1eca4b5c0af8d951576392c0b081631f261c3422585e3069e14bc3b286d10dde04e415883329b2b2a9472d8a0097ef139c9328bc115c3144c5704b0789ce2fe493a84eb0a262fec570ce5b0a623f8c26e80f70772138a503cabb19111a1e3438ddf069a06bc400c74510ed1a1e0d78687100206c41a6923c900306c49324687a4de03960728687180e0ddc505468781ca38540728ded0fc21a1c1bb89fd141220042778e1290030e3c6db8a068d0f1f845ff8bf9180a27646f7828507062fdc9488ae08b9f17842e740e581ca301c1b881af187d039607285a103a620646ca83750d0e48cc58140e581ca0dc440081af160d047608e8afc960f06c491e48019c4620045df8c8f071e36dc64648018c9e0dd432588531002) (ReplayFast.packedGroup 6 0x448c7a684632286325c293830281c706ec07144518c9e4272098c94f0d45038e071818f002e168409882df035e06a422886d70c2e117c22c868b0a1911460d480d308a61b42181c68b12ad038e1818391031e168412182df0c2a409c071890901a6229434581af1fba3eca21bc39708ae03ca0b3c49302cd0c0e0c783a705be090e00b813195aa16b45434017826206ec00b813101a6158c09881af026210dc0c785a12536005c121839108a2166495f8fd30cd6165431b8385060606dc1d2890909a61422181c52706051146069844f0ac1090e0c78131002e034c121878508e6116a121c437031e04c42d0929b0cd61a1c0fd8535002e19bc228846d089e13741ec85950c6e490472f82431cad158607180c486070c0c7c84535802e04c40c785350ac1158e0d488fc8ac31e1423981a90ca914d6098818f035e19242d0866b002e034c06185e908a211b422785950afa158c4ac86ac802f063c09885a1002e0e443864303860616cc171c62506fe0dcc5194017826206ec098818f0d8e0e9c17180d3002e116e0d480c4802f04c42d0818f1ade10dc335868703f606bc33780d30bd2183c2c585d51ffe13741ec8671002e165493d81490ac1005e22d83ef002e14d22b0d27b027a053c2b046718cd60544281927b0ce11b1e09881a90b42063c09886c70e1b1b5c2f483a50c291b5e06986d1836e0312363c131031e19ac06985a1074e22742f4858b04321b1c0a48959067e0fbc98346c781a604c40c785a1074e22742f4860f0d161b1c81c46c9a326328a363c66b02a20cfc983913725791ab62e092c5072d1a1e17c8fd3257e0cf2079c48d0a2a4b84079850e8ce317a41f985948cab034c062462b892614f488e462594860dd4518461d816e476a2cec37d13bd163e324848d0c79162e33590a88af740cc3e6449982a20d02221ca9709da2a6219bc371167d04fe09f833a84e718ec19b84e48263110c13982f90262192c0c7866b0bd218742bd858f0432034c24c89508af7034c2d08e6f0aca15ea098c27305f2192c33585a1026208642c585630da616522c5c0d312a104c617c864b0cd6034c2d085990b2e1b4c2b28950823f04c408f457b8ac625422bcc5210af212bc25683d512b115e6290848f112625641eb84b4885b159431b856312b212ba028c42d00a210ca2b5cc9509d632222b4ca8309d62a022b0c0591239110e139864b05f2110c8fe858b1c21110e2d08b5b04e6034c221821912a1110e50e8273886e110c1a982728abf17548aa45359cae24fc83f8e5e8a634b6425744dd8cde27c42d987ee88874c5c53841ab83560312118c0d30b4208c221bc18f088610da118c5d508e208c48ab44d38d161842262c63709a639ba221c217248e13747b84437831e137429882170b42144c22184370b32157c78e845b0a1110de2f484c50b42085c06985130886158429a84371141158637b850a8abf085c33593250b2e1664315905e89bb168416f93051a0e012410b866b01a605a40d4807509b914c6298818f098a0c041c28b6716d214a42768f568a630c140c784c5070a0d4c61a8c330a5244147c8412d824604b20e5c48d03951376062891d2561131610b866b01a6168419e92fd06764c9422e813f018a10de4a6807526090c0610b866b086d063e33783bf0cde074c0c78301042e034c2d091fd248e4c94874839107e63fa4062418f8cde074c180818f0b5e085c3378a1d19e50c0633783bf0cde0c040e9443785f20cf4101c20306810c0626284dd02da085c33585a102d20c0421b44dd89ba13140c7866f036a295a26ec18f0cde14c47a984dd262514c650c818e89bb48d40c744c58a62063c2d7864f194a19bc0e98217193618fc2d084c5191e157c9728da926260e0426e88188abf19bc7a981af19e51376294866b25163e4c3e683850ad645aa262c4850a5213b433584c50c7223241a08385026a4802262c64f0cd639bc2cb83e30bba13143b19068856319b427b81410561047e08f802e886f144c22192e086033c747fb8598831f14c40c781bb09b9063e33781d3042e1684221866f01a638e4335821702d2192c24a890e82d30c04944410182d20402008c4850ca215e42b0855f086e1314008818f1e4a3dba26ec4dd1ea615a22b5c5dd215115a62a581af09b9072e3249095039514e66d58b9089bb19bc0e98a030a62085c65686710cde18fc64f8cab1686206426e86a5192a1f343f890528a6319bc1df44dd8ce219d431f84dc8a5f14a48f844dd8a524a2c43d44b3890a04343ad84a4892b07dc5dc449185f23d0c3a6831688f311e45db834f14e111e61a6835714b5112e3a589ed07022d3a222c7ff236110761be8aba870f0d2493242f5892a245a09cca0507062c1207ec6c718e903de502838116d9037e2f08dcc806703746578bcd180e190407e8a0b06ee037c06e80fd141600cc5e680eb180e0ddc17a8caf0c82324407b8b73088a04e4019828b01d507368ee8cb881ef03dc1bb86412522486c72587bb0bba3e5494d92d70b4209b436b8f2082732c040e640fd835e03aa07bccb9128e2c2a075c0dd179a32bc0198c3f01d6329c07e857b180e282c1a58a8f06e219041c7865b1c961ca48fa87bb1f26177415d8c9d1f2a149c07b8493070e3bb4648815f04da142c42b868b0a2e2c2c309921b1906118c20e40fd81ba)) (q (ReplayFast.packedGroup 6 0x3d0c0cf82fd26121bfc4ef88b707f61b0c39683a90076105c6c48d8b07d2358a01dc03b01961c7439287150d7602440b78d530d2a353a02ac39b21e217ac112830506c61c4c38e87170d9e1c9438189e700aa06dc41080a307ba0ecc1ec840f21e248a433c85a1044a0e6c325825f04aa06a40ab815104ea0ed47f28f430ff6277c21d80cb0e5a11ac86c89c702de354a02ac05500ae0c72396cd3b0e5a34f2361cd7b1aa235d43618d3e93ef09844fad14702b20c72440c88104be279e0ab831c910322041d381571e860e624efcd311a6a3ddc69947fb9b26363c2e58d7485a336446be82d11b3117ee2f087fa823f0f5408f42cf859e3b8c75685fb1db1277631c83c293b32f1c2d18bc49393303c1378b10884f09bc58b4425884e10943e149c7939627fc4fe89d91162280c32d84850aae43e439549b380423d040dd89a9993232342748ca2934f326464689d3194526962d185552269268e8378c8e931731e46e38c76930715742f39177097215fa4b7c7730f0e258c8ea9226872f12341cb83b30a1d257643d88bc92032b3448e890092af19443298c5a92a7339472c8c22929b194c4a6446d88da29124a8c8190ced25362768f54914b0e7c3004763914a1d8a40cc7af103125262b68621094d2166081892886232164188494389d6214a49fc08701060a9233acfe50ce924461e28910927713cc24586aa926b13dc97942078aba179c103493196ce13ac5b2492d8cde2a920b8c547202e05c2363c6c7170613b45c24929878a1702489c96f008d24460ed88ae921f31048ba8c48823f047c18c4397891a49ac1cb44bb8a2612ea47ec5730b35236665e8467199109762f0825c918305f446788d891673fcc09783390b2122be6a3859a914b0df41b889c6823f18ec08f489d8c8a4a7a139c63504e5186e277861a8fe30b6c3f840638aca018a44bc5d7213121ee28b92b890ef18fc713485d891e481a188c64506211b0603e86c090af191448846698cd2250a425c93503fd206632087c0900319b448947898bce1e223ffc64b121d1fce32090968fe3097c45747ef891a217236ac0cd0da91efe322916886b708a41ad47858fe638cc7f5477b81ba19ac17c82171e8605241a042a9855213bc2768a0c8ecb1d941bb8ae28ecb27741ba89a48ebf1d7c1c1837513cd1d7e575837713511676871859d0ebd1d8e5d5837713911d7e8718bec8eb731946288ae718b910de3198bb0881b4a4c0f982d313c23eda079c27b0fe5030e079840d0186415421b409d813a01623a6d1dd22511c363868bd88e9711fc2174745825248bc946411f85f6047c62a88c28e633a843df8e948e5717843ca87cd1d261802014c8c3005117e68d6837f06f228d2167c2cf0bf1116e22d8af715b11ca63948bf316bd1ca61b8837916950b1e1f188b2805323dc01482c68e1b336c58a892918251b5e0fb90648da3043498846c789de13ac5c746a3a0f20e041bc89f68137026c5674595803207b494c42438bae090c93e44d38b2a134a2d9cc0f17aa334458890b91899041e08385b313e9165e2cb898b06f6260a34ec69d0d3f0e041bf89828d3b26141c18a308d0f0b7c135893b04d1067e2e6819f0ceb415418c4065825607dc0f7806482570c5c18e812b1185158e2b18b4506ea2b5a032c8c300ca0c62338c243054119565848383141118ae07990388c4b17647ad460f89e6122c290806712b224e22d9c38315e916b61a48a5a8b3329ec4d1837f1365165e1c1837d146912ce1c084b28b2b0dc41bd8ae88b170e0c891457d928e30922b1c37306fe2ba22b0c91d0b2d13761aa8b6a892b004406ec66f01b911ce1d381a911390b5616a807504d511b61b98a5e8287125c0a1444389361422220c893063510760a590e6878f110422143699fd2469218dc95925190bde28d845f12b904fe1c8813e8587230462b84eb18950aa650b8a0e828719b40a14243a27a0a8a118c04b02b9063e088815c81c7034c2d080b3a53635bc4a98918802f11cc23680c48023005c00880b30486038c06983690a95005e00b80e3048602cc00885a501a60da4085c7311871041e1bd837d134d00461188563046213746448495192a13ac24289071216005c32780e3186e02cc121818f063e19bc31f85a114060df471c82f9201a2c0c2b08c7b083a404484187bb0ebe1f34081810b020e0f1c18d801117fe076c34f8ee105ee24b46f5852d0a561a7416182a8892b08c424a85639ea6158a24ac0e3046230dc059824301a6158c50182f90c960df40a084952056287427b838504263e4478c823c8ac7038c2a544dd802e32a4118c18f0166090c07180170b42169461c8231192e13741a9856289bb322c2758485140a0df41a9917916da31f480685608463005c2d2823109ba158e7a98b6c8463005c2d28c8b031e02cc121863f140a13745b6900d160a13dc1188c7d079624c41ff8fe28ac3157c2ea911f264d137600b80e30b4a0d4c61c44d395ea0dd45f8445b86f22b62229c3811b5d02ce0598c9f0cea134c22d84530ca202cc64a852909ba2ffa29ac515056913761c491f089a702cc0718c3688b702cc0718017186e0d4c5b5902b0dee0e543de92f90ea218aa229c0b3002e32a2181c353172502ce00b85a5194230042d2801701c630e41b88389031e18fc33a835316da3d4c50280b32516) (ReplayFast.packedGroup 6 0x269c32791f71ebe179c654400f80623f4c00780328063003c0dd8503035200c4024cf43012500c600780310376140c4308003074e0e140db864b0206014c03681c7043a09ec2c381fd1ff6175c1518609048500c6007803100773d0c0dd85030352024a018c14900060b6c3f8800f0b4206ec1d2815710c20cec0278bcd15ba272c5e18bc107062532007c3b50376003c4d98031000616dc01d804880631d7c64c88b12246328a007c0030062003c1d384e703523d3c1cc400f89ce3cfc31a831900a6040c7a78f6303b616dc0dd85a105760b6c303860d05320e940fe816f039205247808473005a3f841fc8055001e0c9c1958425046a3512007c43900ae382422b81890466003c06780ca801f003c1948d9f1bee25047028e07018e0ae4030400f9cea3a34159800e80af4b0419489410b9637fa018c1db000606ec0188f4f1e7e3d8c31a8319020601240a48057074e0e14036c42500da08bc11a8d7c80db35ac1238e7c80af168415d83a500aa013e027832b064e386a027cc1b1d0d01267a7828a8063000c2db8679007601b460c80030b6e00ec0ab8fdf00360fe40278031067209d433c806d1e023d8c70781db0376168415d860b0c0e18347bc901908e605440ca804900aa42b404b805708ae382496083291b3e37dc4a08dff0806382a02bc43908c20ffc02b409786560c9c70b8d45046a40a202bc05722962f6c3c4405784660624451832d0ee21d9c7f782b301961a3c007cdb91c063a0c063800e80ab2b745e284311759012645885170092321c6428765224501260248485192a47ec63b4049894a1d5c3bb86f911462ffc1478b028077000c16d8d2103e207e42eb81b702ae23dc18c863b0c72278497a824308560a8c21484211ff62d641e140038006346401d800300aa015c0248cb880af000c02b82611a31015e0018d190222000a02ac43b13ee4c02001c1bb00aa000c01d89a900ae025c7e98317063a099c17d810304461dec5168cf119ba153c6154097807626a402b85030006015407c803300e307cc112839b060a0c7c7a183590e321ad438f829680af01c402ac0551fa60c740ab914700650156235803b1972025c001822507360c1401d846b06c61c5c381825f037626a402b913f0bd6015416840978006097c0dd82550a060e9c0d483e90731024e947815c8007024c01d8305030e000c7e98317063a0bec2e480f9012d070e8948cb88007024c0c3803b01f2172400141878a661a020b7d20307b9024e049866f0376140a049c03b1972326464685011946139c4e88c030cb214bc081838f1e862f22036cf4305f24afc0a68340807700ec03680931a32012624a866f07360c140248f0f04a606ec43085031d2a3ab4117811103e6061c98480290056070c75f832702dd070e74a827503461cc41958e2a830f094c1cd8305063e05be13a8730826f0984088406d807601b4058cfd301b9025e1cd81bb02ae3f840a488611c9a38ac6cb8e6d030e090404b8ead0386132475081cf1d29025e1d2821b1d7e04dc74a409388d600ea036c03b092a19bc1cd830508d606a40db81bb10c2140c00182250ef607dc0f781f301460a5c35a871906b20c7c98480290056051c715832b04463a52001c1bb0a0621846cb81a907360c140368ead048e000c7078093028e2b7c7158fad039205ba049c39b060a0c7c5f592bf03921cc2001cead019a091c1cd830504fa07c4001821b1d2a0aac16587030d661c5c7e083591be60cac0a48e2a800b033415582cb0e061acc377800480070334123839b060a0c7c7a1835902921c5c38d8e2b0e06000c05882ca80db06ec0db829905d221842818ddd1b2e09f404983d9081e01b2049c8611bba365c2788ec90d621aec04980971db2103c23b446b8cde16fc3bd85c886cf38ac0b7ce9506561cc201dc4cd037605bc01d81f310ee11aa14bcd970e7e37720b7c16f0076074c0d481b7022206ec43085031b2e162c0e983a5052e19d41b38c068d1332ec6488cb5195e2694641458b9d5a091c54744f190c2140c6ee8fcb1b2d113e2278fa682df05bc266cfd3007600ca0b7c03b02de07cc43b81bb08d72184226cc9d14162c2c2c58ca682df172401dc03b087605bc038443b822227d21f5c247048208d4728416f82de0ed618e8157228d05be1da86631e7e05bc0d4815706323d0c33a863b0c720fac21d8fab1fee144221dc6630b3e3c742668510881b23ec48289d311fd0cb640e88a282df0ed43318f3f03b6168401d864b074e055c1c283191e8618ec31c89e11ec61bfc2f790c51e3a05bc2068a8d15061a24543416f82de10ec52d8a8d150e0cb4408443b845e35e46c085cb1ae510ae1ec8e8108564b6a1dac03b0b85032e69a8d6901960ed2212d2671505103612382351ce6252c73d43e99e9e0be43338498876b35046a58d65111e35b20b7cd5d1acd033e6b882b91ac102461118268807700ec038c67b0c6a13c418c403b93ee00ec02bd0f125a206ec36b888108ee402c79f80bd089a18cc3188029084a0f0a01dc03b00ab08941cd83050dae06dc1b187190d6a3f2c0378071006e0154052840d014501560678dc904be36c201dc03b228e097c7a78c188077015487885eb044a0e6c182836313ce1c5c38187130d9e1cdc36b81b71042028c878822507360c1412f8255074e055c0a882750632))))) (q (q (q (ReplayFast.packedGroup 6 0x8497b80690782072412f8021076616441ff802d00060e4c13c828301560e4c2fe803b005200dc73b8c7f1d71097e2dd8ef480d301a40e4845d21e23d041fd422381120ee403240698042088c034825e84eb1e7c82390830eee22aa12fc1c921e217aa111c0210392088c12bc8e72291088e0e4822300421b5c831863b0c720bec17e89a107b20f0c79185ee844700840e4812120b6072401090630c6a452422c85bb0be102ae32080aa80b70df44d54037995232b45e29213186d00a64588c8b191e30c49098bbe8043008494981c90dae00a417d81f3044608ca014c02103e607248a38003004207cc7678f1b02064a4c31a81c92292088c36b90f1047e0bf417d863b0726089427384f902b2053402d8037081a0ea4014405b89f23c741fd80b91e224b8413d868b054900de2f5847700761f847308d871d7a3aec70f803701fa016c2609010844714048a3418da5de0a82067c5bf077e0632010c021019e07242808abe826f1f048868256819f00843a28003019e04dc28091470d02076c13a85a10e8e0e4c11184d101561d1c3cf8783195232ac5ff8b031f8e32b2111c23f0273477409c4137800603743a38877026d086e6138d0f18d646fc68441d5a3ba3c8463f8c8c826f344c5da87bb1de6413c12f40f98d7203e2067c0cf233e0722067c0030042140407540ab8c8634944e48cd08043008405581ef03ee08ca055c021063a0c5c08b812505f605ba010c1c90436000c3a383930156076c8a7827504462afc8cf84770bd608fc140802103aa033c34287230b6604dc233803b1d790a062f583d90c821e7c3c1803b0272374475c922723ba105485385a318f9088e0e4821b00061d1c27c82232292193414088b1192a327c5e291f517fd0a0632081c90446452431a83190206198c27c84e70156076c10d80030e8e1e943b6823f134e262c8fd8fbd1915088e0e484f909ce02ac13a81db0436000c3a3839308ee08fc14c85eb0446008406781d50f763bcc61b8d9d12a5088e2f58747047e11dc1ec83930c821e943cf803b02721db43c18ebd1d72155c208898a83ab190c46c8d2a8157072400183930c960c7418b81250c7618d405581d52292088c8cf823f0bd600ec25f8e611d3a0a1c6e8422383920c5c31a914900060bec177831d0206086c3a384e709f2056414c823f044616844d3803b097e0a0445881d717fd0a0632087c10d0a1d543918281052d088e1118266853343c40e442978e1a429c2544283800608fa12fc0dd1a2631bc87a8be484af33746608e4319e109462d7861a846705bc43d802311ed086e09483190c6a3d740e4c00301d5067e1c1837b13f5067632081d6832b15540c4c6411f1102de05b82ea830f228c0578d10830334548ee8d0e82df21ec28b82b7005d059e32b91e882cb46ec285405582ce01540ce411f880a0f0a007d1e5053d000e007811f1ea6000a09cccab1962222c65b413798122f3c65f8947161903c68f98c86819f2f7c60f8cf70d062c72010cb2317c6334c2be8d0a800706ec0018f41004102ce01383dd01e1008600180331fa62fac067900d03e200846908031026e1712010c0331fa6033c0f880b30bb24034001866d05f22fac32580211f7e03c409b927681e3020c0789086826f0be432591f91095033e001803317d63f4c059813702ca033c01980030cda0be45f58f431fa602cc32581ef00423efc815819f0272020c04480b5017a1d2a09cc23d01ea44cc6fd40f1811202d405e847b085d033e01980030cda2fac7e980cf01e204de7d68a1c81e30be42dc82170271033e01982f917d63f4c001864b026e3eb40fe85c922c613148c440c788fa42444f540b380063d04001811f1fa602cc06382f9000619b432586d317d63f4c80681ef026e3f9c7ec8023092e03c4067881e8167047c7e980030166031e93b8003023e0be45f58f431fa6192c8fc8021143a045c0e3802f01a6248445f87eb120a23ec1bb917a8167047c7a1810300062fac7e980c708ee192c80681ef229e04dc2df83bf004240ac50e8141070a09e412880b309ce04744d88283123623cc233890481670efc34480b30ca23d5482486548273441c19e41378fce000a02bcbcb00ae2ef208fc0331e82000a067c64b09960ef447b40cb89ca053426d40c780063d0400180c705b600cc33683a512e5031e001864b036e00cc7e98f4317d60be450e814102ae032c06380bd1c8e4afc10b82552499032e3e3924f09c5031e3368341038e26c407a8f510da616347ea40b3827249ba04bce3d05ea00ba049c181025e047a048c529150901c665d8c8308ce329a036c5230a4a0f62001c1af0042000a030c5c50061015e2338bc280ab102c062403b9caa36f2001c003001f34647878155074e3d0c6054003801e000c7e983170c6a19ec01940038006003c01d831500aa4a4c0dd82df03de055c340887710c2015c0488071092a113202bc2df260a095a01dc3190c6a19ec01d4055801e000c029815702921a040188055074e41f419d803280ab000c00781570d0206ec0a4805302060c140188275074a21841cd8fad16720d9c24a804995722a8c4e88aae80633484059400f801e04dc68c400f8006003c0dd82df0b7216f428181a9009200c47e9831705f646aa018c00f03e6076c00185bd10ee459c1c281bb10c216e42d08103089a) (q (ReplayFast.packedGroup 6 0x1e7c3d283490eb21344353877703760e1c06c84cb037a139c33789a310c2499407e88fb028206a48d181b71916031477b83f30fed06f627783cb213e280431081bc89a331d42778c7881b3132c0dd838724de0dcc1c08a0112aa276c3da876d0f5a036498a8a1489970e1c010910f09950e1e24a84d1070e11340dd866f070e27c426943878376125426884d5070e058e1c08162870f06ec337886109ce12541c384c5028249d426d925d1fda3cdc0ae44db8cde18fc08e86850f3e079438587771e42305c96784fa870f06ec337838689ab06ec24a84d109a60dcc1c08a011006186c4ed44d3892a49ba268c02116d6132e0dd80210cde1cec1ccc39912a911ae01080110c9e132a1ccc63f0f5a11ac1cc44cd80422cc2265c63f0cee1eb41cc917508b9132640c895489733c2c25c8504814b239405244c585be16e468344c1889a1ec225fc1e5011a36d2259c2f309650e5e2cc926e80ab009c02a41438a2a0e5a015c02b028512be0109276877b15941de4067891e019a209c4130b91126e1b8861e892f169442b424385b6090a244c6470f4d11f65248a9488f7095497644758cb21e2a239c6570f1111ae31f87ad08ba186c4dd88188887110c5bf445d936a4a2c59e445987020dcc4c444578b9209fa228c3c5002503663b980d8889b0e041b989e284574204115403f8ee62dbc4b185570f0e00fc5b84443973a186c5c5403f8bc200fa21dcb7d07962e22188c2c1263d03661e583108153297406c80a91de2185221cd2730b1247f2215cbf909d62fea05cc0b91fd22ec2214c8cf0885109e2258f54884b3b9c1a98bee831b06341ab8548831b21ac1aa8814809b01340c64421891613cc4bb44158a360ad2208cda116dd10364fc89c28607194c328830312ad102e33792488807050427b815c88030b0c1ab83c687f7491c388821c87d337d41878e708767123428a83b287c3464c55a43c3891a1454196858e878349cc890862a877b0bfc8e14097812e00bc31d83f109c90ee629f8ecb08be184a025c14102ba4b74025924a876b18fc22843b38fde0592149cb8b170647445c2429185220a4a1d8c7b50eda13bc98a43a9968226e21ccc9b725162cfa1b5c82516750d9e8db8b6886732dbc1c0919516dd0cb67f28164832f3a641a98930828f05740cb814681b7036c3f1418d84f60632148c23b052107be0f78fc28603008486742fb868205347a142e189361ffa144c087010602d46ab427989e640920f7cb2f18e62cbc0f742578a06171c756425186962f32119cc21182a13a460e4185830a44c210dca6d14ca29ac534825114c5085601088b2811f365c0478ddc83ef26544c989910c36263a0f7c2c115f1061e0f0818883032a7c55e8a9315862194555413989123cba036c3cb099d0086036800306020082075d16324d241ea051c21513f60ddc5fa406d80da008413c909301460bec03640d794461784512406d86720b8406b8021201a0a2412b81ef03ee08cc2ea806c81af000c010900d0e8e04e42f58d1304ee035c196825703b61f043dd876f1de6086c1df818081af008480682f901d609dc09c8d130bd6000c3a383bf0b7e3a8c20080290aa6035a075c25703b604e468985eb000600848068747077e16fc6978d1301d61f043b7836718d24c2a0c0c18703010d9e6148c27015e30b2144c28906733d4c010428980420ce433382790512095a19cc1390042403400182e10b2621dc12b81db0e8e0adc657432d8c8602ac69343159cb233c217ec641056d0a2614482fb8cce0be41a0814d1e9d0bd632087b885c304a413c42d18f4a1e7c3ac8777041618842aa84a719b100a60148d0c857333b466c84e919fd0ade78f82b384161ae42aa8d1081d731cc63580eb18dd0a0659691e1164908561be837113d504e610a900d0041035e7dc8188814709547e9406d8a3a028c03682e10271028e05180d7027108560108da9004208540018f71205508560108f5300060084008825703b61d1c1408214854b0d040a58266853f3b34464429982a20cea14bc6f70f7a142a143c88b12ce141a141cc8f09d6326a140c74d0ad509e67a1802084bf3c3413142579fa60082122c5550b01088e952859e842b000c3a3802103e7004493741c988c625ba0cfc3e10c5504e67788474812731c45168093200904be8bb85e7253a1f3202dc19f00b62be207cc751200e3f6426a899e80b7067c02d40f38a36416429887a881d731c49078af8819f0f2c85a909e812731c41be8a2c80af12bc80f8633241900de02b803680db11c478a8245031501a627f8abe80cb03e42ba4029984e09bc5924021805206c4010405786ea0dec5fa4029804200a43ee8064806f2bb41b88af88053000c010802904ae03aa014c069004200a414c828300060e4c06e80cf229a418a014c029004200b402b8e2f0532000c1c9828300da024c01b40ab99ba109c60a406d804216441418029005a015c717829900060e4c01bc0ab00da134c01b406d80060a0c0148021005a015c14c85a10bfa01b40ed813880db4914010405783e603ca014c29900520ec401085910006088c1dd802d00d20a0c97b8477072609e4055803b0bfa1a1475c8ebd006e1464287872301e2015c0af836b042900a601080290c9601b2014c02900420724831406d80da0f640978f1b2431072631d89dc8053) (ReplayFast.packedGroup 6 0xfc0ed842520ed05be33785bf0bae154c2138471099a0bdc2f94099842612343eb887b08f605bc4ac809910aa3eba2c5c09f024e0f5c02c4427804210941818011084d15f6442813d1ee20cea2a9c0210abe154a2b7d1dd16dd157e27e819e8aa70044212803f03b60c0c33b87ad0ee6105a2a7c87f09de21e22a4c54906a62e745ca85e5171515266338c530bca317a226c7b30d4e1eb43b98c4f089a314a25cc77f0f9a12e21dac5e3076a0e841ce8ffd1e5636721dac5e30769138e5c58b89089b305c48890b286cf0c0c00882c30cee1ed43b687ab1de61eb43a9844309c60d9c4298b7723a22df21b3c443262a2dd2106c0210606004416186770f563bcc3d6875306a60894487820d089a4c441868366841b313c629820d189514fe18587c08a6f0c2c23545339736371c5c9450f802219dc3d68773182e4a544df8377168d11ae3a98773182e15bc94a862107020c342528a12876b16a41cf83b4841b47441064417982e1a8c83b42a980420044154846b10060c3428742a993760aa42768b408783008401f81db00220f0401f81db13de25b420686a3089a105c44543c187820624790855508760f2c81d42c385860d4c363452b810e4c6a292c6330c6212b40ec83c52211105e1ce8416866f0cdc5a9450f8c9e25547aa90850f5a0c2c31089ce8a171f048c781888393178482985fb03921f32106c9550f661a9c3be87ad0ee6193c2aa8c172166468c82485e30b0215fc106873d255513c600e82cb0d421cca1e3c3c706aa1b1a275c3cb1821139601690fa89c72e3c5c2892516f1136e6308e3685230a4449144d5845e141a269c64f12aa3d543d985cf1661134632081e51dfd133623891130abd132e8ae87f8897f305c539877082f305e445144978e024aca24ac5b9006102c62948f2880c34a8c54d403f816200fc1a9806116d5117610991fc807f00fc61b806181ba3f4c030404d809a497a226c6531285105e5aa838113e5018601f844b016201821e0c303149208941b3835316fa2dfc2f183b5073e275a1b3c63f11ae23545a88c41188631142f18b37076a1e4472789d703ca14ac2968f6680c300fc03086be85230c1c0c4406181ba3f4c03080dd002200fc148842524dd0a46148806101ba00fc1ab83530022086c939901307c6149c523863f1f221a941c283890efe491c10282170b062d1a148c06101ba004401f926f05221092188cb57129a2d52148c0dd007e0a4480985271f220e149238b8124e60f8c31f86a50efe08142c1821718710a4601f806101ba004410dc40b24dd02a6921905880c302c406e801124de139c0cf80dd007e004431f87c10ede018433790fd25d62702030c03f01ba004493784e70436085c030863b0152065a10dc0dd007e0646008926f09ce065c0a08191037218ec7c6814525ba14dc1fb41f798722d3c5ae923883233dc480d40a9828a02961ca924680c3085c8fe8196807f018406e8fd30982018401f80dd037606440528fd306aa2e8c00880a8814b03747e98061032202941aa8b7b137a2b5c046863f168a1a1437e829104de2dba0c8c03f150e018606e806103223f4c1aa836a837b26dc1bb8b3e83230374030803f08b23f4c4c283771485036652683811325018e0fb83770435018601f81bb01ba3f4c030806300220d545b880a986aa19bc31f85c908ee0d9c821823b1cd1018e05280dd00223f4c03083550c7e1f043b78ad11cfe2dba030c03f14fe00fc03080dd1fa602a40c880110c360364337863f0d4a25343ca8a81151a373498f85dd05764c0c2e48a8316b6018c4ac83ce832306ec01f8a8481b300fc53f81bb007e03747e980a901b200445238a370c7e1f043b78f33129a186c0f2916f0f3a06241e286230626040c54f82791555036600881df15222adc86384e71e420f141e59051153102a605480a5a4fa49740db80a481530374008803f1fa6291c51b916f1515018601f81bb0cde02a406e8fd300c2004406c819106aa004431f86a524de2dc40de8b6c832309f4008863f0d4a0e6c0c88a8c837b1f343ca90e1234506463e687951512206c40b819081b318fc06c8355173a2e6c32785e30f82058e2aa876f0eea43cc60b40d9949a264c5488ab3037a2ada054c03f037619bc31f80a90b5603747e9816306aa49bc06c84ef09da3c7c20b844d202649cc29383e3151a222454441639fa619bc2d581630c7e1a943ca8a4715a22dc41888b62815300fc0dd866f01ba3f4c00883c106aa02a2226ca3b16ba2aa220bca9d16ba28e2054c5c5146e263453f80a9097d036631f8f1f01b10f060088163002249bc27684ef09ce2d9c1e08b6482c7077c0ca8b9a81b3077c60b8ab306aa2e6a01fc49501b200fc22681628763287c1c08b9881b3193c06c8f54807f00fc06cc4e7033e03621c3c2d304d609947f68d8c8323178c8d18d9d1e1606444eb41bd8c7e1a943ca87a50dc2468c1b78497082e05da07ec3c520a100fe24a84d3037600fc1b98381140203f44ed89550f6a1db498a84cc807f25543d680210c7e117407e89550f661a9c3d68021007d03f626980d91e7a00842cc40fb83ca41da06cc0d901fa058c00880fa82c700845b540fd81b206ec33789f101b203f4226926e81fb03641c381bb00422e645d18b7b170e0ec44aa40d9892a132c0dd80d902c606ec06c84cb0c7e))) (q (q (ReplayFast.packedGroup 6 0x21406082d70bae185c23785f30c21030604a81b11702025406085d90a3a0ab40418089086a10cc1e2846310de1c3c08542ad81820c0c0428011055a065c4aa87ad0f661dcc3be86a70596076c1b3c86f0216178c12286271ff90b2e43780af02150ab615682c383ea0e62156c085012a13f4033851d0882084c0f6826504ce0aec10d83c5050f21bc085803b1bb60eb210dc6ab083a12d2060c095007e076c0f681f5078213f428d80c125f612b4319863b10de0a1c08540c1807e076c04a80110c8213f428d8893095a0f142ba876f08961f0204acb810182025410d820d9ee2083480d421b812a030438385a880ab0154477420d8c5e3c120ffd1fd0aa6099a060cb81012a00440608025002a008c013844b1fce49cc10d40c18182004423840c1812a102c06080c98a420ad2060c03f03da14544ba409580220c0c04a8025010e00540118083031a0304940841f0586083433b85d9118217b43d9854908c60aec82040c18182107c04a40c186060fbc04a83030022109433b87ad0ee6026c2ec8521210d025604a8b80813707fc01f4095810a004404d840306ce030416b80a1081e05b4161822504fa19bc7b885031d5a377475f80c9073e0ab41658f870129030604d82c3010a004433789550f5a140c1ec80c11d910d9e201809b05860c0c00886770f5a1ecc3b986a7041a1764050854906ce40d41e2817d115e118c0ed8603218e02bc1d091f718d90d9e3d986a70f5a1dcc226835309c5083610683668807026c161801108190fbe161801108f619da04dc3030022100c091852308260b5c04d84250cee1eb43b9913b07de258c109845088270c0c00884250cee1eb43d987730f0e1a9c89d85571146258c0ed83c50f0a042c43785df0d7d100e008842508190e66039858a83ff076c20b41458fc23d52042c1ff028a12ec04243658cde3a640e1855703120df44964085828a06ec0428b8086833d841a04145828a0be418b81f11e86014c04283650cda406c50e887500063b3407a87bd01950d960a28f531e8604a417c83170cde000c43081db00221f8483b41818eb60d5c0c042618282139456f88bd24d908c60a084f324e6171421c83f105fe22f421089590461051604281ff06ca175c1cc814504c22e0416d81a9036e005c90b80c4828b02140ff8011028a06bc01f8f7b04850e6604281ff0c4a0e6401f81af17010e662eb8b8105b606dc7bd81af0ce10d96690818c84c319bc04285c4848706dc12141ff810a19bc2e4406383b600441e3907700c60d541cc41b9804a00540ff416f86ca4a8c2ce41458cde11f453c861b21f902160b7808508260b5c2dc85d70cde13dc01581b90362105412a803f05423bec2669157028a290212ac5d7004207d412a826123fa100c21b8132882702140dd866f0b7e02140b781b3842e13dc0a092471dee05141ca408582de135c0428919072234840db80c51d12025e0db81af0bae0b4c2ca858c810b135c0b7866f0b7e085c169866d028206a492391fd02d23bdc950862f05fe08b404285d90166025c8f282a0812f16fc0fa8885012e0fc420988a1036621ea042c2d30b4a0214043808301124b6c7d845a58cde16fc0d4822d07b206bc10b91fd05fe18bc0a092a10cda05a401f81f5110a025c1f881b70f9249fa270c1b70b5e1382116d273036e0fcc28a822c89af05bc2d284d705ae171c2ec82a11f02172e4f091fc8b8f09542d9cf71248d135e0b781410042135c20585a5002219bc2df821722c618bc78284708b5f0fcc06244d78b4a17640b78521127649cc80982b507aa0f5c2c484d70b72421c45e45a5804216942d4c0110d7e0084205864f10a63d542d4830b16c916a6010910520ed16962d2870702dd16960b78021002200fc0ed85a50896102c83b45a589e6067a0b7c16f035e05bc0d8858e8183065c35f91750181163e0088021084a25543d686410a3f441435240c18fea030221bc62f0a3d0fd613d82a087df008421281230606004489d91f725e2076c1e28263230a011c0a990e684472cc46db86ae82df05bc0dd822307de125421b83f505a6085c2ec8263054227840a7916287eb19bc43083f4886f05bc11183ef042e19ac0b484950bb206ec2909087084d0fd62ec80210022076c26943ef8bb206a40dd80110cde16fc8b38d21070a005c8ae82a98bba18944308f5e844705bc0dd80110cde00fc0ed822310c20aa483b4223807e095433781ed0b1a16fc335816905a606a40dd80110c92169434583a7036e0e141118027017a4bec1fa85ef082610dc31c84990959088e01f81f50042247444280c507de163c11145a5837600840088591807e076c2c784d3a0ee134c357458f807e076c5f786c923ba26ec1c084ed13fd163616985d7036e09ec338416f804200440b784c9832e103223dc7ad0c82112c35242858042065c008803f03b61afc142847a86d30da47fb842e881b112c26440b3802a02ca142c96d050a103223dc19720ed05be010816f0cd616e410b80a908f613f4033831b017602f42f7839507ea23242cf431b89fa019c7b8831a8aa701cc45e431b842e3e7492182ff063511ee008842508e3112c93744278c92123443d918912b221a2054c21700420044213851b09fa11c405d92fb072a02a2238c03f03ea07b40ed80210022224c25683c508963c82213c44b05ef) (ReplayFast.packedGroup 6 0x147a181291ea63f4c0ed8103004200440318ecd205605bc8ee854d105d018e0029291000a3d0c7e981f1022e014c170806280d7045c02982f90c9612bc07a891680c7004400280211fa6076c7a181290c9e040c257840123ee1aa40c04039810e020c1514005812a06ec04a81af000a02540428063007200fc2ec893f00d6023c80d924703520b641f9930708be09ca047c03f1ef201ae2ec893f054e0a8404f8f81100100e601c8085000a018c035814121da43940c784e703b6004483b808f06d501ae017803f0bb224ec290893f07ae0302017d27307e213cc0a090ed03722b7c01782191001018e04280110cde01ac031803f0bb2140c24480a98a2e1a32031c03900d60f1c04a80850062076c03185d9012a0214018801109a501ae0358625007d028603380a080d7192403585d91f910286290866b015101ae04a808500620044035829b0b2101ae042809503b6004403584e720ee139c01883a700220e14111406b812a06a41d94005812a06bc002806b007200fc1fd8f790bb20a8484085ca800b01ac0028039012a076c06c84e7035e0a7a035c095035e00143378861010a00440358039012a00c41cd803f0bb2193c33b87ad0ea6042c15d80a1017e02ca085c8610a0639b413e8257054e0a8402290811b2e3a5415586d481b306e413040b39332294c55686d115410286008864f078e19dc3d986a71ffa178c32783c70cee1ed43b687ad0f5e0282002c039000a1c1c939901301923f64272803e800b02540d7806b007202540428031002200fc00282bb01662a3405fc35516e102ce32780b30cee1ecc3538ffd0bc62db41aa8a888167193c32084e717de2f742f18e290aaa3ff418387950f421dcc24183ad078a1aaa002c09500d600fc01c80850062176433782a7054201141158a8d002209f40428095073601ac01c803f0bb20a9c02282a1210219bc018822b0c9e02cc33b87ad0ee600140088095007e193c33b87ab1de619bc04280310bb20a9c02282a104562a240f9830b01b247441d440059cba356c7298c17000902ce1368bef17ba0f8422c85e70f4501ae04a81af007202cc0088095010a193c035864f0cee1ed43b687ad0ee6076c60b8031055901ae0ed801109b6143c0359076816700e40ed801117de2f742aa8189011f0d5422c406b86aa0e044cb4039810a02540188011044a0b4c0c880390cd6085c683816903b607d4047806b24c247f479185ef264901ae2bb827d0cde21842818e9504f63a84911806a811f0254169808500724c1410b8343070a341c0ed80310352004411681af011e193c59880b30cee47dc3d58cef1c763402059d1dd0d91023e0478223218d023e33988110d9100e6042809505a606a40188011050a023c0ff80390a5609ac15789a307b2110c85380bf1d920c3c0ac8df080730a1401889a30022076c05f85d9016632cc0fa81db02820b4c0c881a90022155471b87ad0f661dcc3be8571078a042c1348039040a20a44a7927b0b0606dc1f1811f0189042e0a0866d00ea094c062816921ce4a84085840524e100e61c28651096e08940088269040a0cd42c1824507c6112401c8d17047a18dc95442af836e0b3205fc9a30c9e429c05f41ff812a023c0428285035200c415785d9016607fc16a82cd9d1203120ffc2af012a023c042828505a606440d481db03fe0a7c13d85ec853f193c14f42af812a023c0428285055e06bc1c342af8022193c0d4864103b607fc33b87ad0ee602bc2ba843b18fa4b3427541ff8282139c01581b702fa094c0ae81af21c905f60a091fd21ce3e3496e8fd907da0fda047c085012a0a14337803105a608941cd827d0022190418f864f10c2140c33b8ead0f661ed43d7877d0eda023c0be82651cda08141568245055e0b3438187170a7e0d620bec08f010a025414280310022076c337864f10c219dc3da876d0f5a1dcc60b82ac811f021404a81ff0bb20a1433780110c9e218433b87b50eda1ecc3be87ad0f5e140c1698d2d011e076c13282a70b36081405082450bba1e6c16740a18c821f0429b8532811f021404a81ff0cde0044327828510c219dc3d687730a0606a4112827d0aea0f1414f816d01423fac0be808f00ea242214fc0110cee1eb4235850e83ff0a1433788610022140c01883d91d92429c0d781fe850b00c414285d90a42421c008864f05a606442bc84e70cee1eb43b9829e855b33f46e38cea853f0b4c2ec829f0336099214fc2d3032215e40ed81f50aea224c1e2815721790a160d785350c9e00c4008803f03b607fc14286770f5a1dcc60b8cb2850b00fc0ed8bef17ba15544f4818883ff00fc0ed864f05a600440ff86770f5a1dcc057803f03b603dc86341ff97ba141c4458205070a0d0c1344191842607b413240db81b60572060c801043225d2054c42d234208642bc409597020254042821701520b5c13281f50182107c40040c1810a025410b8191004e03020c8c0950152175c16b8085002219ac10b816904ca076c0fa82690322185c23781ab80ea06aa0c8c66f084a25543d687ab0ee63bcc451841116de0d4c6a688e926421582054c0950cd6085c0b48085015249849238ecd021722140ff40a98b1e06c42c78095002213240548217010a13f4033831b01830a7c94340a981520a1204ac09503620254060841508960642060cb81012a)) (q (ReplayFast.packedGroup 6 0x1c042df85d705ae0fd201bc037173d014e09181a72072085c1ca8298804706bc011800500a616848d3812303b6008459986410b82072c1e2866b056d014e02980230246217404e88bd0b42469c324848d01c2240404383be80a7008c2d091a7000a008459981230c82014c02b81db0f3e1eec3bb91e7000a008404285a1234e1c1c0808cb50aaa2dcc60387db11390216091849725a5015e09180050b82021402b8142810b048c964903880af057c091903909fe1c1c01080050c82015c01b82f3180d015e091903909fe1c1c24680210a4619040af803722fa155465a80570109026e05d8266806f2d845cb8b4d0a52126a011c023006e001404d8b0a820318ec77b92691f390276091807307ae027204dc4ff1342018e2bc80478426018a01bc12300461c1c01080052072170427f83c5006e011c04d803e81b331c418a8c2a810f048c2e083d710ba22f407088db04261c1c04d80870c620362070c13d0201036613b81d88177054c19d40878246123442e85230c9218f42b38213052e0cf2023c123207213fc0028023006e17041e2909b024640e427f816d093a0894002831f008e16fc2f58d131ce237d40f281e7022a0d7c38d86ca807f19048ce84cf1749008e002803f0046014e091903909fe2c2a01fc0210246125c2e04023800a008c8ad80211666048c32085c1078a133c8ce80571749008e01081230c8240e42e084ff078a2ccc8ce8ba916c20b140389042800b014c05a8083002a021c0128005002219bc01181fd01b23f4c0c680bb036a00fc68d82e908ad03660028053002a009401181fd00223f4c096841924de03642a740bb90160d5441d4023804606ec070402381c200140298015004a008410080bd017602d40448083004e008c04380110cde04b408584e7263206bc099803f25aa04741ee842f08fe0b7c262827f04b605f2085c053000a042a096c7d700a5042e010841903e50386029802107be234a047c6411ee501ae8ce8b6e80a7014c00180530376042c035808f000a004433780e10b321cec06cc35501b20c3c8ee8f2109422a7a047c005012a01ac08581fb007e0044070867317de0d540478a3d09da28ea047c3550d3e079404781030191042e02980e10216139c3378861023f19b40a08dd9036e14ec29e80c48217001404a805300d6038427390390232123428a853120a20ecc315813f0426233a070c00500d6038207dcb27163e474458c40e180220e5a06cc35505c603240ef81e509de28e2064c6410a1501ae0d7805380a6001403580bf943a02ce01090ca80d72e0405f800500a6004432080b3133a01ac0d989350f3e03243bb81f681930d4c5b883b516d902fe5c0800500a60504008809f0166267401f81db040241dc2738ade816706c4035c00500a602542058005002201aa04fc2ff08b9025604a80c90c1e0bfc10c91fc812b1c1c6d4866d039600fa029c053012a193c7a980b31d32008400280110cee1eb404f8a750b2e2aea059c0530042025405983570ad102ce002805300423d4c1ab859703e5027e57781e1013d02566d48052811f3d5479084e7078a2b12029c08f170202cc0298095014319246e24095812a0c0c0088425017d02560598005012a267402980110c8216e45a480a081672e0400280530cde02cc27e857904260c6c2df80c103b6038402984fd03b60d4c5b880fb078a036207dc6ab24860e144458b6c81b3001406c40e1986621bc59b8c3881b30d4c5b89239058a0a1a060c26504ce01d417540bf8cee1eb40028095133a4a52059c425000a02544ce8011016602fc07d8011062102fe578894d15e502ce2128005133a00447aa865312b502565c08053012a06c40028011013602cc21283030cee1eb43b981f6816706c421283030cee1eb447092388137048c42e866b042e16e45dd928702d215940964095970206c421280050022026c18186770f5a1dcc04a9077182e116a04ac1db0022026c18186770f661a9c3be80948137011c0294095802219bc2df830306cd011e091885d0cd6011c10b83d7117a080c7ce4053800a0044029809b1ea6008401f81db012a027e3a39076812b1d1c04a409b80a6023e0088005032e01ae222926e80a7001402984fd0a3601ac0108db30252481425a406b80a600140d8803f0a3613f424b9059096a123c4ac81c700c7490c93490e680a736a40298063060610940028011088a2542031c425000a004403181db088a41da031c03f1702015e29181230b72085c133815b00ad011e10b866b008d014e002801100a6018c0358b81010b085c0428263011e0544070833a811f400c0709242810b056c801814f1ded011e0919185008e18ec24c406b800a19ac0e54063933a0bda029c66f000a004418185bf084a19dc3d687730136014c0ed8b810246018c039815b1226400a031cf0d04d5014e33b87ad0ee60b2a002c0050006001402980630e8a3b34815864f1ea63f4c0ed801106ca0512029c063000a192c0428dc5000600140088f431fa607c4035805300c6045c042851d0bb2023c0ed82e10c9e027c8fb8cb109b632da04fc66f0c9e3a6414181c300760724451839f1bb502160028003002202140028f431fa607c40358f53011e193c0a283d90042004474c842b06ae0e248148f711d6d025674c835720523c82047c0630e8a0012031c0050006) (ReplayFast.packedGroup 6 0x8401f84f9006d00fe281803f2125011e64790f716e100fe10b84e7004219042d0803f0026155422281890f821eec3aa8ef3008e0794149806d16c5011e57f8afd224a2bea01fc4450c82133c582919d16d900ee320879f0eee09d41058555191500d60ad800f006a09a405b80a52126140a01ac005001e00842d0803504c6076c01d85bb007e004c60b87770c8211143cf403f888a3c8201dc59316663c8201ac5a1001e02dc05285030b76003c05b80a5057600843208035214e147c01d90ee806b111432081d523c2024a009cc7d0796322a007c0130376004c00780a1002606c42af400f8026001401a800f058613f403388bd0af2027c10981ed2192146c18d85eb1a260efc2df83f91da63b8c1338047251a01340a585251c6212f4678400f800a004c01a800f219213f428d80210c8206c41df85bf1ff2012c0938053112600fc82c4053805a07b438092310099012e27e851b0c8212d401fc3c50109003e86484fd0a361924010866b042e10b40d88ff9007e040482c80f3078a37e473785a11e42076c007403fa19200840d88ff90a3613f421682170cd6190415d81010f3e416407987770d4e0f14737859f0b4217744b186011a2900d60028013006a432401080379666023201ac0352192040c0108b331e1a0554043403589fa4a3403190c909fa146c25a83c500422ccc08a928d091e13f428d84b5042e00841ed849700e6097a009c013006e00d40258f3d007e06a482a853500471454011404b806a00dc7dd80050026014c169804b00ca16fc0c881570af1019616981031f760554010808700bf3414603404b9f76012a029c035000a089418f803707360d8438986eb0e2a1d0c00980531f7601942f58d13081e049c7dd8649044a0c7c1df85bf12ba03e476983af1dae10242038959037e084c09f8e9705ba017c1558eb280cb04640938fbb013a247406382170cd61484081807500ca021c0ac821a810f085c0109305010e098a032d18100c901d601083c507aa0304035406586d2167c78e844f085d014e0098035006e3eec002804b80ae0464093866b042e027448e813f078500d601b8013006a012c312852105be06a47dd803f0baa005c0298ef10995014e2ea8017018a38740c5404b85be012c2eb8243036e165413d404b807e06a4029804b0d1612342e086ad00464b0c8c581a0807f0b7c0d480210cd6085c26285b9045a05a41348073040224740169286806b00dc7dd8005044a0c7c1cd83610e321ad4009803f05a6019408583bf0b7e17ac68981911bea3acc2bc803502b6366a01fc005006e3eec112831f07360d8438a87430026008403a840f0a42217449c810b077e16fc2f58d1307f23b4c2e083af078a20c419c803e80eb00dc009800500cb3eec02b866b042e05a409f8515079e05ac011405385be06a402583b90d5901360938959117a084c1524037806e189403a8065006e004c04c8535000a456c32080211ff21eec77987c11e66175c08c810300a6145424692e101860ffc0168cb91cee48ec27d81db0099026600280751f76015a03ac01300ca0464213801300ca085c0808515033e053407d40658b82019404d803700ea21741e2803705ae456c0098021000a40e404c811d03b63fe417e411d85ae06442eb83f481330f5c04c857d091a1484131815301f70a5c19d409b806e019403a915b002600840028ff90b8219043cf877705ae175c1e282b303b644bc2d0808480eb0b5c2eb866b042e16e40b48265260a221403a885d24c5019601b86250026019401080051f763fe41df89290c8202162678cb480cb001405d801300423fe4335821702d21924320848d207217041e281430f3e1ddc03281db197247842d0809b04ce173404240878b42076c8ee80c916dd00de04391c9006d021e01b80050026021a049cf8f0125021e7dd808681272dbc0f280fb1655021e085811d020600844ce83bf0126076c043411d891a00844ce9039217a13fc1e28115877e00fa085c66b042e05a421340e189f6301a060c5a1250d02ee27f919e813b027c93983f112b101ae8f0806b050102361df808c806f3eec01b40938c821e7c3bb8c1701922e9201bc013000a008401b8515091a040c4ce86410f4a1b843b68ca7012641442738c3f02e2282a049c4ab033d023604e8cb4806f00dc00280130042024c046804b813e122c27982790056012a046c99d0c821eec779879f0df2329c61f8c9d16e6320c5058b0b1f3602340f2839f05290276320879f0eee2c0460b40938cd6085c0b485b90c92008428a81cb04ce099403986050ac1021e28a82b50b7e0efc0818021133a19040608205007e0f14828815904d602dc17580230c3a057c80383ff012611cc65a403f8c8200fc2678b28810b01cc4804053973e2d845cb8e59169900de2ed92ae804712340b24013835e008c00985230c923c4a009c023006e07b40fa8893024626840ed81ad0e0e001402980570bae0b5c93185d70a46004c1e280050b420acc3b88ef3258610a42938d03196a04bc06c405788ee16fc1df8d130bd601c476e40538246148c0fa81ed00260f6c89b83b71126400c96187070cd6085c2cf829d085100de8cd802302461c1c2918021000a190481c848d034e05940af805300ae0a5c04d8087006e0efc04240878bae0b5c0cd40858bd6344c1f440578b82)))) (q (q (q (ReplayFast.packedGroup 6 0x456c0d781a90096027c02680e500aa06dc06280e30c8232d40368e891905015632086850e162dcc6038b0b1416079408684fa809b0b7c0108495098a03c4039820080970014007804722b600d46488861044a0c7c1cd83610e261b3c0324047800a089418f803507360d843898737001e008402384b71e820154648804b009a139c08f404d8c821eec3a783bf009a0f2465a80670aaa16d4282404b800a012a02ac035008e00147a081410cda12dc112831f07360d8438c86b50e261bac3678737001e00843208577042e35248b18ef7027e0e1427084e719221eec7ca8b73180e015c7cf8f7504220f3409d8f6900de381c6a083f10aa5012e7a08cba808f0014112831f006a0e6c1b087130d9e003c0108055035203a40608f4f035e06dc27380c5009602940238a0119262da42428452808f190404983c5008e3d2c2318517080e3ed2025c00f006a01540028225063e0e6c1b087130d9e03a40608ff1070a3d3c27390930b420084025840f00e219046458099099d01c666b8cc7199a1974297404b801e00d40028225063e0e6c1b087130d9e03a40608f4f09ce01c402540c190c23244032c64101c101560028225063e00d41cd83610e261b3c007802101d203b407990931e9e168427380c70c8201943dd87c11de61d743b780c1192e12142a886590a5201547cd4065996615540328b7081e7329c65a8cbb016e3272076c0211922424c2d0864101da2e245c28b8b20ea2e0a076cc871916155407680b7190903b60298b1481d3003c01a8005044a0c7c1cd83610e261b3c32090f110c23244070c7bb0f823bcc3ae8755194e32747cd8ae7090a14a432c805581d2131a01dc055000a00dc878803b008f190485383cb002647cc83a8c76807700ec0234055800a00dc7a784e7004201c402a8b6480e3429c0388c8680ab001401b90930b4243c432084cf233a2c4a01bc47707b2140c01b4035800a008402a803522b621ca031c57b22d5015601a806301da456c0078021000a190407c85d705ae2dcc02a8593041a282c08686850dc61c2c0bb808b054e076c0704055800a00d48ad806301e632d40108b73001e03e416b85d701da01541068a0b021a190434282d10dc6076c895817680ab1554002809f0c82320c036879f0b421ddc10581db05aa09ac897807300a903e601a915b00c603cc0768021000a190465a855516e62c2c32b81e50d0a1c2c070864122e503ce10b85b281e316e498240ed801e001401a80e5a2b63242031c03522b6018a061c641224500d601a809d8042441201ac09d1e8200d2032cb0900a707940c4403580ca014c01a800f0042029406180a1010e031e6508c9316d2026e242865d0135028632080a10f3e1eec2d180b70d4e3bcc01f8c328187103c6458099990a23e45b288f50131029632080a5001e323a060c0af016e477a050c0a1192d02de3209074815314a444440a599363294050c4e92245027603280848137155414840998b46155432e8189008607741838923090e04e2042c0050c8232ec1df8c3f196a01d632b85e30f3e1e6484e40678bc6393a032d023042e00d40028063248e47f4177862f00ca17640544065870a19040728c0680c7003c002864110c2329c8918c9c80a701d47a08053001e01d401080632046019403385550b460eb43bc87730eb2021404c84b91d21026662b8379171d02161d687790eb2008404291e31255021674884a9061a2d9a033c02100cd014e03a8f4100ea0214811805301260dbc65040938c820dbc3d287590126121464b4093894613a464b4053801e01d48118046807700841b7809300a6139c691803a81270dbc6918f20810f168c6504085801e02140438c8e811b1dc43b98ef30f2a00fe2f1803e810f0dbc6454085a04601d60028075004221ca03ac00500ea02141b78cb4810b003c0028c91001e008400286410f3e1f043bb8755010a43dc5b9408589ce06944304075800a32ea02bc641208e0c3c13a4035801e008401a8057214e408c88280130b461904078879f0f761a9c7798baf00ea0f2c8d98c2e80eb4c3c63a40718c8231d4642852910a1015e01a802100ae408c0318f4100ce168c1d687710ee63bcc3ca807110fa30d2038cbaf07424744619406798720de45b6406590b60cda031c0210e51015e01a800f20463d04025c04700963c8402984e70075012e01086410f3e1f041b787770eaa012c02984e7191643dc5b6404b8c821f043aa879f0eee0dbc2b6862100ae322c253830f0095015e2b686210946322a023c0210c821e7c3e087770eaa32cc859805309ce011a01fc8a51b3900d60109105001e00142c983d908ee01c43208057007e00d427382751921015e2df83bf1d8900d6002800f0b260f6423b80710c821eec7ca803504fa089418f8577042e00fc74784e70a06070425b8141248e083c71083850dda1bc43748f250e323db4076835f208e3e7c60a404d8c821e7c3e087770eaa015c1d6804c80af2ea487b8cde809b336487b8ba4806b001400780350099014e2d0824b077d013601f804d0cda3cfc02b404d8042190402690a7002615542d1844501e21e7c0c486a7175e014c57f8afd24122bea029c1e5058a2d3a026c021088a01341258114809b3d3c2df404b92562e6a01fc47707b206948cf80378b2621840388ec2806b003c01a8217000a) (ReplayFast.packedGroup 6 0x32403291dd0f3e1be404d8a2f238225c4055409b962e04344d540898032001400781fb01122ea452a8adb0582078405082e7013502860028019001e022452a8ba9063e0e6c1ae87130e32029437586b5035e2b6c0f082c10c82271486f8dcf1e42410c77f86f50d6e0714127409f85ce07bc04dc5c91cb9022600280190096003c9168077819221647904065a45a0d844198835147e266c38a919d0192062402081050ab2156c34d402b84de0bcc1bf864103ae227c26840198cce3cfc01580190006199c7a1814d1d9a3692015c019016a0054012800f0372026c032802b1e7201dc10e803b1bc20b92015c00f013600640dc8289219200ac044406580323d0400788270032026c00788151f76208c40680d3013e3ce4032882a813f026c00780190372432405a82ed051218a468e8088813700647dd90c91e82031c4824019a1920062026c6471e0900b63338f391e7e053404d40198cce3cfc00c804d1fa612440168f43024a045c333800f029a0b8404d409d813605342e1867e81370be41a0409389d202f2036c3cb00cd01961bc809a80ab1904050404d801e3eec02a809d0cce3cfc2738f41035e2a145b481e3009901563338f3f09ce3d0432080c300aa0194080806d017a2d3a036c6670cf616840f18351220a024a032c05501863eec07840558186199c04f867b0b423cfc2738f4100323ce47dd8919035e0e1402a806d20e22d9a02ac06500aa47c42948b83198a03860f191dc8187199c04f8f3f09ce3d047dd8019001e190407080ed001e292c53a8a9706f2030a070c6671e7e139c7a0800f12320e148388a82813f3d047dd800f01c2027407480f901f6027c49e40fb81f604065b38351186503ee3209105224503e607480f196ca0d4461840e9801e03a407880f389d22a0a078c64101db2a0c05e8a7081d3003c54040e19f76031c65290930b422da43208c9317fa1964966872b1945031e7a784e7018e03847a784e70c8201b45b38b3b135a448a070cf4f09ce0382036cf4f09ce424c2d0864103c60394036837317f50396891830d13a103865b28641190a448c1b98bf8818f003c540864115062744891830d148d030633388a8817b448c1ce9072814b16c432b85e302c61e5c300823b09a902861bc80748133427c85591ea810b195c2f1801f02c608ec8ec407188da0dc41bc8a42803300643338f3f05f2199c05982fa8033006401580891e823ce4333867b0b423cfc273800f010a0264320844500e20d448918b66810b17e40428a848113003c3338f4101123cfa04fc35112550226044809d950a026661a835116d102262738089013216c45b883511879026604c835115a20dec94a87691b8e2d9a04cc4450127477461d40898bf2021632091231505020e245918912e901c60ca8c38803306bc00c406da3ba3262015c00f0055015632b8659198501365008c9316d22ff42598c868057013469b4019801e3d3c00181fb0cce3d7484985a1035206dc0a8815b00563ce402a804d00b20e942cc80c50076087400c802d07ba45b40ea80171c3a10ba02ac00f0cce3d3c0a8802b1e72056c0d4800303f63d747a084e7212616841cd8005063e1a741b087190d6a015403885d5150a01641c283a5002e184c2ee8641224612fc55440599e7201b202ac0031a6d00ae7a7815b02ae06dc0d4800f000607ec3338f5d1e82139c84985a10736191c002831f0b8601bc1d280c50056166401d82190b0e16242c2833500aa26bc02c91dd194501662cc86411e423d347a583c50a4e118c02c8461080e3ffa015c1fb0d3a0d8438c86b51a6e291c0388517080e14342938739005501c61ec8fff205236b439f8d5880df06dc17483a6805729a44c98a3d00562ad2036c6670c8e04c419d40579bca091c69c40558c82077c0f081e322462b4a026c1e103c62b4201fc23b048234f201dc03b07d6150c6aa403b847608a41208d5e806b305c122830f06b5009e3ca87cd007d003e007804d013a003e01a81bb001e00d406980bd016a02240418027002a01548ad8f410cce3d7423f83dd085e00ec169852b03b6075201ac0352192015201ac0551e82003c02a915b000a00d448d8057120a028447d40579f7601560078005124100d68118920801f00d40dd8005004200d48648873006a06ec007402b83ca05e2007c055010a0b5c2eb803500de4324002800f0b4218442ee82b10c8230fc60387db2615003e042806f00aa00d4864800f000a01b4015859300ad00ae27b802b013e0b5c2eb833304f609541504057806a0014007806f00ae4324010807080db0014007803500aa01bc04280572192175c0108641187e2dcc6038cb5193a1f6c1c482f30aaa01b42428c830f4213343e6897c810b01bc01a90c9010901ce2f1909c80e319042678067174901be02a803500de175c16b85b90c2203c42f481aa80df001401a90c90366190461f8c07193a32ec1c4865902c1019e3208f210f820c3c3b787551291015e8648c9080ab00d48648021000a2dcc00280352192301c0028035219230fc585838919720bcc0ce4047a146471a01ac035008e0136026915b00aa008402b8ff1035e0e14598836b06160dcc1c0888b13c9019640181bc80af008441f404d800a013202ac00521e201360108c0706e62dca025d25b15b60dd45a64047800a00d40078021008e)) (q (ReplayFast.packedGroup 6 0xe0406b4067877e218402fd26f195d016e00c80390216148400282d30b7e06442bc8cad00b332bc27385eb077e16fc88d86770f563bcc654805b02a2178c7858ed31c62130c64a4039800a199c7ae8f4f21e23fc400784e7070a130401c4019800a01642a581bb0031016e4cf83fd07f20eec284405980324324025405789ba2a1a00cc019000a327a02acba317221edc5d04019800a00645b5864f16060dfc00890c1191202544a68c9480330064025c005195d01263248515009100a60148d0d0aba179c844404981060ad2020ca871b9630da01fc529005500f61e887a0805f190c3228b64805715148358f0a80333d0400280191f76327c002800f191232540498c36803306bc7a78667000a00642b18f5d001e3d04273802f007a0e14015403d9e7243c4037402f99922e6450f80a119c100ae35287cd1f36325200cc0190056456c0fd4019835e00ac3338f5d000a3d3c7a0915b02ae05440ad802f070a226c01290d5003100be8ad8058805703040029093007a096401f83851e9e199c7ae800f0ac61eec779802b1e82139c017403f85323d3a01ec0051e9e199c2b18f5d001e3d0427383a7070a00e63dd8ef3005600be8918c94805733e46ce8cf4804b293c4ca8ab1154e434c54d4019807e015a00ac63b0659003e3218645170d00160028019005600bc06988cd1fa6076c4bf800f12d60054476837123b900560ed80d3119a06d4403837723b9003e002800f003200ac0178fd303b6034c012801503fa00f44bf88a30ee61e543b88ef30cd6233417c8039130234844768ecd1cb20cfc0a0895e8073034c2f080df0c0224cc15d85d9007100f6007802f004a00640028979005600547e981fd03b6233441b80d3014a260469088ed06e247744bf402f805600bc01e8fd30cd212ba01ec02b1ea600bc00c864b000a3d0c0948fd3000601046e281db0146190401e4041801e0064015800500063d4c7e981db0146074c0e6403d8b260bd409b8557038500be015803d00823d0c7e981f903e200bc07a8491028240ac25783f10f7a40b2017c02b00823f4c0f881f91e8600bc08b82e0805f00ac7a181030032003c002802f025201242d387e519fe274466c402f80563f4c7a18103003200f40028f530252076c0174041805602fc0158f5300ce00f402581db00da0064002805b001e190402f806b252a1a1402087cd0dfa0a3c1248055157101b66d4802a80ab01545574067805602fc033405f8032001402d800f00bd019e00c802b1ea6019a02fd2950f9a017a035caf916422c6c58b8dc315d900be051802e80cf00f4007800500b6012c0ed92950f9a477402fc0d9174e31c2025cfd30055010661082332246307201ec003005500be32081890f8218842aa875519b20ae4252402b800a00644908019000a2dcc02081bb003200145b9800f003200ac002803d151d00ae0028019005e003c0e980e31616301c0158cb88083022401ec019000a012a017c00500322dcc020803d00be00ba032c30b0f75017e00780191382155c00286412202019453b870700be2e34033806d23ba1eec1e2847d03b61d9c3c24065800a0064880800f14f2190432c852900ca0d449428a6e80cb003c00c80052202270402fc0e114f900be0078019007a001488c8ff9005e01042eb86411382477434281db03c60c3c18386e30e4629f4537817722e23baa020c00f003200f4002804114aa2b6c0f08b61057e2d342188b6e808300f40078019000a01048b789c080ab29f472c8a6e80970d4461f4041947e0d4457c403d805e006400780050c8200f45cf8041123206bc5a6805f070a27145b791dd2516076c3e6927d1f3627847c091fd172d010652a8adb03c2012c2b7403d835e00bc00c800f000a00f416d85d700be3df40458f3d0112078c8ee8c2b145a010427d8f3502ed00f601e809b245a47740648041813e28b201ec09b245a01ac42c80c8805f0014017801916e500be00c8041001e00bc01e800500aa440403291dd1381019688081db03c62a8c03388fd079611f202ac041005e0064007870714ee001487f8a790c82196429489c10bc21e44038830b23dd01060d7802f808200bc0078019000a3fe403281e3151d00be0078019008229e400290ff003200147fc86410d0a1c8c35287cd005e078c03b402f8032003c0028a7d14de01541798e591dd62b1c53b826d046213cc017819f077a15e2050c10d0aa1010600c80050082003c02f80a1159628bc0f180c881430064002804114160064002864100be1e7c3bb808903c6219c064809f821a3372044c019000a003c547404180320014020805f00ed010600c839b001e001418f81e306162b2c1b087150e8619043cf87830d4a1e540f18ac904ba478201ec019000a01045d4808902da00640028adb001e295418f80a50096078432092950f3e3c8437c803c811300640028041001e295456d81e1138a437c2b740418032001400781fb245a010404f40658192210c5c68351021a266a020c08900320014032804b000a00641cd800f245a0c7c050929523ba05b432080c90f3e062479080410df215642ad85550156345401ec7950dea0b048e08603052a00f413886bd1176093a055c361106620d4551871502121a6a050c019000a2c2a032c089000a00641cd800f063e019204dd0df2319019691686410096) (ReplayFast.packedGroup 6 0x291c5b9838b0cb62dac01680410b4216ec5b685e31f1615544458167011a42cc02387cf0fa21f5401580430eea1a9c191832b038208240f585050c021e0437383ab087a0b2439b87410d320f9c29680ef032501060028b350696291c1a68b730716299c5b4804109fe13e402a8b6480833c5c8b08b6d006e178c2aa85a3111614a434b802b03b6189a007c005001e008423c8bcd176e296c0208bc3007a2f1432080a500ae44fc5e34057800a13fc27c8bbf00ab024c01b40519e2e13642739123006d0106002800f004211e40288bcc801f0014010847900820d2c547800f150a014628090a500aa1a02007c041069600840288a89007a3e2c3e886a70f9e1dd43e687210ee6178c1c5865f102e0014543800f1df2155485981db02ce091430082bd0a0a0eac021924508ca034419181c114c22634360922a80a30084002847900820d2c54786631e7e008427f84f9150200dc3218092808300140108479007a29c461f8c37014a30e433190a5186a00f461b8641004229c400280a5187201040ed865b0b6208fc4088c3a808300140108479187e198c32d88d3063a0c5c92287e117ce08fc092863b1186137c7c980370a4e0fc4065403d800a01045e58b71007a000c61e4041808232ec00280fe8083014402b8ca51e8200dc7cd87cd195a19040208c3d00062dc49668c0480af01040dd8c3c80ab198c2e14051800a2f2c1c78c04808300145e5803d807a0d145b8403d8042000c5468c3d000a0d2c5e54037807a00dc5b3403d800a00cc5e0834518662fec1c7803d15060dcc02087db192e191402580731935012e55f85bd02b61a1a024c5bd0061010601b8b6700822a0c0028bc1069243c464e4041806e2d9c01ec005068e2f0201bc00500422a0c0018c3306962f02016c6410c8a2daa014c02900470014011402986aa00142d64025800a2cd2011cbcd151e0d1c5b94019846e09346b040158556089c85d40118c8a0e043cf400f950e2a3452d8a7115120e2c4454005801e0014486400f8022003c17c864b002a47e450e8491016500560088301001d0046007801500320be4075800f0042005400c8011228a0be418c81290206012425d80b28023003c02081170032049448e866b05f2008432580230922009400885c9239500460078021008204a400a8103004a00140088019004612447e98253005215cc2e481d3005a15ac65740298252040c00284e71d8e120c01081d3191236fc65740258032003c020866b1e7e00148648129029a37f41c28c89192a41cc64f4023800a003c01080410252040c0118011002a0b9c00c82f90b9202cc01291628047003c02080190cd60be4014802322c500a6059800e8033003c7a98018804b052c59c4023829a3cfa00cc00f0042005400c8037004600947a1810309760122012c023001e006400a8021000a01040818011007a001400c8023002a041c43b80291a1100465608011004901260028049009600f6008803c809733a466a89d119f501265538ab113a22a6a020cf43001d00de0078019002a008400285ab1e86040c0948025006e00f61ab8c592546313201bc00f1e8604a443b80210b5600145138d0918d6343c1be8074805b3ab41238d96804b2a9c0308ac0804736a40074019801e00640108f43005a3f4a00cc00f0cce00847a1809d1fa50056001800f800a005400790c90031003e00a8005008206bc007401980ae32ba007c015000a01040078015003200c448c83910046124c7a081b7018a171429d83f3205d008e007801912320e441c282db0bae005400283b9004600940db80c51bd23df4286851704863fb489e8f810075008e0078f3d0031003e0078015000a01247a081d313e20014260805e801f005400280570096199c00c80051e9e139c7ae800f0982005c64f8f4d1e96014467340178a2e1f1200ac037002a005c27a8022806f06ec00bc017000a152c0d78017000a00443378015009227c4260926e802f00146578f41002b001400a915b1c7206ec01b8005002a456c00b805b0022015432984ed01cd00e63b68dc6802f005400c8097002a006448c8385033200dc8ad8011002e0aa47fd4037802a456c025402b8cae46f2011c0051c71005601e8005004600ac00a8cf91a1e338c008864f19ce120200ac02b004600540028861006e004464a8c9f00a202c2015c005195a001464a8005193e00e40d78023002a00ac2dd919f09ce0162015c529000a0054028802319523224274802a8073008c01c40598cb20014294805108ea15141c2876b1e8a1d84163884680a3119c63d402380463eec00281af1c71008e0028fbb1c7200146568019035200547dd80510cd6085c0b4816b004501461698005077e01642738ca917d2149c02840598b7e11dc002851500b217ac16740518bc63c2c3e886a7193e373463d403d800a00f200ac005002a00f60dd90c91c7100560028cad000a00540d78e39000a32540028c9f002a466c811840f000a003c32c8b6b1216241c6548c890bc64744274848513a2018c3e68109021e0c2401e4015800a00540288e3880b714e4674405598c633ea028cfbb0073001464f8c95191243544e840158032176400281a90072016c02a866b042e05a40b5851702ca00543168ef7248602e47e884071f66014202ac50310c216fc1df85eb00ce3b8c1d88d1300aa))) (q (q (ReplayFast.packedGroup 6 0x1ae2d1803c80a7014c11782351a85014e6a082471c0101060208d77046a39e2020c22f10bd00be2aa80528053195c4c1401f805200bc8cd801e805f0104542802f148e29841b9806b006e191454080f3224501060d8801e805f003c00f8a6100de000c538837100ca010453f802f03b601b4540406f9fb60852020c029232e007a017c033007a007c0148fd3000629c4020802f15163ea42eb8a3706f63ef479c8a88806717d4007402f8c82019200fc01f000a296a00fc06f00662a140178a71003e00a404880ad068a139c8a38a4680df00dc035cf41005100ce0178a710052432452d8033068a291a019c0290a02007c8a3402f805200bc280802f005200cc27c803680672a144c68003148e00cc540810d005e139c0488e0c806700bc27f8028805f06ec014913f15121a0400780650aaa16847a080371e9e296c32d8003148e26341c0864501223e4c0c48385123234da00fc00f003e0014035401f800a00a4540867d003e16dc54485a1006607ec8768065131a291c1c081db14b60bc4017806f068a0c4c538810300b2068c48c406f8aaa1c243bb80fd0ae100be0178028803f00cc0fd8029148e19ec0188667003d01ae52d8033148e26340ed8381021a0bc4189870b00523ce47a08a89006e12143f980648067001452d8003001e2634538837d03b60194020865b00d600cc2ea8a7f00db4504545406b80522a0401784548067000c538864106fa427435287c10bba1c9c3b7803322721842019c0290b4216dc42640298066000c0148a46803300646c282351d150196033806516d5019e0028bc50042000c543834b186d01960028bc5001e0d141a48347186e32bc0388a8680c3087c774927c80bf169c71f8a11040d016e086805080b33d7427f80db0c6612c202bd1c50bfd013e0e78f63054100ce0198a8e801b04841c980590de600340aa8d82801b0e4c02b80590de63a1c027800d1d49013e02c86f302060e4c02b82bb02923f840278e1b1c8229643b189871efe0e8c79287270d6a1b6c39f8176801b033415581491fc2386c0068e4080b30e4c02b8155047e3a1c11a8d8280af074489f822080a3001402b8bd300d6014202bc0611895014654c805f00b2312c8788051161e012402b8cc880b32a64010805b17090146002805106ea3032028cbd300da2e14037864500ca33341a3805100b2332202fcccf000a2f4c1a4834f00bd01960328c4b00ce00845c2800517a601bc038d0f1009501be1a48cce80cf019c0028bd280cf2a64033806d80ca000c625406b8006019e1a38b8480cb0014030cbd3068a0d2c02fcb8500422a6202dc0051e05015e6658ccd00b6015c587405b8c82237454c8021170a0dfc02cc1e525d1015e66585a300ae021454c40578bc6190432b80211fe22e141c2909d06e63032015c02b16c9015639a86cc80a32a648788cca808f0d1c021c005179901061c58a5a806b00141284033800a11e2013d03d006d007e538834514b5003e007801d800a00ca007c00f0006001401e801f0b42009c59a801d0cc644fc273865b1e823d74852803716ca2da42428529008200d43cb87930ec23bcc26383291f350106001800521e2291c7a080370cc642945b48529166a196c5b5823b23de2dba01ac6010bc22dba00ec00f004e007c01e85c30006001459a8b6d0cbe1684337839b044a2dac2f180410ee21e4c1d680af00863d041b180370e2a1cbc0dd8b691b9a4744054801d0f9e27443ba803520e5009e01380399e8200da013c02721e244fc273850109fe00e4015864501c900e60028bc3068e2a12017c4ff150100b68e880390fa5009e01e802f001e007c01686450006011c0138c8b233603dc26f8c00804f15043228026808f007c0178541001e00f401686450b42011c0288c89004f13a40134051807a19148cd8a03070241d2023c39b0aaa19841a382f10c8a14a48e885e3008202a40238f2d0f9e1dc43c9848508ce11a43ba83ad015e180412281e503d20824278402f801e00bc0dd8ca0805f00f4007801f005a19842f1800f003e168401e864500a21a4c1c283a705761804017879480a319143e6802f8d4a0e040dd81af140100b62d08005112222545e3802f005a2f12017d1d103762f0a016c5e30aaa197432287cd0f9e1f443b987750d4e02bc28285810c020c1c0ee81e907ca00543d092b70dd9007e007867b0cca00dc326868109ce218c0018005007a46a4533802f003e2cd45b68b6516d2178c242852923a248543e683250f4215545b5402b800a2efc1a38a80803f003c00191a9005e299c33d8665006e1a042738863007a00ac6448c8b190e007c18591228057000c8d4802f14ce19ec33280370d02139c4318027804e039464f4027890a00140728bc3010e32841788555008d003e01e800f005601540168027186e428401b910500aa00145db8a67186a0d1c538852900a230c4274873880a3299c61a80bb016e30e2013c02b000a0d145e2800500560d1402a802d14ce2f0c1bc864500a22f1c4ec9295004d0156002923f000a2edc1a48c3e805b16840158645000a00b45db834714e216ec61b8c3900821dc403280ae8083178c32d8ef30e9e01046ce40478bc6196c3c086e50f9e0c9c6ce4041864e0912016c5a10c8a00141bc834506a2296c2dd8075178d00ae0028b4f10da21c459a834b069a) (ReplayFast.packedGroup 6 0x5e00e8aef00ca19042aa8017088a2d3c01f86850f7600bc0f2801f0e1601ac17a915b176e0bc43df8313093e01a4618401780ca2bbc010801f0bfa00fa00ac5550bc6195c00a88890afe10fc02b4015887a111c7964013803a00cc79c803c80230084004400d8cae178c2d185550eee1df405780150b010026001801e800f2db41a28c38800300043624003801e00240018025069e0d2c61f8009000e18d4006868125fe3ce40068225000a08841c9823f003100360038679001218d4332802b004a0d2c11280051862004461a893d001900460088f39004a0d2c61c8555000e199401b8009005630c424285a10c6a0c6408180cf109e30ba008c0670011001e00480671e7200941a58c391e7e13e401b8025001200ac1a58c310aaa009479f84e7001219ec2d0834b023630bc8cb89ed000e4a445774009804a006c1a58b4f00360094011806500122dbc568805f16d90026012801b0052089401185c50022009c2808f410b42001448c82db0bae005c0308031035206dc088815100120ee41ec81db0082014c7cc8705064a0cbc6f485110906004c5c3802d1721004e0478012804700941a78225004500c6112800505b6175c92e804f008a00ea014c025069e089401480239e72008a014c225000a0884012801b069e0d2c1128b4f0046089401881fb0472056c01340258052010c1ab8005176e000c0124029800a0094014800f232e272c79c8bc700ca001c9488adc80530094002802b001e2ef40328bbf1e720f2c7a08bc70bee00dc2d385550ee2046c779874f00522f22012c02500370d5400d400d801a0c62015d0611eb9006e0238225060a006c00780111e823ce401384e7068e0014032802b178e00dc2d38555005e046c56e80171779006e1a88005068e2eda008c4ff004d00262eb8fa90ce1001e1c1803e8003001406e80390002001c0048005107900260038001001220e4010834b101100260008007000a0d1441e4007801200844388005000e386436f86f900fe01ec4028345114d002e2f191c68013001c1be807d00f605cc004807f000a203c36c8f951dda204a004c005001207841a588a680130afc003837d00f601fc14680070df61b8470c400780361fa2000c91f003600d401c804d00b200044b285130f86002401090c9105a0d2c45640018036020403f85d10f1e1e343c186e30e921f448e6805b0fd2002c003800100fa020403d807f06fa106c826801112d205d41e980550225016e48f89272192226202cc05d00b2016c3f6405d8ffa2584497404d8072247c00d804d0ffa25ec1be92f50a2a251470c8643201d016e040807f06fa386436f86e30f0601b2026c04d1fea0192026c01b0f1e1b8c70c87e8807300e446840358a2e1f1448f401b8036016c01c801b11d601344418021006a20d2026c03900360d14475401b807206c4002801b009a02041c9805d00c62104443837b071634a4040807f118a1f644634063809a006c02e839301020e24694807d00fe0db439183710d09017603e88451172238c4468375071e3d9439187d51e8e4b7c293925511bd006e02e8063003601ec03f8005072605ec6dd406d8ba61864342406380da0014031406d87163e92031c88d0712221a02ec04d04ed006e02682771b4e01343238079030603540bf8fcd0012108c053818500350136026851925ea240c478891500b200f200dc01b025500e601c891f00a31404013403980a2240c00186470072017483387e88073009c2738009255e21c4322838100723d048918936807301f403d810d20021b743aa8ae700710176001800880b7001445a4059810201ec03f8e85202a1742028c0510006220a028c07d00fe1f7c465403f8aaa169c0c3402f86fe00ba013c681001e16f400f8681001e000c013803f0b423d3c0d7828b00ca15545688599030d009e00780651e9e1a042d08027007e16f400f81e30aaa29441a38bac807f016400f803f004e1a042d0913f1e9e01445f081e317660dcc0644051868e00fe89f800316d900b61d381bb070a41cc5b44027804e3cfc31a8103063244fc5b6802d004e44fc0d7803f0376016c510403f805a06bc02e802700a244fc340806300da04342748a2b007e1784514406da27e009c0168c8a80c716f4031810d068e265a031c347153901760138103227e40f402e90391985017679f863502060c6481e913f004e2e4c08681af1435009e0138059957e003a013cf3f0c6a040c18c8027005600b60818059001d009e0dd8027005a01740288063068e007a031cabf0079017679f863502060c645b4852909d212140288f3f0206193489f86811e9e017426387610ed6151a02ec13502ba47c41988c1b04b6088201fc52920da45aa016cf3f0c6a040c18c803f16d213a4016403f80a23cfc326810d0212043c0d782f11402178c242864309d214a48e88063007e48543e6846700ba1e843f483d080a33d3c0d7806f232206bc039807100de01b481e8f4f17a22f644e683810376014405b8bd480e701c4037913f1e9e2f5c08681af13a901c6081903880df040c7a78f3f0c6a0c6459a406d9e7e18d408183191e9e2cd4081806d00b31a0479f86330f9612c496185bd207a3d3c02c814f028d01b67a78bbf207a3d3c03680370d02168489f8f4f178e04344e58065177a06d42aa8099178501b608691971395)) (q (ReplayFast.packedGroup 3 0x4c0328641000232845e3801d0006003c00f91491e820c8460084df006d0006007801d00ca190432b80010006007c0108049112e456c2ee823f220a4272000c00900ca0064424800b002e0e6c01084450c820074352879f0f2a1f341a28add22b600f403580150bc618046ce82bd059200341c68f6b00010066032800b002e0074470802f00361f342d0834522b600642f38bc8803300748ad83450cae1a4400c8a671785006600e8529214200da005c01700422b4447087690f2a006401e806b00150066010801d157e3d0428084e7006e371c5b440178006005c00f8019001d006e035802e803300742bb915b0095) (ReplayFast.packedGroup 0 0x11003a000c02880130002001c0028bc6800f00040034003800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27549 : (runProg 6 (evenMask 217) (s27549,get4 s27549 0) p27549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h54 h63 h64 h76 h80 h87 h93 h94 h100 h109 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s27549 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4110,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z915 u114 114),(R (R Z4995 u36 36) u100 100),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1893 u45 45),(R (R (R Z5527 u36 36) u93 93) u100 100),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7216,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4292 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1078,(R (R Z5128 u36 36) u100 100),Z1078,Z1078⟩,⟨(R Z2082 u100 100),(R (R Z5660 u36 36) u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7587,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z436,(R (R Z4486 u36 36) u100 100),Z436,Z436⟩,⟨(R u121 Z1277 121),(R (R Z5251 u36 36) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2287 76),(R Z5847 u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3546⟩,⟨⟨(R u80 Z691 80),Z4724,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u62 Z1519 62),Z5371,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2635,Z6838,Z2635,Z2635⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4150,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u87 87),Z5037,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1959,(R Z5570 u93 93),Z1959,Z1959⟩,⟨(R u57 Z2945 57),Z7267,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z293,Z4334,Z293,Z293⟩,⟨(R Z1124 u94 94),Z5154,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2151,(R (R Z5688 u36 36) u100 100),Z2151,Z2151⟩,⟨Z3326,Z7683,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4508 u36 36) u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1342 28),Z5296,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u126 Z2391 126),Z6257,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3591⟩,⟨⟨(R u71 Z746 71),Z4924,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u28 Z1617 28),(R Z5403 u114 114),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2666,Z6905,Z2666,Z2666⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4199 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z984 28),Z5073,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1987 7),Z5599,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7366,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4380 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1195,(R Z5181 u114 114),Z1195,Z1195⟩,⟨Z2204,(R Z5748 u117 117),Z2204,Z2204⟩,⟨Z3384,Z7796,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z529 76),(R Z4568 u114 114),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1391 u92 92),(R Z5331 u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2454,Z6751,Z2454,Z2454⟩,Z3661⟩,⟨⟨(R u1 Z814 1),(R Z4948 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R (R Z5445 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2714 u114 114),Z6978,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4231 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1012,(R (R (R Z5103 u36 36) u93 93) u100 100),Z1012,Z1012⟩,⟨Z2024,Z5623,Z2024,Z2024⟩,⟨(R u57 Z3034 57),Z7538,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4436,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1227,(R (R (R Z5223 u36 36) u93 93) u100 100),Z1227,Z1227⟩,⟨Z2239,(R Z5796 u114 114),Z2239,Z2239⟩,⟨Z3456,Z7850,Z3456,Z3456⟩⟩,⟨⟨Z602,(R Z4651 u114 114),Z602,Z602⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5350,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R u57 Z2522 57),Z6809,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3719⟩,⟨⟨Z877,(R Z4972 u93 93),Z877,Z877⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5494 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u63 Z2827 63),Z7041,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4123,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R (R Z4999 u36 36) u100 100),Z935,Z935⟩,⟨(R u109 Z1902 109),(R (R Z5536 u93 93) u114 114),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2916,Z7221,Z2916,Z2916⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4316 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1087,(R (R Z5133 u36 36) u100 100),Z1087,Z1087⟩,⟨(R u57 Z2099 57),(R (R (R Z5666 u36 36) u100 100) u114 114),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3205 126),Z7602,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z450,(R (R (R Z4490 u36 36) u100 100) u114 114),Z450,Z450⟩,⟨(R u28 Z1291 28),(R (R Z5255 u36 36) u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z5855 u114 114),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3568⟩,⟨⟨(R u7 Z719 7),(R Z4907 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 Z1557 63),Z5377,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2649,Z6856,Z2649,Z2649⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4168 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z972 28),(R Z5047 u117 117),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1965,(R Z5579 u93 93),Z1965,Z1965⟩,⟨(R u121 Z2949 121),Z7287,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z297,(R Z4348 u114 114),Z297,Z297⟩,⟨(R u7 Z1132 7),Z5160,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2162 u46 46),(R (R (R Z5693 u36 36) u100 100) u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3337,Z7723,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z482 76),Z4528,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1347 28),Z5305,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u63 Z2407 63),Z6577,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3619⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z4933 u117 117),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1659,Z5415,Z1659,Z1659⟩,⟨Z2671,Z6928,Z2671,Z2671⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4205 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z988 28),Z5077,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1996 7),Z5608,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7388,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4408 u93 93) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1202,(R Z5188 u117 117),Z1202,Z1202⟩,⟨Z2213,(R Z5768 u114 114),Z2213,Z2213⟩,⟨Z3415,Z7813,Z3415,Z3415⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4582,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u28 Z1398 28),(R (R Z5336 u93 93) u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6761,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3677⟩,⟨⟨(R u65 Z843 65),Z4953,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1720,(R (R (R Z5450 u36 36) u100 100) u117 117),Z1720,Z1720⟩,⟨(R (R Z2718 u100 100) u114 114),Z6987,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4260 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1021 u92 92),(R Z5108 u93 93),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2050,Z5636,Z2050,Z2050⟩,⟨(R u121 Z3058 121),Z7559,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4456 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1231 u87 87),(R (R Z5229 u93 93) u114 114),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2243,(R Z5805 u114 114),Z2243,Z2243⟩,Z3489⟩,⟨⟨(R u109 Z632 109),Z4667,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1469 u61 61),(R (R Z5356 u36 36) u100 100),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2563,Z6813,Z2563,Z2563⟩,Z3759⟩,⟨⟨Z884,(R Z4976 u93 93),Z884,Z884⟩,⟨(R Z1788 u36 36),(R Z5510 u93 93),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2857,Z7112,Z2857,Z2857⟩,(R (R Z4075 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4132,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,(R Z5015 u114 114),Z943,Z943⟩,⟨Z1925,(R Z5546 u93 93),Z1925,Z1925⟩,⟨(R Z2926 u128 128),Z7226,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z269,(R (R Z4321 u36 36) u100 100),Z269,Z269⟩,⟨(R Z1100 u54 54),Z5141,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u121 Z2119 121),(R (R Z5670 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7615,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4496 u36 36) u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1305,(R Z5271 u114 114),Z1305,Z1305⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z5864 u117 117),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3579⟩,⟨⟨(R u7 Z725 7),Z4911,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1585,(R Z5384 u114 114),Z1585,Z1585⟩,⟨Z2658,Z6874,Z2658,Z2658⟩,Z3823⟩⟩,⟨⟨⟨Z35,Z4180,Z35,Z35⟩,⟨Z976,Z5057,Z976,Z976⟩,⟨Z1973,(R (R Z5588 u36 36) u100 100),Z1973,Z1973⟩,⟨(R u121 Z2955 121),Z7292,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4360,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R Z5172 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2186,(R (R (R Z5698 u36 36) u100 100) u117 117),Z2186,Z2186⟩,⟨Z3352,Z7730,Z3352,Z3352⟩⟩,⟨⟨Z486,(R Z4540 u117 117),Z486,Z486⟩,⟨Z1358,(R Z5313 u93 93),Z1358,Z1358⟩,⟨(R u109 Z2428 109),Z6714,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3635⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4939,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u65 Z1689 65),(R (R Z5425 u93 93) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2679,Z6954,Z2679,Z2679⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4212,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z997,(R Z5084 u117 117),Z997,Z997⟩,⟨(R u71 Z2012 71),(R Z5613 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),Z7490,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4423 u36 36) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1207,(R (R Z5196 u36 36) u100 100),Z1207,Z1207⟩,⟨Z2223,(R (R Z5775 u114 114) u117 117),Z2223,Z2223⟩,⟨Z3425,Z7831,Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4598 u114 114),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u28 Z1405 28),Z5341,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R Z2501 u128 128),Z6774,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3707⟩,⟨⟨(R u65 Z851 65),Z4959,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1735 u36 36),Z5464,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7008,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z4267 u36 36) u100 100),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1046,(R (R Z5115 u36 36) u100 100),Z1046,Z1046⟩,⟨Z2070,(R Z5648 u117 117),Z2070,Z2070⟩,⟨(R u28 Z3080 28),Z7566,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4471 u36 36) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z5238,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2271,(R Z5812 u117 117),Z2271,Z2271⟩,Z3503⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4683 u114 114),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u62 Z1504 62),(R (R Z5360 u36 36) u100 100),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2584,Z6817,Z2584,Z2584⟩,Z3775⟩,⟨⟨Z895,Z4981,Z895,Z895⟩,⟨Z1805,(R (R Z5515 u93 93) u114 114),Z1805,Z1805⟩,⟨(R (R Z2876 u87 87) u127 127),Z7150,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4142 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R Z5023 u114 114),Z958,Z958⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5553 u93 93) u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2935 57),Z7259,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z289,Z4327,Z289,Z289⟩,⟨Z1114,Z5150,Z1114,Z1114⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R (R Z5676 u36 36) u100 100) u117 117),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3317,Z7639,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4503 u36 36) u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5281 u117 117),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6053,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3585⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4918,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5397 u114 114),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2662,Z6880,Z2662,Z2662⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4191,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,Z5063,Z980,Z980⟩,⟨Z1977,(R (R Z5593 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u121 Z2962 121),Z7332,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4371 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z5176,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,(R (R (R Z5703 u36 36) u100 100) u117 117),Z2194,Z2194⟩,⟨Z3372,Z7775,Z3372,Z3372⟩⟩,⟨⟨(R Z515 u12 12),Z4556,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1384,(R Z5327 u93 93),Z1384,Z1384⟩,⟨Z2434,Z6734,Z2434,Z2434⟩,Z3645⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4943,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u65 Z1698 65),(R Z5437 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2699,Z6962,Z2699,Z2699⟩,Z3868⟩⟩,⟨⟨⟨Z87,Z4218,Z87,Z87⟩,⟨Z1003,Z5089,Z1003,Z1003⟩,⟨(R u71 Z2019 71),(R Z5619 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7510,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z364 71),Z4428,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,Z5203,Z1222,Z1222⟩,⟨Z2235,Z5781,Z2235,Z2235⟩,⟨Z3451,Z7844,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z587 76),Z4610,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5346 u114 114),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u57 Z2515 57),Z6798,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3713⟩,⟨⟨Z859,(R (R (R Z4967 u36 36) u93 93) u100 100),Z859,Z859⟩,⟨(R (R Z1759 u100 100) u114 114),Z5470,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u126 Z2818 126),Z7029,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4055⟩⟩,⟨⟨⟨Z194,Z4276,Z194,Z194⟩,⟨(R (R Z1074 u93 93) u117 117),Z5120,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2078 u100 100),(R (R Z5656 u36 36) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3105,Z7580,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4475 u36 36) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),Z5245,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u76 Z2278 76),(R Z5840 u114 114),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3531⟩,⟨⟨(R u80 Z679 80),Z4704,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u62 Z1513 62),Z5366,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2616,Z6833,Z2616,Z2616⟩,Z3782⟩,⟨⟨Z907,Z4988,Z907,Z907⟩,⟨(R Z1815 u100 100),(R (R (R Z5522 u36 36) u93 93) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2885,Z7179,Z2885,Z2885⟩,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4111,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z916 u114 114),(R (R (R Z4996 u36 36) u100 100) u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1895 u45 45),(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7218,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4307,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R (R Z5129 u36 36) u100 100),Z1079,Z1079⟩,⟨Z2083,(R (R Z5661 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u62 Z3190 62),Z7598,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z440,(R (R Z4487 u36 36) u100 100),Z440,Z440⟩,⟨(R Z1282 u93 93),(R (R (R Z5252 u36 36) u100 100) u114 114),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2289 u100 100),(R Z5848 u117 117),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3547⟩,⟨⟨(R u80 Z693 80),Z4904,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u62 Z1520 62),Z5373,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2637,Z6852,Z2637,Z2637⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4152,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u87 87),(R (R Z5043 u114 114) u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1960,(R (R Z5572 u93 93) u114 114),Z1960,Z1960⟩,⟨(R u57 Z2946 57),Z7270,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z294,Z4344,Z294,Z294⟩,⟨(R Z1126 u94 94),Z5155,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2157 u46 46),(R (R (R Z5689 u36 36) u100 100) u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3328,Z7687,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z479 76),Z4516,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1343 28),(R Z5300 u114 114),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u126 Z2393 126),Z6386,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3596⟩,⟨⟨(R u71 Z748 71),(R (R Z4925 u36 36) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5405 u114 114),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2667,Z6913,Z2667,Z2667⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4200 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z985 28),(R Z5074 u93 93),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1990 7),Z5603,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7367,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4382 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1196,(R Z5183 u117 117),Z1196,Z1196⟩,⟨Z2207,Z5756,Z2207,Z2207⟩,⟨Z3385,Z7808,Z3385,Z3385⟩⟩,⟨⟨Z535,Z4570,Z535,Z535⟩,⟨(R Z1392 u92 92),(R Z5333 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2459,Z6753,Z2459,Z2459⟩,Z3663⟩,⟨⟨(R u1 Z817 1),Z4949,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,(R (R Z5447 u36 36) u100 100),Z1706,Z1706⟩,⟨(R (R Z2715 u100 100) u114 114),Z6979,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4232 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1017 u92 92),(R Z5104 u93 93),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2030,(R Z5632 u114 114),Z2030,Z2030⟩,⟨(R u121 Z3046 121),Z7542,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4443,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1228,(R Z5225 u93 93),Z1228,Z1228⟩,⟨Z2240,Z5799,Z2240,Z2240⟩,⟨Z3458,Z7851,Z3458,Z3458⟩⟩,⟨⟨Z605,Z4656,Z605,Z605⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R Z5352 u36 36) u100 100),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u121 Z2547 121),Z6810,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3722⟩,⟨⟨Z879,(R (R Z4973 u93 93) u114 114),Z879,Z879⟩,⟨Z1765,(R Z5496 u114 114),Z1765,Z1765⟩,⟨(R u63 Z2830 63),Z7051,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4124,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,(R (R Z5000 u36 36) u100 100),Z938,Z938⟩,⟨(R u109 Z1908 109),(R Z5542 u93 93),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2917,Z7222,Z2917,Z2917⟩⟩,⟨⟨Z247,Z4318,Z247,Z247⟩,⟨Z1088,(R (R (R Z5134 u36 36) u100 100) u117 117),Z1088,Z1088⟩,⟨(R u121 Z2112 121),(R (R Z5667 u36 36) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3207 126),Z7603,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z458,(R (R (R Z4491 u36 36) u100 100) u114 114),Z458,Z458⟩,⟨(R u28 Z1299 28),(R (R Z5256 u36 36) u100 100),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R u109 Z2344 109) u125 125),(R (R Z5857 u114 114) u117 117),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3570⟩,⟨⟨(R u7 Z720 7),Z4908,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1560 63),Z5379,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2652,Z6862,Z2652,Z2652⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4172,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,Z5048,Z973,Z973⟩,⟨Z1968,(R (R Z5582 u93 93) u117 117),Z1968,Z1968⟩,⟨(R u121 Z2951 121),Z7288,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z298,Z4352,Z298,Z298⟩,⟨(R u7 Z1135 7),(R Z5161 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,(R (R (R (R Z5694 u36 36) u100 100) u114 114) u117 117),Z2177,Z2177⟩,⟨Z3339,Z7725,Z3339,Z3339⟩⟩,⟨⟨Z483,(R Z4531 u114 114),Z483,Z483⟩,⟨(R u28 Z1349 28),(R Z5307 u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u63 Z2418 63),Z6581,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3620⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4935,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u1 Z1663 1),(R Z5418 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2673,Z6947,Z2673,Z2673⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4206 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,Z5078,Z989,Z989⟩,⟨(R u7 Z1997 7),Z5610,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7392,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4415 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1203,Z5190,Z1203,Z1203⟩,⟨Z2217,Z5769,Z2217,Z2217⟩,⟨Z3418,Z7814,Z3418,Z3418⟩⟩,⟨⟨(R u76 Z574 76),Z4584,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1399 28),(R Z5337 u93 93),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6766,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3679⟩,⟨⟨(R u65 Z845 65),(R (R Z4954 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,(R (R Z5451 u36 36) u100 100),Z1729,Z1729⟩,⟨Z2735,Z6988,Z2735,Z2735⟩,Z3881⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4264,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1022 u92 92),(R (R Z5109 u93 93) u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R Z2053 u36 36),(R Z5641 u114 114),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z3059 121),Z7561,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4463,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1232 u87 87),(R (R Z5231 u93 93) u117 117),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2245,Z5808,Z2245,Z2245⟩,Z3498⟩,⟨⟨(R Z646 u93 93),Z4668,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1470 u61 61),(R (R (R Z5357 u36 36) u100 100) u114 114),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2576,Z6814,Z2576,Z2576⟩,Z3760⟩,⟨⟨Z885,(R Z4977 u93 93),Z885,Z885⟩,⟨(R Z1789 u36 36),(R Z5511 u93 93),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z7114,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R (R Z4076 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4135 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z945,Z5016,Z945,Z945⟩,⟨Z1928,(R Z5548 u93 93),Z1928,Z1928⟩,⟨(R Z2928 u128 128),Z7234,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z270,(R (R Z4322 u36 36) u100 100),Z270,Z270⟩,⟨(R Z1101 u54 54),(R Z5144 u117 117),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5673 u36 36) u100 100),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7627,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4498 u36 36) u100 100) u117 117),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1313,Z5272,Z1313,Z1313⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5866,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3581⟩,⟨⟨(R Z728 u16 16),Z4914,(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5385,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2659,Z6877,Z2659,Z2659⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4181,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z977,(R Z5059 u93 93),Z977,Z977⟩,⟨Z1974,(R (R Z5589 u36 36) u100 100),Z1974,Z1974⟩,⟨(R u121 Z2956 121),Z7308,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4362,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z5173,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,(R (R Z5699 u36 36) u100 100),Z2187,Z2187⟩,⟨Z3353,Z7732,Z3353,Z3353⟩⟩,⟨⟨Z491,Z4548,Z491,Z491⟩,⟨Z1367,Z5314,Z1367,Z1367⟩,⟨(R u109 Z2429 109),Z6715,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3639⟩,⟨⟨(R u80 Z798 80),(R (R Z4940 u36 36) u100 100),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u65 Z1692 65),(R Z5426 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2681,Z6955,Z2681,Z2681⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4214,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z999,Z5085,Z999,Z999⟩,⟨(R u71 Z2013 71),Z5614,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3021 57),Z7499,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4424 u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1219,Z5199,Z1219,Z1219⟩,⟨Z2230,(R Z5776 u114 114),Z2230,Z2230⟩,⟨Z3427,Z7832,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z581 76),Z4602,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1407 28),Z5342,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2507,Z6778,Z2507,Z2507⟩,Z3708⟩,⟨⟨(R u65 Z853 65),(R Z4960 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1736 u36 36),Z5466,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7012,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3885⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4268 u36 36) u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1070 u87 87) u93 93),Z5116,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2072,Z5650,Z2072,Z2072⟩,⟨(R u28 Z3081 28),Z7567,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4472 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z5240,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2272 76),Z5814,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3505⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4684 u114 114),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u62 Z1507 62),(R (R Z5361 u36 36) u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2585 u54 54),Z6818,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3776⟩,⟨⟨Z901,Z4982,Z901,Z901⟩,⟨Z1808,(R Z5518 u93 93),Z1808,Z1808⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7168,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4143 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u87 87),Z5024,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5556 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z7261,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z290,Z4328,Z290,Z290⟩,⟨Z1115,(R Z5151 u114 114),Z1115,Z1115⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5677 u36 36) u100 100),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3319,Z7641,Z3319,Z3319⟩⟩,⟨⟨Z472,(R (R Z4504 u36 36) u100 100),Z472,Z472⟩,⟨(R Z1339 u94 94),Z5283,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2386 126),Z6065,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3586⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4919,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1606,Z5398,Z1606,Z1606⟩,⟨Z2663,Z6883,Z2663,Z2663⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4192,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z981 28),Z5064,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1981 7),(R (R (R Z5594 u36 36) u100 100) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),Z7336,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4372 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R Z5178 u114 114),Z1182,Z1182⟩,⟨Z2196,(R (R Z5705 u36 36) u100 100),Z2196,Z2196⟩,⟨Z3373,Z7781,Z3373,Z3373⟩⟩,⟨⟨Z519,Z4562,Z519,Z519⟩,⟨(R Z1388 u92 92),(R (R (R Z5328 u36 36) u93 93) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u109 Z2438 109),Z6736,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3647⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4945,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u65 Z1700 65),Z5441,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2701,Z6973,Z2701,Z2701⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4220,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1006,(R (R Z5090 u36 36) u100 100),Z1006,Z1006⟩,⟨(R u71 Z2021 71),Z5620,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7518,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4432,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1223,Z5206,Z1223,Z1223⟩,⟨Z2236,(R Z5783 u117 117),Z2236,Z2236⟩,⟨Z3452,Z7845,Z3452,Z3452⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4614,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u28 Z1416 28),Z5347,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u57 Z2516 57),Z6804,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3715⟩,⟨⟨Z864,(R Z4968 u93 93),Z864,Z864⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5475 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2821 u114 114) u117 117),Z7031,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,Z4056⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4278,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5123 u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R Z2079 u100 100),(R (R (R Z5657 u36 36) u100 100) u114 114),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7582,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4476 u36 36) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R (R Z5247 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2280,(R Z5841 u114 114),Z2280,Z2280⟩,Z3533⟩,⟨⟨(R u80 Z680 80),(R Z4711 u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u62 Z1515 62),(R Z5367 u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2619,Z6834,Z2619,Z2619⟩,Z3783⟩,⟨⟨(R Z912 u114 114),Z4989,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1816 u100 100),(R (R (R Z5523 u36 36) u93 93) u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2888,Z7185,Z2888,Z2888⟩,(R Z4099 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4115,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R (R Z4997 u36 36) u100 100),Z917,Z917⟩,⟨Z1898,(R (R (R Z5529 u36 36) u93 93) u100 100),Z1898,Z1898⟩,⟨Z2908,Z7219,Z2908,Z2908⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4308,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1081,(R (R Z5131 u36 36) u100 100),Z1081,Z1081⟩,⟨(R u57 Z2086 57),(R (R Z5663 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7599,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z446,(R (R Z4488 u36 36) u100 100),Z446,Z446⟩,⟨Z1288,(R (R Z5253 u36 36) u100 100),Z1288,Z1288⟩,⟨(R u109 Z2336 109),Z5850,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3550⟩,⟨⟨(R Z703 u94 94),Z4905,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1553,Z5375,Z1553,Z1553⟩,⟨Z2643,Z6854,Z2643,Z2643⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4154,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R Z5044 u114 114),Z970,Z970⟩,⟨Z1961,(R (R Z5574 u93 93) u114 114),Z1961,Z1961⟩,⟨(R u57 Z2947 57),Z7283,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z295,(R Z4346 u114 114),Z295,Z295⟩,⟨(R Z1127 u94 94),Z5158,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2159 u46 46),(R (R Z5690 u36 36) u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3331,Z7701,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z480 76),Z4520,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1344 28),(R Z5301 u114 114),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u126 Z2394 126),Z6457,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3613⟩,⟨⟨(R u71 Z751 71),Z4927,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u80 Z1640 80),Z5410,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2668,Z6915,Z2668,Z2668⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4203,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z986,Z5075,Z986,Z986⟩,⟨(R u7 Z1993 7),Z5605,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7373,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4399 u93 93) u114 114),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1197,Z5184,Z1197,Z1197⟩,⟨Z2210,(R Z5757 u117 117),Z2210,Z2210⟩,⟨Z3388,Z7810,Z3388,Z3388⟩⟩,⟨⟨Z538,(R Z4575 u117 117),Z538,Z538⟩,⟨(R u28 Z1395 28),(R (R Z5334 u93 93) u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6755,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3671⟩,⟨⟨(R u1 Z823 1),Z4950,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R (R (R Z5448 u36 36) u100 100) u114 114),Z1712,Z1712⟩,⟨(R (R Z2716 u100 100) u114 114),Z6980,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4248,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1018 u92 92),(R Z5105 u93 93),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2038,(R Z5634 u117 117),Z2038,Z2038⟩,⟨(R u121 Z3047 121),Z7553,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4447 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1229 u87 87),(R Z5226 u93 93),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2241,(R Z5802 u114 114),Z2241,Z2241⟩,Z3467⟩,⟨⟨(R Z621 u45 45),(R Z4659 u117 117),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1448,(R (R Z5353 u36 36) u100 100),Z1448,Z1448⟩,⟨(R u121 Z2548 121),Z6811,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3753⟩,⟨⟨Z882,(R Z4974 u93 93),Z882,Z882⟩,⟨Z1779,Z5501,Z1779,Z1779⟩,⟨Z2832,Z7084,Z2832,Z2832⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4128,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,Z5012,Z940,Z940⟩,⟨(R Z1920 u117 117),(R Z5544 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2923,Z7223,Z2923,Z2923⟩⟩,⟨⟨Z267,Z4319,Z267,Z267⟩,⟨Z1097,(R (R Z5135 u36 36) u100 100),Z1097,Z1097⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R (R Z5668 u36 36) u100 100) u117 117),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7604,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z459,(R (R (R Z4492 u36 36) u100 100) u114 114),Z459,Z459⟩,⟨(R u28 Z1300 28),(R Z5262 u114 114),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R (R u109 Z2345 109) u125 125),(R (R Z5858 u114 114) u117 117),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3574⟩,⟨⟨(R u7 Z722 7),(R (R Z4909 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1563 63),Z5380,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2655,Z6866,Z2655,Z2655⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4175 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z974,(R Z5052 u117 117),Z974,Z974⟩,⟨Z1971,(R Z5584 u93 93),Z1971,Z1971⟩,⟨(R u121 Z2952 121),Z7290,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4355 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),Z5162,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2183,(R (R (R Z5695 u36 36) u100 100) u114 114),Z2183,Z2183⟩,⟨Z3341,Z7728,Z3341,Z3341⟩⟩,⟨⟨Z484,(R Z4532 u114 114),Z484,Z484⟩,⟨(R u28 Z1350 28),(R Z5308 u117 117),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u63 Z2420 63),Z6694,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3632⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4937,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u1 Z1666 1),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2675,Z6951,Z2675,Z2675⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4207 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z990 28),Z5081,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2007 71),(R Z5611 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,Z7393,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z340 7),(R Z4416 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1204,(R Z5194 u93 93),Z1204,Z1204⟩,⟨Z2220,Z5771,Z2220,Z2220⟩,⟨Z3420,Z7822,Z3420,Z3420⟩⟩,⟨⟨(R u76 Z576 76),Z4594,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1401 28),(R Z5338 u93 93),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u80 Z2487 80),Z6767,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3689⟩,⟨⟨(R u65 Z847 65),Z4956,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1732,(R (R Z5452 u36 36) u100 100),Z1732,Z1732⟩,⟨(R (R Z2740 u54 54) u61 61),Z6990,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4265 u36 36) u100 100),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1023,(R Z5112 u93 93),Z1023,Z1023⟩,⟨Z2059,(R Z5643 u117 117),Z2059,Z2059⟩,⟨(R u121 Z3060 121),Z7562,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4464,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1233 u87 87),(R Z5233 u93 93),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2248,Z5809,Z2248,Z2248⟩,Z3500⟩,⟨⟨Z652,(R (R Z4679 u114 114) u117 117),Z652,Z652⟩,⟨(R Z1471 u61 61),(R (R Z5358 u36 36) u100 100),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2581 u54 54),Z6815,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3762⟩,⟨⟨Z891,(R (R Z4979 u36 36) u100 100),Z891,Z891⟩,⟨Z1802,(R Z5512 u93 93),Z1802,Z1802⟩,⟨(R (R Z2874 u87 87) u117 117),Z7126,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4140,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z947,Z5018,Z947,Z947⟩,⟨Z1931,(R Z5549 u93 93),Z1931,Z1931⟩,⟨(R Z2929 u128 128),Z7246,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z271,(R (R Z4323 u36 36) u100 100),Z271,Z271⟩,⟨(R Z1102 u54 54),Z5146,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u121 Z2123 121),(R (R (R Z5674 u36 36) u100 100) u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7628,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z466 u12 12),(R (R (R Z4499 u36 36) u100 100) u117 117),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1322,Z5274,Z1322,Z1322⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z5869 u117 117),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3582⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4915 u114 114),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5387,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2660,Z6878,Z2660,Z2660⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4183,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z978 28),Z5060,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1975,(R (R Z5591 u36 36) u100 100),Z1975,Z1975⟩,⟨(R u121 Z2957 121),Z7316,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4363,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R Z5174 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2188,(R (R Z5700 u36 36) u100 100),Z2188,Z2188⟩,⟨Z3355,Z7772,Z3355,Z3355⟩⟩,⟨⟨Z493,Z4554,Z493,Z493⟩,⟨Z1378,(R (R Z5315 u36 36) u100 100),Z1378,Z1378⟩,⟨(R u109 Z2431 109),Z6718,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3641⟩,⟨⟨(R u80 Z800 80),Z4941,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u65 Z1694 65),(R Z5429 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2684,Z6957,Z2684,Z2684⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4215,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1000,Z5086,Z1000,Z1000⟩,⟨(R u71 Z2016 71),Z5615,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),Z7506,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4425,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1220,Z5201,Z1220,Z1220⟩,⟨Z2232,(R Z5777 u114 114),Z2232,Z2232⟩,⟨Z3428,Z7838,Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4604,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u28 Z1409 28),Z5343,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u57 Z2509 57),Z6793,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3710⟩,⟨⟨(R u65 Z854 65),Z4961,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,(R Z5467 u114 114),Z1743,Z1743⟩,⟨(R u126 Z2812 126),Z7023,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3886⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4272,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5117,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2076,(R (R Z5653 u36 36) u100 100),Z2076,Z2076⟩,⟨(R u28 Z3091 28),Z7569,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4473 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z5241 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2274,(R Z5838 u114 114),Z2274,Z2274⟩,Z3509⟩,⟨⟨(R Z677 u46 46),(R Z4688 u114 114),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 Z1509 62),Z5363,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2586 u54 54),Z6824,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3778⟩,⟨⟨Z902,(R Z4985 u114 114),Z902,Z902⟩,⟨(R Z1813 u100 100),(R Z5519 u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2878,Z7172,Z2878,Z2878⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4144 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u87 87),(R Z5025 u117 117),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5557 u93 93),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z7262,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z291,Z4330,Z291,Z291⟩,⟨Z1118,Z5152,Z1118,Z1118⟩,⟨Z2136,(R (R Z5678 u36 36) u100 100),Z2136,Z2136⟩,⟨Z3321,Z7659,Z3321,Z3321⟩⟩,⟨⟨Z473,(R (R Z4506 u36 36) u100 100),Z473,Z473⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5292 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u126 Z2388 126),Z6133,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3587⟩,⟨⟨(R u71 Z742 71),Z4921,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u28 Z1607 28),Z5400,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2664,Z6889,Z2664,Z2664⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4195,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,Z5066,Z982,Z982⟩,⟨(R u7 Z1984 7),(R (R Z5595 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7337,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4374 u36 36) u93 93) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1191,(R (R Z5179 u114 114) u117 117),Z1191,Z1191⟩,⟨Z2198,(R Z5711 u114 114),Z2198,Z2198⟩,⟨Z3375,Z7790,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z522 76),Z4563,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1389 u92 92),(R Z5329 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u109 Z2440 109),Z6737,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3649⟩,⟨⟨(R u80 Z808 80),(R Z4946 u114 114),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u65 Z1701 65),(R (R Z5443 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2710,Z6975,Z2710,Z2710⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4228,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1008,Z5100,Z1008,Z1008⟩,⟨(R u71 Z2022 71),(R Z5621 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),Z7520,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4434,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1225,(R (R Z5210 u36 36) u100 100),Z1225,Z1225⟩,⟨Z2237,(R Z5784 u117 117),Z2237,Z2237⟩,⟨Z3454,Z7848,Z3454,Z3454⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4615,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 (R Z1417 u12 12) 28),(R Z5348 u117 117),(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R u57 Z2518 57),Z6806,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3716⟩,⟨⟨Z873,(R Z4969 u93 93),Z873,Z873⟩,⟨(R (R Z1762 u100 100) u114 114),Z5479,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2825,Z7032,Z2825,Z2825⟩,Z4060⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4280,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,Z5125,Z1076,Z1076⟩,⟨Z2080,(R (R Z5658 u36 36) u100 100),Z2080,Z2080⟩,⟨(R (R Z3120 u92 92) u128 128),Z7584,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4478 u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R (R Z5248 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u76 Z2281 76),Z5844,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3534⟩,⟨⟨Z683,(R Z4712 u117 117),Z683,Z683⟩,⟨(R u62 Z1516 62),Z5368,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2632,Z6835,Z2632,Z2632⟩,Z3784⟩,⟨⟨(R Z913 u114 114),(R (R Z4992 u36 36) u100 100),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1817,(R (R (R Z5525 u36 36) u93 93) u100 100),Z1817,Z1817⟩,⟨Z2897,Z7186,Z2897,Z2897⟩,(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4116,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R (R (R Z4998 u36 36) u100 100) u117 117),Z926,Z926⟩,⟨(R u109 Z1899 109),(R (R (R Z5530 u36 36) u93 93) u100 100),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2911,Z7220,Z2911,Z2911⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4315 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R (R (R Z5132 u36 36) u100 100) u114 114),Z1082,Z1082⟩,⟨(R u57 Z2097 57),(R (R Z5665 u36 36) u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3204 126),Z7601,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z447,(R (R (R Z4489 u36 36) u100 100) u114 114),Z447,Z447⟩,⟨(R u28 Z1290 28),(R (R (R Z5254 u36 36) u100 100) u117 117),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u109 Z2339 109),(R Z5854 u114 114),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3566⟩,⟨⟨(R u7 Z716 7),Z4906,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1554,(R Z5376 u114 114),Z1554,Z1554⟩,⟨Z2646,Z6855,Z2646,Z2646⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4156,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,(R Z5045 u114 114),Z971,Z971⟩,⟨Z1962,(R (R Z5575 u93 93) u114 114),Z1962,Z1962⟩,⟨(R (R u57 Z2948 57) u61 61),Z7285,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z296,(R Z4347 u114 114),Z296,Z296⟩,⟨(R Z1128 u94 94),(R Z5159 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2161 u46 46),(R (R Z5691 u36 36) u100 100),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3335,Z7708,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z481 76),Z4527,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1346 28),(R Z5303 u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2401,Z6489,Z2401,Z2401⟩,Z3615⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4931 u114 114),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5413 u117 117),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2670,Z6920,Z2670,Z2670⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4204,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z987 28),(R (R Z5076 u36 36) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1995 7),Z5606,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7384,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4407 u93 93) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1200,Z5185,Z1200,Z1200⟩,⟨Z2212,Z5758,Z2212,Z2212⟩,⟨Z3390,Z7812,Z3390,Z3390⟩⟩,⟨⟨Z545,(R Z4576 u117 117),Z545,Z545⟩,⟨(R u28 Z1396 28),(R Z5335 u93 93),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6760,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3675⟩,⟨⟨(R u65 Z840 65),(R Z4952 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1717,(R (R Z5449 u36 36) u100 100),Z1717,Z1717⟩,⟨(R Z2717 u100 100),Z6981,(R Z2717 u100 100),(R Z2717 u100 100)⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4256,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1020 u92 92),(R Z5106 u93 93),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2044,Z5635,Z2044,Z2044⟩,⟨(R u121 Z3048 121),Z7557,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,(R Z4448 u114 114),Z387,Z387⟩,⟨(R Z1230 u87 87),(R Z5228 u93 93),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2242,(R Z5804 u114 114),Z2242,Z2242⟩,Z3488⟩,⟨⟨(R u109 Z629 109),Z4666,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1461,(R (R Z5354 u36 36) u100 100),Z1461,Z1461⟩,⟨(R (R Z2556 u114 114) u117 117),Z6812,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3756⟩,⟨⟨Z883,(R (R Z4975 u93 93) u117 117),Z883,Z883⟩,⟨(R Z1787 u36 36),(R (R (R Z5509 u36 36) u93 93) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2836 63),Z7091,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4074 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4131,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z941,Z5014,Z941,Z941⟩,⟨Z1924,(R (R Z5545 u93 93) u114 114),Z1924,Z1924⟩,⟨(R Z2925 u128 128),Z7224,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z268,Z4320,Z268,Z268⟩,⟨(R Z1098 u54 54),(R (R Z5136 u36 36) u100 100),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u121 Z2117 121),(R (R Z5669 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 Z3231 63),Z7607,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z460,(R (R Z4494 u36 36) u100 100),Z460,Z460⟩,⟨(R u28 Z1302 28),Z5270,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5860 u114 114),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3577⟩,⟨⟨(R u7 Z723 7),Z4910,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1566 63),Z5383,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2657,Z6869,Z2657,Z2657⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4176 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z975 28),Z5054,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1972,(R (R Z5587 u36 36) u100 100),Z1972,Z1972⟩,⟨(R u121 Z2953 121),Z7291,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4356 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),Z5163,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2185,(R (R (R Z5696 u36 36) u100 100) u114 114),Z2185,Z2185⟩,⟨Z3351,Z7729,Z3351,Z3351⟩⟩,⟨⟨Z485,(R Z4539 u117 117),Z485,Z485⟩,⟨(R u28 Z1351 28),Z5310,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R Z2423 u45 45),Z6709,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3633⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z4938 u93 93),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u1 Z1672 1),(R Z5424 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2677,Z6953,Z2677,Z2677⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4208 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z993,(R Z5082 u114 114),Z993,Z993⟩,⟨(R u71 Z2010 71),Z5612,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7394,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4422 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1205,Z5195,Z1205,Z1205⟩,⟨Z2222,Z5772,Z2222,Z2222⟩,⟨Z3422,Z7827,Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4596,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u28 Z1403 28),(R (R Z5340 u36 36) u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u80 Z2489 80),Z6768,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3696⟩,⟨⟨(R u65 Z849 65),Z4957,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1734 u36 36),(R Z5458 u114 114),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7001,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4266 u36 36) u100 100),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1032,(R Z5113 u93 93),Z1032,Z1032⟩,⟨Z2064,Z5645,Z2064,Z2064⟩,⟨Z3071,Z7563,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4470 u36 36) u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1235,(R (R Z5235 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2254,(R Z5811 u117 117),Z2254,Z2254⟩,Z3501⟩,⟨⟨Z657,(R (R Z4680 u114 114) u117 117),Z657,Z657⟩,⟨(R Z1472 u61 61),(R (R (R Z5359 u36 36) u100 100) u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2582 u54 54),Z6816,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3763⟩,⟨⟨Z892,Z4980,Z892,Z892⟩,⟨Z1803,(R Z5514 u93 93),Z1803,Z1803⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z7148,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4141 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,Z5022,Z952,Z952⟩,⟨Z1937,(R Z5552 u93 93),Z1937,Z1937⟩,⟨(R Z2930 u128 128),Z7257,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z287,(R (R Z4324 u36 36) u100 100),Z287,Z287⟩,⟨Z1103,Z5148,Z1103,Z1103⟩,⟨(R u121 Z2125 121),(R (R Z5675 u36 36) u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7632,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4502 u36 36) u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5275,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6022,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3583⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4916,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5388,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2661,Z6879,Z2661,Z2661⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4184,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z979 28),(R (R Z5061 u36 36) u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1976,(R (R (R Z5592 u36 36) u100 100) u114 114),Z1976,Z1976⟩,⟨(R u121 Z2961 121),Z7330,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4364,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),Z5175,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,(R (R (R Z5702 u36 36) u100 100) u117 117),Z2189,Z2189⟩,⟨Z3357,Z7774,Z3357,Z3357⟩⟩,⟨⟨(R Z514 u12 12),Z4555,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1381,Z5325,Z1381,Z1381⟩,⟨Z2432,Z6719,Z2432,Z2432⟩,Z3642⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z4942,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u65 Z1695 65),(R (R Z5431 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2697,Z6959,Z2697,Z2697⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4216,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1002,(R Z5088 u93 93),Z1002,Z1002⟩,⟨(R u71 Z2018 71),Z5618,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7508,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4427,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1221,(R Z5202 u114 114),Z1221,Z1221⟩,⟨Z2233,Z5780,Z2233,Z2233⟩,⟨Z3441,Z7842,Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4608 u117 117),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u28 Z1412 28),Z5345,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u57 Z2512 57),Z6795,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3712⟩,⟨⟨(R u65 Z856 65),(R Z4966 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,Z5468,Z1756,Z1756⟩,⟨(R u126 Z2813 126),Z7027,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4052⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4274,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5118,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R Z2077 u100 100),(R (R Z5654 u36 36) u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R Z3092 u64 64),Z7576,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4474 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1253 57),Z5242,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u76 Z2275 76),(R (R Z5839 u114 114) u117 117),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3519⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z4702,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u62 Z1510 62),Z5364,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2613,Z6831,Z2613,Z2613⟩,Z3780⟩,⟨⟨Z904,Z4986,Z904,Z904⟩,⟨(R Z1814 u100 100),(R (R (R Z5521 u36 36) u93 93) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2884,Z7175,Z2884,Z2884⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z967,(R Z5036 u114 114),Z967,Z967⟩,⟨Z1956,(R (R Z5566 u93 93) u114 114),Z1956,Z1956⟩,⟨(R u57 Z2941 57),Z7264,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z292,Z4332,Z292,Z292⟩,⟨(R Z1123 u94 94),(R Z5153 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2145,(R (R (R Z5687 u36 36) u100 100) u114 114),Z2145,Z2145⟩,⟨Z3323,Z7680,Z3323,Z3323⟩⟩,⟨⟨Z476,(R (R Z4507 u36 36) u100 100),Z476,Z476⟩,⟨Z1341,(R Z5294 u117 117),Z1341,Z1341⟩,⟨(R u126 Z2390 126),Z6154,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3589⟩,⟨⟨(R u71 Z745 71),(R Z4923 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u28 Z1611 28),Z5401,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2665,Z6904,Z2665,Z2665⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4196,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z983,Z5071,Z983,Z983⟩,⟨(R u7 Z1986 7),(R (R Z5596 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7339,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4376 u36 36) u93 93) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1193,(R Z5180 u114 114),Z1193,Z1193⟩,⟨Z2200,(R (R Z5739 u114 114) u117 117),Z2200,Z2200⟩,⟨Z3382,Z7792,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z525 76),Z4564,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1390 u92 92),(R Z5330 u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2452 u127 127),Z6743,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3651⟩,⟨⟨Z811,Z4947,Z811,Z811⟩,⟨(R u65 Z1703 65),(R (R Z5444 u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6976,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4230 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1009,(R Z5102 u93 93),Z1009,Z1009⟩,⟨(R u71 Z2023 71),Z5622,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),Z7535,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4435,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1226,(R Z5222 u93 93),Z1226,Z1226⟩,⟨Z2238,Z5786,Z2238,Z2238⟩,⟨Z3455,Z7849,Z3455,Z3455⟩⟩,⟨⟨Z599,Z4616,Z599,Z599⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5349,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R u57 Z2521 57),Z6807,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3718⟩,⟨⟨Z875,(R Z4970 u93 93),Z875,Z875⟩,⟨(R Z1763 u114 114),(R Z5488 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2826,Z7033,Z2826,Z2826⟩,Z4063⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4288,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R (R Z5127 u36 36) u100 100),Z1077,Z1077⟩,⟨(R Z2081 u100 100),(R (R (R Z5659 u36 36) u100 100) u117 117),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z3121 u92 92),Z7586,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4480 u36 36) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R (R Z5249 u36 36) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2284 76),Z5845,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3545⟩,⟨⟨(R u80 Z689 80),(R Z4716 u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u62 Z1518 62),Z5370,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2634,Z6837,Z2634,Z2634⟩,Z3786⟩,⟨⟨(R Z914 u114 114),(R (R Z4993 u36 36) u100 100),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1871,(R (R (R (R Z5526 u36 36) u93 93) u100 100) u114 114),Z1871,Z1871⟩,⟨(R (R Z2899 u54 54) u64 64),Z7215,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4108 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27549 ok27549)
