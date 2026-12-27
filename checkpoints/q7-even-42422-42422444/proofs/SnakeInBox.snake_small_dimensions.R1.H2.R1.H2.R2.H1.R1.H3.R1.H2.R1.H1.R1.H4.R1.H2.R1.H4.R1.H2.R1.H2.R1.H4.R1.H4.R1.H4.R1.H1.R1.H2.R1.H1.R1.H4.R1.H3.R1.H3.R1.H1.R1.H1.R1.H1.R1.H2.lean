import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s29647 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131952670539816) (lf 90117) (lf 90117)) (node (lf 7046832169) (lf 7969885229540465754124) (lf 7046832169) (lf 7046832169)) (lf 13893198023) (lf 974931)) (node (node (lf 2214731785) (lf 12214517814) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 7674728322658879438870) (lf 16040468655) (lf 16040468655)) (lf 53332287332377) (lf 3211553)) (node (node (lf 119307280507017) (lf 8634103170363527299168) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638576050203) (lf 8560081975002093977638) (lf 34638576050203) (lf 34638576050203)) (lf 15772459235) (lf 3514795)) (node (node (lf 6509830169) (lf 8560145008904202862600) (lf 6509830169) (lf 6509830169)) (node (lf 5973270537) (lf 8560226103384309628990) (lf 5973270537) (lf 5973270537)) (lf 131957033582820) (lf 6715389545532692463640))) (node (node (node (lf 581639) (lf 128654404042796) (lf 581639) (lf 581639)) (node (lf 1044931881915957384) (lf 8560009907512451268628) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 132506252353741) (lf 974903)) (node (node (lf 7674638256168252833928) (lf 119859250413626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318524526761) (lf 7231979445490303877146) (lf 97318524526761) (lf 97318524526761)) (lf 1558295504352788506) (lf 3391797)) (node (node (lf 120409073885339) (lf 972865488294707232) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341815) (lf 7674638261661448142890) (lf 4228341815) (lf 4228341815)) (lf 127558718603460) (lf 3539307)) (node (node (lf 2886000675) (lf 8560226073697495678984) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 8560262135479863541828) (lf 58829979623499) (lf 58829979623499)) (lf 129207784521898) (lf 119856968712216))) (node (node (node (lf 80999653353768227677749252) (lf 8412670159695316156468) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 8560262109091584475156) (lf 1417261) (lf 1417261)) (lf 1744981) (lf 3252619)) (node (node (lf 116560313385109) (lf 126457528238156) (lf 116560313385109) (lf 116560313385109)) (node (lf 3557187603) (lf 8191210140623480274976) (lf 3557187603) (lf 3557187603)) (lf 123710025195727) (lf 3227975)) (node (node (lf 86322065875085) (lf 7674476113383164837896) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728709) (lf 8560145030894435418160) (lf 1728709) (lf 1728709)) (lf 131407277777095) (lf 3187075)) (node (node (lf 1368103) (lf 7674512144379207122956) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 8781623070961850581072) (lf 42336231399437) (lf 42336231399437)) (lf 131407411994831) (lf 112160655638556))) (node (node (node (lf 385055) (lf 8855446060660679245876) (lf 385055) (lf 385055)) (node (lf 95119165653132) (lf 6494019608349008805910) (lf 95119165653132) (lf 95119165653132)) (lf 52232775721031) (lf 3293455)) (node (node (lf 18143619768341) (lf 8855491114249139077204) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 8781587015776552484896) (lf 105015642742935) (lf 105015642742935)) (lf 123710025179345) (lf 3490133)) (node (node (lf 6375596055) (lf 8560027915313891016712) (lf 6375596055) (lf 6375596055)) (node (lf 15369674949) (lf 8560289146082511536176) (lf 15369674949) (lf 15369674949)) (lf 9076870067985174806694) (lf 11274616843)) (node (node (lf 2751782949) (lf 6494001588452941152268) (lf 2751782949) (lf 2751782949)) (lf 114362968211596) (lf 16175194345) (lf 819747496929968168)))) (node (node (node (node (lf 286731) (lf 112161729380396) (lf 286731) (lf 286731)) (node (lf 92919941079177) (lf 8560226075896518934540) (lf 92919941079177) (lf 92919941079177)) (lf 16040714439) (lf 679987)) (node (node (lf 5436088337) (lf 126456051843126) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 8781541974282720559126) (lf 12819226791) (lf 12819226791)) (lf 15034163412) (lf 3260711)) (node (node (lf 119307817394313) (lf 131956428636256) (lf 119307817394313) (lf 119307817394313)) (node (lf 1414162721943142426) (lf 8560145025396877279270) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1925347) (lf 3457381)) (node (node (lf 123705863954585) (lf 7674728314962298044424) (lf 123705863954585) (lf 123705863954585)) (node (lf 5436383241) (lf 8781623061066245931070) (lf 5436383241) (lf 5436383241)) (lf 1925227) (lf 7527091320773662916632))) (node (node (node (lf 92919001391241) (lf 8412535051706494795828) (lf 92919001391241) (lf 92919001391241)) (node (lf 90067113590792198824411146) (lf 7010555462912068419604) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1080987069898670284) (lf 16577773750)) (node (node (lf 46732801122323) (lf 128655343566906) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030833321) (lf 6494019613846566944800) (lf 132503030833321) (lf 132503030833321)) (lf 122060489244874) (lf 3309881)) (node (node (lf 119859250954395) (lf 936845487368699952) (lf 119859250954395) (lf 119859250954395)) (node (lf 105015844192430) (lf 8560145027595900534826) (lf 105015844192430) (lf 105015844192430)) (lf 127558718357668) (lf 3375473)) (node (node (lf 55528357437477) (lf 8781695088973470040072) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410416455883) (lf 8191291226307494019142) (lf 120410416455883) (lf 120410416455883)) (lf 7584211051) (lf 126454038577176))) (node (node (node (lf 112710479126669) (lf 116560312827956) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055082509) (lf 8191048005539336503318) (lf 26941055082509) (lf 26941055082509)) (lf 12544308436063486623812) (lf 3227913)) (node (node (lf 47832447000599) (lf 1080980466318360660) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187605) (lf 7969876233336327274528) (lf 3557187605) (lf 3557187605)) (lf 1008928926708908190) (lf 3424585)) (node (node (lf 87971467575436) (lf 7231799291609604079624) (lf 87971467575436) (lf 87971467575436)) (node (lf 1859783) (lf 7969876242132420296752) (lf 1859783) (lf 1859783)) (lf 131407143526599) (lf 3416479)) (node (node (lf 88859811120682653817520134) (lf 8781316788803793485836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1495239061920104460) (lf 1080995317913600174) (lf 10469687324))) (node (node (node (lf 1302673) (lf 125356405981236) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 7674638250666331865110) (lf 3288719399) (lf 3288719399)) (lf 103367511432038939215151174) (lf 3277079)) (node (node (lf 2214797335) (lf 14630469718) (lf 2214797335) (lf 2214797335)) (node (lf 104465886920854) (lf 8560289137286418513952) (lf 104465886920854) (lf 104465886920854)) (lf 123710025113761) (lf 3359067)) (node (node (lf 12819112095) (lf 7674593206973476683784) (lf 12819112095) (lf 12819112095)) (node (lf 6912925767) (lf 7674728344649111994430) (lf 6912925767) (lf 6912925767)) (lf 57731273498665) (lf 12214255627)) (node (node (lf 26940786663433) (lf 8781415867995595816972) (lf 26940786663433) (lf 26940786663433)) (lf 6376005711) (lf 16175194289) (lf 102265856147496)))) (node (node (node (node (lf 2483101701) (lf 8855392013067104190508) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402121) (lf 5903633724897170210836) (lf 128104447402121) (lf 128104447402121)) (lf 7583965263) (lf 1859795)) (node (node (lf 11879456909) (lf 112162668904506) (lf 11879456909) (lf 11879456909)) (node (lf 62125695688749) (lf 8191327228716233981974) (lf 62125695688749) (lf 62125695688749)) (lf 15034163352) (lf 3309867)) (node (node (lf 972865490711117960) (lf 128658296356966) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 104466155389082) (lf 7674737338654227218470) (lf 104466155389082) (lf 104466155389082)) (lf 57731139018789) (lf 3408231)) (node (node (lf 123705863905425) (lf 8781532959386884407304) (lf 123705863905425) (lf 123705863905425)) (node (lf 7047159889) (lf 8191246189211708604484) (lf 7047159889) (lf 7047159889)) (lf 1630363545429098538) (lf 8265060162915189489688))) (node (node (node (lf 11275534473) (lf 8633913994989921583156) (lf 11275534473) (lf 11275534473)) (node (lf 129204361732267) (lf 8781442893991406600212) (lf 129204361732267) (lf 129204361732267)) (lf 1080987069898653840) (lf 210014640652350)) (node (node (lf 29139004465157) (lf 8855392030659290234956) (lf 29139004465157) (lf 29139004465157)) (node (lf 1080961229026328744) (lf 7305703374689027883040) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 999919527894007962) (lf 3473723)) (node (node (lf 15944730714125) (lf 999903578733396030) (lf 15944730714125) (lf 15944730714125)) (node (lf 860289795624386718) (lf 8781532978078582079530) (lf 860289795624386718) (lf 860289795624386718)) (lf 57731273252903) (lf 3482023)) (node (node (lf 99517413531813) (lf 6051198665889813790732) (lf 99517413531813) (lf 99517413531813)) (node (lf 129207314784459) (lf 8781623065464292442182) (lf 129207314784459) (lf 129207314784459)) (lf 7449960551) (lf 92369446043676))) (node (node (node (lf 112160656195725) (lf 8265123228703135580212) (lf 112160656195725) (lf 112160656195725)) (node (lf 1351106279510409228) (lf 7969714098252183502870) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 12544308436063486509076) (lf 3195149)) (node (node (lf 84023517546408279781031942) (lf 119860995244116) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482900) (lf 7674737335355692335136) (lf 1482900) (lf 1482900)) (lf 53332690018385) (lf 3293515)) (node (node (lf 2214846491) (lf 8559964864919107715080) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 8191246178216592326704) (lf 1613893) (lf 1613893)) (lf 135805726941351) (lf 3539325)) (node (node (lf 127005875314855) (lf 7674521151578461880332) (lf 127005875314855) (lf 127005875314855)) (lf 114912724082829) (lf 62129856913489) (lf 126454307012636))) (node (node (node (lf 1695903) (lf 8412553067204515938358) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 7453340372176197894166) (lf 4228243499) (lf 4228243499)) (lf 1777753) (lf 3277083)) (node (node (lf 2214797321) (lf 15435874390) (lf 2214797321) (lf 2214797321)) (node (lf 450613) (lf 7969759141945038684196) (lf 450613) (lf 450613)) (lf 15101206689) (lf 3490139)) (node (node (lf 14966579355) (lf 7305703361494888349704) (lf 14966579355) (lf 14966579355)) (node (lf 5436399685) (lf 7674737351848366751806) (lf 5436399685) (lf 5436399685)) (lf 7584161893) (lf 15435874311)) (node (node (lf 57727112241161) (lf 7674638245168773726220) (lf 57727112241161) (lf 57727112241161)) (lf 7449731147) (lf 132506789224625) (lf 116559507521576)))) (node (node (node (node (lf 2483200005) (lf 119858310889516) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289417) (lf 7231844334202947633172) (lf 128104984289417) (lf 128104984289417)) (lf 7584096337) (lf 958517)) (node (node (lf 14026940553) (lf 116560715481146) (lf 14026940553) (lf 14026940553)) (node (lf 7583703085) (lf 8781695096670051434518) (lf 7583703085) (lf 7583703085)) (lf 52232909840411) (lf 3457325)) (node (node (lf 50031738740763) (lf 792710508083281932) (lf 50031738740763) (lf 50031738740763)) (node (lf 516155) (lf 8560289140584953397286) (lf 516155) (lf 516155)) (lf 13134604255219358924836) (lf 3391851)) (node (node (lf 1008894837821472912) (lf 8560181037701221892104) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12101532535098593296452) (lf 8191291225207982391364) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 131407411765419) (lf 981868287690981400))) (node (node (node (lf 614411) (lf 8855355988668131672116) (lf 614411) (lf 614411)) (node (lf 128654538801323) (lf 8781541973183208931348) (lf 128654538801323) (lf 128654538801323)) (lf 6107619411) (lf 1966304)) (node (node (lf 117110136316053) (lf 8634058123372137234508) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080961228892078224) (lf 8781442900588476366880) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 6510338135) (lf 3408193)) (node (node (lf 1279038238836817932) (lf 5460866824533992112136) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 401441) (lf 8781623050071129653290) (lf 401441) (lf 401441)) (lf 108203214782563847118569510) (lf 3473779)) (node (node (lf 98967590600869) (lf 7010429357724455305228) (lf 98967590600869) (lf 98967590600869)) (node (lf 1053962173398221003) (lf 8191291228506517274698) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 132507192090831) (lf 8633886960198017777692))) (node (node (node (lf 253969) (lf 119858847760436) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 6272640665065582018582) (lf 97318390243469) (lf 97318390243469)) (lf 118761551708356) (lf 3162383)) (node (node (lf 12215058583) (lf 8486529211176512684116) (lf 12215058583) (lf 12215058583)) (node (lf 4228309031) (lf 8560199065293870940192) (lf 4228309031) (lf 4228309031)) (lf 1585320401457315920) (lf 3375445)) (node (node (lf 2080595991) (lf 7969714090555602108424) (lf 2080595991) (lf 2080595991)) (node (lf 5704818693) (lf 8781587024572645507120) (lf 5704818693) (lf 5704818693)) (lf 9076870068535266394278) (lf 3441023)) (node (node (lf 1035927981531660455) (lf 8191075021639542636556) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 936861435992506508) (lf 1657386792662138960) (lf 8264952085320225423400))) (node (node (node (lf 1140957193) (lf 954863182332723254) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 8560145016600784257046) (lf 7449600047) (lf 7449600047)) (lf 6510288983) (lf 3440925)) (node (node (lf 84122774184073) (lf 125358956118106) (lf 84122774184073) (lf 84122774184073)) (node (lf 434201) (lf 8781541981979301953572) (lf 434201) (lf 434201)) (lf 7181475939) (lf 3375457)) (node (node (lf 8191210140627843104918) (lf 7231979435594699227144) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5973352519) (lf 8781541996272953114686) (lf 5973352519) (lf 5973352519)) (lf 132506789404901) (lf 6715317487938654404632)) (node (node (lf 2751766537) (lf 7231979437793722482700) (lf 2751766537) (lf 2751766537)) (lf 14027448523) (lf 958563) (lf 123156577386536))))) (node (node (node (node (node (lf 155653) (lf 98967589650476) (lf 155653) (lf 155653)) (node (lf 57727649128457) (lf 8191246158425383026700) (lf 57727649128457) (lf 57727649128457)) (lf 14966972619) (lf 974899)) (node (node (lf 3288473609) (lf 119858981978166) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 7969876227838769135638) (lf 11745452199) (lf 11745452199)) (lf 5973385241) (lf 3162407)) (node (node (lf 88520954912905) (lf 125359358771296) (lf 88520954912905) (lf 88520954912905)) (node (lf 1414164371814629418) (lf 7231979452087373643814) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1876195) (lf 3375461)) (node (node (lf 87046200935750735069642768) (lf 8781505937789120135176) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7047012361) (lf 8781587032269226901566) (lf 7047012361) (lf 7047012361)) (lf 1080992019110461608) (lf 94568200896536))) (node (node (node (lf 1122313) (lf 131952938975276) (lf 1122313) (lf 1122313)) (node (lf 1044931881915941000) (lf 6494019607249497178132) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 123709085556881) (lf 7986798679)) (node (node (lf 1543675923) (lf 123157785346106) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 8191210137324945391642) (lf 132503030849709) (lf 132503030849709)) (lf 12765570287405265141786) (lf 3424565)) (node (node (lf 120409073901723) (lf 882798993305272362) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911309487) (lf 7969786166841337839658) (lf 105015911309487) (lf 105015911309487)) (lf 127558718603428) (lf 3285391)) (node (node (lf 6644129827) (lf 8191327221019652587528) (lf 6644129827) (lf 6644129827)) (node (lf 12175328513094859710474) (lf 8781623064364780814404) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 1071985919098699946) (lf 8855446045267516456984))) (node (node (node (lf 81000833945388945089052676) (lf 8486457135990288580660) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 8781623037976501747732) (lf 26941055131685) (lf 26941055131685)) (lf 48933972369477) (lf 3318163)) (node (node (lf 116560313417877) (lf 128656551526476) (lf 116560313417877) (lf 116560313417877)) (node (lf 3959873587) (lf 8560145022098342395936) (lf 3959873587) (lf 3959873587)) (lf 123710025195679) (lf 3293511)) (node (node (lf 88521223348365) (lf 7969660047360073564168) (lf 88521223348365) (lf 88521223348365)) (node (lf 1859781) (lf 8781505959779352690736) (lf 1859781) (lf 1859781)) (lf 131407277777063) (lf 3219847)) (node (node (lf 56628540153895) (lf 7969660049559096819724) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388872717) (lf 8781695128555888640080) (lf 44535388872717) (lf 44535388872717)) (lf 131407411994799) (lf 8412670146501176623132))) (node (node (node (lf 647199) (lf 123157382692916) (lf 647199) (lf 647199)) (node (lf 96768634421388) (lf 8781415873493153955862) (lf 96768634421388) (lf 96768634421388)) (lf 52232775720983) (lf 3162391)) (node (node (lf 13745439023113) (lf 128657088397396) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322663) (lf 8191327234213792120864) (lf 135802505322663) (lf 135802505322663)) (lf 15101321433) (lf 3359063)) (node (node (lf 6375858207) (lf 6494001586253917896712) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 8781695110963702595632) (lf 125908377247941) (lf 125908377247941)) (lf 1908841) (lf 12080021511)) (node (node (lf 22542605918217) (lf 6494019602851450667020) (lf 22542605918217) (lf 22542605918217)) (lf 1695823) (lf 132507192074449) (lf 8043600163634562908200)))) (node (node (node (node (lf 286739) (lf 954857684774584364) (lf 286739) (lf 286739)) (node (lf 128104447402149) (lf 8781587004781436207116) (lf 128104447402149) (lf 128104447402149)) (lf 16040845519) (lf 13651122103079349665842)) (node (node (lf 5436219409) (lf 128655075131446) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 7674755344256643710998) (lf 16040452263) (lf 16040452263)) (lf 123159866671256) (lf 3309863)) (node (node (lf 720660063086346376) (lf 126459138850916) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911211163) (lf 8781505954281794551846) (lf 105015911211163) (lf 105015911211163)) (lf 1876069) (lf 3506533)) (node (node (lf 88521223381137) (lf 7969876220142187741192) (lf 88521223381137) (lf 88521223381137)) (node (lf 7047159877) (lf 8781695118660283990078) (lf 7047159877) (lf 7047159877)) (lf 61030076801099) (lf 100065759117336))) (node (node (node (lf 92369178460297) (lf 100067638165556) (lf 92369178460297) (lf 92369178460297)) (node (lf 90068884478223274941366282) (lf 7231916391796985692180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1008921229322190992) (lf 3113076)) (node (node (lf 29139004497941) (lf 131953878499386) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030833297) (lf 8781415878990712094752) (lf 132503030833297) (lf 132503030833297)) (lf 122060489244826) (lf 3359035)) (node (node (lf 119859250970779) (lf 999895882152001584) (lf 119859250970779) (lf 119859250970779)) (node (lf 105015844192414) (lf 8781505956480817807402) (lf 105015844192414) (lf 105015844192414)) (lf 1892455) (lf 3408241)) (node (node (lf 55528894308389) (lf 5534689831825006821388) (lf 55528894308389) (lf 55528894308389)) (node (lf 129206509478091) (lf 8560226107782356140102) (lf 129206509478091) (lf 129206509478091)) (lf 7584211047) (lf 128653061865496))) (node (node (node (lf 112711552868493) (lf 981883680853770292) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351106279510458404) (lf 6493974572352735019030) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 12544308436063486623764) (lf 3260681)) (node (node (lf 84022336846697872777953286) (lf 14227783764) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557072917) (lf 8191237162221244547104) (lf 3557072917) (lf 3557072917)) (lf 123160269275294) (lf 3457353)) (node (node (lf 86321998758028) (lf 7305586267904576503816) (lf 86321998758028) (lf 86321998758028)) (node (lf 1728715) (lf 8560172052492199690288) (lf 1728715) (lf 1728715)) (lf 131407143526567) (lf 3441021)) (node (node (lf 88859811120685952419553286) (lf 6493929530858903093260) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1495237412451287052) (lf 1080995317645164718) (lf 8634085118581622439964))) (node (node (node (lf 1433745) (lf 126455917625396) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 7969786155846221561878) (lf 4228259887) (lf 4228259887)) (lf 103367511432038939215151126) (lf 3293463)) (node (node (lf 1677910025) (lf 1053965465221333078) (lf 1677910025) (lf 1677910025)) (node (lf 135252682399910) (lf 8781695102167609573408) (lf 135252682399910) (lf 135252682399910)) (lf 15101272273) (lf 3391835)) (node (node (lf 14966595743) (lf 7969741112153366380552) (lf 14966595743) (lf 14966595743)) (node (lf 12027736550504854511622) (lf 7969876249829001691198) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 7584161895) (lf 14227767303)) (node (node (lf 57727649128487) (lf 7010555458514021908492) (lf 57727649128487) (lf 57727649128487)) (lf 7449747535) (lf 132507191877809) (lf 7822338313941447966760)))) (node (node (node (node (lf 4630585349) (lf 116559775957036) (lf 4630585349) (lf 4630585349)) (node (lf 97318121808009) (lf 6493929535256949604372) (lf 97318121808009) (lf 97318121808009)) (lf 6510223437) (lf 16510632146)) (node (node (lf 14026940557) (lf 8412670162993851039802) (lf 14026940557) (lf 14026940557)) (node (lf 7583703087) (lf 8560262110191096102934) (lf 7583703087) (lf 7583703087)) (lf 123159866671256) (lf 3375405)) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (node (lf 12550750362) (lf 8560226090190170095654) (lf 12550750362) (lf 12550750362)) (lf 13134604255219359170628) (lf 3424615)) (node (node (lf 725166411895472272) (lf 7674737322161552801800) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5973352457) (lf 8560181070686570725444) (lf 5973352457) (lf 5973352457)) (lf 1630363545428901930) (lf 8855355973274968883224))) (node (node (node (lf 106507) (lf 102266661453876) (lf 106507) (lf 106507)) (node (lf 129205167038635) (lf 7305793440084505690132) (lf 129205167038635) (lf 129205167038635)) (lf 1728595) (lf 210014640521278)) (node (node (lf 46732801187861) (lf 116561923440716) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855234388183685070992) (lf 7674638256163890004000) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1826911) (lf 3506491)) (node (node (lf 18143888187405) (lf 999907976779907142) (lf 18143888187405) (lf 18143888187405)) (node (lf 516145) (lf 7674737340853250474026) (lf 516145) (lf 516145)) (lf 61029808136231) (lf 3359091)) (node (node (lf 125905692598437) (lf 6124985642184786214924) (lf 125905692598437) (lf 125905692598437)) (node (lf 15772278987) (lf 8560289158177139441734) (lf 15772278987) (lf 15772278987)) (lf 7449960495) (lf 94568469331996))) (node (node (node (lf 112161729937549) (lf 8412697181293080428596) (lf 112161729937549) (lf 112161729937549)) (node (lf 97318390292645) (lf 8191075027137100775446) (lf 97318390292645) (lf 97318390292645)) (lf 119311307530437) (lf 3244301)) (node (node (lf 100615985504407) (lf 8412724220483030745172) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148048020) (lf 7969885240535582031904) (lf 12148048020) (lf 12148048020)) (lf 53332690018337) (lf 3391821)) (node (node (lf 2214846487) (lf 7231844327605877866504) (lf 2214846487) (lf 2214846487)) (node (lf 5704884293) (lf 8781541988576371720240) (lf 5704884293) (lf 5704884293)) (lf 131407143297191) (lf 3359103)) (node (node (lf 127005875364007) (lf 7231844329804901122060) (lf 127005875364007) (lf 127005875364007)) (lf 112713566560397) (lf 62129856913457) (lf 128653330300956))) (node (node (node (lf 1695919) (lf 102266795671606) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 7674701301061115166742) (lf 7449468971) (lf 7449468971)) (lf 53332287348821) (lf 3293467)) (node (node (lf 5972959257) (lf 15704342614) (lf 5972959257) (lf 5972959257)) (node (lf 450601) (lf 7969786163542802956324) (lf 450601) (lf 450601)) (lf 1013431976446263456) (lf 3539291)) (node (node (lf 12819095703) (lf 7969786148149640167432) (lf 12819095703) (lf 12819095703)) (node (lf 5973270597) (lf 7969885257028256448574) (lf 5973270597) (lf 5973270597)) (lf 62129454227497) (lf 15435874315)) (node (node (lf 3288670245) (lf 7969786150348663422988) (lf 3288670245) (lf 3288670245)) (lf 6375989319) (lf 16174948529) (lf 1035920280117755944)))) (node (node (node (node (lf 73735) (lf 123156845821996) (lf 73735) (lf 73735)) (node (lf 792726454291169416) (lf 7305631310497920057364) (lf 792726454291169416) (lf 792726454291169416)) (lf 7583965201) (lf 2023543)) (node (node (lf 11879587985) (lf 1080966172667199546) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672337) (lf 8191075029336124031002) (lf 62125695672337) (lf 62125695672337)) (lf 1558297154224275530) (lf 3522861)) (node (node (lf 85231410240267290920763402) (lf 855760902866583564) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 516151) (lf 7010555475006696325162) (lf 516151) (lf 516151)) (lf 128108474425509) (lf 3441003)) (node (node (lf 1008894837687255184) (lf 7674755336560062316552) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12101532530699875680264) (lf 8560226106682844512324) (lf 12101532530699875680264) (lf 12101532530699875680264)) (lf 130857656139978) (lf 1008889885857857560))) (node (node (node (lf 1155085) (lf 112162266251316) (lf 1155085) (lf 1155085)) (node (lf 1053944579064430763) (lf 8191291198819703324692) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14698586323) (lf 3162371)) (node (node (lf 117110136348821) (lf 119860458373196) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421747) (lf 7231979448788838760480) (lf 3691421747) (lf 3691421747)) (lf 6376087639) (lf 3440961)) (node (node (lf 1279039888305586188) (lf 7231754255613330292744) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926021586976) (lf 7674701315354766327856) (lf 175926021586976) (lf 175926021586976)) (lf 131407277777123) (lf 3506547)) (node (node (lf 125355869667493) (lf 7231790286609372577804) (lf 125355869667493) (lf 125355869667493)) (node (lf 1679437) (lf 8191327257303536304202) (lf 1679437) (lf 1679437)) (lf 132507192090799) (lf 98966515908636))) (node (node (node (lf 385041) (lf 8412724202890844700724) (lf 385041) (lf 385041)) (node (lf 792728653582860428) (lf 7453232285785140805654) (lf 792728653582860428) (lf 792728653582860428)) (lf 118761551708308) (lf 3211535)) (node (node (lf 100066162573463) (lf 8634103163766457532500) (lf 100066162573463) (lf 100066162573463)) (node (lf 4228309015) (lf 7969930276531855818784) (lf 4228309015) (lf 4228309015)) (lf 1585320401457315872) (lf 3391829)) (node (node (lf 4228112411) (lf 8560009900915381501960) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 8191327243009885143088) (lf 55531042086981) (lf 55531042086981)) (lf 8781695141208057757862) (lf 3473791)) (node (node (lf 126456052433063) (lf 8560009903114404757516) (lf 126456052433063) (lf 126456052433063)) (lf 936861435992506508) (lf 1657386792662138928) (lf 98967321215016))) (node (node (node (lf 2214731789) (lf 8043735279319965663286) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 8781505945485701529622) (lf 11879702699) (lf 11879702699)) (lf 53332287348761) (lf 3473693)) (node (node (lf 119307280507029) (lf 126458467762266) (lf 119307280507029) (lf 119307280507029)) (node (lf 335897) (lf 8191327236412815376420) (lf 335897) (lf 335897)) (lf 6778806307) (lf 3408225)) (node (node (lf 1318945) (lf 7305766411889671651336) (lf 1318945) (lf 1318945)) (node (lf 7047094343) (lf 7969903271426765963326) (lf 7047094343) (lf 7047094343)) (lf 128108608659625) (lf 85772107743256)) (node (node (lf 7046766629) (lf 7969849200743446724620) (lf 7046766629) (lf 7046766629)) (lf 14027448519) (lf 958547) (lf 125355600674856))))) (node (node (node (node (node (lf 286725) (lf 100067101294636) (lf 286725) (lf 286725)) (node (lf 7046766601) (lf 8560181039900245147660) (lf 7046766601) (lf 7046766601)) (lf 16040714443) (lf 811091)) (node (node (lf 5435957257) (lf 123157516910646) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 8781532967083465801750) (lf 12819226795) (lf 12819226795)) (lf 6510288921) (lf 3211559)) (node (node (lf 119307817394325) (lf 126458870415456) (lf 119307817394325) (lf 119307817394325)) (node (lf 1414164371814629402) (lf 7453340380972290916390) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15772475619) (lf 3391845)) (node (node (lf 88521357631641) (lf 7305793433487435923464) (lf 88521357631641) (lf 88521357631641)) (node (lf 5973352517) (lf 8191327250706466537534) (lf 5973352517) (lf 5973352517)) (lf 131957033582760) (lf 98966247473176))) (node (node (node (lf 2751668233) (lf 819754093999734836) (lf 2751668233) (lf 2751668233)) (node (lf 1400875) (lf 7305676346494193844244) (lf 1400875) (lf 1400875)) (lf 132505178579089) (lf 7986667575)) (node (node (lf 1812127763) (lf 125356808634426) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849705) (lf 8191327230915257237530) (lf 132503030849705) (lf 132503030849705)) (lf 122610245066907) (lf 3506485)) (node (node (lf 102265185861787) (lf 891806192560029738) (lf 102265185861787) (lf 102265185861787)) (node (lf 105015911309471) (lf 7231979454286396899370) (lf 105015911309471) (lf 105015911309471)) (lf 1044961022799544484) (lf 3309935)) (node (node (lf 1351717) (lf 8560262102494514708488) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 8781695121958818873412) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1957999) (lf 123155503644696))) (node (node (node (lf 81000834017446539126980612) (lf 8634031088580233429044) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 6272586621870053474326) (lf 26941055131661) (lf 26941055131661)) (lf 46734814781461) (lf 3482023)) (node (node (lf 954862087519273109) (lf 131955086458956) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1482805) (lf 8781505950983259668512) (lf 1482805) (lf 1482805)) (lf 123160269373646) (lf 3342663)) (node (node (lf 720662262378037388) (lf 5903633718300100444168) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663175) (lf 7305793455477668479024) (lf 1663175) (lf 1663175)) (lf 135805324288199) (lf 3375485)) (node (node (lf 88858040197222780681601030) (lf 8191020978444014092300) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495239061920104516) (lf 8560289168072744091736) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1080995317913796814) (lf 8634031075386093895708))) (node (node (node (lf 647215) (lf 8486529193584326639668) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 7231916392896497319958) (lf 1433647) (lf 1433647)) (lf 48934106488855) (lf 3211543)) (node (node (lf 1677910037) (lf 131955623329876) (lf 1677910037) (lf 1677910037)) (node (lf 135802505322647) (lf 8560262115688654241824) (lf 135802505322647) (lf 135802505322647)) (lf 123710025179297) (lf 3424599)) (node (node (lf 10805829787) (lf 7231871349203642138632) (lf 10805829787) (lf 10805829787)) (node (lf 125358554316997) (lf 7305793463174249873470) (lf 125358554316997) (lf 125358554316997)) (lf 62129454243941) (lf 12080021515)) (node (node (lf 57727112241189) (lf 7305676342096147333132) (lf 57727112241189) (lf 57727112241189)) (lf 5436465227) (lf 132507192074417) (lf 8264961092519480180776)))) (node (node (node (node (lf 9518673074317735018500) (lf 8412670155297269645356) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 97318121824393) (lf 8191327223218675843084) (lf 97318121824393) (lf 97318121824393)) (lf 8781650092566125297862) (lf 2023651)) (node (node (lf 9731940489) (lf 131953610063926) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 8560226081394077073430) (lf 16040583343) (lf 16040583343)) (lf 123159866671256) (lf 3326247)) (node (node (lf 972865490711134356) (lf 128658162139236) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12752216234) (lf 7305793449980110340134) (lf 12752216234) (lf 12752216234)) (lf 57731139264581) (lf 3539301)) (node (node (lf 123705863938201) (lf 8191237149027105013768) (lf 123705863938201) (lf 123705863938201)) (node (lf 5973254153) (lf 7674737355146901635140) (lf 5973254153) (lf 5973254153)) (lf 61030076604459) (lf 102264782405656))) (node (node (node (lf 10201727113) (lf 7822257255745224917044) (lf 10201727113) (lf 10201727113)) (node (lf 90068884532267569981440010) (lf 7305703368091958116372) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1080978823360118928) (lf 7449862207)) (node (node (lf 46731190542357) (lf 8412670172889455689804) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030800529) (lf 7010555469509138186272) (lf 132503030800529) (lf 132503030800529)) (lf 122060489179290) (lf 3391803)) (node (node (lf 1286173) (lf 1044931878425788464) (lf 1286173) (lf 1286173)) (node (lf 105015844126878) (lf 7969876238833885413418) (lf 105015844126878) (lf 105015844126878)) (lf 61029942616135) (lf 3441009)) (node (node (lf 55528894341157) (lf 5682263784414951669772) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698520779) (lf 8191327255104513048646) (lf 14698520779) (lf 14698520779)) (lf 7584211023) (lf 131951596797976))) (node (node (node (lf 112711552966797) (lf 1053941275965440052) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510458380) (lf 7305631311597431685142) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 102762974708232082422267924) (lf 3293449)) (node (node (lf 84023517438318590189256710) (lf 8412697198885266473044) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363716796102272647188) (lf 8560172043696106668064) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 122610177917086) (lf 3490121)) (node (node (lf 87971467526284) (lf 7674521149379438624776) (lf 87971467526284) (lf 87971467526284)) (node (lf 1859787) (lf 7674737344151785357360) (lf 1859787) (lf 1859787)) (lf 127008828350631) (lf 3473789)) (node (node (lf 100617059377319) (lf 7231799293808627335180) (lf 100617059377319) (lf 100617059377319)) (lf 1495239061920055308) (lf 1076488969238724782) (lf 123155772080156))) (node (node (node (lf 1695889) (lf 128654940913716) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 8781442895090918227990) (lf 7449485359) (lf 7449485359)) (lf 103367511405016791359471638) (lf 3326231)) (node (node (lf 5972893719) (lf 15033172054) (lf 5972893719) (lf 5972893719)) (node (lf 135252682399894) (lf 6494001601647080685604) (lf 135252682399894) (lf 135252682399894)) (lf 123709622460577) (lf 3440987)) (node (node (lf 10671579287) (lf 8560036922513145774088) (lf 10671579287) (lf 10671579287)) (node (lf 15503843527) (lf 8560172060188781084734) (lf 15503843527) (lf 15503843527)) (lf 62129454243881) (lf 15301640199)) (node (node (lf 2751782921) (lf 7231916387398939181068) (lf 2751782921) (lf 2751782921)) (lf 5302214727) (lf 16175145169) (lf 112161460944936)))) (node (node (node (node (lf 1409392645) (lf 981879282807259180) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289445) (lf 6493974571253223391252) (lf 128104984289445) (lf 128104984289445)) (lf 7583965261) (lf 958565)) (node (node (lf 10805715081) (lf 8634031091878768312378) (lf 10805715081) (lf 10805715081)) (node (lf 3288703017) (lf 8781623039076013375510) (lf 3288703017) (lf 3288703017)) (lf 1794139) (lf 3391789)) (node (node (lf 50029859676187) (lf 131957099724906) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564735) (lf 8191327237512327004198) (lf 1564735) (lf 1564735)) (lf 13134604255219359170596) (lf 3457383)) (node (node (lf 1008894837821505688) (lf 7969885227341442498568) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7047094281) (lf 8781541999571487998020) (lf 7047094281) (lf 7047094281)) (lf 1630361895557480490) (lf 112160387203096))) (node (node (node (lf 221195) (lf 7822338320538517733428) (lf 221195) (lf 221195)) (node (lf 129205167055019) (lf 7969876226739257507860) (lf 129205167055019) (lf 129205167055019)) (lf 5839167571) (lf 210014103650366)) (node (node (lf 99516339658901) (lf 981896874993303628) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080961229026328720) (lf 7969786161343779700768) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 53332690034775) (lf 3522875)) (node (node (lf 1279039888305635348) (lf 1044957167193227358) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 516129) (lf 8781541985277836836906) (lf 516129) (lf 516129)) (lf 108203214782563847118798918) (lf 3391859)) (node (node (lf 125906229469349) (lf 6272559594774731063308) (lf 125906229469349) (lf 125906229469349)) (node (lf 129207314800843) (lf 8781650087062056714310) (lf 129207314800843) (lf 129207314800843)) (lf 110620845065368920025317422) (lf 7822230220953321111580))) (node (node (node (lf 918828892453732493) (lf 8634058110177997701172) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318390292621) (lf 8560009908611962896406) (lf 97318390292621) (lf 97318390292621)) (lf 119311307530389) (lf 3260685)) (node (node (lf 100066162573463) (lf 8634085149367948017748) (lf 100066162573463) (lf 100066162573463)) (node (lf 12148048020) (lf 8191246169420499304480) (lf 12148048020) (lf 12148048020)) (lf 53332689952801) (lf 3457357)) (node (node (lf 4228128799) (lf 7305631303900850290696) (lf 4228128799) (lf 4228128799)) (node (lf 6778626117) (lf 7969903263730184568880) (lf 6778626117) (lf 6778626117)) (lf 135805189808295) (lf 3383707)) (node (node (lf 100067236446375) (lf 7305631306099873546252) (lf 100067236446375) (lf 100067236446375)) (lf 114912724033677) (lf 62129856716849) (lf 131951865233436))) (node (node (node (lf 113261375897744) (lf 8412634131997808754742) (lf 113261375897744) (lf 113261375897744)) (node (lf 4228243495) (lf 7969849206241004863510) (lf 4228243495) (lf 4228243495)) (lf 5973401685) (lf 3375389)) (node (node (lf 5972893705) (lf 16107044950) (lf 5972893705) (lf 5972893705)) (node (lf 450585) (lf 8560081973902582349860) (lf 450585) (lf 450585)) (lf 1859683) (lf 3277151)) (node (node (lf 14966579351) (lf 8191147077034557440008) (lf 14966579351) (lf 14966579351)) (node (lf 7047012421) (lf 8191246185913173721150) (lf 7047012421) (lf 7047012421)) (lf 7047258153) (lf 16107044875)) (node (node (lf 26940786647049) (lf 8560081960708442816524) (lf 26940786647049) (lf 26940786647049)) (lf 7449731143) (lf 1085498367650955440) (lf 11274993704)))) (node (node (node (node (lf 188423) (lf 125355869110316) (lf 188423) (lf 188423)) (node (lf 1044931881915957412) (lf 7674566191972782178324) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 123709085573325) (lf 974951)) (node (node (lf 14027071633) (lf 12482953274) (lf 14027071633) (lf 14027071633)) (node (lf 7583703081) (lf 6494019610548032061466) (lf 7583703081) (lf 7583703081)) (lf 1558297154224275482) (lf 3178801)) (node (node (lf 102815008792731) (lf 936825696159399948) (lf 102815008792731) (lf 102815008792731)) (node (lf 516143) (lf 7231916403891613597738) (lf 516143) (lf 516143)) (lf 125909316706469) (lf 3457387)) (node (node (lf 2617548835) (lf 7969930263337716285448) (lf 2617548835) (lf 2617548835)) (node (lf 12101532535097922191368) (lf 8781587035567761784900) (lf 12101532535097922191368) (lf 12101532535097922191368)) (lf 130857656139946) (lf 10201251864))) (node (node (node (lf 24740957921293) (lf 8043735278220454035508) (lf 24740957921293) (lf 24740957921293)) (node (lf 128655344107691) (lf 8781587009179482718228) (lf 128655344107691) (lf 128655344107691)) (lf 1745107) (lf 3187075)) (node (node (lf 98966516727957) (lf 123158993305676) (lf 98966516727957) (lf 98966516727957)) (node (lf 3959857203) (lf 7674701306558673305632) (lf 3959857203) (lf 3959857203)) (lf 6376054815) (lf 3522881)) (node (node (lf 88521223397525) (lf 7305541231908302716936) (lf 88521223397525) (lf 88521223397525)) (node (lf 1630405) (lf 7969849220534656024624) (lf 1630405) (lf 1630405)) (lf 128108608643239) (lf 3252619)) (node (node (lf 125356406538405) (lf 7305577262904345001996) (lf 125356406538405) (lf 125356406538405)) (node (lf 44535388921925) (lf 8191327260602071187536) (lf 44535388921925) (lf 44535388921925)) (lf 132507192058063) (lf 100066027552796))) (node (node (node (lf 647185) (lf 8486511179185817124916) (lf 647185) (lf 647185)) (node (lf 96768634470564) (lf 7969741119849947774998) (lf 96768634470564) (lf 96768634470564)) (lf 117112082825364) (lf 3244303)) (node (node (lf 12215107735) (lf 125358553464916) (lf 12215107735) (lf 12215107735)) (node (lf 3691307031) (lf 8191291205416773091360) (lf 3691307031) (lf 3691307031)) (lf 1585320401457250336) (lf 3424597)) (node (node (lf 6375596059) (lf 6125057697579801018376) (lf 6375596059) (lf 6375596059)) (node (lf 14295867589) (lf 8560262124484747264048) (lf 14295867589) (lf 14295867589)) (lf 9076843046387410583718) (lf 3506559)) (node (node (lf 1384489) (lf 7305649320498383061004) (lf 1384489) (lf 1384489)) (lf 114362968260748) (lf 1657386792661942320) (lf 7527091329569755938856))) (node (node (node (lf 3288473613) (lf 8855392018564662329398) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 7305793441184017317910) (lf 11879702695) (lf 11879702695)) (lf 5973401625) (lf 3490077)) (node (node (lf 88520954929289) (lf 128657491050586) (lf 88520954929289) (lf 88520954929289)) (node (lf 1405152774043533336) (lf 7010528451209908797478) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 7181492323) (lf 3440993)) (node (node (lf 2214830105) (lf 7674701293364533772296) (lf 2214830105) (lf 2214830105)) (node (lf 5436399625) (lf 7969930293024530235454) (lf 5436399625) (lf 5436399625)) (lf 132506789404841) (lf 8264898033328603856920)) (node (node (lf 57727112224777) (lf 8560145011103226118156) (lf 57727112224777) (lf 57727112224777)) (lf 14966989007) (lf 958515) (lf 126455112319016))))) (node (node (node (node (node (lf 155659) (lf 102266124582956) (lf 155659) (lf 155659)) (node (lf 97318121824421) (lf 8781541968785162420236) (lf 97318121824421) (lf 97318121824421)) (lf 14966972615) (lf 811059)) (node (node (lf 3288604689) (lf 125356540198966) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 7674737329858134196246) (lf 16040452267) (lf 16040452267)) (lf 123709622493337) (lf 3227943)) (node (node (lf 119307280490633) (lf 128657893703776) (lf 119307280490633) (lf 119307280490633)) (node (lf 1414164371814563866) (lf 7969849215037097885734) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1892579) (lf 3424613)) (node (node (lf 123705863954589) (lf 7453367386077380771848) (lf 123705863954589) (lf 123705863954589)) (node (lf 7047094341) (lf 8560262132181328658494) (lf 7047094341) (lf 7047094341)) (lf 131957033566376) (lf 6863008534118911098904))) (node (node (node (lf 79790579942186610048679940) (lf 8264961099116549947444) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827831877675) (lf 8781415872393642328084) (lf 58827831877675) (lf 58827831877675)) (lf 132506252353681) (lf 16577781943)) (node (node (lf 1220629) (lf 126456320278586) (lf 1220629) (lf 1220629)) (node (lf 97318390276241) (lf 8191102054232423186464) (lf 97318390276241) (lf 97318390276241)) (lf 122610245001371) (lf 3522869)) (node (node (lf 119857371906203) (lf 855780694075883568) (lf 119857371906203) (lf 119857371906203)) (node (lf 860289795624386718) (lf 7969849217236121141290) (lf 860289795624386718) (lf 860289795624386718)) (lf 125909249589412) (lf 3342703)) (node (node (lf 29140078370853) (lf 8781623031379431981064) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893214411) (lf 7969930297422576746566) (lf 13893214411) (lf 13893214411)) (lf 62129856929895) (lf 125354526933016))) (node (node (node (lf 95118293082253) (lf 8855392017465150701620) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741897609229) (lf 7010456384819777716246) (lf 24741897609229) (lf 24741897609229)) (lf 48933972254741) (lf 3178761)) (node (node (lf 1237015) (lf 1053958868151484500) (lf 1237015) (lf 1237015)) (node (lf 3557187621) (lf 7674728328156437577760) (lf 3557187621) (lf 3557187621)) (lf 123160269373598) (lf 3408201)) (node (node (lf 87971467575444) (lf 7010438362724686807048) (lf 87971467575444) (lf 87971467575444)) (node (lf 1728711) (lf 7674728336952530599984) (lf 1728711) (lf 1728711)) (lf 128108608413863) (lf 3391869)) (node (node (lf 88859811084653856798556166) (lf 8559955859918876213260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12248998395249496195084) (lf 8781695132953935151192) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1080995317913796782) (lf 116558702215196))) (node (node (node (lf 81605370723245044590002182) (lf 8855464075059188760628) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 7305703369191469744150) (lf 3288719403) (lf 3288719403)) (lf 52232641372183) (lf 3227927)) (node (node (lf 18143619768329) (lf 1053962166686400598) (lf 18143619768329) (lf 18143619768329)) (node (lf 135801968320663) (lf 8781623044573571514400) (lf 135801968320663) (lf 135801968320663)) (lf 15101321425) (lf 3490135)) (node (node (lf 10805829783) (lf 7305658325498614562824) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 7453367415764194721854) (lf 1630279) (lf 1630279)) (lf 7047274597) (lf 12214255623)) (node (node (lf 3288670247) (lf 7969759128750899150860) (lf 3288670247) (lf 3288670247)) (lf 5436465223) (lf 16175194321) (lf 100066832859176)))) (node (node (node (node (lf 872488965) (lf 8634031084182186917932) (lf 872488965) (lf 872488965)) (node (lf 128104984289447) (lf 8781623033578455236620) (lf 128104984289447) (lf 128104984289447)) (lf 1712209) (lf 2023635)) (node (node (lf 10805715085) (lf 918836584336949306) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 8781587010278994346006) (lf 1450033) (lf 1450033)) (lf 14564360344) (lf 3195179)) (node (node (lf 972865490711134344) (lf 131956697071716) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12752216218) (lf 7674728331454972461094) (lf 12752216218) (lf 12752216218)) (lf 55531981545509) (lf 3359079)) (node (node (lf 123705863938193) (lf 8560172030501967134728) (lf 123705863938193) (lf 123705863938193)) (node (lf 7046995977) (lf 7969885260326791331908) (lf 7046995977) (lf 7046995977)) (lf 1630363545429098570) (lf 7822338305145354944536))) (node (node (node (lf 11275468937) (lf 8412553066105004310580) (lf 11275468937) (lf 11275468937)) (node (lf 102816082665643) (lf 7674638249566820237332) (lf 102816082665643) (lf 102816082665643)) (lf 1080987069898670224) (lf 210014640652382)) (node (node (lf 46732801155093) (lf 8634031101774372962380) (lf 46732801155093) (lf 46732801155093)) (node (lf 797232803100295312) (lf 7231916398394055458848) (lf 797232803100295312) (lf 797232803100295312)) (lf 120410617757850) (lf 3440955)) (node (node (lf 18143888236557) (lf 1071953476190060592) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015575691422) (lf 8560172049193664806954) (lf 105015575691422) (lf 105015575691422)) (lf 61029942616103) (lf 3457393)) (node (node (lf 55528894275589) (lf 5903624713299868942348) (lf 55528894275589) (lf 55528894275589)) (node (lf 15772262603) (lf 8560262136579375169606) (lf 15772262603) (lf 15772262603)) (lf 7584210991) (lf 8264898035527627112476))) (node (node (node (lf 94568470151309) (lf 12080300084) (lf 94568470151309) (lf 94568470151309)) (node (lf 1351104630041640972) (lf 7674566193072293806102) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 12544308434414017740820) (lf 3178765)) (node (node (lf 84023517546408279848181766) (lf 8634058127770183745620) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1482916) (lf 8781532972581023940640) (lf 1482916) (lf 1482916)) (lf 1843297) (lf 3195211)) (node (node (lf 1302559) (lf 7969669054559328321544) (lf 1302559) (lf 1302559)) (node (lf 1017928978064261316) (lf 7969885249331675054128) (lf 1017928978064261316) (lf 1017928978064261316)) (lf 135805726941383) (lf 3506557)) (node (node (lf 127005338443943) (lf 7453160222693544607756) (lf 127005338443943) (lf 127005338443943)) (lf 114912724082885) (lf 1974385) (lf 125354795368476))) (node (node (node (lf 1433759) (lf 131953475846196) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 7305766419586253045782) (lf 3154468903) (lf 3154468903)) (lf 103367511432038939215052822) (lf 3162395)) (node (node (lf 1677893641) (lf 15301640278) (lf 1677893641) (lf 1677893641)) (node (lf 135252212498582) (lf 8560036937906308562980) (lf 135252212498582) (lf 135252212498582)) (lf 15101272225) (lf 3473755)) (node (node (lf 12819095707) (lf 7231889363602151653384) (lf 12819095707) (lf 12819095707)) (node (lf 15436726471) (lf 8781532989073698357310) (lf 15436726471) (lf 15436726471)) (lf 7047274537) (lf 15301640203)) (node (node (lf 7046766631) (lf 7305703363693911605260) (lf 7046766631) (lf 7046766631)) (lf 6375989323) (lf 16175145137) (lf 8412670153098246389800)))) (node (node (node (node (lf 4630618117) (lf 11543429164) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 7010483405318030360596) (lf 128104447385737) (lf 128104447385737)) (lf 62128917192781) (lf 958549)) (node (node (lf 11879456905) (lf 8855392020763685584954) (lf 11879456905) (lf 11879456905)) (node (lf 62125695672361) (lf 8560289131788860375062) (lf 62125695672361) (lf 62125695672361)) (lf 52232909905995) (lf 3440941)) (node (node (lf 50031738724379) (lf 720652914045222924) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341815) (lf 8781623047872106397734) (lf 4228341815) (lf 4228341815)) (lf 13134604253569890156580) (lf 3359083)) (node (node (lf 1008894837821505680) (lf 8191246156226359771144) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7047159817) (lf 7969930296323065118788) (lf 7047159817) (lf 7047159817)) (lf 13355938164155175485482) (lf 116558433779736))) (node (node (node (lf 352267) (lf 8265060178308352278580) (lf 352267) (lf 352267)) (node (lf 102266259734699) (lf 7674737328758622568468) (lf 102266259734699) (lf 102266259734699)) (lf 6107603027) (lf 1974497)) (node (node (lf 117108525703317) (lf 13690912844) (lf 117108525703317) (lf 117108525703317)) (node (lf 1080961229026295952) (lf 8191147090228696973344) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 6510338139) (lf 3350935)) (node (node (lf 1279039888305635340) (lf 1071984262515638376) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4228259873) (lf 8191327239711350259754) (lf 4228259873) (lf 4228259873)) (lf 108203214782563847118798886) (lf 3424627)) (node (node (lf 125906229502117) (lf 6493920523659648335884) (lf 125906229502117) (lf 125906229502117)) (node (lf 15772377291) (lf 8781695123058330501190) (lf 15772377291) (lf 15772377291)) (lf 132507192090855) (lf 8412526031313100505116))) (node (node (node (lf 112161730035853) (lf 8855419039062914973748) (lf 112161730035853) (lf 112161730035853)) (node (lf 95119232770189) (lf 8781370837496880168982) (lf 95119232770189) (lf 95119232770189)) (lf 119311307415701) (lf 3293453)) (node (node (lf 10604445847) (lf 123159530176596) (lf 10604445847) (lf 10604445847)) (node (lf 1499191) (lf 8781541979780278698016) (lf 1499191) (lf 1499191)) (lf 53332287299617) (lf 3490125)) (node (node (lf 6375612447) (lf 7674566185375712411656) (lf 6375612447) (lf 6375612447)) (node (lf 6778691653) (lf 7969930285327948841008) (lf 6778691653) (lf 6778691653)) (lf 9076870068535266394310) (lf 3408255)) (node (node (lf 126455515512999) (lf 7674566187574735667212) (lf 126455515512999) (lf 126455515512999)) (lf 114362968260804) (lf 62129454063665) (lf 94569274638376))) (node (node (node (lf 1187857) (lf 112162400469046) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 8191210135125922136086) (lf 7449468967) (lf 7449468967)) (lf 48934106603545) (lf 3391773)) (node (node (lf 88520954929301) (lf 123159932829786) (lf 88520954929301) (lf 88520954929301)) (node (lf 434217) (lf 7969849213937586257956) (lf 434217) (lf 434217)) (lf 6913040483) (lf 3318163)) (node (node (lf 14966841503) (lf 8560081958509419560968) (lf 14966841503) (lf 14966841503)) (node (lf 4765294601) (lf 8560181067388035842110) (lf 4765294601) (lf 4765294601)) (lf 7584161833) (lf 6198808653873847435288)) (node (node (lf 57727649128485) (lf 8781442889593360089100) (lf 57727649128485) (lf 57727649128485)) (lf 7449862223) (lf 974965) (lf 119858042454056)))) (node (node (node (node (lf 319495) (lf 126455380754476) (lf 319495) (lf 319495)) (node (lf 1044928033423917192) (lf 8191075026037589147668) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 132505178595533) (lf 974935)) (node (node (lf 14027202705) (lf 8634058113476532584506) (lf 14027202705) (lf 14027202705)) (node (lf 91882494582086001678942224) (lf 7969786158045244817434) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1558297154224209946) (lf 3375413)) (node (node (lf 120407194837147) (lf 999876090942701580) (lf 120407194837147) (lf 120407194837147)) (node (lf 516127) (lf 7305703380186586021930) (lf 516127) (lf 516127)) (lf 128108474179749) (lf 3506539)) (node (node (lf 2885984291) (lf 8191291192222633558024) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 8191327254005001420868) (lf 1663051) (lf 1663051)) (lf 130857655943338) (lf 8265123213309972791320))) (node (node (node (lf 42334217805837) (lf 8265096207105371308084) (lf 42334217805837) (lf 42334217805837)) (node (lf 128655344124075) (lf 8191327227616722354196) (lf 128655344124075) (lf 128655344124075)) (lf 1794259) (lf 3195139)) (node (node (lf 116558702772373) (lf 125358016593996) (lf 116558702772373) (lf 116558702772373)) (node (lf 3557187619) (lf 7969849211738563002400) (lf 3557187619) (lf 3557187619)) (lf 105784551419033653416149022) (lf 3547567)) (node (node (lf 88521223397517) (lf 7453115184498247565320) (lf 88521223397517) (lf 88521223397517)) (node (lf 1663173) (lf 8191210149419573297200) (lf 1663173) (lf 1663173)) (lf 135805726957799) (lf 3449251)) (node (node (lf 125356406571173) (lf 7453151215494289850380) (lf 125356406571173) (lf 125356406571173)) (node (lf 44535388921869) (lf 8560262142076933308496) (lf 44535388921869) (lf 44535388921869)) (lf 132507192058031) (lf 102265050841116))) (node (node (node (lf 253963) (lf 8634085131775761973300) (lf 253963) (lf 253963)) (node (lf 96768634470540) (lf 8781397859094644441110) (lf 96768634470540) (lf 96768634470540)) (lf 118761551593620) (lf 3260687)) (node (node (lf 1253401) (lf 126458065109076) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 8560226086891635212320) (lf 34638307581975) (lf 34638307581975)) (lf 1585320401054597152) (lf 3473749)) (node (node (lf 4228112407) (lf 6493992579054663139336) (lf 4228112407) (lf 4228112407)) (node (lf 15369609413) (lf 8781623053369664536624) (lf 15369609413) (lf 15369609413)) (lf 9076870068535266164902) (lf 3539327)) (node (node (lf 26940786663461) (lf 7969732107153134878732) (lf 26940786663461) (lf 26940786663461)) (lf 112713499443340) (lf 1657386792259289136) (lf 7822239234749645635624))) (node (node (node (lf 5435957261) (lf 116560447045686) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 7453367393773962166294) (lf 12819243183) (lf 12819243183)) (lf 6510288981) (lf 3522845)) (node (node (lf 119307817394327) (lf 131956025983066) (lf 119307817394327) (lf 119307817394327)) (node (lf 1531963) (lf 7969786164642314584102) (lf 1531963) (lf 1531963)) (lf 15504023779) (lf 3490145)) (node (node (lf 6509830173) (lf 7969849198544423469064) (lf 6509830173) (lf 6509830173)) (node (lf 7047159879) (lf 8191291221909447508030) (lf 7047159879) (lf 7047159879)) (lf 132506789388457) (lf 92369177608216)) (node (node (lf 3288670217) (lf 7674737324360576057356) (lf 3288670217) (lf 3288670217)) (lf 16040730831) (lf 974947) (lf 128654135607336))))))
set_option maxRecDepth 524288 in
private def p29647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2742154747878a1b5c3a5474381ce317a333c0330ccd1d0600f8c508e7f007c632473782a63182114c0370451034613a80d08c830fbc32047318ac63042070c15301c11c9e0a98c5a8e4b0e4c60640278036009a28bc6150a2d046e01a811a838b007c0e2404580660112115c037045501060198040874700e41d1436b80420daa0e4c01f0391071e00f81c68397007c0e540cd803a0332067c01d019d032e00e80ca874b00e41d240438066010a166c6190599113630b844c88a3185c228444f8c2e113a225c617089508b601b822c8893185c22445198c2a1462289c6150a25145630a85148e471cfc39b47138e7e1c4a372c73f0dc91b2639f86c88e0f1cfc38347018e921d1a369c7490da51a563a486948cef1d2433b46bf8e8232a231dc7410c751af635f86bc8d6b1afc35a46a78d7e1a9a34dc6bf0d3519fe35f867e8dff1c0437f46f18e021bc2373c7010dcd1b8638086e08daf1c0436b46cd8e021b3233ec7010cf91c76398871c8e2b1cc438a46d58e621b52365c7310d951c2639887088c7f1d5431f47178eaa1c5a387c7550e1d1ade35b87268def1bdc39246a98dee1aa237ac7230de900363a1800c8c571d44315474b8e9e18aa3a3c7470c551d163a2862a8e771d3431547398e9618aa305c73b0c151cce39c860a8c7f1ccc305400d8c7e003231dc63b0019313e00f8c4e98bf029400e8c5e97f702745fd4cc981322fda663c08d005933160b380f701a9330e0c686388d331cc434c4cc18a02168265fc0fd0cbd326e0ad801f05be326a653c1e9194d32f604e842c994f020c6534cbb85ba1a2a52dc2d905b6296a40ac4b9102919be3a0866e81c3028c07080ca997305c463a465f812a00b2033c65f00cd32de04f8cb587f601d263ac09f116b0ff403a473d88ce22d2333cc750089197610c802e8cb3006c033801b0cb219743a0873d0c8e199c01380cb03ba0b5c0ea4c6598ca019a627c26f189d32ce04f8cb08d9f1d0c3674cb184f601d2657c2ab00e9319e0338c67019932b613e807481a3056c01a80d099570b7c34540d1814a0b7c0684ca98cb2019a628cc51038d329e075868a8e6b1d2439a860a994b17c415b4c6d8036078c008802698b7039c04081e904d21a2e00d864d0dee1a2c0e2800b000a316a326c01b0c9a19ac6364c6598ca072a159c5f10565328e12082ae98bb00340338c5d0c7d1a4637b8690994305d406b46c58d6e1b1263acc7500cd327e12b81b88cb7196c0334c9d8c92194a64dc0a5019508a61808228993310e425a849c992f09fc1964c95806e08a2649c165029932463ab86ad8e921ab232bc6910dee195a647c0690055323613e81d499171d5c375c7490dd5198633080668db71d2436d4c8982e60bba643c61f097218ca642c16f0661320e1618321060932061ff807498ff01a4027468f8456019c62e868e8d0f1cf434346498e7a1922068c01d00ce319c06846ab8eaa1aaa63ec09d09da066234ec33f07c119463a18650853f1a7414f4be78c1618ac5f3873298f718cc3a9c62b17ce1d4a63ccbd90e05315e3058c570e0531de3a1868e98cb31943434c71803e31c263ac6590e82193a639c65d00cd1b0639e86c098e306840e34c6f81be00b2320c46706d518f600e808303fe03ac03386590cba18f432086470cce31b60138003019531ae1fc807498c7318c0334c698e7a199a633c66718cb1cf432e4c638cbe302406546638e82198a630c01d002202040738c4d804e019c62686468ce31c8c3384c5f82b2032a341c7410d0531763a1865a8cd319a4391868898b7032c0138c598cc61d043234c578eaa1cca62ac0fd0059190e321868a98a71d5c38cc7490e31314634580670c861982627c1a103891a76033869d189b1d0432c4c4b85120752624c28903ad311e3ad872f8bb61916322872e988b12dc26c4c43881e0f5a195c1b5059d0ca6195806f0651310608b81348d431d243504c3f813a065a61ec62306d211a2619c0730995137631584dd18661d1a61dc4db0c2e10d437e86dd089530e63108632986f02d41684c3589b21b6c619c7490df530c605b845a985f02e41684c2d88f20da45d847378e6e182a33cc6790dbb1cfc36e46e98dd21d5433a4c2b8de21c043594c298db2309e3aa86e8984b11a436c86e38eaa1b8a351c73f0d45308e142823698430a0c11c4c1f86c60f5a60ec3b107ad306e31785d908631d4c3aa8728885310a403684309833185c23a84350891305e1878313182b0a1411c4c1398262b4c1bd8ada98270e441bf8ad0982330444ce837b1329304660689a106fe264a607c29f0d061d0434e4c0d87220de44cc4c0b812a040c0164c098e4619a2603c6150a32301631587070e7e1d2a0cdc09d0335300e205807498030d041a1861297ff12dc26e4bfd812a066e084802c832b066c034819497f713a41fe842e97f3025c109802e97ef085c0174bf581360ad25f9c2810b95131e0da8528898b131c03884c497e302640174bef813200b25f6c3a117d7126c5f4c62b0dd22f9e3aa87448e0b1d243824be584962f8e31586990e621d325f0c60f03a20bba5efc60f02da05bc1764bdd874212825edc55317a52f663aa875297af0a642ef4bd585860c5c1814bd38506076a5e8c4b5179f10e424d4bc988f2104c5e44bcd8532092a5e5c415083222f25e4c3690731) (ReplayFast.packedGroup 6 0x38ee16f87269c73089c5ea4e378b5614d271ac5ab063636ba633c08303d209a435f8c670c8e000c0134e3386fe0e2c4c24e319c622e3c1cb8b929c630e341c78bae9c5f0ddc1c18381174138b61c0837d07062efa715c1a10e8131c61378c70933726641b9898e92e30dcc4b8494193360f044a04dcb9b9614d2714ce2907260e545d74e29974e0e5c5d5496d86ea2622348c69112d932ae2c3858509fe149a2afc2751955156e2af860d0ab5389e304860308d136de33180ca99770ec42cd4c95809a0f820acc1591b6d28460d6851892ef10d4224494581da2512077c0f101de03ac508469183be25da339c4ff0ab919c613487408cab03ac65d45cd861e08fa180c19d045309dc0e3411b8a8e36fa020c06d00d61732005c301048a010408d800300163252020c6730ce21a4432a8229000a010264ac2671929389600e81610cc1388e1a6861281ef03dc06b4e2185f60be43ed4e1f8256052270ec73b0e3a163a3c0c71d0ddd1de63c0803f0ef1386e24e86e9026d386627c851299e710ec27484ed095633cc6aa4e1782d2365a222c605088a145a70ac3b107bd384e36b870a9c230cfc2904e0f807e383639d86d50799382e1d583dc9c130f8427584589ac716a427c8d630b1d381e25b849a9c0b013412f4e03890e3552700c28f0bb529ee383872c94bf29ec16c8a5e9bff185c6fa4dfd882a17624e8c4f70c2a2f9a4e6cdfd13a20ef44e64dfd877e0f045404dfb9b32136a6fccbd90c6137de30282d5014e113a305c60b0dc211226fac2c3064237126f9c5a50c6137c6053814a827318ac33f81389bdf13e428a4ded8ae614526f5c3a1093537a621b844a9bcf13e41138de58742165229dc53b0c25378e39d86450bb1378638e86b08e5f1cbc39d4ddf8e761c242894ddd8e3a16426edcd1d0b2137663a986309baf10dc25b8bec9bab12dc24e4dd38c8a1cea6e8cd370891373e14181d698b331640654dcd84fa081c0eb47eb8fde0d543f54dcb8bfe18142344dc98b62371e38087571b5d37161138dc38e8a1aac1814dc18dd61bec26d4dbf8416075a6dec4e5099536ee1f88db98a660daa6dbc0a518cd2aee55d812f154136d613a816318e536ce6d984d109ae2b2a6d9cb9f09aa2b226d8c16f061604926d7c61d0c6136b6204836e9b5717c41fd842c9b5309ec12982369b4f36446d2c43d017d368e6d1897703da2c026d1c20103ce07fc4b64da189f2145a6cfcc8b0939367604e808f1381325612280410cae32526cdc55303b5327664e80409b331bfc3a54d97850a01d26cac0a3014a26b2633c01d18cd364e0cf8247192936462838d8f8c4e184a6c6c06d00d617226c5c267033e090c1154d8980da00ba6c3c16d01b936161858c22954700fc1e68aa30271360e2c88d81862a35fe112830c9afb1bc43ae86ef0e3a16a42c782b98bfe18ba158c2b900d60ac26bdc04d029935e620b8c1a94bb0b6c52e4d7789ee14526bac43508e6112a29bc5370e1e1c0a6b6c4351ad935ce23984b9190e35c626d8d6f8dfe1d726b6c473190e112c36e87589ad70c6c61c4d698b5218c233bc6770df5359e142832e9acb10ec22c4d638a261c1c38d4d61809a098a6afcd3708a135760d282ce8bbf1cec32285de9ab71c8434d8bcc9ab3024c0294d57896e136a6aac43b08b5354e1198d5182420c4a251c4bb0945353e21a86db0891353621d845c9a9706dc16a45938e8a1c5c2c94d498e761c742ca4d478c2235161a085209a8704846a0c3b1095d34fe1b185269a7b06dc1674d3b84660c4a69cc44b1a6f1b843a54d358b52164a699c5010b3534c6090830e9a5f0c641834d2d876212a2695c67d0e9534a636d84b91a4f1bec26c4d25824212aa691c4b7093d3486142832c9a3f06c41674d1d8e2e1d1268dc40f09b1346621d84a8995f0a8c6574d17831e061c03a4d1585320932689c0b30271344635586749a1f08cc2ce4d0d8a02148a685c23306192c1615e830894e305fc09b4a5b94e2296c16e8b049a130ff421380749a0f13e42ca4d05886e1282642c28506163212551c6d50cf51b0e00f86c30d82190c6398009038d292601c83f10d7d1cce38a87328d3b1a741dc4a47948e05646824a479492291c0b08aa29493057c0ad8163149134160ae815b14ed340e136827913d534060b5809d116933f600a801d00f633f40708cff8cc6193a67ec133008133ee282859a968b33ec5a7838d168933ee1bb8381169129c652d8a7099f305b409244a5894a049a159c215056533de16d80ca8ca309fc1574183808219440c1465d812e197267ac503037d33ce0b2813d024933c6039842c8a9315242a7861299df09fc15a4ced82d2064a675c349068e184a674c1690659329604f8ca499cf05cc03a4ce582ea0352671c2dd01953386280852099bf01cc2154c0382ee300a66ec5b900e91a060c180430ca319443404cdb88163332601c28d18053366203836e99af19a40e54cd587fa132a669c2dd18bd334615e8302999f0f0c0214c0f84d214bc2e98c0f038d333614685ca864f0b5c1934ccb8cae0102654c17301a9319635e862a98c3102403a4c5b851a0cb2628cc050a2d3046627866918bd19be046802e8ca702940a886530c9e31a433780cb02360b5c17f8326981b024c1ea80528eab009c62c8c5e8ea30a34197474f8e961d3637f84d88e93)) (q (ReplayFast.packedGroup 6 0x3c1438e83151d693c162cb871f0de23bbc6824f03873e08942238f019d3a38da77fc56306a2148277ec57b1c513bee0b681269d73181c166844f034a0d442934867888e0eb4112839f1df6219c4808e9d1d71219e7588e9d10cd3bee43688e30c32243447e87d3086e02cc39c86dd1df30d5c2274ef7880a172277acee711f93bce30c8db30f9d3bc60898e9a90cf36cc4334eef82260c3a776c17f02753bae695813a9dd31b842274d379a6e113a773cbe91c353b960898315061d3b8e38c8ee18e56176276fc4fd1a912ed625d8bb49dbb18742d5862e9db7386c3c085969db3027c15b4ebb864a0bb274cc357180d2ed61b48bb49ccf09d432a4447874e111a70dc4371c0d1cc6224846906e21362392c7310e4930b623988ee944310dc5108d049537381c510cc290891287e46f8c2d119527665cf8bad06e22ef2374c6190dd23aec47146e99b66399c46e44478dd2111a466cedb120d1ba619f86e8888f0cfc1a684470f97148433ac52704ae2852223c3ad0cea111c12b87cb067e3a6470d47cb84ae1f2c061833f044a0e7c1f08ed90c323b746d98903073e089430c8db3018628843e188cd02fe12dc4ec8a9b0262287a510c39f044a18646d9833f068a17b43e7817f0166288450d837514313b7648388e30fa605fc0598a1f1db712dc47e4ed990da3a741cf8ed89d3310941f044478cea098c02584471c37385c1874447873e0eb41a2833f0186098c1e88637044a111c30c8e1b1b66240c74c88dc9c37241c4718e1b0fa5111e74e84471d3a3b6611288ce888f211442a87b910be111c25b8ed782fe37ea753c2f111013a663e78e1b816605fc50d8a1906e22872469c2f70ffd19d619f86750dd309542f983e08ceb0eb4089833f069a19d437488d31a2618643e5833f044a0e7c6d983e1081e2374481847f1d4d234e374811311a5344e2908a158bda0f82469c7cb067e0f8420788d311c5235661386f891a7241c23f8e988dd3044c19f834d044a0e7c37483e111a617b429048d39d3a233e6d988688dd31f2c19f839f108a21543dc885f1a0a1bac37d86e88f97108434e46e982fe0f842078bfe8ceb0eb409381650616044c061833f069a08941cf803b04ae149c70d86370f9618646d9867511a61f0c37488cc8ceb19d468987ce8ceb19d46138d0511f11f2e3e588cf0f8a2354374ca710dd2348a3e5c7d3142a12243e54e1b844a18dc74e8ed71d2e36cc42987b71c36216a76bc84510aa1ee442f8e1b886e05fc25b8e1a9dab03740874c6598ca0cea769c06f03313b4618c83029d9f18dc46a4ecd86d214d22cbc4fd0b62165a765c31911493ae66d98eb90b253b261ab8c189d8f0d4420783e09b870c646e14ec597b2321a761c473016605fc7228d749d83031c2354dc3857a370a758c6191d613afe25c861f18f53af617888869ccf240c3e78e6711dd3aee48387d31cce23ca75cc5a910cd3ade38e8eb58eb618c2759c57b056d3ac66d98d1d121d3a7630b8848946b16ac6d749018c323472475ce9d12051f2e3e5890111d602cc1ab847514693abe0bf8d989d5b1864755c8e31d5336cc46e4e999d321f4a753ce990f9d3a961ab8da08fdf0bdc3f74ea38bde148a750c2630a3e17d274fc2870be93a7630c8db28cf302cc74d867908a13a6e0bf81349d3302cc0bf84df0cee04d250bc283047d2856059817f142a0ccc50b4c2d8b6230b274bc841108a3a5630a8db389f2352209cc617016604e251dc2870b91111e2388a3b09a2135c6d98447143d28ee51d8b9909a62b1a749cd2f106139e60bf8e789d2311cc4274e3790de21b468ecd1d1a6928ee2238a3b09a628720c1c165032d002e135800a80f701ec0c145378aca14da340c07b0d0138c630e8e368cab07b432a4db5803e36d2607c1eb181d329e1348ca69c5b103c716496d870625b2717ce2f1c61333e03f8cce9b57027c6d54dbd82d636f2159c09f056533de0af8cf6894710e4251464180421902747c209037139560b88e549c9b02447264e3d802a38f207bc16701ed3a362b28d769b370a2c6cd4e8b82ee1d42070c01d01c112960b884a49d130a0c11b4e879cfe014a742c33f08b93a0e30284a09d0304842564e7f80d608e273ec40b050e01d273dc41709b139e6315867f026d39de30c873a9ceb048472c4e7397c609326f6c1ab1bd939c630f862e83b309f40ec4c8d840e3232737c09300a9250e0ce81e1038903be1ad8da081cb03bc4a780e5128539b604f809b09e539ae2b8856b121539a6675862719b138b61be8e3e9c53189c27f85568e6338a439847259c52268439289a49c5338b47144e67816635b203cc8df06b62302007c00f00f1399628c8e6394f6176a730c19d04ea071272fc08d00a1397607c80be9cb70854129851f0375396621d84aa993b05c4092407980f232740134e5781e202040134e558806129c2644e538a120ebc2cd45c782e60cba2e2c5c500e6171a728c23304b914de27b8d770b5614da727c20f04fa075a726c255009d11ee23b847b11ad08a629982289c970dc44cf4e49827e0142723c4370891391636d86fb09bd1a0600a86809b33366426f4e4385ae3212720c161019b119c0664e3f9c7e0e241c78baa9c7f2e341ca8b929c7b04cc03d80428d0304cc34049578c2211724aac95312ae0dc44aa494d86e225324b6c37b12d9) (ReplayFast.packedGroup 6 0x13fc2bc8522985b19e41a2822f044a0e7c30b8edf1a92164c616886b09ea16942bc85230ab606cc0ea4c2d8c2e3b7c2c985a510d615e471446799e4608941cf86791d591ba625c8c3a8cf33c8c30c82251e323c741cf86791d2a1f4c46188f301660d6c21a8d368cf33c8c1178f191e3a0e7c31b890d0cf230b44814679844a3bcc33c81131e0e1ba233cc8bf120623bc7618679078604e2792c35b12ed3c8e1cf822509413c860bf8f1f897237ea78ec1211e370d2c2554f19860e35447804f1789121c9278ac2f110fd3c4e17b87f89e230bc43de4f0f85e2220a786c7db05e620aa785c12706253c26192830c9e033c041838f05861a05bc1894f01860e3c041894f038c3a242a780c3ad024d3bf617b87b09def12dc63d4edb86260c340b7812687a30f442f9825e9d9f13e475ccc050a29387627c8e1c9d5701a409347cb879e19d621e8458820b041402684a3067e10f422e80b71c121242251c43d1d5104161d6843d045e0d14112839f020a0d8c25186371c123bdc12b8d3f09ea13fc33a87cb0c3235225dac5b117691f2e435884f10b221bc2d48bb48ceb23f448a88f30cea2442251c1050f9618e2082c225073e128c08286371d553a4e25d849a820b10f408286389c6f1c1c6d044a389460eb4112839f1d2638dc30c830f062a23f44798eb58c3e12ec63d4e93887a18dc7494e37998638da082c4a31d260414754444785f21e9a082c39f044a3a54223822f09220cfc1d3845d020a03ec0838eb502f20c9475e4e93875a128c117839f1d5211c47494eb580ea32bc025842501413ac6038832e9d271f4c47e890702fe3c1c25b84db0df61be43758bd91c0e180431944a3887a0eb47498ea909460d8c22e8127017a01a4038834d090e10bc293825707c1128e1d68ea11d2608941cf84a31d573ac42234ea9867e1162251ce93075a044c1cf863909463aa424389009d5311641e784f28947330c42a874b0de2128c4264e93875a08943e58e929d4305940934e938c6e044c1cf8e931d2a0cfc22c847112061f3c47c8d23096e05fc6e047cb86c60d343e54e938c6e044c1cf833f08b211c448387d302fe23f469184b71b813a0e01682209987185443444a190da111e74a8868860f0eb4183844709420134693812b0296052466180c09bc3185c39c8d490d461b7427a8eb89a4f01bc11f4b05850a227e0b7832c8f871bac693471b85ee200233ac5ab176912862238307094221243da86750c3208941cf8eaa89430eb418384470f6a128433ac7b7009a19d42f685ef1d4112861cf82250c6e128430b871b0f8636cc42989028f8708941cf889f0f6e15e445088fb0632165c6f08cd08e3718dc2508225073e216438d88690f6e15e44318edb10d51c6e30b8db2894321b447e8225073e22a448383191c3630ac6684447860e0eb443284470c3208941cf8eb5160a111c1178225073e18e425087c30e3634d417c87ac912b186444a482d883220b2250c04d031a12842758dc3867e3252250c149094213ca582c44711fa238c30c804d073e231c4838745184e34140898149031a240617c87aa918f18647734865875a0c1c223822f044a1ac443288c70c320e7c754839f0e36341c1cf8853119f18dc4814853886e12dc70d86ed0dd61b7437d847f10a5231e358889f844a18641cf88959b6623e2432c3ad060e23f4471863710c9219e0898d0490cb10dc1cf8907096e381c37686eb0dba1bec417885389b6112c0bd80a71af520be23988f289430fe421184a0905b0a742ee47ef8a42149c0d985848e3710dc026839f0e361c7c36e86f11a0a044c0a580a7089e0d4464a83f90fdd20a6310831b0c611fbe0a58149018202743e2c18500e91ace31b883e888f08941cf84471e021ac61af8675809a28541a68520888f08941cf8e970c2e233c1cf82250c2e111c21b822f009a1ce43a286dd184e341470d811310be052c0a480a71a2e113c1fc83511929128608e8074888f21546d98852860f0eb42238225073e0c1c30c86750d621f142508d1d0fa9128630c8d1d1156045c58286b30de23414250843911911f16112839f0f87240447f46b1888e0c1c35887d3044a0e7c4548117160a1acc3788d05094210e446346b1875a111c1838225113e18646e146758c321ed450b8345044a0e7c33a87c51b6623e441488930f86045c58286b10e3a165c46c855b0afa1fba414c6750f8a0e7c11286191b6623e43e7839f044a18646d9882911491f16112839f11fa20b444a87c5022e2c1435986f11a463b3a416c8fd044a1f4c1cf88a91053045c6828c2b16091ee6370870a8f6b0a1c11f4307888e0eb4112839f060e20b441e87b5108a045c3dc85f90bf616543c084a08f731d146a48c271d050c1e1d68447060e19d4112839f0c2e38da33ac7b7069a0cfc33a47b7869a3842183ca17044a0e7c74b86170f7236cc41788530f6e045c68286ef0de61c7435a8597060e320c4328315105220c631382ea8f7320c442a87b910ce045c37986b51d25219e41888550f72045c6824447888e08941cf8f030c32219c75ac8e51a3a238a433cf03088e0eb44338619045e3bdc112839f1d6a347447e87d3086e02cc782844b0db2309c77e4f07862a1732782c47511e53bf624d84bb11e53ad61a2839f122a23fc75a891305ee0bc44008efd11193ad630e85b10b2e))) (q (q (ReplayFast.packedGroup 6 0x5fc383867d026a04dc053824708ba0d446d04e79807e39e26d9c351014e11722cbc1390c6e10ec25581131cea3bd421d85971e463c443f5c6190e961bfc33e87390e0e05fc74d80a708b61174238835109b612e447782cb1b41165e30c87450e2e18ac21d839f0b2e08946d98f19185a1fac3e84f198fd624126d9c43b1b21165e30c87450e2e36cc2cb8d49121613d46c74f018c4e300277ac1390c6e39d41cf8cc30942218c3dd82251e313b9e2d887eb18a636ba76fc22f1c093a4627f8579034f0d7c29041398c6e069c74881390c320e7c46888d70e961bc45e888ca9d23069c4244dd78fd6314c43248d3920e23cc5e888fc918f10dc42fc43511d1069e31b81a690ab13d4290450d8a1a2f9a183c8d310d9069e09c81a7073e23f448388c710aa0c1c42f4b9d86b6374242dc75710c9069e31b81a6835f1ecc79d87ce834f06bc0d3882e8d630cd426d41a7835e185c09c8345073e216c35883b907f210140d388eb8e8a3b7c482485b8c2e04e41a2839f0d620ee41fc8405067e069c42d84371c3612dc378875d10ca2fb446048658b621874317485b91f622ec2d8835308262e72418c4371ba11ac63588f008797074441841af835e04e41cf885b07962192433c2c917cd0f2e30b83cb1e7921961a2839f0c2e206479e81ad1c3a3b3c42985a50b62158c47d82f10ab60744441485b90b2185c183885b079713e46a48745044a309c43343078c2e3b9a0d7c8eb02720f2c0d783070f9a219470282a91e250c1e30b8139073e3c041838e0505523b9c429c2f70fed06be12082ff073e214c48181af1179214e120861710a63b9c0d788ba90a7185c47c8dd7117d0f2e09c839f07963c0442c885310c50f2e1cf88691076216443184371d220d6c22486df0e121b5438e80ef0796341c0d2803b044a0982475c8eb0272185c1cf8ef50c6e241a682c113062123ae09688eb1e0220bc79c81390c6e0e7c05986171e7a36cc3a2874b044a309c33e83130226341409a817f11ed3cf630b89031dce23e279dc1ad1d9d37861898f09024d23ae09c83b900e23ce40968f0b044a0e7c31b8de11d2a185c45f88f91bae23aa79cc1390c2e0e7c3a28c270c6e218c70d885890cf219c1894e45844a341a665ce450e1506be1ad86171c3a1cec6d985b30e121b5407783cb078a06bc6c9807f19953cde25c862e9e6b0dd47134f3389fa16c47664139875a04e2798c40f1b311cc637f86e70dc2187c21a84b90e6130560908d51182a0c3a78ec62705dd3bc603781929ba3185c6e84ee990c6321c4274edf8e2e1faa74bc6171c471cec3848ea49c270c5463d48db8c2e241c39c86dd1aea23ca46cc1ad1d49233e18a830c8cf3308417541838796384c28b41398306354409c87c70272238c33c882f027219e44248619073e204c3a586d70c561a6c46e81ad1c3a3b3c2d28563116600fc1e48251081e0a3c2fa41398306354409c87d30cf220bc46748ad915a1f42467c6790306354409c87b3073e1f043e7835b0c2e1d2c39c8db30dae1c1c1e5824701dd22be1a58e22915b1cec407c71d0fd5069e2bc8c3b0ab617d47148c8c8273069c0c18679101e185c315867f016618dc1898113027200fc74d88bc901f185c315867f016618dc1898ef11035069e30b81830cf218ac33f86371076200c1898863007e069a3f5c4fd0b62163a0d3c11314e1060e33c882f0306069c42488e30c3230841128345073e233a0d3c1830cf220bc112880f0c321fac30c8c21044a0d141cf81a6901f0e7c33c8225105e060c74b47eb901e22bc78e88da834f3a54456880d007e3b7c2c9862b0e9623642d2869b0dae156c12783cb0afa069c3f54e878e0e03ba0c1c679105e3a1c6108225068a0e7c0c18617119e1f4c461890d0242052c1ad84ab014e1d2c2198ee8919f36cc6a485930f9e13d427e85a50242233c4854e7f831a0302467c5610c1e12aa0c1c679025a030c30b882f044a0e7c25081831042230c78e890c8307060c112839f0c2e36cc467418382fe133c1cf82250c2e36cc059812d1d0e39fc78d8183135e207401f88be9e3b06b478ac03f17c6093a417c34d067e149c290857f03711ace78a88488cf33c7441787c7105e19e435986190c5630b431b88d68d673a743158c2d0d653c1e78382cc9e470bc4442482f8c6e3c8c33c882f1e4e3cbe78988629e573c14197830c9e4719e478e84cf105e3c8c7954f2d80a2097a795cf271e533bf43dd4f238cf23c8a793c2a903660972791c6171e3318ac616c67f0d7a05fc189830d02260c54538833b00760a3c12f482f8cf23c641cf882f185a241a783c609089d30b630b8903185a22f2417c6171e323c74783890d10da230c3e980b306b61d2c370882f08a13c1e30b86791e323c741cf8f070f9e30b43e04f078c2e05fc791862b01661af433f8e9b0276044c01d831104be0c547834f238c2e21a441d8c2d8e961cec1ad86d70e120f2c6168da09e0f0a3c19d4e458dc21142616c1a500760982421c2f110ed19e633c8c2d044a34dc471839f1086186476f88de90873a7476f8842985b3c6478e8c2d10da230c3e980b30c6e241c0bf847f06a6104c72284509de70aa4756c2231cbe098a616c6791d5a30b2761c2f70fd93ab630b82251e3a0e7c69b8de11dbe1f426f0c617016635243028de09a6f13fc2bc8e109877) (ReplayFast.packedGroup 6 0x37527bfc4ff1b1d375621b8dd49efb0d4c45c4f7b8c4218c27bcc47f11093dde435856f0fb53dd647b843711ad3dce431847f10913d2e1788f4a9ee30bdc3bf4a1f8912235c50f88e29ec730547b14f6f87fa0ea41eb4f6d886a37427b4c9a3175a0df45de4f679ed211fc7b3447b9ed211fc3cb847b11953da67b488d69ed7051c6c3810c9ec70d7c7b14f6988ea23b27b3c47911953d8e2628f630c713d9606b82e89ec7137409c83d70bda3d7e28185209ea70534029808d022113767ac8f5309ba10ec090884b867e12ba26ec4dd1ea60d8c431884b109b044c60b484b9ec23d5c41d84131ebe212c42683a111a93d7e7af88589ec311e44274f5f993212d43e14f5d8f0a0bd441548d589b2235424f4e859d0a11627a1cf43095d3d6e2b5886a9eb302ec1684bb987422ee27abc4b9096e212a7aac169028d3d4e7a884910ce93d4605b8f4f887a11725bfc8191932205a269c4151c1913462688b7f09ae2b02268c4d309a22af226acabf16fa13545c24f4d85e20be43c54f4b85ee1f9a7a4c27b04713d1e3a28c2717b9137626e8f45887604842578e751e87100c78584ca9ce30e842ca4bd1896a1f0c5e844dd86c21372682c4b911d133d625c84791bf51d363a584b908f21d3260fc33518f523ae27e85b11b0636ba26ec4dd11d52ea639d8645175123ae30c8639030623ec47e88d389fa16c46e4873b062a1c7467a44dd91d6234c73884b70c321cec3a2874b0e3a2f6461386ff183e13742ca83a1118a16a431786350bfe180418a8591093a089468244dd8c321d2c37f84b7122a230c20b84dd09b211c4079845f016e1eaa60fcc1f07be103c26c847108be050460b4e71896e18640c18e710e8a2f647a1859510ca0e844604f438c321d1461384b71222187463d8315061e044c64c88f29773104c5dc4f418b56306a754c3a11bad39c660f83df0bda14843088ea9182d37c625d8e709a3b0e8468e873b0e8a089438e8bd91be20c32475c63911d623da67acd7f0b2123ae4698cf5120e23ac1d088bc91d718644758f3f86c2060a67ac2c506c6307c2f6852119ea14a2469c8d308063cf672a84c91e1705dc18748d3858a234a2cac745184e1cec38e84b71a46381c08986050c02165463d8311844a0c42755c41918353a6e25d862e9d2710e47494df1862a1aee2d4858f0bfe18c234bc2990d2e1aec5e68251044a00ec186814d062a31160bd833a97d3186439c873b0d461a64166824f007637c2374c4730dd12ea614c85dc973306b4603499f86d238c2469c0450c711fae09e8126808b18dc02287eb10d922b65cc8ba906ee267a3f5c0450fd618641cf8be911a5225631486128fd718dc022886d0c32011409c8e75075a10ec255811311861f4c483874b0cfa3a6c0538d5508e2104c75747cb86160baa32bc5ef04c5128e0d68656820b00bc08740458c6e011419f834b073e041442c8863096e375c43581831b2221a4415884f17a21bbc378871d0eba341c6c08c38820b0cfc1a58139094604121a6c2f90f410416022810507721864038839f1e1608941a68e95112a22fc48188ad096e1faa1a6c045020a0ee4038833f069a0d2c09c839f0a4e069422e80a70c321ce445686778d460f4630382cc820b01143e588630272311408283d11b860f4442c84b70f7610f419f817f08b211741f08471014e00ec26d8677027531163e58863008a21641cf882f19861d146138bd1109d1f2e62287cb027204141e88dc29d23322c69147cb988a1f2c09c4d938636220a33cc6790619311609c8045073e3a4462281051bc218643a28c271e1e3c8c25b8e071a461804089831118f5311621e86190e021bec79e833f08b23c3c7918c4507c231fc027806b1d56364a622c471081e311279ec39f1d2a08946f04f198122013a748c04502723c64082843d1bc23af419f8de108b211c41cf8e911e1e186479c8dd70fa23b5c4824f39897612dc4764f198c3201141cf882f11f2240c3a28c2717a223ba251ce8509453c4618d8c7a8f971f2c60b843d067e0f84754c14108b91f2e19f87cb06963a1622e80b70921364e197830e9a6f104c26c4d2b8c12165a456cf0b101f08946a44311862a0c423f5c60517d919ee1c8838b06fe2e3232bc7390b2f1a8c38382cd1b66145a09bc43b1d51011609c843b0956044c73a839f008a18dc32b87bb10c634dc09b859710d5195e1cf86191a6e22b469b8619073e23ac69581368b2f203c33d44a19a563a6a0d7c57f0a51060e27f85790a4104de74d80a71d0902c617c877a808b04e473a8597087612ac09b8619073e12840c18045035e38742b185670aea16943e887b105e202c43de4045873e10ec25586370776044c17f8045103618641cf8e1d1e7616942b185670aea0bc448287f9110a02c60e8807f868a156a022c6190e721d2c70e8e950e0e19f41398a711d36029c058845b08ba11c41a88eaf1b4201fc0d68d930cae01120c1c4a1027239d42cb843b095604dc30c81830f821ecc0d687390e0e0d546d04183827210ec73a84ab0c6e128427c8597026e0e7c3f5881b117a06b401f835503051fae21d84ab02261faa77ac2f11009128609c8e750b2e10ec25581370c6e39d43e78619087612ac08989030e9605fc33e8e9b014e116c47784711e3d04de089839f100618dc3dd88691986218c39c874b0942)) (q (ReplayFast.packedGroup 6 0x1206211841d00e9112633c84490902240a787c78117b93a5e25d8f5c90b71c0442d44818cf211247e888690c3212047a28e968947185425147358ae2242233cc7350cf2241a711c2f90f4919e639a84811e8a23dc787881b035a23b47918f390c3e388c238847d0f4a02dc22d845f0c1e0d446d0870317b219e43194e238e6a12047a288f71e1e23b421c881b1e463ce430f81ad1f6a18cc43283151c4624127dac7570eb21c143728def1faa36827d9c5a905323eb43174f5d88721d2c75a86f1062a3bbc24e4f4d86ba1172787c7351fa2218a695c60909392fa611287191f512dfe7a68f5c8e6b1cd424a84811fa2185478787390e8a309c25b8fb3044a2fa40898b7f093a06b421986051a552fa630a87010eae0c3c18a8eb50c66205c3018be89e6b0d4422f4f0f8c2a3ed442747359e1e12047e88fd30242216440c88fd11d206b427c84b90c3e0be43d080b71f7e1d5c3ac87350e0a1b946d08def06a2117c2388f349f7f23f43198865062a388c47d47358c2a1d5c3ac8fbf0e693f561ba84689fa7120430a830f1e8a0c5475f88e89e1f3f447e984811ace3c2c73a8f0e9fa70484787434d869a21627e8cf590901127e6d083a10e06309c24f48d9982e04f41684679862a19e2240c4490902240c46e86170e021d5c46c8e9791f23ed447748d982420c3c18a8c8711dd120646c881b0902218c0d689071d2e3f42711c6270cf11c8e15d86210e45236630a8c1511b220647da881691b318547e88745184e1c043ab8c1511b223f46ea8113061e0c5471148d99fa2120460a86150e8a1cec3848c271fa6044c6ea88d910b13f4e2408c150c2a0c4c11287010eae0c3c18a8c8711d212dc63d860317d23ba2711cc8711e5120624089071c463f42426c35b199603ba240cfd1182a18543a586f1109a30dc3d08481030234146fd4e238c2a0b3c0d28e22991712dc6ea8c8b18713f4646b8615182a23447da88ca9f9f3c8c4314fcd908620ea787cf0f10b13b3e30a87010e8a3b3c39587170bb6090c7d44fcb844a16942c84fc9835a205a738c6151ce13f1e112824a8f731ee40774fc586ce155a6fcc7b91b411bd66fc8728897f019c37a84be9f870e7c20783dc87b318541ec8e1c9cc715cc14e8e631bdd3f0630f84390976367c3194fad89f21d5c3ad87050d2a1c643228da104a2163c7d685dc9f7f10cc2cb4fbd857618943914fbb896631ea7dcc6cd0e1535c66b886329f6f31e46f742b9857216427dac745184e1c043ab8ee5990e3b9464c4fb3896e0c341898315022631ec300849c9f630a742b985da87b30e7c14c86150c561a6c128803b179a1cec3848da10b1a0d441ec8ba89f5f15c47324fad80760d441cf83d89f5716a47d44be9835a2fa240ac4b71029209630f862110491e6625b84b90f313ade75b8fa989f216427a1c1211e8634927d3cc051c313e9634d870c9f4711fc1ab8e469f430d5c41843d9881e0f627cfc0950299377639d84f91bb93e763c0858e9f33159c6bb4f7d82263262743c3a1078939c674387389c8b309c64c4a2187420d6c7238a210dbe044c38e8e450625360e1ad8f6c98871b8c3a24c298c2a3cea50ac6151d9d239e20a83c48893305422448d59ada205a41ac07108551bb61cf8c428b2b176c3958f9d0e5113761fc83b8889313742ca88d70b2a241c2ca84490c72185c0d387450af22f6438b88eb1209165626e859511c6165422484dd11a218e426e84b70b9e204c0d388350afe17842f785b110ca1fc43ab8295125e1c022cac4490b2a23f421b847f0c7212dc41081a70af215fc2f685ef12221ffc30e82950dda391c36c8bd9184e18cc7728dd48ddb15fc25b8351142a0f5c337839f182e39c472a838912e9165622486390b2a185c0d387450af21c5c6c188fa834f140c0d3459588fe1bb42f686170b2a20c445cc39f06a20f5a376c47f182e044c6ea86ed0dba391c1a88f5e8893137422488d7089223dc48384dd0892305c08988bd07420d4c7b38a20906b237c2bc88e48893137460b81130892234447188b3096e0e842098f6711a9112641a8c170226112423f8c2911723df42098d2911cd30a621b8c291f32112a224c449117611247cf4f9d8e322f644754449982e3e740898437096e375437686f10dba1d74432847f108a11241a8818311813e7660b81131f3a22ec60b81131f3a3e7e1a984131a5223a27cec4b71baa1bac37d847f108a136420c88c48e5f0a643974f9b984e1272694c47f1a5230627ccc0a705a130d61a9841308fe30d47234f978dda1b747234f9586a637427c9c5a910513e46675855c9acf0c4c6b3830e820b05a40824f8f8532176a7c6c2950bb53e2e20a85de9f1316a4310862e9f0f1c043ab862e9f0b1c043ab86349f030d4c60c4f75881e12cc26c452589fe14927b1c3bf0bb9360e6e485b109fa360a738c4b70f871f0c7034a9b86a6104c22483c50daa1b7a428c437074211fc1a98a9a908b11fc41e483589ba39c47b98f63106a211474e874b0de22164426c84d1ba9211641b8851107b0d4c418483589ba20d441e8845107e0e8425b8413109a2352738cf6309ba39c430c8f751f02305a7c1c1470296023c0294f818e961bc437081131baa22ec1a98c1911d13dd630c874b0de2137445e8f7511ee241c4268bdc9ce3186446888d711c639c44594c299852) (ReplayFast.packedGroup 6 0xd4c4484019831e16641188501038606cc291857b0b960ffc20584d300321a7621f84a889a701341ee4019831e288411881c30a0206cc291857b0b9601c4690840b07fe158c29381dd044a1694120801904aa1974107836106a204b409587df09a639fc06b82e91cea2bea269cf6715f63d9c17480d701be1a744d1800f14190b5605a82d48033063c5108231038614040d985230af6172c0388d2108160ffc29381dd044a1694131879f17a608441b082cf05ae00ec09584d300323d9c73f8e74803304ac31c8e7f01ae030400c8a9105f2038a269c35108e212242778147014e123c61b8ab71522186435784d311411abe18c8cd10d5e1ad436e875f08a236bc46f479f8a4615ec3cf852689a712ec44d84d3111d1e7e036835106c21e7c5608e471cfe18e2759cf7305e23aae7bc887e9cff06342794e4788e22bee72387570d5a2bec43f8bd51131391e4148861167f18744444afb8d5a1b6c72388a117aa220a430c82910c218c23cfc071025601b43cf8ac1805a086a548c859147f12ec42740e38f4212ec3ce401995222bec5ad8aa5177a268c51f80190116038c3aa479f84360ba407c80fd028d1a7679c869c8f370ccc19a8ab48f331e643cf84bb0f352ade55b833306722b0255bcb3f066a2ada710cfdb1c423dc270fce1f05e60bd43bf4e1f8f160bec3f341c38a02070c29385230b0a14fc6004da38fea0bdc4274c958fe20bdc4244c898636218618c887290bb047c2574847913222844488c351145209e18c8303192218d2412c2d51e191f866d18205040207bc4b147df829213bc31c47c583161f120e1c18f1442140411881c30fbe14840db87e10aa230023f2c7f108ea1fd23f1cc350fe11f8619e855d0c4e3c323efc1b70a8614fc78687dd85d6322419647d997be05220e1c18f04ae28840db85990462169428085cb03ae01b403883ff0816102469081c30a420d041b0802f09521f6478b41c380e206dc28f834f192a183c21e843f0fb20bac2b181c30fca0bdc17887e30fba1f8441287de8fcb0bdc17887e4904b12d461a41c3838620944138f571d551f660958e7f1c3d063e28085a11c2214042d08405031e09742f287d8831f063c28f8847030618e2423c5010b42101442385e10b95215e25b883991a220e445d4847831e16ec31c4845863228d241cc4131fa9209e42b8861108e211441c418f8a02168470885010b42101431b87d9144206cc0c78563104e0edc42e861905ee1fdc3f487f512530c6475a485d836e06cc41b8f3b107621bc0348415056e10b449485de907f011c0a448379a2e01d40238e1e904f14042d084050c6e1f640d985c30b09063e0268e0507620a0415b8069031e387a3ecc2610a46097402382811d662fca0e1c7d910ba20fc413883710c2070c1a98415161d3f561a9847f172d288628082330b3a1684202834b067e14845108527036e06cc786cf4b1e193cee437829d0fb53c2628082331d2f0ebc2d04d7986260c3408e8750944308cc7848d91061a0c8c66680750bca011c12f469d91ee23a445d88ff0972187c6bc46978b52306a288c4490c6e0f6423885110d3a3d6447989150ae221b423e87ab016e117c1a88821035a3fb434b4511982a185428883d908e21a7451088f508fa3fac3d6469d982a18547ef8c150c2a1a74288c5111d2e205a34ec3d90d3a30542888f3b1fa91a7661b8e74874f0e9c1ee4483890623921d3c3a70d393cee30a8f3b1d2e15c447a4fad886e2fa2241c4830f5939d67d684831ce93eb6465847d0f2d39d623a879c950308e41864a7d9026205c23b878292932a044a4837d14f90f66224863707b1347609084ae87b3185460a8fdf07b23fa460a8fad1cea185468e8fd71fb2117c1a88c051b413f667d68fe907b2305430a8d1d016e3f627f6c70714213fae05b8fe29fd30f6473a8fe7887a3f961ae84589fc710f422d4d1d90de216468e883a9fc3061c09e8d669ceb112431b8e749fbb18744784fdb9c421e127dac06b00d20cba73ac3d908923eb430a84e31cea305c7da8fdf08923d3473a8fda9e9b10f47a64fb588920f642718e750c2a3ed47ee8fdf91fa3a5c4794fdd87b211247d68fdb890e18547ea8fd985f21e843ca8d1d0f593f5e30a81ad102e3a5c40c4fd590de28844014fb588aa115c0a08e089f6706b40d587d69f5f13e42c74fad9eb20f627cdc56712253d7613f832e9d9b169c7664ee1904606b44374ecf8e0a3b826fccdf91c8d3ade1ab8fae9cff39fc0a54d9385f22122510c5710b523b3a1ecc3d91b2630547ae86790c2a3adc5108fb49d6f3a5c45b4d938c2a232c6c98e9711a1364e47188cb0c3e1124090830f06260c541128eb70b5218dc4724d5b8eb218ca5f4cf9b0e890f6630a83d911e63a5c60a88fc87b3112431b86151f663054288867907b23a5c47a43d98b520f6430f8be887b30f6440b4511903223a447f82990c3e16a42888859035a3eb43188315061a08946ad8fa88a2323a430f88190a220c546c9830f061a30dc08e8c211ec914462d482990c6235747d643d987b237442888ece9fa7187c31088809f67232c40988e50c3e305446884bb1f6606940d682cf10912fa625d8d9f0c5e044c3ab8be90625367e30f84bb0872367c3174fd180da13327dfc7091d193ed64718b9d11853d764748d83117519e621b84391195)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc6744807e93b30cfc4124815844a401a3f1c13f102a400428087e30a4217b42f08a1f07c234cc1a283b3107a3cf442b89d88fc70d7c808833f067a0d046998d1d0bc2179c41e8af1052a1fb43fb84b70fc52bc65ae8b5706f62d3a40acaf11036140429085ed0bc2287c1f0881495e30d7c40d8815076e0d0468e49fb97462daa46ac8071026206c18c88d493e7104c6cc49e795ee2cf412489fa93bf351c41784a8848f277c59189f3048e2bca4efc9df048609244f349df93be0914578501b844a34ba80cc3190609405e66a84aca02b34cc2f183dc833302d40cc4ba3973e18b45d142af80e60aba809c27b05021672808c5010bde17a47088d32906b01a441a4fe982da035a328cfe90ca10abe03682ae999f005c667500f82da0352806c9a3173e0e245de4d298a023f5a61ac073046d20564048819102634a461a43d3902a200a115c58d045504fe09f8f5907a5402e17782eb193f05cc06b483988ba02dc71043d3827e388405b813f07a63d3a33cc501031d147679c88e9097223da09fc3d3030604fc31b851d1ebe34f41688449028217b418785e11ece287c18a8c37092634cc1cf8e531fba20f464f87570dd620e433c8e06993f18cc6438f3911d120f645e88d7107a23da28ec13f0c6e0f4c64f8a210a3a402628185268a3b3cbc02682570626048428e4b3f8c6630e459f4c9f8c6e327c224413f8c6e04fa7e8c0691fa1401e2d2859ca00b1ff417b886aa0071f5c17b880290bf217c63d4e9d8c323a727eec61f1fb9217e7f6831910be070c6e85001986e124a7fecc371c3d327e28085270a42327c7fe4fff913a205c7f9884e9feb119c0ac48258a023fd209fc13f07a6060c33785030a4e14840dc88250bda3e0c029806b00d2023c7f481d71ffe387c05a80dd02153ffe61b8f649f070eb41eb4a1f876e34ca412c13f07a6140c293852103063ffc7b381b9104a0b4405385ed0bc20f5c1a28a1f10be34e630b8d38904b06e4029806b00d23fa40eb812b1f0602d44124fff827e0f4c28185211ff6014c03582371ffb17842ce4ffb8a060ebc7fa4fdb8bda0f5a423c84706322e127ecc3751329217e33c885e9cd319e442f88d0827f18dc28183d30a4e095c0c781b703063c340268d79087e122409f888f073e0d3c73484a8827f19bc259813f095535e628e8f2e911f0c1c428c88f05ee2142447cdd70ff921466eb886a8a3b3254183851d05ee20ec42888588a3b1fdc42887ec87a70d841e98637067e223c61d851d04ae1124606c5b71a6514762bc8c3b067e18dc6608449009a011c12c8d470a3a36446bc488f867e0f4c31b888f089234cc7ed85e1186e124c6068fd89fb70f4c31b888f08920cfc5dacd330bc23de2447c3d30c6e19bc281888f0a4606dc12b8489062604fe09f814102223882447c3d31442147c167804d06820cf419f8637060e34742f084c5111e0bdc3fe87f7176a1fd20c2c11d064a061406981788f6b1fc423f87f887a718dc3da8fdb181a0f4c2bc8fd89fef06e461d4fdb87a615e461d8259008e013428e85bd08563f66337833d0e491ed61e98c3b0912115c3da8e2985a206e23dac48908a60f4c27f8c3b036e363c786451d8af217d4215807307f6156c71481d487a70f4c3da82411faa147419f8ff719823f6c1208fd89fbf228c25c889c9fb330342fa80411fb10f4e2f7851f059e18dc3da8fdf07a609040298fe9011e01b403484cb1e5e2adc7fcc4b91b453fde11e8ff59fae34ca7efc3611fbd3fce15e8dc49fe31b243ac4fef85ee1fd27f6c31911313fa6035806906593f7e1af87b5091209041a8866f00a601ac047833d046e33040208e210f3e044450f80a71abf185c6af48159066089c43647b58f6a20547edc0911fb30d7c0294815902a1ed460685f50cde3a8c3f087d69faf16842dd82369fab140c2914f798a0206e429148158f6a20541e9805300d601a4036808f065a18dc2658ab7102e12e440d48158a3e0b3c1af87b500a601ac034806d011e0cb431b8f2f0682132c2548815156d3dc640d847f102534a640a881a8f6b0cfc3da418f831e16723dac7b504b2147c12b81b7008e01343378cc10c6e0d84797835109120cf47b885f5081e10ac03981d70fc21fd46948a1e9ee31c941ff842a9ed3124c3924f5787fa10aa584cb41130207a45844ea38516075a723c4c5095e047c265840b07fa17d2633c62f0c6a187418c88a69583007c63347b5867e1ed41678e20904b035c1748e1e8f6b1ed412e85031d451ed63da882500e608fa412cac1016e10f422d8487158202dc337843d08b6373c68284a9008e2094723814702163c4e069812a9c8f03fc70b82e89a0b131444d84ca95831ed402680470cde0cf41a0823f00de18dc2158ac1099612a257dc8a90b62229a560c4c905aa12247b38f69156b3cbc548c4b71a091ed63da833f1a65226e08f8185028d1ed644d87b50bd2097244dc5010bc2148a357c439097630f200cc0190a021abc2f087df86c21482357c0190c6e16dc0c782310b4a288428087df0a42148c0d981b704ae075c244879f1b520d44357488f9076218c4248859152230d2357cf0d1c42223c0538c9508a21b645ec86af062a0ccc19a82e901ee2ad2447c14d0296061409547df8bc200623cfcf73192a11fc78941c383862262357c6351b5e23ec25b89048387) (ReplayFast.packedGroup 6 0x2bf657e858d1615135629081bc89a3134426a428385060752723c27d056d036e06d8ddd80d200b26bcc20d005d344e27f8d129adf331c10d4a7b882a0d542ec8a7b0a251cce39985349ab314142ac4d1d8e2a1d6a689c57b0a4534161db84a899ff28d463c8e8c99872f4c10e4a1f89f21c2438e8a1f0a2932e6771858e994f02dc6824c2b98561272649c6151bb9318e44482f110d530ee11a822f089130e60a08126981b02640bb88b481c338f467f80e097cf02642708f56976b166451d4b378a021672363c6db0d8d2c5e2828d0e95e70e7c2cd4abf822e3262548c2bd0609291e1bb8b9a86071ab41814a1f9f520694112825c941f154c75149fb85a206f229bc61d0a6d277e16e8ca6831f15f40c749d9809a0f7a498c6191985217e00e8c6290ab0b647304159806a05623efc4d91ade18ca3eec2a90362088a3e5c6150e011e7e243845a8f370a6419d44db82fe136a2dec7390dba112c6e882c906a221545f3400f896e30e2005c00f0656002a1dace2f13163f644d2400b801e15fc7af835f0015063e15285bf0be905161b185208017003c2bf800b03663f52005c00f0afe01f4005408d811a014a03ec5030fbd002e007857f1a8e01f40c18c3b09fe1e7c7088c0d0c6e0cf4224818f001612bc254811f1c8e132c10385bd0ab5002e2448eb316fe1124194812d028a002c2de85bf0f8a04fa005c4c509123acc19485f5106a356406e812b148e147400541458912084c10389310ab504fe3cd8b3d06722afa03ec637001e15fc09f81451ece01f20a2c82f1a8e0ed2072c33d0a4101f607284491d3a0512005ca0d166e2d6c5528b8500fa002a1dace4713bd04fe00782ad054a014c09f80c10fba0ed209fc00f0afe122415682a5027e3f5410987cb0fbb003c2bf813f054a03942248d4709121f7419f833d1faa084c42f84af095232e439249a7863231ea42fc4c50bd217cc20647cb80ea1f14069810e828b14747ee885e827f003c2bf8f5f0c523002072c489001e15fc6a385010f9614847088d330b420cf42dc85bb1ece40444d38e471d02300409f80c113b220d46ac874917de035c07281450f32279e1858ab693b31c940168cc71f3d04fe3e2813f021e0b9c11049a797a608845bf813f8052014c215813e926317ac39247dd8a52148410387dc91ab24c463d4839886e113a412c10704411e1e18c87868f97140470888248f3f15fc27f81d1067a070a32bc17706590ed603a8c930295070e313855c827f1f140a4811d00ea00a4050400f838634f400741398c4e10f4309400f801e388405b8d98801f003c2bc8f0d1a8e3642007c00f034e04fc0e185ef04c6146c28f8d1280330d7c1ef400f9c42037c0e18241027e04b432b825f04c6373c09c86370f3e006411f818f00d601bc0398285050e17b428f802f0912132c0074019827e070c09c86570c6e098c1da8d330bc200621dac657038604fc12f8dcf027208c42808e210c6e3c3413188391c2217b428f83b50f8a052444f82e9076e3c4a1dac4890f3e3cbc03683b5005e2a448064139838604fc32b825f1c4218dc510822f02721f2c6a388d48f9704fc0e18e210cae097c31b8a21045e373c786813904c617b42f0851b0a3e269c1b787c5069e052430787ca934f269c66c8e811af1269e1a7840d087e131209cc8390271195e78681c3027e0a8c4d386570c6e2fe46e685ef0be6276429087dd8c1a1f724ecc33d1e2d269e0e18637144217bc6a387b711ab34746bc488f8be60f72428c06b1da520f60b2812a9073100c72a87c502911f8e46f85b111c51b3620f8e0a831f36a411f806b00e60a1c36640199a8e14040c78e111b52006472384a8801f1f8c00746cd885617d232bc6570a46140436647e3a01a27ec3168b7d071225fa007cb5f134e2c5c50781e9001d1b361308263054608fa00cc0191a65070e0e18f3f03863d640e1813f0d9a0d8c41c83630c22344a366c637038638847ee80b71e5e1d1c5da87e30d9a0d4422e843b15362bcc28e83070742223a3f1cf771e7a186417b83190e8a3b143fa46cd8fc6186417b874b0ffa1fd43668bc88fc721ac427883309722f2418c8ff10c651326209824789721d3a0e1c1c31fee060c61b8f011c3d070e09f88510992091c31b8449107a1f8c16880a711aa070c3f8885785f61e5a0e1c6170e721b74228844b0386182421a8319108f371447947e3986e091a264c2470c6e20f43f18ffb099120f661b847a8993140412387e3104a38442f0859d0bda18dc4ec8c23046e01bc0398a1f200220f442b84c9108d1f8e12386370fc52146281835f1a251f0e18781691acd091e12386370f3d091e31b82468e8f3b0c41d42479d3a04fc7978c95048e1d1c22483070e961bfc4f388511f8613623a3d015073e0ec454d8437096e1d1c76387c29537214c42c47479f2e386a123cf2f1d3a091c22483070e961c0437f87570e8e279e25c889d06323ffa3a3c86509b2104c4604247992a3cbc09f901120062ed4412839f0912091c3a382f7052a20ec1a98b488e8f1fd43f684351535091e1a881b90e8e091c18c8c2313cd34be1138d2ea043089c1255015a02a3de25dac449105e2ed280fc3a11dcd407605b8e02a00f0d8c1f04f3d914e15bc3f44d9986c23d3a5d1c5b70b392bde30186328e8f20cc44884130c321d1a579c82f1049)) (q (ReplayFast.packedGroup 6 0x22c4e389bb17fa0e2c4e1408b811626f407e819a8117025404589b3042200ba045c08b033726e462a904281fb077c4e4819b1366410c10c89b701fa0ffc6424ce7928626c20cdc095005e08444e38ce7137a38ac4e0819b06fe270a673c09502d20a2403a83fb13820e446734cd799ae033a045c08b01f938961c78d8b867a26ea62ac21917ef0ccc4db40fd812a05a407e89bd03be2724146807481fb025470b89b517ee26c48218219136e09bc0ce81dd038205a462a81c50d0a31dc6c5907113921634828408b811626cc1088d88811710041fd840707c602540b490711392022c32e89b6811709dc04a8bf7137e00e44e289c103ce022c4d8819d0382025401680fd18aa26ac0e286431c4941c61468c6098ab02544d982dd18aa26aa836c337135d0a7e1c989388487054c0aa81f793560b844dc41e3806e154c4de80210a86271c03b806d00d201ac0f189390132025483389c1135e26dc1f385d704ce090c0fb829f209a1cde1bc89c283c7154c836419f833e09bc0f181c684e3027c4e0905500ee025c49c809b135e41c44d9803700d641d44de81d703b6077439b8271137241de1718ceaa0eb025c49c809f20e70df44e0507182a609bc32a506f81be039c06a89aaa08f119c823506d937a150c1c189c6a0d719544d950698a5614c42e585e5138d419e04b8074a0cb0df41c089c109c2270a82ec09f20be2702338c9b703fe05ec01180a10222037c03b8e57129e00144d88c0d0a3e19c44d9820b13f5415e01b827118e508ee11d893920ba270c82b83811379415e1f1836f0476417482a89c1138624e483289c907e2415c4df50658a820e5c4e3505d847624e482e89c107ce418e4de9061867a417e1c489baa0bb0f8c069905b137a0fcc81a89c4a0b73c5c82cc62719d5415e82b89c50dee008c1f180d320b240d4088505999420e044e1505787e61bda659c26904de26dc65989b4847703f482789b905ca33ac4de83f504760a344e4505587ce0f94829c9bd20a30d144df504f866a26ba650c0ff194141360a781531356040406b504b9c5626bc1bd903aa09326ac08089c2a08f03744d55045a07226ba81bc20903ad08ee1f9823b13893fee1bf89c683bf3fec81b89ab0cba26dc0ef89b30422410e04a802e83bf09b41fa81df0a660b740e5868d207b1b141b5503781fa38ac5f789c09ff73fec81b89aa990b32144e05037812a03f45f7802b1382321410c89b69ff711946734e2b86fa0de449c8ce797fa270a642d03d18470df449c46f7868a26f2157cc0f136a1bdc49c8339136e09fc04b8c23135a00d439f874105ba06744d589b119ce084c12982ae984709fc60789b50616227a607c0371c551bde00f80f10dee07ac01b803505ae26d464289ac981b053c0ab903713891bde35f87410c8e001472b41eb83961cfc34180011ff5077e0f581df03d2271c4d889390dee33244e046f786f6271c1be893917ee02548194009810e055c004423b87ce30344e040098ba614bc0f582690dee00dc01a8009136a26b460781c706160a14120868d04761adc2c485b48def09a400f87410cc20a7c0d086f7048226d42da8d851846162460b4d0182d6101c2a089c72086340403a89c1012a0e5449c49df93be26aa821c28d20830ccc4dc503f841206ea81ec37913862ff4819503b938e197481cc339136d40de1fe903589c2132a819c339135d40c631689b8a05f18b44e2453b8a7e14ea6acc0470299258e4b1898b06fa2e5a4b1c37106ee26724afc0bf05a125663ca82f9107521c618d831910e125164a2895901d629424a2c0f5128925762a98dac8f5f039c067407980f2242a3bec0a310bd1dde091830e8d2316dc6ac41f183e206040be87ae83e31df40bf877683cb1a440f281f112ba1a440f281f112bd079634881f703fa07944b1495d83d625726cfc1171b3d40b61be8371131d40ae1c38ba6a05338441b24f9d807e02cc09d45bd886a16f271fc3a11d29096e0d2825a89370e847ce849a9887310c2344e1d8c2a3872648c3191bb12bb61138bd5192220a21e6c03f0799080e2b183831c7d07c60f8820303fa2bb212dc2a904b5409e0e882a90afa0872812c1b105a9255e1b189571a7d408e1308cb104c5405621f8c9c84ab095413f831302de01d26b1c3e107ba0d441cf8d6287530ea426084a8a0230984048805094f715c453d500d8ac20d142cd500186b638627ffc3190f19315e62b85129ff7191c01343d587aa01427f8c4f71bbd02be3e380af0f753f66048814c9f6f3edc6b44fc38a0a16727d2c04704c5287e1478a1e9e17089c6f78fa517993b3621d8c9d895e327425445238366148a580c36308b12bd61d88e808807102c2018cfa95df05c478549618ad63b32348caef0d222582577caef03d2078c57a4aef95de07d45804f9f890e117a612c977086a30926f5c4391bd53e5e2d48590974714145d14f778aca16ac30e8c1a9e7f16dc67d4f3d91e21ea423b88de8ea7183c17545f784120b84625458f8bee1c742c786bb0bf21d4a2fbc75b0e7617dc3184f1787f60dba789c3550a253b8e30b87009d8f3b1c3fd857110013b1e2bb8575121d253e0088ec68b930a342e440f381d203c4079894e9da714048098c7494830e041c18a409d8f07d40134ec5813e10b2761c06900e210b2759c2c306092c2e1f583f513fd) (ReplayFast.packedGroup 6 0x14ac1b740a5935a00d46ca806713820fa402d802b1366053c16e885e810f019c4e0808320c5021601589b300ce270402d8085029e09d416f895d0e7d021604189bd0072414202dc0850112016a041c0671382308c04189ab00d2021c080802c810f019c39b89c08107019c4e083e7005626cc0a78083135e02240438467138a05dc0b889b9135a365413a82df006a217c06f80e71bba24e2043c0671382020c4d7808907ce021c4dc816f135a02940748158814b00ac4d98269136e021c4dc806713820f9c1be8939005626cc5fc89b103c20b74157408780ce27041be80a48107019c4e083e7005626cc045816502d605a449c89ad138a26e4042846701a1019e01589b300ce271c0f78167010e26dc0418939005626cc0388bf9136221540ce89b902e626ac16e81c91af2066e2958c8482cf020c49c808b135e00ac4d986891812059c4d580e919a626b40b7907082cf05cc4dc8083014b2fdc49c4087810640e449c4067810624e404589af005626cc05289b704d2021c03340a580de08646524067810624e466489b1011626bc01589b300ce03a44d5817302da05d40cd89b9135a27143438035038a36d2033c02b136613a44e281c500ce00d400389ad02da05bc4d589b9014a0b7c0b344e989d205d44d544e982e226b40bb89b9005626cc16f8c9b02cf19a40b341c587e60acc4de4167805626cc04189391992339a033c083127233244d8802b1366007c0a780670cc23024321819b02ce26aa0cdc02b136605cc4dc82d91285059e0418939199226c401589b3003e053c0528d9502de07144dc40a5805626cc0a78ce2810700ac4d98083137205cc0b780a5135626b40b38c0919a5059e81d89c7010626e40bb89c5014a05bc0b489af0102059c4de82b3135a00d401589b3003e053c3258c6d1362066c03342b387de41420cdc02b136601bc13782690565059e04189b902de26b401a8169135e02040bb89c502e626ac6ca80a52076271c01589b3029e01bc1f984671c822b047fa8c09136e09bc32589b518da066c4d84083810626ac0b3904e810740bc01589b305be09d40a780830e8626bc0408654810700ac4d9866b0c8607b401589b305be40ec4e3814f00de157c7308c4f010626c4159c9b5136e066e12982b2814b05a40b989af01ce26aa015c02b014a26bc04581670cb224e2052c19b014a03c4015ca0f0cc600ac4dc84e9209d31660388069085d13a60b384e90e850336043808300b726bc04589388057283c331802b033605cc06689ab137a016c6cd89c8819b053c0b9816f02ee26ac6ca80cd1389283e0cd864718b2283c49c4c59833640ec4e3820f041626dc4d88083129d00ae0cd8c59127200ac105903c8057316449c819b136200ac4db820f207b271c81dc38f0706317e07e89ba8e87059c0b289ab18be26b2015cc591272004416b802b0106009c3238663208205a40b9816f135e1d0c4d54d8b81164112642c36f137931660cd8a0f811632144d7419b8336059c4d787af82e641c2336c54703ad066e034802f033619b44d5419b935e05a44dc816b138a283c0cd466d8cda283c4e4466d9272039c040814f012a420c33680010006004442f89b104da09cc3d789b71b1626d2336c0e70056420c040814f0cda009c0038c588cdb40bc00d802b029e02048418755189a26b413c816f137100ae0ee80690cda037c015902f127119b60ee8069005e19b24aec1dd00d200ba336c06f127240ec4e3866d1b7e41a2336d03b138e150c4e4866d135605cc0ba907a8cdb40ec4e385431392151c4de83f5210219b44e2817702d625744d7466d937a119c295814f05ae033e067903d0cd940ee1028938941f01bc0eb8543141e26f44e3907901163154822502f81e226bc0b3865981d626aa1f8c0f1135d02561fa83f120a5016e04a8169135e016c07380a5990a24e204ac9b9012a02920fec1fd135d029649c80eb137202944d7816b205d02964dc80a5138e083c0fe405b990a05dc4e283f702de26b401a8d95029e01bc49c808100b63fd432c89bc80b709b402d903aa1070b5c840c06f03a9385e16d89b892bb077449c90690f5f02944e3893900de046c4de83771376147c4fd40a5927208144dc82db014a272449c8081029e385c4d880110eaa009c4d6864702e2198c4e287af08ce25744de4e17814a272449c8e1720ff0e0c4de47438e8626b283ec3371371029649c8081014a26b40b8907ba05e26e270bc9b90aa637340fe40a59372016c70b89bd07ea029270bc9b900b602941f8905083fb0cdc4db40a5814a00d40a782db10bd016e03880691272016c139827904da26d44dc89b71c2e05cc0b78177135e26ac6ca89c501ce362c4d8801103fa009c32386631c8238944de4d8b991a0c946d44659806a19640098d8a83c709cc4e48267136e078c1385079870624e2838c335137141a60fc89b0a077271c10789b6a073022c81942af811626bc157853120750abe0ce808b135e0224074815303921a2460480cf055e0ce42338277136e27144e48097180535e60ce8229128607244e4826504d20ffc83489b6990b083481c4c55812e35e20e2c2db033a078413a81c50d121a1c6048c7317fb001c0654bf78116413a274c2db1355077e27484ca833718b44e44095841a2fda045c08b138e02545fe89c306fe03f619e89bc812b))) (q (q (ReplayFast.packedGroup 6 0x253c06f8c7d07e1016e004893900b608a2040c2e12081016e325801f019a002449c801b0056151c08d8cd91362271400881f507d2016c4e4826d03b60b5c0fb8345137e00e431e81591899016e0158c60803f002449c89b70102022c4e0801f136609f4115401f801224e40f6808b138226dc0428009127200ac02d89b1003e26d4638868518ee029403a828104fe27244dc83eb033902960d080d1136e02040398401081226fc4e48ca30149007e04589c1136e007c4e380091272396c82f405b811627044db8081010a002449c802b00b5034604589c1136e0204042801f138e002449c802b03ba085410789b11366016e02d86470d06067c18089b513921024658405b801224e402d802b18da037c07580d0811726dc0408085003e271c0048939005615042f883fb139232c421789b504e6022c4d981a1041a077410a81c713621a0c00886471cae13c44d7420d8056007c4e3808107f6022c4d98cb1136a06842f88541139202141588241041a1a1463b80a520a10836004820d1271022e107827d0cd9020600f89c70cb217c404089b3041e391a040c01f138e19642f8808b137a002449c8081137e090c1bb89ba84870f3c2164081937a007c32c89c70be2022c0048939048602044d7800912720e0421784ed1385090e01c801f0cb215044e48277137a0fd44e385f10116021400489390056059c1c0842f1386419427689c5135e055c39f86c305ae411a106c1ed18e1059e0048736811726f4042801f02ce01cc04589c682cf01cc4e38009127200ac0ee8215041e26c44d9801102ce2724180868d0d061b143238e57135e0df44e08c7507f227144df86411b76283c4d541678012083449c4085803e002449c80851366059c4de8533139208362a0907282cf007c4e38167138236ac0b5c33d068a0f7a0b3c00920c224e20acc0df01a3035c4d5408b8bde0ada043d06f135d0216295801f1c9e271a041c0df01a9007e4ae8009801226f404289c70cd6020a004c009139205ac6c540098012270400f8bf08013002482589bc8107007c0174009803e36240158009136640e44db80971959002604189c520620fdc04289c7011626bc0158009136e09fc833401f805640e44db801f00b6270406889c902b232dc13f89b90c5a021a0acd039136e00ac04589af02b2419c13f907082b326f40ee9039136e084c4d8820d136600ac04289c7003e016c4e080d1139214bc180868d0d8a0fe41fe89bf138a19044d5815901ad007e81c89b7041a26cc04289c7003e13a413b89c1139205ac0b3401f810a271c0159039136e007c4e480d102d627040b3c37b1379007e04289c7005640e44db824320ce0f8c10689b3003e084c4d881dd011626bc29783010d0e09946398157138a0ff482684071382059c4e14265938e26cc29785a500721dcc4df84010ab5090e81c89b7041a26cc0ee8085138e022c4d78265050209fc13d89c9137226d42978155181e0fac1fb89c1010f021c4e241f782c2058c0fb422b8452083c33641f9840a07e44e389b10a8637320ecc09b135e03c404f89c1048608ac0ec42439b9a26c4008809b135e027c4e0801b00ee090c33481f9138e009c10786491b9e41544da905704e207da334c09f0cd12f9e28085268a8315044e38be7081e36748224be7936e2f9c4e18339135e022c49c838d0702317a5f3c5e307fe10bc4db84ed2065277e4ef89388a83271c2f183ff013e2f9c32e8541127226f4217838109d6270a5f3c3ff138e178c5f94a4185c240c2507c02b08c2035c07f89c292bb24e483f8e251271250e4a183771379250e13e802b0cda271c62a8939196e19a242ac12b1359034604f80d080bb00ac02e828118e901764d789b720fa26bc49c805d13660f8c0158855099624e401584e11a12336c2a98543148226f202ec05d00c6019432a485585160a344d98e3b13711b0e361836a8f5f07b44d947439372365c4da473783da24e2344cd9d013e41122a6c54d0aaa184a335c09906f62702334c395138119664e0864b937a157e1be855e8c8741fc4e3455fa09624e2274c277139200ac1ff8cb2855f26bc0a98cf7019626e416b8fb48393057c324801d00b6415c4da8647000e1afc13a826b136626dc62a89390392373c115c20f04530e544e341ef866a026c4d741c98aa60df44de41c582be007402d80010006004406589b118d237341be89bd0aa627241f5827918e5067600f803700b607b416c8c4f0d0e36d482b89c502aa057c4d789ab19420e4c4e1416b881200ac140906682b326cc0ce89bd04521a34362815902d627142308467209105ae4d989bd033a08a43448c090d0e0fd413b80df003e022c4d780871382016c0b389c3020241344d58c7305ba2ff20b3c379137905661fa8db881a30a0464040a584e608aa043c3fd0056021c81a89c2810f020c4de80851ff5020e04189c7010b19746c54083867a26ec04183871381020e1a3802b010626ac66c8d9101b9020e19e834501060264016808b018e0432041c3df17cd019e16e8cd68057021c49c808b135e00ac4e2817720e100ae043893900d231bc0438939011626bc01587af135500ae03389c107d2021c49c8083137a01c4015816f13720344042402b805626cc0438939014a09a44db8bf9136206744d68083137a01c416e8cd303c219ac32181c901a3) (ReplayFast.packedGroup 6 0x39ac7cd4159846609820abc0d31d75046e2dd8cdc823310546f140fd8c1e0bb2079c3690a71039e03781d681a3258c1c48994819b245c77540a58686166a04ac0f31289022e2d3856b0bb1021e2d28b36810b0d441cf89d881073f0c12e85a51c0102061318351034a3682031c2330b41017e1ae8e1480bb0ec42d0405b809e01ac0498c1d047100e61eb83df0126013a015c1650fd60b42013c6171f59007e28e862e8037183417540138366344a008c31b0f0d002624c873c800f0a042f582b4800b17142e584050b41000e1d58cfa8003016c4d580071c2e001c16b80051366000c02d89ab001224e401589af01ce000400f8077003632344d8801103c6009c4da86470cc6004c6ca82ae8037002449c802b0002006c00f4007801224e40158001003e001c00dc9b7014209b400d89c9137a0e0c2a04007800a26cc000805b1356007c004893903b200e44da81e304e626c44e482070aa2001a01cc039137200144d9800300b626ac0048939005626bc073801f00ee004c4d68755002226c410382531c5100e600f809f138200144d9800300b626ac0048939005626bc073800100ca018403b8279038a27240138647039236da009cdb11ab23612002c02b000209d413789b9136a00144d6814d1b61001602d89ab05ba000413789b5003e13a44e08269136e000c0048939005626bc07380770eaa004c00889bb1362396c1144003801224e43d78001001224e400189b904d609e44db81f91391000e00280028057020400f401b800209ac4dc8267136a09b44e48269136641dc5ed400180b626ac00f8077001224e40008063003600ac6ce401b935e00e44db801b003e0cdc7da89b880730004031805b1356007c03b80091272027c4e0802b805641aa00dc001003626f416b8039136601741f2905080bb016c4d5801f001224e44e08d9d013e26bc39389b68073007c0158689138100ae00d89bd07d20fac4e289c90aa6336200dc05b1356007c00483e707ea0fcc4e08d9d139201744e24005803e01ac0ee81d70c4e002400d89388003002449c8039000a26cc00081dd00060b8c00dc1ff136e001e60089431375000e0ee8c4a8003016c4d58009127203ac0428039000a26cc000805b1356007c03b80091272006c62680030026004442f89bb13620b5c052400180b626ac00f807700d6002449c802b006e00d402f8001000e26d44d680270616191c331832701950016004893900b626ac07581670072020c0028085803e016c4d58153135e02066ce800912720e244dd8e2b01f9001604089b702ce016c4d5801f00ee01b40048939003631cc6268ac10d0e00140e383690335020e02d89ab003e01dc0048939006e00d402f89b5135a390c345408180b626ac00f8077001224e404d89af02a6195201cc01f001224e401c89b7013e02144e040398106025400f8077001224e400d805b135626e40af80390d7e191c04180871376020404540a5803e01ac004893903aa0cf41058642810f002449c8013010d00e604189b900b626ac00489390072000400389bf067e26ec04a80870c8e198c0758cf6812b007c0358009127207740f481d51365021e00f8077001224e40158389004e367404340839372020c04a89bb00720cfc4df4095803e002449c8095136e027c1c489c0812b007c08d8d9d20d9022e00f89c11b3a027c0fe408380b626ac0af800912720b5c041863d136d02161c489bb01030df407e405b8056037404289b700b602044d9405b80b626f40048939012a022c8394095810a26dc1348009127207a402d89bd0056037406b823b01be0b5c00f807706ee072c0f5838313760df4341805f138e36743238671135d021602d89bd20ea007a041c1ef003d016e015801f001224e402d80d1067a020c82e80a0810700ac82d80dc80b700ac06b801f0012016c6ce811080b7270c004829e803f007c4e080091272417c04280fc803f02144de80091272007c7128540803f02144de8159014a26fc4e48085137a0fec015808302ae365c4da858d00b626cc0d08095003e09a4004893903d231c4342868d18ee1b3c35b822d0b6a0bfc2e7842d07760e9424a811910a9020e05289bf007202144de83fb012a007c02d89b304d2002449c81e9019a00ac0b18c0f01061d0a0b1c085137a05662958f168107025400f805b136609a4004893903d2033400d802b0e821cfc00282d705be313404189aa82af26e41fd802b02c605544e281df135d029604286f6812b02144de80950566271204ac095139202944d58085137a007c004833d1376046c4e0805d1a0236b208dc009071224e2052c02b0235021601580a500c6021408dc0d704760372052c55f1382002449c80a50702270c0158c0d135e03444d58161138a0ff46de40d181fe035a052c05b1366157c4e0808b003e09a4004893903d20334015808501ba035c16b80df03d5022e29985310a822722042c01f00b626cc00489de80b7016c14489b90666007a02dc02b00b6270463589bf011602144de408b80b627040158cb4810b016c4e0802b010a22d44e2408580b6270400f8009127200ac1c18381138e15044e189c9010a07dc0ab8161135e26ac07f80d4810b09b41f68039019a002449c801b005631cc36080850c820dac4d58a41208d021613680cd001224e400d8a490c8e00ac2958dbf1362)) (q (ReplayFast.packedGroup 6 0x2ac44f781070ded031e544826d14cd01ee104802f00d640dc0ea85570a7a0196313809900da01a482184710fd50056104802f00d640dc0ea85570a7a005403d80610fde2fe410480310fbe2154080806480f70824017806b206e00c40ea85570a7a189c00a8e8f0e4e30dc81f851f01be02640348bf9208619bc0638737024e01843f7807b04e609b454e89e316422aa458e812f0ca6333a03dc065020e0b42032cb5f04ce2ce2030c209005e075481f806b206e189c61087871a650056104802f00d640dc01881d50aae14ac16b809917f2410c3378241002a01ec26b806100ca0ce4573810713f6147c1b88ace80cb2f045708a0b020e33f451e406180ca018406f82d708ca033a26bcb5906f222c203dc209005e01ac81b81d50c4e02645fc826d00f60de41b98c01168d01ee1368015041200bc0359037006207542ab88b5048214f431382d7013201b40348bf9208619bc03d86130e4e135c3c383410e620f6c18584cd0011135e104802f00d640dc01881d50aae14f43138613020e0b441a5859b0b660c1a03dc26d04f2340c5568b3d19fa041c5144015841200c4120806117f224e413c826d09ae00542fb810116790056104802f00d640dc01881d50aae14f431380df17f2410c3378a6b1496272c0838613142610f400a81330912133c03d44d7927209b4104802f048202645fc84d706f229a226bc26d04f20184104803101be00bc04c8bf9208619bc2fb80f91a062cec5568a2909ae0054099807a927308245fc9043127229b455c85f7066a2d0a49cc2090062410c1358943127217dc19c8ac4927324e4104802f01320de4547494382020ce452b4939952a17dc5c448b58482082401881d505ae2fe4821866f0fde22d43ef885502022b9c19c8b5e916b22d4139826d1552278c5918cfd020e288a45ac8b104ce2ce44f48aab020e33f451348b196be27dc55c810719fa28c242acbf90fbe298c1338a6c8fdf11c4104802f00d640dc29e81d50c4e0264036806920861fae3938613099a10f42798f668fbf2fe413c827304da29842fb8b1a8f5f1ebc5a98273163d1ebe133826d16691e1e1a586128eab2e541e18a068e63166c398474397be1c9c0934741822e3f022c7c5a90b1d00265a78b4916b62d545ab8a9f077a00220cdc19b15b11cfe14a829d1045119e30a861711b9118e39f846708c62dca39fcb7508ca2e1239ec88105e61fd239bc62705d91cc650b825e8e4f10fc3094723910e0bcc3fd470f8f620bcc3de44d5837a13fc26a46f9869636420e4c9cd0392273c1e18a8a8def33f451645578c4e141c2ab46f38b522e22376c80105321f5a375c0f9191e035a363c501097e09d2202c063080a343a362c1b31a2614043f740a18052064405046c38f5a0be443746c1892204da35fc06d00d2132a35bc23304bd1a8660e8f751a591a3e0228d1883ab00bc03581d48d1b06b467f468b903a208c67f881e8d1314241db85a28ba72f042e98b568d0f11842318a6e8d0b013c1ee439988ea3064363839889b3078c37c84d88d07159c27b8f128ce30ec467d466d99d61582335c6ed1bc519a630a8fa68cc70cf422c465988323aba321c6f30de21ad43ae8642897f170c67d43f3822e10dc1f7cc2b1d6502be07e828907e500d601a849907de12fa056c5710fa902ae32c80af015a02ac42446598f2e1dec05987848cab20cc17c878c8c97388c431464986321d1463d86ab0c064062323c17f05c1190e57b901889bf3b8c37d861706a6104c23f8d5f09be04cc706464197b236ba31ec63d1566174c570463d8bae174455c460b8e3621ba058c0b10f7517c63fd85eb85ee21a20d7c1b3035d16d6355855f86322a422a9c7a705f221a22a3c439097611a213ec56504f9150623a87308a73187c79b453186f640b2297c3ad2029001e04f80068a4703e405e4515880a2ed2276c13d1d4105b60b6812a87ab024c1ea44e98c2e182a24ec61918c9101e30c8722880318647de43fb867a0d1c22e43f7811e39221f9c60f05dd0346068896307020de41b9898881a303441f9838d070a264a1f9cb8d07262612068c0d1171d0fc63068cea87d33ee45e443e589721f7a1f1c4b9064231ea1e8c4b70fbd0f062198ec101f90efe05b8110874b121c618436b822e2fa219bc34507ad0c9e27f8d3e862f18542b3830589ee301478940d181a22e9a121c24317a60c32180c0b308a10b86059813485bf21bc178888c85670acc48985b112290ace2d485ab122100661d68018855f00fc5f18250853f15fc291427d89ee3b7468e8e3084ef16a47678e1884eb16842cd82870b9509c637a85d8806f00dc347426f857a0b32132c2ed18920bba121c28903b508ee0b7832e845b045c0be831718823444759422b8b5607ba0f9c1f31bdd08a60dd82ce842b06b438286a107a21452107c4f50bfe37cc2ce420d80ba18446a041fd88e63c920fcc319190d07de28485a083eb0d5c1aa88b083df311c31a41eb88f212d43a741e988760ec464e405b8a0201745f38e1504ae016a0f1c6230dc61c3c6e541df8eae1ab43758d2b06090766092812902e212a20e5c989077e261a0e4c9cd14fd071e0358ef080ab023c02a41c59f12068663c8e18833f02e47f1419d8466288476d419b93b60f045664167811e01420b2c4b71b8212720b1c33f0b41057e735890f0a16) (ReplayFast.packedGroup 6 0x1ce226bc62309ad21e62bd896c8a4b15ec2924811869e183c2ae421d854208723c7c35706aa1e3a2e9c81110f9067e0cf887880c301842e948e18b4a3f1244bc5a90a71204647088111c72225a4f1c0bb1e9d0dae21c84bb06d5277e76a8173021d05be0b7875093b70c3c186811d187601d24d9c1231365275e0918aef0959264e09184ae83b7076c11047898bea32342ad47798ef21e2211dca810476305a4c2c4b30f0d25b627f81448407080c4b68985070e264a4eac17109950c0e181875693a70d4429249cf844e37443028dda939b02340a649cb80da0ad24e4c2810441271e3e2814c8ce70cf433949c5874a3a1200dc5210c1a099406b806f02e6006a09cc4ff0271270e2b1807c93832834552812f15c509ee6e78ea30b39075e11c827b1d3d006e0eb801a937f034c19282e8937b20d461f49bb8ac63f524dccae306722d6a4dbc0b31a7126d635f8684936710fc25849b1897205fc6b849af8076097a4d6cfe905d126ae11b859e93332fc408742ef9a9e1d5a07fc0ff05dd265606982e892c70c8c192807492c3035c177495d899605c425747318e620c3a4adc68104a10efe0c683be84db10d413649538a0e1c9a4a8c43f1b21253e18c8945897235c24a1cdc309a525066c08d68927f0ebc01c493b876e018a49cc1211a62152c0bb8d6683bf0c8400784b7022e077a0cfc487033d22d61db859a916301340a4485f8966356a0b6c11702d9215605c8e0280ff0a0c03f483d844a083a2fbc5a90bed05b63a286ab190504360c6814702da04323f7c5c10b8601d2066c17f007e03323f5c6151bbd1f7e08b84391e1e379a298c7030e2e3ea21e1c06b19e10ef615082a700e9064e03680710325072e0e480eb039625041de83c3127d052e298814a8f5f26940758a928f0f04dc68c466d8c2219b23bac16f1ea91d5602783da8e633fa417646f78a12343a333c1130959194e09284ac801300246f74625809a09822fbc645143e176a004c0090e1917462e883c4846b10fc1af811b9a82048c1d88c1d084a031c08d82350b3d175e6a083b1061607da2d9c40b0995169e21f8d048aaf14243934047808e1ada043c225010d152e21f8d248a7b181c2c84531907a053204dc09b04f60ada0e5c1cb127514361bb8b0e89af13f44b040f192a203c452a44d581d603a44ad4463886a34e21f3c5a71f1d0f8e2d3886c84e7118c53b426d8a1a3742135c0e912a5099e2318a74841313dc2b2851283ab18941f1416182c215bc2ba890a82c31fec2b387fc819f033c4d08a47175503861598b8a819f38b42988998818f107c212807481470e7c6eb40618ba2175c5af40338ae222aa00ac90d0ae22452004c69b20410006104802f03aa01ac81b905904120754017806b206e189c018809900d22fe4821866f0002150c2a5803300c230dc3938127002a3f441688c010df2041c1ed800900ca0ce4609407b86ea40aa032cba1175e0dc45df4009801229aa00ac20900c200540184061841200bc03590370002150c26a8f0103a900ce10481d5005e01ac81b80010a96019200ecfd109e5005607c82d080030824017806b206e07542ab87ef041200c45fc9043018e00040838b4f06722b4a000c0cf018e01ec104866f03aa00c45fc802f00d640dc3138c01002a037c16b809900ee410c4fd8183003a275450389ef0002054c58585d501461dd442f401d819e031c03d8015041200bc0359037006207542ab853d0c4e037c16b8077208600cc00e8a1b15ae028c1f5885f02c2099c56a401d819e031c03d801d041219bc0ea803117f200bc03590370c4e155c29e8c01002a037c16b807702a6038451c8a33145a0fac1e180170cce09041228061144903860a980330146038442f83eb0ea9033e063807b041200bc0359037006207542ab853d05ae02645fc90430cde2d344ff8ba715a2041c51b8cfd048209140308b32818f0824017806b206e0754337904317f202643138c01018e033c4f8833913ad033e104802f00d640dc01881d50aae410c5fc807701320b5c313853d002a300403d80c7019e037c019826b143a2b8405183f510be05841338adc84d700cc104803101be075416b802f013201dc5fc815306722d6451783f50ef9033e0838b5706722b6a063c371019e082433781d50062410c5fc802f00ee005403d80c70672274a067c2090cde0754018904317f200bc03b806b206e005403d80c707ce155c29e862701be0b5c0198371019e041c19c8a190146217c0b08acb04cf1c9c7e840cf86722b22063c0c7020e0dc45a440c781be0b5c063837113d9031e1f3803306e22abc51581530ef901ee104802f00d640dc01881d50aae02645fc80c700f6033c5348a6b020e27ec28f837114c9033e104802f00d640dc01881d50aae031c03d8099019e041c4fd851f04ce2a3c1b88a8484cf0824017807b0132410c1338339149d099e06785d5041200bc0359037006207542ab810713f6147c0c1807b0a7a189c04c866f0c260f841a581c91189033e03d820920860ce452840c797f2082401880c714ce04045a740c78412410c03d8339149901ee104803117f2410c2fb8101027d0056104802f00d640dc01881d50aae14f416b8bf9208619bc00a87af00c2090403d80cf018e17dc0808b7304d62d3a067c0cf04da281c5d88ad719fa041c51c40cf969e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x139c3c341c589e61c9425985630b0214fc67d87ab0f5a1e9c0e2878a8a9f03d4167843d07023f940da8d1f08b2300419e833f147202540c9c193038e08ec65e87250b0214fc67d4381891e010431b804109c603d4167854f05a2115c0208a39070213ac06789490416080c16e878a8aab25343ca87ad082a1de22a7c0410c6e15547da8ced0a9d155607a8d1f00820c3c2a782d1038e139427685a70475153e07a80411472138c1688457070213ac13543819a3e0d146758d190c52155452285451492088207ac0f505a107663c787a681eb03d405f41cb96f62c9c2c68b8881eb347c16881cb087a11641ae832b026e0d0c19f81d9038e331411b85a106521f7c64480eb81ea29d4075897e81eb03b407a894683b301040e5843d08b20d74195833f067a0d0c09b80d9012a18dc008832903b21f7c2d084bf046d07660af858113022ddc1c08b8683970b4402084ef08ae072c0da90088397010422b84550f1a08f427580d9065228241a28349193a076430987a30c52153c2a6854504423c640e5478d859e010406c845708aa142430986290f1a1e4630983450a9e15344b285a31b5208823c6c4eb141104de09b8ecc80831f74020895e89a3185452b85710e7607d4384851680831e440ca8041059e0b4460b823b036a029c51c811300d600b424880950ef61e943d3822d8c2a1282020c2d10c7212443c8819500822fbc3c681b5087a3f9411684d08f1b2fbc4e0422d906a035404a4041814e18e424883290f22065416781b5087a13441168c89012a29640168bf9042e17d44d0804107220dec2a48b7289a31e343c582c314b908b61948195201e339472c8c8909a2228c3d288f7110a08b43e64a5d80221e0c3c687a70f5618546e24a5b934229641bd838716c9296653980e9157927062f685f304451e463c887dd8362270431c81b113f615f43ee49c1805a331c04b82628f3302543cc89c10ef5295e30a8eb894130ca41bb826b00211e463c8895e912b15f45d18f3f0b6e2bc2156c2ad027d1e46167843d0a121e44504802d17f2085c04c85f50b6e225252acbd914a318543a24a4f8c2a159c6028d7694131e44167893f0a1210f45048613092218a42be8f3f0b6e04dc1a28789106a291249fc35d127d292e7eb859a8f230b3c5258791005a01a435f85a714891e46284843d0f220edc4c985a70996102c2cd4791832a291462c80d90baa124404a8fe50f21292e0ca832914122fe42ea8491027d282606c8195132e0ca42ea8491012a00445044a4980de01a415a4a45824e359a51cd00f19520c3a504c4c50f322e124d0ca7901d22b0a1edc36f186a0f6a3efc7ab0ef61e743d0878d0f4e1e543ef8782933b231c69c4997876e3b324c7cf49184208824c4c907097223ca4bec915142a243a015c30f1b0e00ac087497b846e00124bccfd318f525566af88cb0f8e23441b588988d131a2466d85a69297230478a87d0919b23ec6f488de8ef32a345898adf14120b74074877884d7292c135416d8f9e23e4452816d110d0fce44588cd07e51e8e4aa888a890b28e43ff43978e4a0cf41c7c485071e0e5c1c5839113110ed61da8e2f1c66266a1bbc94b0f460ddc1c48b7092972da44bc837d16c910162028ccc890b0e3c242838d070a2682242c98f07262e6a217c77f090a1fe21cac049085d0e3e1ca838f070e0e244d2438f933a0e3c5df407f8b6e3cfc03f8ba28f4725ec1b8897c8f272b940748a928f2313143c8879917791e463c987a3082a1e421edc345132d0b6e1a28dad1a65072e1ed894b0396296c16e82da83970f6c43b81cb0f15255648687d31152293c47e494b83921f0444888091176089c08b8a4492932524524894a929b1eb42b887a684d7255413580e9129725344a54a4f8c2a05b23c9c41308321e4a4cbcdad0b451b4635486d0800b00142ce498d931a392c4cb4287850e08da526c96f0a1200124b8ce11198125be284859c872b2e845cb8395131525ae2388b4512e225ba16dcafd05b6297c2c68a5883db25ac0f381ed12e525ae4b581ff15fd0b6652682dd05b229d2526ca5d160d21d616e8874932336b41a744d591c60d4c46140f189aa03c2286c8f308ea238a101c2030a19261e1f880e487e71f4c47188a907e623f24b4cd5f11c5259e1298f4892c3189c4b049658a8a33aa286c96912ca0dc44b3420384060e241be8b0c8407143458840cf8406033a4b7c96f132216344c34a4b81d629244a4426b84d62522524c38906ee2a1a4cdce2f1335291e47f8571148323bc25d88f891ff23d425d88fe947b16a413845d58baa121423c879c8bab1e9423e88ec80c301845e38b5d0baa2efa51cc7ed07421fda449c5770ad61ff2406c893044e203251bc227102528ce20988c49463185c39d870906ae144c3028dd0945f1c1438c8e1911723eba516c3330bb528ae27f857b0a41283637f8a0c9453144c302844e8317062c6ac4a279e1a004c0d982a91e4e15fc6614a25995e3e9403a4a23801618e250fc5a91bf9287621e8b00943713e462b4a1989c612a2509c43d0749283e0c680b7090e3daa05ac0b51a95283625c8d3694170d7c7c14a07859e0c340d28fc693ff32ac294409b9ac2026c31249fb855209741318bd31add27de2818d3e933f13dc4cf49ed81763d321dfc487077d151e30f854693d309fc5fa487d8c2a) (ReplayFast.packedGroup 6 0x34410b8064805700ac214842b0bc602641da402b81a2019432f85988047347c030807b00460cf401c402380f6018404b8041020618dc0118a4501ba10fc25483a900ce062403a819f1ca60cac01586290b02057c1598c01176e2f1c1b98ba4805712cc21f82d1014e0b3c0d2832b185e141c0e78727069e156c30d83510ac600ac3ab862f06da09a4286436d92d209a62d4897c833f3a2c73e830c831300a40c8810e80cf040c03d80970046291421f8a1880571c1428c8ee311b9008e020809700f6040c030863705a20cac6178d1f01be07740378071029e2bbc0c48c7f1366292411d8e530a120f741ef82750b4a103c275835118020d04295853b0aa200ac30d802301f2067c03389b906fe2d4419c8ad480cf2f145b08b1917662a5c134846500cd067e523819f06f10a9614c8eb6833f119c0cf84750ef222020cfc19f10521d64364839b08c223245d4880a820701ec030809700820b441678c2f1a3e0a9457789b308aa00ac5fc81031ece14744dc42a5948a10fc25484cb00e6102c729823a80f7018404b8d1f075e0eb411d806f1489001e2ad80070441018603d863700c1063e23a88dc80c301041958c2f031e0fe41528ceb068e0d9416781a505a218a42a4854d06da0e5c5fc8029020610b40b68061070a0e445a38339158d018603083f3121d0e5e1cb8ec504410a9603d818f07f2025c0208ceb068e0d141688d1f020e18a42a6822107fa3cfc152823a87fb292450c8a4487f333ac2a28628831f01ec31b818e870b0d940b68acd06722d2a1bccae506722d720c7c041012e0cac617836500f60b440c78451076a00a40328ec3085a29141fc83fd0d390196032867b070a2e6c1bc8b9288a3041c101c4eb019d063e04b82cf0416085c020832b185e0d9403d82d10b02063c2f98ec3148a3b5421f819117f632f4254807318d5063e053847101f613ac1b2878f0f1a357a03dc041012e18e40c78451040601041958c2f06ca0b443d1810700f63d9c032407b812e01040148639031e347c41a842b148a18a403985570475019603d80648f47080c020832b185e0d9424483b48407025c0208639031e0cac61782d1059e069410b820308a318a4675420386ca080c2f680d08407158c1218365014e11c407d85ed0f1e080c4a4878d05ba114436f87090a32221a3c7c3650406252416e887e831f0b3c6178d1f0afa12242df878f068a0db479f823b00d610ac0c7478f8ab61e2400089bd106a3b522dfc5b70b7e08ea03dc07b172e0dec5c74385870a0dcc5d5478d840625241ab835310e9027e04f82b48f0f0edc1a747798636376231ecc07121d17ce10b896501a100ae015816913bd025e68f8096833f067c25d887a8ba71d5c3194599843204fa26ac4d5047e01ac037807300a2408a2aac5a911c9153e2c0815f056617145d244d5a0220972070c58102be0382122c4891ece131428e8b8482db072412288dc812f025c31b816c8587045c55041938e7238dc161416d865601040b68193050f0ebc2848286832730bc2338c89032630bc233862b0d6a1ce436e8707059e069426a88e31d9223ca26aca151d4a15c42e9416d865605b217ac8a5121e2114485416d85ea21c40208c2f08ce064c02082f5185e03d4233816c89a3301c6d0801485eb010461782cf05a2069426886050c2a1ce436e80a71df20bd40e48c0687e713440e48605180e374417ac57111c90b0e47188c31b0623ca0c9c8a5110e2434161819281eb0edc80a4097859e06d40d280f51912025c17a852f08ce0fcc39c816d0e0e3a9446b887f11a222640ef87c685eb0b3c04b823d191203d40da832906ca11547b38b6b05ea2c9a22ac0f509110e067cc8da11221025e31c8097075e0d262848a4a812f322407a8639059e0ca402083490a12025a1a4c50901ea0b3c0da84670e721c1c02b83650c72225464481a5065201045258345076e0ecc094816d069207247cc837713f21f440848aba812f015c0da8365112a292c1a283b306920ddc5fc82170bea16641c08f710cf6025a1c0cb6b16fa0e1c0324349885617cc2f6806b0052076a17ac4d50392091440642878b420a1c2cd424586a60d5c45f41c986aa0d5c45941c59bfe24320cdc89d108e205a0c9c8a51b8a207207acc2f0081036e3d687a919fe1e9a06ac94b103d032627b87a8812f2ca45a0824513f9017e48284b911e101064af804101ea197c016809900be01b47da8cc700d2025c16781b5042e000421e8fe508b611641a881b1014e18dc27980d50192359c089813f0aaa11f440b88f5116e14fc3e440c9826e133202fc95f01ea00b404c8fb5198e01a403580970cbe010406d8193059e0b446b3830d1a3e06d410b800108aa115c093823900be142431b8557076e18a41a785490aaa066c0e281c9019215c431e817d0f9d032644680c911e9066e0e281c901d2066a0e2c2f510ed064e07a802d198e025c0c981b104c5064e07a802d00d2049402080db0132331c035865f059e0b440da8217000208dc22a84570c6e01b47048fb509c639640c980110fbe14242d08345129a2db45bb83710ef1064e6448a5b14b226841a2834906de15241c385a1164a2dbc5b3858d002903d616880bf008218dc07a82cf00820e0421e845918020cf419f8fe5036a347c2a78193038914fe20a8aa2838b0d440e28ec3148a)) (q (ReplayFast.packedGroup 6 0x18543808fdd0e220d5446088c3116e159c799422183ea18541da41f59d96088203cc4670e021cec3ab870905ea10ac03c8e8d03e9111616882cf034a029c222832b00f6119c31b816d1ece255203dc46702be1c0439d807b0eae1c2403c8d7705e9114630a8c50888b347c16880a700ae02e42228637030314742628195019a12442ea818115c5111616880070172142468f832b0b0211144bd806b20263a0a222c1cd12f510c647888df118207f4482442d91de23746ba890288571d2c39d86e10e12145c30284f7089e237a015c02b12190ff647888df08e624121fcc8af1d9903360ca80cc87e7159c48243b5980a0e02066c7830f2a1dec06687a487371eb43c187950ef60a6420a803f1232177a1cbc02309510e3e4d6830e870b0b642d383b7132616e4265437f92c60c3a1bcc43f0f0d0dde192877682eb0db47b282e902ea33e472c43739fa21334601899486db227c32b84aa868f0edc0fb42d98a1222d216ac30b0d1104f62d5813c856b071454081cd1ec90ab672982a584ea025c1ff86848517102c13a4281875a00e2121c5ab1f1d05f62078a2e826b05f409a418182fa06043e64221921a22fc485901f11f1084e3e984a1120d084628e8b9e83b718547f841d9868a336468c41cb982e049c0e2c06f04723c1209ec4311f1d03ae27c8a7a81d31eac2d487ac81c31eac77387a881b313747618137024a138472c40658fa61efc69787b280572294113881c804733544da4007805618dc003401191c6372446f4007800e019416782d1004630dc51c802b1fc206d40d28d1f1eb2004411d806b005a16040af82b301e203aa008c06505a2008c61b8a3900563f8416781b51a3e3d64003858102be18a42478e75002230045d087931ca6076205dc1c515d5019600380650b8a0ca4644832b01c1019601182d1000e30dc31480bb059e06d423380a7034a155c3a587450e761b845ec870905ea019479e8e8d090501960328e8d119901862d587a880230184003c02b0046001c7ac82d11a3e30dc19580d91fc2004411d806b1cea123c01683d9012a1e9a008c0230056001c1688fe11eb20cac61b80d9059e0724008813d1ca639d4247836502da2a0c5648ba101d2253209ec02b0046001c7ac82cf1a3e30dc19582d11fc207240d285a501b2123c0758095005a2fbc00e40eb8f5a1e9c3cb82a50f05004610b8e75091e02543d387971f421e82003c02305a202ec61b80d90652001c00883471cea123c2a4854d05b204f2008c0231912076c16880bb065630dc06c801080cb239423188f480230ca473a848f050200445f780ea800f141c01182d101760b3c61b8007068e1e4473a848f0395001e28381db00460b4405d8d1f059e30dc00380010ab6170c11b848f02c60192003c50703b60b3c68f8211000e3a240b183b4800f08840038da902c60102108c02305a202ec61b848e83b7008c16880bb059e30dc06c8329042e082c73a848f05b20ca464480eb0f15072e109865f065204fa008c329002225345c3413d8652322444586f3111900ae011802b1eb20b3c68f8c370892142409e8e530c7225bc2cd8c3b076622bc31483450afa1e242ad848d08f620d43a48207065e04fa0e4c121087e0edc25741c581d22a620ccca9701d22ba20c4c0731d61018604b802d00c104f60158023186e347c22481890c7216fc121813d075e179c2f483dd00923a0a09ec02b0046347c2248f59059e06d461b8493031218e42dc8365027a3ed4016842b071d04f60158023186e3d6423d849305a20c3c4ed813d055906262f086388057347c0118639001600ac0c4819919120ca411e81c906a20cfc19e81cb1eb2119c0e281db15f61f8c16a84f70ace377a0edcb8b1656159c0d882d5114d072e2ad82cf186e124400085d501b203ac0e587aa839308f41948f59098e32240e28f6709122dac15a8b268333347c0cc41898c7200ac19480230ac615f42bf8c89031206640e481db06a23d6419f833d08ce07142f683dd009208441458afb0fc63fc416ac81f122237fc4444211842e0b5401641db8c72072401181890056066411e8c890afe15f42b183291eb207141b687e306ae17b41eb834516ca0ddc0ed853304222c0a1b6cb6f16560ad61ab81b08393008c31c8189005606642bf857d0ac60722145cb7917060df44c141c99eb2119c0e281c9048b3fc40edc66912210666729834912de0edc0cc41898afa06220ccc23700d601bc02981988363238c51b8898833f183c306834e833304ac0a58199029106260d8902513f500ae011802b1eb20d1c1a2832919120624122402b804600ac0cf86390bc2179c1ee8f59186e076a140cb7316fa0dec5c341c5914a221c40e81c511b909a639d8d5f1ba21c2422241db998e3da20cfc023186e008c19f8f59191218e4194849308f62dac5b9837106ea17842f38b80831312a4257840b13a9025e035806d0b9500ae0118c37005501ee3808c070eae0bd2033c08d02120532015c02300ce0ca403d802b012d040e2838810812f3d640058365076a01965f7806480573d642f1857f08f60d94068802d00da00aa03dc07b012d037614082b4812f008c0338f59085201943928365005a06d46868d8c80f7008c0338f59085201ec10b82ce80f70344195836480cf008c7ac849280c3018414589c880c3172c4e581da8083) (ReplayFast.packedGroup 6 0x1fbc002401d82ce01441ea801c83bf0adc0eccfd11cd9071e21d8d8e838b0cfc34e41b59bfa239c0d8c5a515e5067e31b858483370cf419f840c83330d8422c4067820e019a0c0c38d07260f320bcc351179101c61d88cbb00c609d420580710ca5058e119816282eb0ec41528cba82e716ac5168dae82a722cc01f881282870c8408b83ee826b1f2444e81df1101040e60086f913b103d639f86ec81e3140c39340ed82fe2482070c5052019036e1af803881b314c46f740bb85e6222203bc817007e22da008c43d0f3d001e0088077000e347c31381d11e3a0b4416783cb065605cc0d28c01062a0c8c8058d910a0e03dc6178c370df203ec675843f0396040c79f85610ac6119c2d285c106e61d1439d8bd90c8a02ec28e8634817713cc20784810bb205b431e40798ae228c203bc011000e189c0e88f1d05d605cc196828d0cda3642015cf1d0c4e0bac0b98960805312041ee40118022001c1688d1f005600a431b80770892394c1d785b90bce0f740a0804906fd01de0088d1f005200ac31b80770396071421f83ad072d01de0038011005200ac31b8e530b7201dc1bb843f099634b203bc029005601dc72985b9000e0ebc06f86371a3e24fc7b3858905ae0eec0ee82c5098a1474244836f17762eb41f683a30da20bf203bc02b1a3e0b4449f80be8053004416880a70656347c0158029186e3d6403b851111de1e9c46e847708c501de2848e53075e18e413a840b07fe123c705814309e500a6008832b1a3e0b3c0d282d1014e036460b8113017630bc03c80110176001c68f80d9039600ac1d6843f038a0acc2e2832b05ae0b141d480db0646258c240802905ca30041eb4029832200a403b80df03ba057c2c08aeb153226a417e81530d52193206dc011017630bc00382d11a3e03641958a81061a07341748e5d0b02263a05dc02b0022001c16782d11a3e03640e5843f182e0eb425481c5056617140d2832b017e3fa415a835d1fce0c5406d80bb0d7e33543aa40bb89ca057c2c080ba81b3347c01583af0a120ab2066c2331db501e6233874b0e721b84383842d00f212844848e8d120901ee3a28bd918cd018621f83ad095e12a442e814119aa0f72008c0d900f6347c06682d1014e0b3c0da86371ece119c39c86dd00c2004418c8d3908c618240cd40d985a201ec0158637017203562488fe680f7033406a82cf034a06d4233807a81ab0b3c0d2802b01aa033415985c502be160449b807a81ab06d44fb407b85661ce4383807b1fba3242066c02b1a3e0a1a03dc8a7114a3a3445540798f8e1f246ba87cc80cb232c4688abf11ad018644c889d1aea228a016c8c7089d00ae0158d1f059e06d401682d1014e069461b8f5900ca112460a863700c10196016802b1eb20b3c0da8d1f05a2029c0d28c370392018431b848d08f6131428e816d06ca2e7a030c46700c229f42418f3d05322f9439d82250e120c4c1868e8d02260c5447c8fc111dd0186233899d0e76237c46e8fbf11c9010644f8ce9029100ae0208d1f005a0b3c11e81a505a2029c1958f59186e00aa008cfed002100ae1b2816d1cea123c59681b10056332c1c04041805a01840328d1f065630dc16882cf014e069428480410692119c23d848d068a0edc380873b098a14744ce87570e122eb446f88dd11ae232c6bb852d0a7101061b2842909160f6c020406580c218dc19582d1059e029c0d2807880c33d64016c06505a2029c16781b51a3e035460b8113005a018423382130e021d2c3a287570dc21c5c47584310859018631b80d5059e00b40da836502da153a016c06500f6347c003837705a2029c02b8c2f01ae01840ca80cd0d82124404a8d190d7e00b2030c0d500ca0b3c68f807b000e30bc15a831506ee0b4406b81b5034a18dc2e280db056616040af8a99017603b460584ef00c1035606a82cf00f606d41db85570b4e0d9466c819e81ab019403d843f01aa18dc1c240d580f6019421f83b7095e30bc00382d5071e0704032807b059e0b4421f83b7095e0b5418682250226347c0da8509014e06940ec815f06f20d4431e80d90c2a14dc06a40d9917e1f3c29f881c80c31ebc5e380610f5901ee03282d11db608941678d1f014e06d40d2807b06ca05b406c8637098a12247b3821081b3119c0b6815f08561cec31e881d0d322f3203dcd1f05a2029c02b8c2f0302001c03282cf087a347c0e585090c2630bc76d81b5034a18dc0af858100f6347c167805705a20c3c1c78fe909da000410380f1073501ee31b815f0b02089418a832505ca036c345807b06a2116406c8515076613342778199017623fc52085ab0c2a252a06cc34f1b5a166a03dc68b180e18f44858a41053208aa032c1f51a3e019402b8c2f065605b4233807b059e069411e80d9202901ee0328d1f03ea30bc19582cf034a01ec16c85bb046e0d1a06cc345076a04d2032c06512bd033e465836911bd01960fa80071a3e07641688ecd065604dc360845701ea0fe416780e1039a0b9c17180010416033c09b8ecd073e029c67980d9084e019463540e188ae3b341cf843b02ea01ac03781c7005a049406b8f6509560c54270826b01c104d645f87cf103a23bc485802b007e0da44f2406589c205e408980650c2a24344858ecb1dcd01963a587450cfa1aac03281351ffe03820fac445059e06d40d2822103ea))) (q (q (ReplayFast.packedGroup 6 0x66c28585c50852057c2c082b3178607ae5e58a331211066e28481851a16101437b4185932e052a0b2c05f00f6141c0e886270c720aa42be843d0aba2094331407b9e9a01ea085c16510b6241c3e988f311fa042c45441658fa2241447888a711f6042e0bf84790872045c0b2407b80be18e40c280530c2a01ec39d87450e3a2f640858d4d011a052c475818b862e230a085c6150e761c241548351070206947568563048901ee02f8639030a014c154807b1a9a042c0a5c61502960232085c23306261adc77d83f71cbe042a0a5c6150e8a309c18b814a80f7142419f80630b36265c2d2851d0c2a01ea0c2c62703a215f428383fb0ab9051e46189891a6e241a033c1a500cd017e02f8053000e051c31c818b098a061405381eb033601141ae8038833718543a28bd90e721a8c28e819b01fe0b34137860315f63e1a0f5c05f028e075e28481cd887a0eca033c56300cd066e30a8745098e2f640d680fe8317017c31c8053000e062c297868f0d7e0d741d6804f07bd062e21d8509029906167a6805e82f706b46d087030d560af41138ed0829b34b465d805d1a821afc0b88e7c829722dc45e88910f822afc45d40678c2a1cec3848d77071a21aa02fc053000e18e402f8147029618543a586ff0202158c1f9814d00ce35920a6c43b08ae071409b84b30d7e3d5c1c281d71802186c709830c82030424080848a80bf001c0a3805f0297185404685670203185439d8709021235dc080835510110236046890480bf18546aa8d4d08e20d443a581090dfe017c1f94147887a3642084c61509363fc440f4101835a143c789883a81ff218c048c84f03f220ca029c45300a6024405b8f4f06860cfc1a881a50316185410e8639055203fc0808d190212018c1da41099e9e0d440d2861502960ed2080cf570816329a07fcf4f06a2158c603409180a602dc04884c50a3a18e4154825d01fe0734111843d186204240a381010552279a080c89f156d03fe154825d016e0ffc07f8185045e17b47a785e10336289207fc0b71fc6285c206821b1a420402052c84f1f822162048c053031602dc2858d551a9a10ec44d8f43012203fc0e6836d043e18e4154825d038a0cfc50b8e7d014903fe6a68581055209741ff81c5186608fa048d0270c71023647d88c111e2104c0f5405388a61854249848308ca023421e805280cf11c402fc56700bd014e05b8c310a3a03fc23885630c2a37ec0bd8067029a014c0488222811b119405b8d4d087603fc046884a81ff1cd42b380ff1209023608980b71aaa10ec7a18d4d06a211c40038615011a132c30382c7057a145c44e8891141a1c2a046c0b71aaa10ec7a1800708e2185408984cb0f96128c37d84f700be03fc046405f9182017c69b421f8202087a265c84f106612e432444c7902e2064494880688cb02dc7a6846482030404174449b8c2a2e647f8886a88cb185424184650927124c40c881b102e3ad43a283150632309c4038eef1931124e05b8d5508e2206c40b84c91011120e003850b037d119623284711fd51196003861508ca120c28e87cb0eae124c431884f1bf60cd464344938c2a1cec3848b99035a35dc07f848b86aa2302241c007016e18546a683511fe22e6407f886a88cb001c232851d0f961bec241886f10c639ec41d448397320d447a84465816e18546a68351173221bc14c8bcb0bbd0b8e31382e288c306b41c6c6150719085638282151b66284222fc007045111562d285a901c221b2229c0b71e990efe2be8690865b063405b89cd077d03fe05b857d03a2087c0338fe2811b189c0e8808d043603fc19684531b210cb605b8c31022227a43a9408d816e0234033814d186232fc5f040ff816e271422f875301fe3f64677423184aa0ebc12b823107ba00a427584f101a62662082c1050659102e20585f4888b19bc017809907c10876313843d18022712050c42300960a9c05041f78e12185439d41cd839a08720a5cf4f067e052c12b81f688631be467d442d8df23cfa082c06901a60412215c34b0b41109e3138f1d05d615840698c5a808301bc4df80d300820ba2206c0b701a61dd4174418b816e062a1ffc5090bc2166c19f8f4e87f31fbc07043ef81c2170c2e0848100ea0ef402580a0821f26fc06982e919d2043a1f2c4871fcd0f6e0e88f1c87670d7472983af13210ea612a835d075e095c1ef40fd865a03f21cdc3a900e90e5e1d784d2830f001c26983ab0182061c1cb40c1818235ea1cbcd17077a0e4e1188e0480930f742cd85a1009239f208fc11f09861fba0e4c1c9050d0a2e145859a86ef350c3088376871b1ce433b8a5682fb16a46b48a3d02fa1d5a1bfc073075626ac1d583ff07ad0dde1d88cbb15ea275c2d9411f876232ec08f87ef04e9047e1d8811f09590dce08b8dd486df18540d68be482b308cc7288159061a08460c4821086cb08cc79543498866116a1a3c5a519f50cae1d880631a1618442eb42f59aee190438142078976081a173c35b089d0b9631381d120150b8e0e880e085b3121c09b42d5863220f215ac2251da10ab618a8d0a854b06b452b426d89ea06d2135c5a501c106be0d786c484ab142474b422b8c2e273a0aec61704d9006e1b1801a806b057401a422180e61b1a109c61f07c90846048825484170a5c15742078872126a0fac4711e69059e1198d0f1e0a) (ReplayFast.packedGroup 6 0x204c05987b2843b004471041d9907632ec42c408584ee021465c41b59ada0cd4374414f86b6053a0b3cdd10c0a1faa07fc61d0c3e1fca073c0ff1aed035e06b8c492015035e17682eb01ce035a023cd0b064614240b382a7008d066e0cd826f034a098c12e803b044a04ec6888cd083371a7c35286ab0cfa334409d8225135d055e03683ab083a1a12084c4c50a3a2f12070c72b0eae05ca03dc7b905cd004603d8637000e00440da81570d86066c0ae8033030a10d473a8357133e042407087108393187c25d8f86834316a431885710341066e008807b036a001c0c2819b000e07220cdc007030a0574311819b069a12ec31b86150d8616ac7c3419b800e18dc0ae86150d86055c0cd814b082a25620e4c0ad0c6e187c30a86c30b5238747c3839f096612ec68c834c836b0044172419b887634b4259836904f903561d789d880f7004403d80d5000e057400381b500650356008800700f606140ae864b0ace03544ac835507d21a0a0c2c84f05f21e720aec7a905f221aa0abc6c302ba159417c87a880f70044003861507960c5403d40ad920221b203dc74517b201ec17c8ee880f71e94643879c806f1e0c17c88028067364c3cb402d8c2a0c12008c19b0c6e004401b401584660952008c19b0c6e00cc03d83cb06460c5431381d102ae066c00880070c2a07240c280a107de12044a187390dba0054764884e802b142c30a87390dba05f400a80ad016600b41a8810b07ae0e7c2c7402d889e00b4219839a830b00441e583150392001c0ec884f030a20ea0ecc50b002205b431381d107960c540e48615029e158c39d87390e121b740ec84d10596254c01641d98a0a018c1a281c28393185447288cb0c3e37642d285a9162e238a03dc19b0c6e01ea0c2c4751b0501ee01983cb06460c54313815703a2066c0088007030a07240be821d09020d5c30a87390dba1a8c0ec807b059602cc2388451015a17fc7dd8e7e843b142c30a87390dba1a8c0b6807b08e2076405380b3015a06347a941d9889e3c1c21a8fc88393001c43781c91005061647288491026232c30f8571035a076c7db81d882bb21bc2b2886a8067066c31b8032820f11d40834033806600de01b850b02be001c1ab86151fe2053c4354109830a21aa01bc50b02be004446f88e5030a232a019c19b0c6e066c0848011000e00dc10e80330ae221bc47a82bd08ea187c0ae421d8022066c0848037000e0874437884f08ea01e210ec0110336042401b817d86ae053e30a8c070e720b2c38386dd1451038638286db0a320b2c226403783a2189c28588e511323fb401b816d1196187c2b88fed03a2189c0be88e307de034c78e40379196187c2b8803711c606846b440379196187c0038849057a15c43b582410b1203842d282710c62105420d84110eae1d6c45987050d5a19141f785131da2176c0a784fb052600da084c19b0c6e042210dc4751ed90426003810910de200c41983190ae2072443585ab0c3a076a0e4c0070ae2189c0e8884f0c3e11540ed41098a16004400381c902be086c1ab81088437237c472881311320c6434641c98022189c0e8821b043a072444e88170ae20a640d68f0b1d6e09ac47941c98022066c10e862703a2086c26780df0446072421a83570ae211d45ce89b7043e1eca111c4350066201c1ab8475053206b47328b9d106216942d48891114219c445441c9857a066c21a861f099e037c30a83570ae211d450d8b9d1062087c40c88210392202210fc61f086a06b450887030e161c345ec86e10d7a1a6c2268319053218cc19d8251097a1a0210ec62703a2086c0038615021623d4770847504d1086e47288cb102622647f6861f0ae206b478588e304d6076e37a8f8e83b309ac47141d785de14e20dac56706ae076a0cdc1b506ae066a0dac0110336001c0da41bf8c4e07441df41b59ece185403d874b10c61504427419b8022235c4658f67031718540464185933e059638a87130eb61cb40b9414b8b56378a0a3ce1506fe0e5460e413788e60232087c43510ce118a085c35711c9041e21a862309d1040625c86b1190d03fe381870517b21cac0b940dd88f2023630f84b9183e3c7a03dc6151abe0b2c13440678e761d143228bd902e5014e23f8435097230f200ec09701b90046029863700a60f940298011003a121c30a850b02be10f422c835106861d2c3808ff10cd21b5c39588c1122606d4488401d890e07442838a1300ce071c21e84590cc60d4400e81c30ac6301c0d2826280cf121c28381d10c4e185414782a1054e10f439d84590cc61c243228351038615842b1865d0b4a386408785db07f22452008c05307ca014c00880070a16057c0804011890e0744008850700be071c033800700f6148c1ed407b800e074428581bf0435019e31381d919de03743a986630ac1017e1f2832c80a7017c31c82a900f6059403381d700a6001c04684c501fe37840228fe706ba0f7c1eb810704ae17b411140ff8a3a1854085408d800e14bc347835d15de33547c1406782ca01ec02f80530336061400386150e8a2f6415480a701fe019c347851d011a21940c540678d7e2bbc0288f2d1eae098c73e80670be903fe30a80070e961bfc3a28bd90e721a8c05380ff029610ec09b8c9d08e20e7c0a38e1d15f609bc0d284d4830b10f40c283850199066e029805f02ca)) (q (ReplayFast.packedGroup 6 0x62c0b3419388261d3a0b3c61902ce23d20b6c43b143a0d8c24889c50501059e0f5824682c300240b3861902c1051605481450fb621bc42c800910d205b40c58f7282db0024434800b0f7605fc6ab86fb02da3a74380416d887a0024434884f00f23dfc4354145815200240a288010ff61fdc00587b102da05fc25b861909b627cc37d87ed0db6064c3f880b31bd1064e1b181830fea01e43fe416d88f21fd20a2c619015205b40a2847911ea3d9c0c5c57f00f9051631c8619028a023447441458c321c0437d857f001612dc69b81a71dae1f02073c50101ce15ec0a2416d801205840b3c47911dd01e635786e700f10586004808d11dd042e49685de82070eb412240e78a020732072c61901af15ac03340cb8c4e15ec27f81d101ca1572054c5cf0c7101ee2808cba80b3374c7c64053844e2cd2021c61d09721504029875d0dca18cc37e86b0801b11d421a89b70c3e0a647ca8dd10e961cec315810f08c60d6437386990d7a02a41658bcd04a2068c006863b0cca193c0218e3d199e016419d8ba90bbe032c316837508dd01e63ae86e50dfa0402032c619011900964978dd8803f185c30c88408013007c31b800880231854285807a80130044004801f004a059c03c82d101720b3c0d2806480f30b4405c82cf0462069430a850b0e761c2476384d1142a042c471850d00f101ee0b68451032613e428640658a1605b47638c0680c30d5c2284025804a189c00480110a16018403d8f59059e0b4411481a5014e254473480d703ea040c032885681af1dfc3fa87ff0fe21fdc23b83571bf101ee00480251b4e0b42032c07b04d101860128627003e0024008850b0a0a402c30981d300c20b3c11489510df210c421580630b82095c68b87d9106d018600480250c4e14143098da505a1009600f80110a1601840b0800900220b3c0d2863702fa0acc0128e6303e9018600881bb003e00440b380d70c1a18dc00482cf00220694285817d0b06009413d80310fc2094c8098a4c804b039c3fe401f80120b3c0d282d1014e18e4008801f0c4e009461b80b9085a141c4a881d90212131428e8a150ac6081410080611db633ac4b381c3000225d2030ce690c2a1d1439c8c270dba01947b3844a804b007c313800902ce0b3c16880a70022142c01580010192123423d81d9004a081405f8103180205b44c540258012059c16882cf003e0324246802b000211ec00880a703b2069431c895f00c225442168269098a1474084884d134600943cb40c99eb2369a00fc00905a2029c008801f019202e40ec856911e224140da88de819300440f887f5085e062c3fc401f80120b3c16880a7019202e400f4245887e3e0c66a84a8819b1424066410991b6238a064c0c9048901864a180610bda0422122c00905a2029c167801f834a007a064c0110012059c1678f5904e2069406487f90f621fd450a82450ffd09c607f80c9834a0322134c2fb0f29032617d80c914ad07c62b481f08377142c0b041678a1600440dd8166843b206c40b81b5102507d617d87aa83e30bec3d441d98ff21fc40da87f481ff07c43fc80ff085e1fd44a787e882fb200417d87ac819b24ec06640a58b8a02920b3c2cf001102961598b6280cb1f1c0328898803f185452b87390c0a13dc36e88df07fa112a004c01f0022087400480a50fb615d430a886f1e763e2c41d83e510920d5c0b38475109d029600880090a16029431b8ec6814b002431b80110e3602940be8c94814b002410e80110c2a0f943a3841506aa1d2c39d82770fd61b5c322826d060d007e31b80098022002400f85750fb5007e0088f2f1fde185406e4009803e00240088f2f043a09a40ec8615109e029418381f504d704dc42441f5816e13e430a808d03ea1faa052cd3b1a16044c0908315014909a6008801f00121eec0ec8f2f0c2a213c30f84b9048a0c1c334808d0e8a31ec1a884711ee6309c18a8d65061e3df442c42458466342c6168315047f1d7c64341d980223cbc00f81d884470c6425b8373022e190a0ecc8330632185475f884e835712e463d401f80223cbc00f81ab14a23fbc0088bd9184e321c18a830f1a62044c64c8852835700447f780111e5e185430f84b905ee269c3f4401f8022002479786151dfa007c0d58307142a18ac0d282cb0cfe1284776817f022600ec1878263062a0a3c24e41ab80223bf4685831504663fbc643819b985a1d7a00fc0111e5e3bf4004861503360c1c00f8a1483370044004819b0c2a1c0431582230719066e7978efd0c2a007e0d582cb0fd205fc18c819b051e3192004c0110c72007c3ed880303520a5430a81d90012112452b8be509ee08945d1886a801306a414a861510660c64004886d0f96295c5f287571079007e0088f2f003e09147d9823f089200443e58a570eae13d43028fef0c2a1d2c3788539190e169418a859b0b3a34c4134423f8022091411f8c29060d08fe00882451f6618543e584610c56088e52b875705921ad411f401f802209147d98f2f0f961d5c50a83070c2a11845cc874b14ae088c05383510de213d42ff86051a9a007c2d2859b0b3a09a61cf82251c0e0dbc14a87f6848b0bdc3eb41d99006218c30a87bb142a1d2c52b886d0de213d430284f710d63cfc5d185b7073e08947038f1503b108fe17b87e905aa3b42111c38d192a0bdc05987b0843f) (ReplayFast.packedGroup 6 0x23bc48180090156057c02f4041816201940068639009a05ac00488ef1426063c05080df03ba02b431381d10a0e01042ae83f90ac6002430f890f121a06ec51e840f128502c600488ef0162063c43487cf11ba02cc23140ad8012243c48585ab11de0da40af8581001a02b400a85c5178e2edc275818a815b002416b886911ba229421a80ac816301941f28638815b0da42d5856b0c3e211418c87570eb21ab437287130abe33442368c1101e502ae20c84790376084a032c00d00ca004c055815d0d8625640c28fdd0b5610542b585d918361cb425984bb0e260d3479985a7015902ae31c8065001a004c0d9815d0d8602ac08c85ab13ee39d424780b10b8a2ec41b481848163061c27880c08157019400680e9002602ac009815d0d8616ac28081af00e2058c05881850caa367c1a640e9801a06cc05e895680cb00242a9405f9e0622fc477890b082e12e47a0405582160cb200fc487087a066200ec4871439003600e800d00ca01546d1801f065a1d1c74e8c950e961b847c0401f803e069c006806500aa007c00e800b01d205b420e842301ea182c0858e9d192a13fc6d18475081e060454d811f060e187c2b186970966071402f411f89fe047c03d418190623bfc2ef416d80ca01540068da3003e00740858c9508ea3a740b68a0b153505b621a84bb106222e45f5410b816e0d8c7cf40e98c16368c30f80f50b0a046403e8e9d192a03a420784750bbe16f47ad40e98b0a03d41588f790b8a0acc0528b5306f62d6202ac00d1c41007600e801f00f20074006801f1e52400c15880f50c1601543a380e1807e10540708e6f12320abc7c58e0f034a158c4e940e180ae27c202ac00d003e368c02a805f837227fa02ac35106c6086c64a401d801a019400f8e210c6e400c30580551b463f74794858500fa261c02f8c95086a11d44db8dd110d63d6c1b8801c80bf182c07a82b11b46161403e8e9d192a11d42de8f5b0215015615880f50c16161402a840f1126042a02ad0030c1603d415881911e52161407080550e8e017c01f857713e90386794807d009e261c74e8c9507c20d44017874b0e4a1b842388c190602213a065c8230faa0abc46240c581d207ba02fc7db0ffa20043f68619018900de00485f0801b073400f80cb001900ce3e382af11650036006805f109221bc4358f5b1dc60382006c03300be019400f8e9d001a05b40c688f511ca11d421a891306d2187c0c080371f2a231201bc119006e17141598ad706720cd45a98b791492305464b418191ea239421a88ff188505b647a88e508ea10d44db87d4801b037c74e82d701ca207c47888df0ee61dc4006413b866a3e7200ec2990b56076c19a8ad7003a2ac201bc5010762017414582211d0208da019c05f030a00dc361803302ba16ac21a848f1cea0da409d8f9512b104ee08c8bb1003a0a645a74119868a3c5c0b6405f80ca18dc00f813900ca017c401886f0532213c00f886b1eb604642438a1d10760cb420a87bb17ae00fc395872d0d2a1b4c389824d0792135c112839f198221b208cc05f109e21ac4378f5b10061e1423e862306d216ac0ed8f8f062a0c6439687290caa1b9438981e30a8e03cc259834d038239640918f6480bf007c09c8065003e017c2438a1d065a186408c81810276039447a41818e761b5440f8913118210541e683510ce904ee30c811900ae186439d87150daa18ac33f836901ca208c462803f027619d41a8833d1c1e0e44500413b807e0da47ee8f33122a0b6c5028a01030224f410b821913ba27bc16583390275017e0c286c3006e057430f85ab0ad63e3c0ed872d062a0c64389865501e607041c7401f8012019402f801f10d2002446e8637001223bc40e890f00120be43b6876f05ae003202fc065038e0024434805f088d071e0328637038d073631b8064838f002416b81c7003e21a43b7876d103a23bc48788dd05f200320e3c00900ca24c4434881d11de1f3c4878299088e073428383e5117e00fc20a87391c1a177c0e386e507160dd42a388f8839b01940048869088e121c487881d053224c40af8fe71f1622fa08cc7d10faa1f04062c56b0b560462055c48f015639d406281cc83e30c0c31841cd856617145214053904623d448988ab122a0da402941c3834a08945f241bb862a0f2a0d1c5010009062e1a2816d867a0f5a032c0650152242479788ed0c3e218c30c8009120615fc0c588d71ece16f20b0c5b50e8901e631381830af205847fb406580f20194054816d10de0024434800b0f76077442784790c3e12e47fb886b0ade028c0bf84db060e35c437e8501062a1b941e08c3d029a17ec0b387468147187c0514145818e0f72051c8651a3a3cca03cc0a3028a002c0b688590f7612dc03c8e9d1ee63b5a03cc859109e11e403c813910d505b617b8064828b00242f58064814702a403281dd0c150196054800900ca21a43ed886f0afe213c03e8e9d04d5019630c80a90012019440087fb0016028c3d887f101660762051c0a91002051400487fb00161fd425c81670fda0d8c0c187fd00b600e4051830682cf11e4264406582ce01920b0c1d10ce501960b080a902da002c0d18f670c3206ec3a580650cfa232c3e488b702fe3e720ddc57f034d068e10f821c82db186447a813711c9059e0b080a902ce11e40c588f482cf05140b0816d0152)))) (q (q (q (ReplayFast.packedGroup 6 0x232c47288130c3e076a012c1ed0049000616781a51efe02e40038d3d03a6150c6998c210002305c01881050e6e03dc15880f5027e25ac2864031986e02e40538007056211c407d848900ca13ac63f83dd01ea00ca015c01b008213fc0158d451efd00ae006801b014600ac2a1856300860104003803103a634f43138f7f087a257c21f86f919f6014c60b873111b23fa418a805e80a7001c0188d3d00a60c5464f8ce900bf02540be80f501c60312029ce75000e34f415882ed01ee04fa021c00d0036028c064848e8083003400d85070c4e001c02085871f21010600680070082028c05c80a7015600243fd801b12a20b3c31381d30002010c0ef85871d8e02646758c011335010e1678001000e02e405380ab0c4e161c6758c0104050106020800c8037003400d8c370082002c006801b186e3d6473a800d000e006c61b80411a7a3d6407a82b1091e00c42c280d712e62d7419e8383169d00ce4ce87c7102600cc0a98918804b26743f8401b81a200340218d3d015e006c0d2800700be009431b8585056203d40608ce1014a1714159892f0aee032a012c05f0086003405780a31a7a006c06885030a3e18dc814833d000e02fc15880f50182014c3f080f9005e0994036809705d2186c13a831505660092029cdcf016209ec029405f8086003405780a3000e34f400d80d10a06015c0d280a709123d9c0ec80cf01ba14842b180a10162030c072810900be357c2318353116d017e46f88cb00be235a072c50305b60de2061c4c50a3a2c540f385ef16b502867b381d90142030a06ec0f501b9033e00380a703b23d9c24483510a3e0cf46af88df019e15bc5d740dd885207ac1588b5681a30034021801b01460d8400380b91a7a034431b80d78b0a0ac407a817d19c2224c05240d1800e02e4018805701ae1754248819501620e3c1928d65193e049c26287988037003402180a30036029c69e800712be069c1af858501a218dc05889bf043a07642448f67052a037408181ca81bb0d7c02d8e53098a14742f28b5a81a314bc73486371ece34e4068401b800e02e450e801b033e124206bc0ff032a1754248826905f61e943ce877b01da059a068c8df11ae232c3e38fed0c3a26c2033c61701a211d43e48067102d034623a88b68143028430b874b0dc20a5406887c91f021f02068c6170e761a64128862b0d7a0abc45b889108c60c64099833a8143205c050880881871f1c4598fed1026054c14a82af1236194448c40538b8a161415880f501820acc052857700a503063f888010ffa185c06b4067852a0aba021c0430146029c03380bd8c6e02aa057c2cf001902ae00488ef11ba06d448140a385a20032033c00d0082003416880b908ce001c76380091216019c487409996ba07fc4d24043801a30bc020c007001200de3fd82fb0f4d0036020800d006e00242f88da30086030464a8475086a02643138f7f18020d2c4ec4043808200242f880370016182c8028585014615ac7af8c9506a2010a04ccf950e8d00de05780411b46030464a843508ea00242f88f950e8e034401b80c3022219bc017809906be0f8201bc041006e02f46d180c1192a11d421a8f950e8e00242f884ff0c4e039422280dd097613ac27183d7068a02aa072c009008217c46d180c1192a11d421a8f9506be1d1a06ec7271535034605780370322010400485f1005e13bc278835f066e0342060c009006e02bc020801f0be102f605e8637006d02f602080bd192a40146d180090be2182c2c28f5f06a215ac021c475008502f60048037008217c431b80a38b0a01f2021c5ab086a0da43118977184a0e6436f86d9097a106c365871517b21b8c1ce80f3146a399c2364037806e288c02080370c72368c79780bd014632540218627030615e427f83510972187c0eb88e11849010e0208da3017a028c8028c9500863cba051c037027200dc03e8037008218e479780bd200a158c00680dd0146147c28d8747082610f407283071ff20302072c0bd1e5e0b6c1bc834f15360e7c5e88da281471d1c6d184b91a6e028c37e83070d9205e45f340dd93ee0ea418380c109662ad4347852e8183028c6d140bd9e5e11e46d140b19b9e312418640ab815622b2057c0411c4102b605e8d98815726341be8389172100de020803680cb02bc07e4041808218dc006804100ca140c14f4065801223bc498800901ba240a020c065001a18e40208013036602ac437801f0162244c48a84fd11ea239415985c5086a0da431186190182149c29483f10ac602b2060c36906a20cf408c8106816306bc1a888f504362392056c1190e6502ae05680ab001a010400981b301820acc7ee80e50a4e14a427a8563021e03a4058410f9d3a03a446f810f10d503a61b481650a6903961a880e9016211d40724119858e2be2072c0e5109103a60748f6d11bd03a62b58e9d00cd02b60068041002602b4060c84f01ca23c2056c00d008206cc686856301563a7400980ad00ce02c623a88de815b003402081b31a1a158c0d7835101563a7400987390e8a1cec36e8bd90c8a25dc0b988de8157010431c801f00c902861a98f6c80bf12e4051404180be010400488ef11ba10d40c78f95117d017e02f806500820024487848711de24c445f80a1082a057c0a5890a8143187c004893103763ad447c898518f5017e0048041121e) (ReplayFast.packedGroup 6 0x4da02ec22f0902250a02dc001065101662d882f48083000478640358002387a018c00116fd00a61d88029111a3cfc4448031100a00d411a888709ee01b4020845110fe0d4421d811a806b00c4014888d076200d443f8041110e34a403d404180622014014888d07623cfc44484f700da018201ac03503d100c601a87bd006222141958c89110205fc6b981e910fd00d6018837710e604b41d88029111a3cfc444800b0c3a221c27b8c8900ca2014037806d10560af401a887f087634642cb885e806b00c4442837710e60af41d88029111a3cfc444800b110e13dc30e806d0f96274422886fb08660d4422186a080630284014c5cf005200c401a40298b9e0ec4014805b13b2010402180a4805300a401ac7bd006a014e021837680530d8c43f8617005222147558658806322344438029110a04b402f803103ee014c1a88209111214140a640539a8234b40b884b307623dbc02d8c1d1c2a221c207809300ea12fc7bb8888806310ec43f8881097211cc29c81d70eba0d4437f8d1b183900a61d8869d00a60ec479f888d00620694282805d044a33ec2d284bf098601a43f780290eae00ec0258695049e2012029c12d0c6e016430885011a5a014c443405980e205d2029c637111a185402f8fd309663e1a018c0310116221c30a8159191218ac43986b500a620ac2af8cd10226045c112820d1105014e018808b110e185431586b50e7619140ac8873000e1f9c02985731106020c08b901a8063201414c85050062221c30a806d17ca08942ce85a50ae21cba018c12d0116055c40285cf0532025400380310562220c05182cf1106001c3f385770a0a069444084bb00b224ac57784cc80b3016440a8be48147173c00382b1100a0a646448329124e3ad4440409590563c3443c857b10fe338405983511abe11d4440408b802634f478640678c0e0ad410740658f7a01340338065111e18dc1cf83b1110a220c25b8881179e1bc43ae81f9190e0ab443940658fce013444386b71c0a0e5c14184250bda0ca4644802f00c9019e3de804d000e0aa441586b71c0a21cc1128c8919a218dc35a888511021d7c0fc40658aea2c22024c6190b52163c38087450eae1aac31a84990abd00d6644887300de20ac02480350966019201ac05f00de20ac15e88270c6a08943ab875f0d5a1af42af8113041a00d4402804d1c0a05241478c44809321cc037882b0c32322402484b312f1012643b806f009221fc0558880809320ac30c8e5902260582021c3b11a862bd44eb861109ce0122018c2990482173c003806f00620ac43de888b006a16a4439806710ee022c18a80428117001c3f38299034e158c7c6872b0d2a281a033c5a90b9e090400382b1053200fc0218315061a089404a8d14808716a42e78fd31bb2249c49781890b9100c600385cf04820ac403787bd0fce0a5c01883291912010c43b8057007e27aa021c2410b9e0ec40524031800e173c12082b100de1ef43f380310086019c43b81c500b5019e14b8241077600fc02b891913c2078410540438a02001c2e78241056201bc3de87e7052e130c6b384a7094a34cc145853b034e038443b40359116089c2d480a3016221dc44380af006a010c43f86170cd6164a021c067111600d42d482270162221c04580af014621dc17f8241008608f401c839f068a164c49285f906e232e2033c88b0b52089c058888700ce022a01ac5a9044e02c4443808b014621dc1a88363006a21fa058c06d0ae20362051c5a9014603ac4434067911600d443f82270b52173c17f82411926221c05180af10ee08f41b1892316622cbc02c85c50af61f9a01ac4cf044e16a43b386170b261cec380862b1bb608ac033871d0eae1ad4303847505220a6c15c8035061102be0518877044e16a42b1856b0aee22243f384ff12da001c290887f1d3a0d4414c80668117028c43b85a9110a1064057808b105a176444487e70ac613fc43c852110fe3aac1a8822a815f1ca45ec8897110102966608221046d028e2d48227014a34d4390869b015e069405140af844e2f32052c227073e0e844418fd3014a21fc30b8ddb0c563e1c30386b50966199c18440ab886a11d47ca40a588763464257806902261d5c35687190a7a0c22051c5a91a6a1c7c38c86d70e56287c20a856b0aee177444487e7049214941a883c6814318dc44640998c2e1cea04ac6930d321c5c2c885f90e7501be0038ffc80db06b40d4882b000e1f9a034c4b31fa618ba033cddb0e0218143958dd10bba0e442ed406590e6017c033875700c9019e15e86ad0e32157c7688113044a12ac256820d0c1e0e7c4458faf01e2221a032cfd310c1014e02f80070fce15cc14e805310fe176c771872a80bf16942d485ab111619c44444053800e1f9c42a82fb0f15010e0218a0f0f15010e06f8f5916fd01061d8805b06ee27640a3403380de00ca01bc68704e500ce03482b68063001c1418f2b05120c32015cf2b004b09fc186401b80d6337a006c489027d002630c8ff28003006c004800103060d047bf4009800200340048007006e028c05380b90179000600d80411efe351c2b1800d0036189c02080a3005602e47bf8c37014e001c69e84ff0e861c9c6758c010df20b3c0d280011e3a0bac213856101a603ec07b86eb062a305c19185a50fde3f4415880251ece1f94279848100ce)) (q (ReplayFast.packedGroup 6 0x8c000812912623d14032816302aa147421c8bec82df0304419861f0972269a0b6c439019e2fb45ec8c271dca22f20b1c00102c6222a0b2c0130105058e00c82f10ffe001c436405d80ba02d20b0c30b1609053e21d8154821b12a40aa40b79cb20552023c0e51001010e16280310086284c03740438086043431b80cd0062063405b88b1008e013408e8121074e107424083bd1dbd02de1628637016a01ec0118571029d02ae0008ef480870434162803100f602dc238848707b201bc0348357015620c4011804302a902de16280538002014c05b415f8c6e02d205bc18d1ed5014e05b806f02be0554034847501560f64029802282bf02dc03780a70c2a1ce436e8357107104361628001006201ec31b80b502c204340378c8900d23f4c0af410da03a04320afc43500020b1403d847506ae3e540af4161800232241628471090e01bc0348fd301560d5c0afc023034220c417880bc81e304846a88d311272152c11780f10982345c41f8962819f18643a2407b80f6001c0674047809a1adc02382a106c90296052806882bb03043dd8833157e213a0acc7b71e7d055e119830d1e560a344b7411f823e20a208cc6cf023105160268095111e0514702811d064a1732086c0b702190556000888305e20bcc42c80070fed041e2d285ab020d054e094882f06c600e2007c00700021f9c1898113061a0c540158f2b1f6a097c146815300a218dc37b8d510ff21fdc2428e91001d054e000802b000e1f9c18683150c6e003470287f90fee1ec40cd800e82830c4c78282d304ba0984155814118720034028414d86b6127a0a5cc370061051e2b58082827f15544714139915616a445440fd81fa375204bca21012d04de1518392826702dc4e3412d9a7a04a205ec0bd111504ae00c87f08253000451341278afe34f4020411f8eb619147d840eb800e01ba044c0eb0111046e0758c5c823303ac32d411181d61982087c88508f22202084c5a90b5621b4083cfc3010503b60768cd08033077400c41058f7207f2081c7d50b521f4a07fc6170c5503f63c08de481f715b42ca40f99ce602642c986451ec503de41d87bb007e200a05dc0bb0339025e1198f09012d03ce31b80c081e310fc7a140eb81d60bc43b2800700321d82077c0011eb9018e284806281db1ad411f40eb80021da2074c2331a1634ec0b7859e81cb001c05a40e38f8205fc45e40cf819e21a2070cfb51e59037e3d8817f0ff1029600380d4812f14042ce81a3012e029206ec4f70549036e25b8f8481b30c847bd40d780021ef200cc2f700310356000873c81a7000438740d180023c8a067c0011d7903360008f4a8007170400140cb88e22e72064c6ad0569031632286d50e123c4c1aa826c818735f46f54087979a021c7c740c180023f3a04ac2a3012902e605a82c5000e0064400407780ee1f22057c18d0061019e42c8067109d02161378073800221ca036c3e310dd019e033883a806b00d4402406b89f21142033cdeb10d901762d4886c804700047e6401985e60062006c023001a18dc02e8280809f02e40184023867e07144eb800d0c6e0174011403580da221a006c3ad0c6e00d4027800d009a019c252809a801b0eb401a800d04b20b3c006804b85520102006c04f075a3dbc0398637006a01344eb804b032e0004197835d1ece0032033c43f095d013e1d6869c806b275c1ee888f012a031a014c5a90109006600080bf0f1620ac01488871a7a20143f38035059e30bc61b81a510fe1ef430b8019052a0abc43b83af01b50066000882b017e1e2c617887f186e185c16781cb0f7a0694402823b052a01ac157804f003221da01ac0011a7a20143f3887305a20b3c61b80b9034a21fc30b80351116089c05740358c2e140c3de8873100a0a1c43b820b111a292c19f83b7110604a4644832906a60b0a014c00110561f9c3b480bf0f1603044028c37005221cc1678c2f034a21fc066888b09f2295c2b9888d0c6e220404488848053000430a8029111a15cc14e806710ee30bc43f80350e76177c1a885f7081e0f5c1d7888a80cf0a742b986151f1500a60008615005221dc38087570186000430a87450d561cec38482ff19120d6c01a81fb08a203bc033888a80530bfc0008c89186e1ef4617887f005218dc44240298c2a00040bf8223110600a4445873b18ca1c2410081f2818300043f3857500021e2c06080c3985e21fa060c00100da3a6205fc0df006102f601488828113187c25c843508e6185c78f8463048e1d2c7c38c7b02aa022437383eb04f21df423540358c2a301c3a587eb034a1b846fb4031806a00c205dc501127502d600082de816318545f540af852a2f9204dc95d0989021627c804d1ac6103c042405d86ee1122024c5590aba102451d403386320122012c00b004a026c45880af009a00640198d27025500ce04d88b10016009408e805d0c71009604d88b1009a189470281b30066250c00c8ed9004a04aa057c35f01a9026e04d80b506be140c29381b30081026e0058031000e06dc04d40a5a0263cb2051c3a10b1d020e0008c630106001c3fe40a18002062204ac22f04bd024e21c8400811712dc70d81b11f0d020e00080ba80f70004391407588f2136a038c61f0b523a6a01ac007006901be00086b2806f00dc133406980020196753884e80c31254262405f8c2e) (ReplayFast.packedGroup 6 0x18dc051c7bb018205fc0518833026205d4380862b0e8a128437d867f184e029c00c8a71007605140238173096e355c6ea8be908e20d244244173818205e408683dd02e63cc20bcc123008905160a287ba82eb1eec060800d100639e441d4155824605b2098c113014620cc3dd80c102fe003440187010e761ae434c817502f202dc424816d02aa048c2198173008a34e405a81310f360c4468a417982f203020a2c0c10832051475741798e021d5c25b81779ad605320bac7bb018205fc38086fb022620ec0ba841317fd05d605b80c1109e3dcc78f4173829e3dca0aac4ab02a905b6256815482af12bc0aa412789620552091c3b102a90486091815481f70edc0aa40c5875a0552061c12102a902b621f8154803f007c056409780320bf2012c6170391003604b80b5004a037c0064025812e02d44198637004a24c4051c7010eae0c6477440978b9e025c02e802500f6058c27c89310e761c743808757000220ac31080d901de20ca04bc02512621cec04b807b014615c4062883b065614ba051c0971aa620cc01289310e8a1aac0518107044a030a051c0971aa620cc01289310e021d5c0ab4097804a24c43a286ab0146058c04b8107044a08cc41980c397aa0532014c1270051028e012893100f61cec2b885f6812f05540128931005707244274025825a02d40158024811f0e8425d80c28057004c01540258106023c01285cf012e058c05187db0b56173c79d80fa8147020c0b184fd0b5620ec427820702aa028c36f875b1dba12cc0b68f81109105b60d98d1913760e7c20a8cb881471c5426b408f9066028c74e808f0c6e02d438083190eae28d404180c980260102047c0251076028c42480c1011e137c3dd408f8146009441d808f001602d2047ce9d1092030420b808f109d028e0b680a308760324094c3a50061032605182d90061028e4198155025202d4012883b0632213c051861f09761d0475a81630c661eec2fe8757019219e2012c02502c604a40b680b502e23a7438087571f2605320b8c3e5006105b60948638804b009478488330f7614bc0aa83190e82213a0a2cf61018103f60b1883315da053203cc637058a186403c8fdf15f63f747c340598c6e0192006c163025201ec49884f901fa1eec380873b0df61c740a28225001a05546f2883b0c6e0204060817f1ee6355a006c0fd025201ec0b189310e761c24006863700b202944248e71200206942b18ef300810516007830c81fb003c186800f1a62055431b80a5109203041128c3b01fa20ac18d8c8b0226173207ec00f02da34c40aa8637014a21240608163025201ec27c830f028a044c07e883a82db003c31b80451caa0c3a0b4c539109d055e06c814d800220aa0a0c32d0061049e4e1857100f503c630c80f7123903be4a08f9681d3000443b405981d2016441d40e9858a008a069c00701a50166003805881c31eec06bc2f101ad037e0078d0a814300643f4408f88e6091a03ec0ab1005014615e82bb10e500be41588331bea200a015c0190fb5005641d81ad1011003e015800f005e18dc00a800d010227b476d4015800200ac0078637014a003c015805100f6058c0178637059e00544f180f1062606941a881550a3a044c6d0849f0e0622f472288b680a3049c03e402b800200bc0078255005603a47da843d067e0144025c9c5006100ae01780951e55003e017802b001e012c12e400f805600bc18a800f1d3a2e8c041861d1bb2169437b400f801e00ac0d28163025201ec0118e7100dd00ae0078637005e0c540a08313034a06dc089807b005603c40aa800102ae058c7e081550a3a22dc0a688ca805700bc0078001002b00ac070400f805e005400c800e802b023c00a8162811f18dc2c4808e805f08cc0178967059e012c017c23302c60c2c1128637005e0284094807b09f2037c0aa802306aa324c74a87eb0b4a0e7c2b185f513ae405a06fc2250466058c01780a1025201ec71f8022814300bc31b823306160a140038001065e06240bb883501be0554050809c81bf3c6c25640a182c6125425b83b91772016600c87ec805f18dc119830b050a016418a88b1001a055404780070002312c19785c71f6a05dc04e84b7005e028406f87e714a60b7455340a1825a01ec112823302c600340aa84b70aea3f4c31987570e0a1c646f78e191a0e06941a8839f1fb6079204ec0190ff1023e00681550252020449887390dba030403d8fa300dd016e17887e680b305a4077805b0c6e05a402c8197011e097c18580010f85016604e8637062a0284146828510a217d412e812d186e158c0d281bd00f615f4041896f00b2058a050c03101421f1204ec63702d202740cb816d050a381400d416d80020cba052c0c1025224c4032808100ea029423c817080eb12cc347851c80cf058c094807b00ca0204498874b0dfe019c34784b3014a05b43e08075117905b61aa8da1034a012c13140678e961bc428e8067014a05540b6816282e31d2c37f8dfb1a6e038a040c1291262058c03d8065001a1cec38e87090c5614742628045010205c41eb840f087a1164238874f018105c61a883d51b4219a40d285630aea05c41548e4d0f6230b43fc417189f217d47e5825c81030f7c447808080cb0194229803082df0bc44394065825201ec498800100ca01a40b782f110e6221452a81f880cb))) (q (q (ReplayFast.packedGroup 6 0x1c402d80df0c6e013c0608005001a01143e382f101130be404487c8808b01ec30a874b0dfe18ac33f800d014a136c0bf84b300de01141708113024d029623f806e80d701ec30a84b91dae11cc037404f80b618dc03880a5009e037c0a780bb00f601c422e82d306a2069403540df8002016c31b80bb00f6185406f811300e2058c007830d044a13e46a480e51e722fa2072c6010872125c06440df81ca016a038c0df00b700040388fb5000a016c11980ef04aa3cb2077c0ef042201c2077c07100b608cc35b8f051eb901c6685805b8002058c05c80bb00f613e430a8fd300b6001c0068e770e8a1c745ec80ee80b702ec03d84f90c2a1cec3a287090e3a2f64038800d1bda016a086c6151bb2180477c4071800e03bc3108070817702ec69e800c81770b1405d8163001a186438087450eae1c5c02088eb02c902be00080ae82172124003812a81f7181c22840eb807e1f32074c08302c60acc2e2892f11a50376259816c81b73b8c3ab817680d701ac0b140ad8182106405a40a1828a3eec0134095858a02d2043c0c1096a01a2031c0070141011e000804700e2011c17982f102961f6a023c0c303ba011c05680930c2e1cec322869900a6018c2808095053203340d2824b010e08942b18970819b343468985630197090c041406380a6018c0568093018600040b18617012a032c2d4872f1752051c2b184ff0a420d441c888308197223417980468187002c02940ad80a6001400586390282014c0058639021600c2029c07b000a185402980630e961bc422480ad1e72030c7e986391e7e0e7c5e780c99e222202061c00500f6014c22480ad0296018c79c80410f961d5c1e582e3062a169431a40ad815a069403d8a4f010502b604182cf00a601ec04a80050892142406180ad0181030e2b380dc815b014c03d800500c61f2c3ab86150e961bc42248169096e16942cd839f179e213a038c0190fcd014e002845f00a6052c03d86150152024c038874517b2053403d80050a2220a42d28e5280a70014031807b028200c4011809300a610dc06540a9942600c204ac005012a001c03e4095800a00643eb40718882142c066804300e1024e075812a811712dc70d80db167e0e7c1a34071800e03040038e9d00de0014224863900c6142404540638186018c0028c1680c702b407d8156803721dc04988b6800b025431b80a9023a01c40b0801b02c6018c06483230a121be400240c98ea21bda00dc0a9012a01c40b083150186047431b80c900f600047ae8e0501d23f4c00d83a10b5235a46298fae803713e40578877116e006c3ac811f087210043f68007001903a6054809500e218dc18a80c302263f0447a4071812a04340388433025101c6086830d012a02a4061811d022618dc064807b044a08cc0b184f9022203a438f871d0de21d6c5ee88b700e22312088c22f009a12041ae83e0821b342c1868225045e032403d80950c6e02a4061810d02c6047408986151e8e13e430a8d4919260e7c00d848109a504360b184f90c2a180421b88e5027e3eac38e875b0c5e125c6a440af803620a443b40a9812a02bc05440e98b22379400d40a98292032404a831304ae0b3c021800c812b025406180e50c71025604a8d3b012a02a4072c00f061d02a6064807b02c613e407280a9012a185446283a1101e0c4a04ac6390226025408680e906363f0445b410d801e04346858162821b032403d800f09f20434377871d1afe3792086c3a11a463a4c47640e5812a18e2064cd3d019204b469e800d1442058c04182b309fa18646ed8225119e18646e34095809a003c04a830f1286047406340a39a66058a040c47508c501fe0d28d13006901d6017891c80cf05cc7c34059909e0094424402f816a105441d401b8b52231200ac36100f615c400a80e51d8d005631b80a300fe10f402c8001005e0f54003840f06a220d400d8cd500ce0cc403a807b12620cfc0928f3f021a17340b184f9000e005412d845080eb006c41a8001066233542b187b7021a3f4c6448f3911a9019e02c883519aa028c03f843d005e0f54207806700f601fc2b180a30002056400d80130475019e0038351067e3cfc08681630c2a1cec00a870900cd0166000802f00fe001c051835106c60f3c20f842100f624c479f816309f23f4c21e809b021a11443a587450de2016404080751e2200d202ccfd302ba014431f8439026a23b2017c07f000e028c08881cf03a210f419f8f3f02c6016411c8f2b001624c403d84f9005e014425180aa82230cf405185630bce156a00ac4f908a21cec00a86d51d0d01fe4e180a30ac601ec0208351000201fc0b18d5d00d5042630c87bb01ee05fc48b40fd829e116a051c9c3012f020c2b3807a81171d14613808b1c3618741cf8f3f010501760a7810c804f0034401802701ee04c405a82990e8a39cc5ec8225000220ac05a88290b4a0422013c0a302be003440182990b9e009c08987bb0ec618ac3a286bd17b203f408a815500ba16b42d78107044a39cc097803d0f36044418d80bf0d52025a0aac829029903f63a28bd90e761c742e7880302aa05b40b9886d073e03f435d83110b25009e09880270e8a2f640ba814c82e702d42d2805d0b5605ca0bac0b5105238d42d2805d02e7020c0918cfa804f028c018802707ca2122013ca3f004d051618d882a8263) (ReplayFast.packedGroup 6 0xce00181bf1e7e15f46448329068a2dda010c00d001201ec30a801303d61d2c01986d706aa00b433483c50106058c1cf8048802f002403d81630cd20d54011400d8c6e004c006804f00a6005c000802100b900a601f807c804301ec004884306aa21f416f870705e215c45088804802f004c006800f809e117a006c05b0012004c00680010282003c02e400d801a003e03d8615002600c4021806901ae0084007848706d6053c331400980b601a402d8009002e01ec30a82f100020304087808c804b35ac0874009802e002403d861501821eec42784791e41008601b800e802f05c40094009801202a4009400980a6004c0048021002e3d64001884f106603041e981f9097211e43ab87590d5a1b947138ed0802f002400b8021802627b4006401780a60a1a004c05300860024162800100d2003c03e80c11912005a004c0090086004c001804d02d618e409b86cd004a04cc0308f39092217545d6400980860b14009807b02c6002403280290171002603d8053058a003c30a83190042002475a88168043004c0a78e8506a205ec055401780f60af430f80130c2a321c0768ef70eae005c0a780970429000e001805300f618540098001006200840a58a130069008600180530002322403d82c5008601a40608a55190d005e30a82271dee02440b140038026000402d807b06ce00dc007804f00fa017402c814f035a01a401886150e721a8c02f80c10972005c25182cd09ee13e4053808302c603f400184710326008a00bc07b0c2a016c0098367006e003c027807d0e021d5c0348031000201740d68059029e017c0608c870a7209e41fa862b0cfe035c010860705820afc16484511dda005c18f803d0235017e30a87390d46121c3cf8459014e0d4407d82cc80bb3f4c03d861501410166009805b00d212ec21c8367006e003c027807d00023f4c03d80d7035a008430a8be918f61cec0588f8702b60ccc18e869907da0dbc15782510b1a0e8c01e8118806f016c034800105fe322401b80590e82035a01bc00105fe0ca4644801300b601a47e9803100f60174243805f096602dc67c803680bf00046448fd30ba61f2c03d405d80d218540d580c080b7004c617803080b310e441987bb105612ec0a14049829e0174201809a8007000c01240458e9a01dc7064035909e030441981d5105500ce45b874d117900960a781230136048c02e4013808a02e400980490c32024c01a8025000a18ac17886a700d60212012c0350126004c0248619058a00cc2c4800105e2035c03e8299055e2f9443b8225017a041c0128068806b012401981a500b2069430c82c50e021cac00082f1008201f4066803480b3012400980d700921864002874b0dc21c043ab862b0d6a00cc04982c501660bc40008041191221cc6688a35044a020c0838d1300b10126085804900b6006400380810fe9016e05382d10093185c00980270966036a019c09300260114024803300b6034c3dd405b812601240b186170b521c043ab882900e618ac35a87010eae0c642c78dd90c6a0e7c30184b32032044c08b816c8067185c0b1862b0d6a1c043ab80330b52185c380875700e202cc16286170e961b846ec8a350c02020c2278351008228ac02cc10d00f500ce0b187bf02060c642af80330b1e18d4089839f01b90126009805b000e0384049861702c601143808757009202bc02d80070126017c0098617008a1c043ab882900de009c42780590966187c033406f81660204031c0011101017e2d4816280b7058c2d480450126185c02d87010e561d2c37080f50bba176c1c38577072225dc3fa40498126058c30b85a900c601243808757105201ca024c61702c61c043ab805f02c601142d4861700b61c043ab882901321c74395831500de001c18680f50562089461085db01d23e5c07c856309ea2014313804880df004c30b87010eae0224022805b002603fc33f80ab0276035a031c61702c61c043ab831900bf00646b4861f00a31fd4003806880270004023805f058a01bc022805f058a02d402f805100c63224009861905e2201414c82f71b8a1f9c0b187390e021d1439d80bf093a1a8c3ab8c270d561a6442290190106054404a83bb017a01fc045895b01090256031805f00a2322400982f10c3220146e2816310ee3f4c30c80ff0132376435a86d50b4a16ac6688083044a141459b85a300f60e7c1ad85d11731004e022806300be0bc404a86190e8a00645ec87e7108a020c00980430c71018e0b7805f80be011c03188328123048c2828cfb0b42169411281f080bf052c006882b008a02d474e87450d562f5411287010eae0bfc1e9810701b101160228e9d0c6e017c06087010eae0224061809081133a7401384b302ed017e31b804500de034402f806880e30004644406b8166035a022c00700321fc430b87010df61d5c31b80d50f6a04043fc401197ce058a007c833000205ba002c0bb00b601c406f8637009e0114003809d001e0c3c0908113061a08bc03d80050112029c16981a504ae01ac0084089845a01ea002c16300f600143e3800f061e0484186822f0f920b3c0d28257020a1f04035c0c7018a0f72022c04f00b602ec03d807102c613e40078615000a003439c80450866101c1878113014a01ac04487c680d701ec30a862b0cfe01ac32388ca814b03cc02d40458176)) (q (ReplayFast.packedGroup 5 0x2e2004c001000e18dc00280570016002405c400b923a24641e1809e8013000c70682af17520d440d285a90021001e000800500ae001c427883b018203dc2098167021226f448e40078c320004034802302ce0302002c003001618e400981410003004c000814f00060d8c0258003002600041b180c5007100060018007000a18dc00580610012009c03480090e8a309c5ec87390c6e3ce46f88001179d002631b8f3900c2186407b8057123d00160078563000e0014001801300121864427883b016a023c0b1804700ae338407b801500e900260078563000e00340048299002e00ac003800d001e158c0048299002e1d141788bd91be2018a00bc0030b4a16a40b18d0d03862cda004c00311ea231421c8008801f001c0068003001e020c30e801700321864067873b184e191406588f51d2612ec7c3839f0b4a34cc1594019909e02d425d813d1db9005e0348005008e001c006800f004618dc79c80610106005c7548162802f000c31b808305b6015c1b489331406059c075400f800e00340028003001e213c41d84bb002e02d414c808f02c6011c01780f700ae177c48c891f01e229247694017909e12ec00186370af2002c0308935004d003e0038069097610e430c80cf184e2f6439c8beb1be200061cf80030b4a34cc0b18deb0b16000400d400d8006205c401880908721864004c4bb0c3e3e1c5f58bed0b4a0e7c0514007800a0024003807c8013011c00181530025001e00480b90c8a000c0098363001a001c0d2832717ce020c1f38162801b004c00680028013004c00180b5001200362b1856b12da020a004c73b0c32004c427800300321f6c0188879143a039c00e808308e2030404380ad06d201b426c40078532000c00986990c8a09445eb803b081e401a002c003000a2274419861f087212ec30c8f8717d631ec2d2839f191234cc03c8138800b01a418c80030c3e1d0449486190f76002c00280b508f210641e840058006004c01880550181000e002800d0012000c0078025116e038c30f84791289000e03d80030aea003400b807b000615d4004802d0fda001c010402d829601ec30a816700d1009603d80030aea1854007816700a1003e03d80030aea003400b400580f6000c2ba800d000a01c4029800f005a005e3fc80070181003e0388053001a002403d8615116e22f40718cf4800b00140384003801a003c79c800300f618540008fd30e721d1406486e517b210e40128468801f00340048013002e013c029800f00460304016c07b06aa002430a84130089003e0078012804300240114017802e016c0204017800e002403d8021002e00cc041802d0045) (q (ReplayFast.packedGroup 1 0x7c002c001000604b431c400180b6001c31b80050002105405c40018002008a002c001004600140148008800b0014070400980fa001c31b80090532) (ReplayFast.packedGroup 0 0xc0008d3d000a004c05480130006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29647 : (runProg 6 (evenMask 217) (s29647,get4 s29647 0) p29647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 33] [57] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 34] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h46 h54 h60 h63 h64 h66 h89 h94 h97 h100 h107 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u33 := (R u97 Z1659 97)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29647 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5190 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u28 Z988 28),Z7018,(R u28 Z988 28),(R u28 Z988 28)⟩,(R u71 Z2016 71),(R u57 Z2940 57)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5479 u60 60) u107 107) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),Z7267,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2255,Z3470⟩,⟨⟨Z581,Z5839,Z581,Z581⟩,⟨Z1461,Z7586,Z1461,Z1461⟩,(R u121 Z2538 121),Z3763⟩,⟨⟨(R u32 Z777 32),Z6854,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u36 Z1827 36),Z7789,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R (R Z2713 u100 100) u124 124),Z4769⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5308 u60 60) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1021 u92 92),Z7080,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2070,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z386,(R (R Z5564 u60 60) u124 124),Z386,Z386⟩,⟨Z1209,Z7362,Z1209,Z1209⟩,(R (R Z2320 u46 46) u61 61),Z3564⟩,⟨⟨Z635,Z6333,Z635,Z635⟩,⟨(R u63 Z1566 63),Z7638,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R Z2607 u118 118) u122 122),Z3809⟩,⟨⟨(R u1 Z823 1),Z6876,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,Z7813,Z1879,Z1879⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4881 u60 60) u124 124)⟩⟩,⟨⟨⟨Z268,Z5376,Z268,Z268⟩,⟨Z1076,Z7168,Z1076,Z1076⟩,Z2136,Z3322⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R (R Z5745 u60 60) u124 124),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨(R u57 Z1245 57),Z7458,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2429,Z3645⟩,⟨⟨Z683,Z6726,Z683,Z683⟩,⟨(R u97 (R u65 Z1694 65) 97),Z7703,(R u97 (R u65 Z1694 65) 97),(R u97 (R u65 Z1694 65) 97)⟩,Z2645,Z3866⟩,⟨⟨Z917,Z6896,Z917,Z917⟩,⟨Z1931,Z7845,Z1931,Z1931⟩,Z2863,(R (R Z5010 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5400,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z7227,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2194,Z3388⟩,⟨⟨Z547,Z5783,Z547,Z547⟩,⟨Z1384,Z7482,Z1384,Z1384⟩,Z2485,Z3713⟩,⟨⟨(R u7 Z723 7),Z6804,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u97 Z1746 97),Z7730,(R u97 Z1746 97),(R u97 Z1746 97)⟩,Z2665,(R (R Z4183 u60 60) u124 124)⟩,⟨⟨(R u28 Z972 28),Z6960,(R u28 Z972 28),(R u28 Z972 28)⟩,(R (R Z1976 u110 110) u118 118),(R u128 Z2909 128),(R Z5093 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5266 u60 60) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z999,Z7029,Z999,Z999⟩,(R u71 Z2022 71),(R u57 Z2947 57)⟩,⟨⟨(R u7 Z343 7),(R (R Z5501 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),Z7277,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2289 u100 100) u107 107) u124 124),Z3503⟩,⟨⟨Z590,(R (R Z5850 u60 60) u124 124),Z590,Z590⟩,⟨(R (R Z1472 u30 30) u61 61),Z7603,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 (R u97 Z2550 97) 121),Z3780⟩,⟨⟨Z791,Z6858,Z791,Z791⟩,⟨(R u36 Z1831 36),Z7793,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2719,Z4802⟩⟩,⟨⟨⟨Z184,Z5321,Z184,Z184⟩,⟨Z1044,Z7119,Z1044,Z1044⟩,(R Z2077 u100 100),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,⟨⟨Z450,(R (R Z5582 u60 60) u124 124),Z450,Z450⟩,⟨Z1221,Z7423,Z1221,Z1221⟩,(R (R Z2342 u110 110) u125 125),Z3586⟩,⟨⟨(R (R Z650 u69 69) u73 73),Z6513,(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨(R (R Z1601 u96 96) u127 127),Z7658,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R (R Z2612 u118 118) u122 122),Z3826⟩,⟨⟨Z877,Z6883,Z877,Z877⟩,⟨Z1899,Z7824,Z1899,Z1899⟩,(R u63 Z2827 63),(R (R Z4896 u60 60) u124 124)⟩⟩,⟨⟨⟨Z288,(R (R Z5380 u60 60) u124 124),Z288,Z288⟩,⟨Z1088,Z7185,Z1088,Z1088⟩,(R Z2157 u46 46),Z3353⟩,⟨⟨Z503,(R Z5758 u107 107),Z503,Z503⟩,⟨(R u28 Z1291 28),Z7464,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R Z2451 u127 127),Z3654⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6756,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u97 (R u65 Z1701 65) 97),Z7708,(R u97 (R u65 Z1701 65) 97),(R u97 (R u65 Z1701 65) 97)⟩,Z2651,Z3875⟩,⟨⟨Z941,Z6900,Z941,Z941⟩,(R (R Z1948 u46 46) u54 54),(R Z2875 u127 127),(R (R (R Z5027 u60 60) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5406 u60 60) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),Z7243,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2210,Z3427⟩,⟨⟨(R u28 Z552 28),(R (R (R Z5794 u60 60) u107 107) u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1388 u89 89) u92 92),Z7486,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,Z2489,Z3733⟩,⟨⟨(R u71 Z739 71),Z6813,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1773 36),Z7771,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2670,(R (R Z4363 u60 60) u124 124)⟩,⟨⟨Z976,Z6981,Z976,Z976⟩,(R u7 Z1986 7),(R u128 Z2913 128),(R (R Z5113 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5274,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1006,Z7038,Z1006,Z1006⟩,(R u36 Z2036 36),(R u121 Z2961 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z5540 u60 60) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1186,Z7287,Z1186,Z1186⟩,(R (R (R Z2293 u100 100) u107 107) u124 124),Z3524⟩,⟨⟨(R Z598 u92 92),(R (R Z5864 u60 60) u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7613,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2576,Z3786⟩,⟨⟨Z802,Z6862,Z802,Z802⟩,⟨(R u36 Z1835 36),Z7800,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R (R Z2741 u54 54) u61 61),Z4852⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z5336,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z1053,Z7127,Z1053,Z1053⟩,(R Z2082 u100 100),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z457,Z5714,Z457,Z457⟩,⟨(R Z1230 u96 96),Z7437,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R Z2347 u125 125),Z3594⟩,⟨⟨Z657,Z6589,Z657,Z657⟩,⟨(R Z1605 u127 127),Z7666,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2623,Z3830⟩,⟨⟨Z901,Z6887,Z901,Z901⟩,⟨Z1905,Z7829,Z1905,Z1905⟩,(R u63 Z2836 63),(R (R Z4919 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5390,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1102 u30 30) u54 54),Z7198,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R Z2162 u46 46),Z3373⟩,⟨⟨Z519,(R (R Z5766 u60 60) u124 124),Z519,Z519⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z7469,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,Z2459,Z3668⟩,⟨⟨(R u7 Z707 7),Z6762,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,Z7715,Z1712,Z1712⟩,Z2657,Z3879⟩,⟨⟨Z952,Z6912,Z952,Z952⟩,Z1954,Z2884,(R (R Z5049 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5425,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),Z7259,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2242,Z3446⟩,⟨⟨(R u28 Z563 28),(R (R (R Z5809 u60 60) u107 107) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z7508,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R u128 Z2500 128),Z3739⟩,⟨⟨(R u71 Z746 71),Z6832,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1819 36),Z7777,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u36 Z2678 36),(R (R Z4701 u60 60) u124 124)⟩,⟨⟨Z980,Z6987,Z980,Z980⟩,(R u7 Z1993 7),Z2923,(R (R Z5155 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5290 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1015,Z7074,Z1015,Z1015⟩,(R u36 Z2047 36),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z367 71),(R (R Z5549 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u32 Z1197 32),Z7292,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2310,Z3531⟩,⟨⟨Z615,Z6057,Z615,Z615⟩,⟨(R u63 (R u32 Z1557 32) 63),Z7630,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R Z2586 u54 54),Z3803⟩,⟨⟨(R Z809 u96 96),Z6867,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u36 Z1839 36),Z7809,(R u36 Z1839 36),(R u36 Z1839 36)⟩,Z2761,(R Z4868 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5370,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1072 u69 69) u81 81),Z7157,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,(R u57 Z2095 57),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩,⟨⟨Z482,Z5728,Z482,Z482⟩,⟨(R Z1234 u96 96),Z7443,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u63 Z2407 63),Z3615⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6713,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7684,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2638,Z3839⟩,⟨⟨(R (R Z911 u66 66) u81 81),Z6892,(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨(R Z1921 u69 69),Z7834,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2854,Z4948⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5395 u60 60) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,Z7215,Z1114,Z1114⟩,(R (R Z2183 u110 110) u122 122),Z3382⟩,⟨⟨(R (R (R Z543 u67 67) u73 73) u107 107),Z5774,(R (R (R Z543 u67 67) u73 73) u107 107),(R (R (R Z543 u67 67) u73 73) u107 107)⟩,⟨(R u28 Z1346 28),Z7477,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R Z2475 u46 46) u64 64),Z3707⟩,⟨⟨(R u7 Z716 7),Z6789,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1727 36),Z7726,(R u36 Z1727 36),(R u36 Z1727 36)⟩,Z2661,Z3883⟩,⟨⟨(R Z968 u67 67),Z6943,(R Z968 u67 67),(R Z968 u67 67)⟩,(R Z1972 u110 110),(R (R Z2899 u54 54) u64 64),Z5081⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5464 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z7263,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u36 Z2247 36),Z3454⟩,⟨⟨Z574,(R (R Z5826 u60 60) u124 124),Z574,Z574⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7551,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R u57 Z2512 57),Z3758⟩,⟨⟨Z754,Z6848,Z754,Z754⟩,⟨(R u36 Z1823 36),Z7781,(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2693,Z4736⟩,⟨⟨(R u28 Z984 28),Z7001,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u71 Z2007 71),(R u57 Z2935 57),(R (R Z5176 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5206 u60 60) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,Z7019,Z989,Z989⟩,(R u71 Z2018 71),(R u57 Z2941 57)⟩,⟨⟨(R u7 Z340 7),(R (R Z5486 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z7268,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u36 Z2257 36),Z3498⟩,⟨⟨Z583,(R (R Z5841 u60 60) u124 124),Z583,Z583⟩,⟨(R (R Z1469 u30 30) u61 61),Z7597,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 (R u97 Z2541 97) 121),Z3775⟩,⟨⟨Z780,Z6855,Z780,Z780⟩,⟨(R u36 Z1828 36),Z7790,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R Z2714 u124 124),(R (R Z4782 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z5310 u60 60) u124 124),Z141,Z141⟩,⟨(R Z1022 u92 92),Z7107,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2071,(R u57 Z3032 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z5570 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1212,Z7367,Z1212,Z1212⟩,(R Z2321 u61 61),Z3566⟩,⟨⟨Z641,Z6461,Z641,Z641⟩,⟨Z1590,Z7639,Z1590,Z1590⟩,(R (R Z2608 u118 118) u122 122),Z3823⟩,⟨⟨(R u1 Z830 1),Z6878,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1894 u33 33),Z7814,(R Z1894 u33 33),(R Z1894 u33 33)⟩,(R Z2771 u125 125),Z4886⟩⟩,⟨⟨⟨Z269,Z5377,Z269,Z269⟩,⟨Z1077,Z7169,Z1077,Z1077⟩,Z2138,Z3326⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R (R Z5748 u60 60) u124 124),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R u57 Z1248 57),Z7459,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2431,Z3649⟩,⟨⟨Z689,Z6744,Z689,Z689⟩,⟨(R u97 (R u65 Z1695 65) 97),Z7704,(R u97 (R u65 Z1695 65) 97),(R u97 (R u65 Z1695 65) 97)⟩,Z2646,Z3868⟩,⟨⟨Z926,Z6897,Z926,Z926⟩,⟨Z1937,Z7848,Z1937,Z1937⟩,Z2864,Z5015⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5401 u60 60) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z7237,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2196,Z3422⟩,⟨⟨Z548,(R (R Z5784 u60 60) u124 124),Z548,Z548⟩,⟨Z1385,Z7483,Z1385,Z1385⟩,(R u128 Z2486 128),Z3716⟩,⟨⟨(R u7 Z725 7),Z6807,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,Z7732,Z1755,Z1755⟩,Z2666,(R (R Z4305 u60 60) u124 124)⟩,⟨⟨Z973,Z6971,Z973,Z973⟩,Z1977,Z2910,Z5094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5268 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1000,Z7030,Z1000,Z1000⟩,(R u71 Z2023 71),(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z344 7),(R (R Z5504 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),Z7278,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2290 u100 100) u107 107),Z3505⟩,⟨⟨(R Z593 u92 92),(R (R Z5855 u60 60) u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1487,Z7604,Z1487,Z1487⟩,Z2560,Z3782⟩,⟨⟨Z795,Z6859,Z795,Z795⟩,⟨(R u36 Z1832 36),Z7796,(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z2731,(R (R Z4811 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z5325 u60 60) u124 124),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1046,Z7120,Z1046,Z1046⟩,(R Z2078 u100 100),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z452,(R (R Z5584 u60 60) u124 124),Z452,Z452⟩,⟨Z1224,Z7433,Z1224,Z1224⟩,(R (R Z2344 u110 110) u125 125),Z3589⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z6521,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R (R Z1602 u96 96) u127 127),Z7659,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2613,Z3827⟩,⟨⟨Z879,Z6884,Z879,Z879⟩,⟨Z1900,Z7825,Z1900,Z1900⟩,(R u63 Z2830 63),(R (R Z4899 u60 60) u124 124)⟩⟩,⟨⟨⟨Z289,(R Z5382 u107 107),Z289,Z289⟩,⟨(R (R Z1098 u30 30) u54 54),Z7191,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R Z2159 u46 46),Z3355⟩,⟨⟨Z514,(R (R (R Z5759 u60 60) u107 107) u124 124),Z514,Z514⟩,⟨(R u28 Z1302 28),Z7465,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R Z2452 u107 107) u127 127),Z3656⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6757,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u97 (R u65 Z1703 65) 97),Z7710,(R u97 (R u65 Z1703 65) 97),(R u97 (R u65 Z1703 65) 97)⟩,Z2652,Z3876⟩,⟨⟨Z942,Z6906,Z942,Z942⟩,(R (R Z1949 u46 46) u54 54),(R Z2876 u127 127),Z5038⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5410 u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),Z7244,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2212,Z3428⟩,⟨⟨(R u28 Z554 28),(R Z5798 u107 107),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1389 u89 89) u92 92),Z7488,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,(R u128 Z2497 128),Z3735⟩,⟨⟨(R u71 Z740 71),Z6814,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1791 u33 33),Z7772,(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u36 Z2672 36),(R (R Z4581 u60 60) u124 124)⟩,⟨⟨Z977,Z6983,Z977,Z977⟩,(R u7 Z1987 7),Z2914,Z5138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5275 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1008,Z7042,Z1008,Z1008⟩,(R u36 Z2041 36),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z364 71),Z5545,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u32 Z1191 32),Z7288,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R (R Z2294 u100 100) u124 124),Z3527⟩,⟨⟨Z599,(R (R Z5866 u60 60) u124 124),Z599,Z599⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z7625,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,(R Z2581 u54 54),Z3787⟩,⟨⟨(R Z805 u96 96),Z6864,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u36 Z1836 36),Z7801,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R (R Z2743 u54 54) u61 61),Z4856⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5338 u60 60) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1058,Z7145,Z1058,Z1058⟩,Z2083,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z459,(R (R Z5715 u60 60) u124 124),Z459,Z459⟩,⟨Z1231,Z7439,Z1231,Z1231⟩,Z2401,Z3595⟩,⟨⟨Z663,Z6641,Z663,Z663⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7668,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2632,Z3833⟩,⟨⟨Z903,Z6888,Z903,Z903⟩,⟨(R u97 Z1909 97),Z7830,(R u97 Z1909 97),(R u97 Z1909 97)⟩,(R u63 Z2840 63),(R (R Z4935 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5391,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1103,Z7199,Z1103,Z1103⟩,Z2164,Z3375⟩,⟨⟨Z525,Z5768,Z525,Z525⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z7470,(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,Z2461,Z3672⟩,⟨⟨(R u7 Z710 7),Z6785,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1723 36),Z7717,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2658,Z3880⟩,⟨⟨Z961,Z6938,Z961,Z961⟩,Z1957,Z2885,(R (R Z5052 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5429 u60 60) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),Z7260,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2243,Z3447⟩,⟨⟨(R u28 Z565 28),(R (R (R Z5812 u60 60) u107 107) u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7518,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R Z2502 u110 110),Z3741⟩,⟨⟨(R u71 Z748 71),Z6835,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1820 36),Z7778,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2679,(R (R Z4703 u60 60) u124 124)⟩,⟨⟨(R u28 Z981 28),Z6988,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u7 Z1995 7),(R u128 Z2924 128),(R Z5160 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5296 u60 60) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1017 u92 92),Z7075,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u36 Z2049 36),Z3018⟩,⟨⟨(R u71 Z368 71),(R Z5556 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1198,Z7304,Z1198,Z1198⟩,(R (R Z2316 u46 46) u61 61),Z3534⟩,⟨⟨Z620,Z6065,Z620,Z620⟩,⟨(R u63 (R u32 Z1560 32) 63),Z7634,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,Z2590,Z3805⟩,⟨⟨(R Z810 u96 96),Z6869,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u36 Z1841 36),Z7810,(R u36 Z1841 36),(R u36 Z1841 36)⟩,(R (R Z2766 u118 118) u125 125),(R Z4869 u107 107)⟩⟩,⟨⟨⟨Z247,(R (R Z5371 u60 60) u124 124),Z247,Z247⟩,⟨(R Z1073 u69 69),Z7164,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u121 Z2115 121),Z3317⟩,⟨⟨Z485,(R (R Z5730 u60 60) u124 124),Z485,Z485⟩,⟨(R u57 Z1239 57),Z7453,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u63 Z2413 63),Z3616⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6723,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7700,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2640,Z3840⟩,⟨⟨(R (R Z913 u66 66) u81 81),Z6893,(R (R Z913 u66 66) u81 81),(R (R Z913 u66 66) u81 81)⟩,⟨Z1924,Z7837,Z1924,Z1924⟩,Z2855,(R (R Z4950 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5397,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1123 u94 94),Z7221,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R Z2185 u110 110) u122 122),Z3384⟩,⟨⟨(R (R Z544 u67 67) u107 107),Z5775,(R (R Z544 u67 67) u107 107),(R (R Z544 u67 67) u107 107)⟩,⟨(R u28 Z1347 28),Z7479,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R Z2477 u46 46) u64 64),Z3708⟩,⟨⟨(R u7 Z719 7),Z6791,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,Z7727,Z1729,Z1729⟩,Z2662,Z3884⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z6944,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,(R Z1973 u118 118),(R (R Z2900 u54 54) u64 64),(R (R Z5086 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5465,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),Z7264,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2249,Z3455⟩,⟨⟨Z576,(R (R Z5830 u60 60) u124 124),Z576,Z576⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7561,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R u57 Z2516 57),Z3759⟩,⟨⟨Z758,Z6849,Z758,Z758⟩,⟨(R u36 Z1824 36),Z7783,(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2696,(R (R Z4749 u60 60) u124 124)⟩,⟨⟨(R u28 Z985 28),Z7005,(R u28 Z985 28),(R u28 Z985 28)⟩,(R u71 Z2010 71),(R u57 Z2936 57),(R (R Z5181 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5220 u60 60) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z990 28),Z7020,(R u28 Z990 28),(R u28 Z990 28)⟩,(R u71 Z2019 71),(R u57 Z2945 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z5492 u60 60) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),Z7271,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u36 Z2260 36),Z3500⟩,⟨⟨Z585,(R (R Z5845 u60 60) u124 124),Z585,Z585⟩,⟨(R (R Z1470 u30 30) u61 61),Z7599,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z2544 121),Z3776⟩,⟨⟨Z785,Z6856,Z785,Z785⟩,⟨(R u36 Z1829 36),Z7791,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R (R Z2717 u100 100) u124 124),(R (R Z4797 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z5318 u107 107),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1023,Z7111,Z1023,Z1023⟩,Z2072,(R u57 Z3034 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z5575 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1215,Z7392,Z1215,Z1215⟩,Z2334,Z3569⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z6465,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨Z1591,Z7652,Z1591,Z1591⟩,(R Z2610 u122 122),Z3824⟩,⟨⟨Z864,Z6879,Z864,Z864⟩,⟨Z1895,Z7817,Z1895,Z1895⟩,Z2825,(R (R Z4887 u60 60) u124 124)⟩⟩,⟨⟨⟨Z270,Z5378,Z270,Z270⟩,⟨Z1079,Z7176,Z1079,Z1079⟩,Z2145,Z3335⟩,⟨⟨(R Z492 u66 66),(R (R Z5750 u60 60) u124 124),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1288,Z7460,Z1288,Z1288⟩,(R (R Z2448 u107 107) u127 127),Z3651⟩,⟨⟨(R Z699 u94 94),Z6749,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u97 (R u65 Z1698 65) 97),Z7705,(R u97 (R u65 Z1698 65) 97),(R u97 (R u65 Z1698 65) 97)⟩,Z2647,Z3873⟩,⟨⟨Z938,Z6898,Z938,Z938⟩,⟨(R (R Z1945 u46 46) u54 54),Z7849,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R Z2872 u127 127),Z5017⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5403,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,Z7240,Z1129,Z1129⟩,Z2198,Z3424⟩,⟨⟨(R u28 Z549 28),(R (R Z5786 u60 60) u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1386,Z7484,Z1386,Z1386⟩,Z2487,Z3719⟩,⟨⟨(R u71 Z733 71),Z6810,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1764 u66 66) u100 100),Z7769,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,Z2667,(R (R Z4307 u60 60) u124 124)⟩,⟨⟨Z974,Z6975,Z974,Z974⟩,(R u7 Z1981 7),Z2911,Z5095⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z5271,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1002,Z7031,Z1002,Z1002⟩,Z2024,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z5506 u60 60) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z7285,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2291 u107 107) u124 124),Z3506⟩,⟨⟨(R Z595 u92 92),(R (R Z5858 u60 60) u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z7605,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,Z2563,Z3783⟩,⟨⟨Z797,Z6860,Z797,Z797⟩,⟨(R u36 Z1833 36),Z7798,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2735,(R (R Z4824 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z5330,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z1049,Z7121,Z1049,Z1049⟩,(R Z2079 u100 100),(R u63 Z3231 63)⟩,⟨⟨Z453,Z5711,Z453,Z453⟩,⟨Z1227,Z7435,Z1227,Z1227⟩,(R (R Z2345 u110 110) u125 125),Z3591⟩,⟨⟨Z652,Z6525,Z652,Z652⟩,⟨(R (R Z1603 u96 96) u127 127),Z7663,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2619,Z3828⟩,⟨⟨Z882,Z6885,Z882,Z882⟩,⟨(R u97 Z1902 97),Z7827,(R u97 Z1902 97),(R u97 Z1902 97)⟩,(R u63 Z2833 63),(R (R Z4901 u60 60) u124 124)⟩⟩,⟨⟨⟨Z293,(R Z5386 u107 107),Z293,Z293⟩,⟨(R (R Z1100 u30 30) u54 54),Z7195,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2160,Z3357⟩,⟨⟨Z515,Z5762,Z515,Z515⟩,⟨(R Z1313 u30 30),Z7466,(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R (R Z2453 u107 107) u127 127),Z3658⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6759,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u97 (R u65 Z1704 65) 97),Z7713,(R u97 (R u65 Z1704 65) 97),(R u97 (R u65 Z1704 65) 97)⟩,Z2655,Z3877⟩,⟨⟨Z948,Z6909,Z948,Z948⟩,(R (R Z1950 u46 46) u54 54),(R Z2877 u127 127),(R (R Z5040 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5413 u60 60) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),Z7247,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2213,Z3430⟩,⟨⟨(R u28 Z556 28),(R (R (R Z5800 u60 60) u107 107) u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1390 u89 89) u92 92),Z7490,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,Z2498,Z3737⟩,⟨⟨(R u71 Z742 71),Z6816,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u97 Z1803 97),Z7774,(R u97 Z1803 97),(R u97 Z1803 97)⟩,Z2673,(R (R Z4685 u60 60) u124 124)⟩,⟨⟨(R u28 Z978 28),Z6984,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u7 Z1990 7),(R u128 Z2921 128),(R (R Z5146 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5277 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1009,Z7071,Z1009,Z1009⟩,(R u36 Z2042 36),(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z365 71),Z5547,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 Z1193 32),Z7289,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2295,Z3528⟩,⟨⟨Z603,(R (R Z5869 u60 60) u124 124),Z603,Z603⟩,⟨Z1553,Z7627,Z1553,Z1553⟩,(R Z2582 u54 54),Z3789⟩,⟨⟨(R Z807 u96 96),Z6865,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u36 Z1837 36),Z7802,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4857 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5363,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1064,Z7148,Z1064,Z1064⟩,(R u57 Z2086 57),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z478,(R Z5717 u107 107),Z478,Z478⟩,⟨(R Z1232 u96 96),Z7440,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2402,Z3596⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6701,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7672,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2634,Z3835⟩,⟨⟨Z905,Z6889,Z905,Z905⟩,⟨Z1911,Z7831,Z1911,Z1911⟩,Z2848,Z4942⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5393,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1105,Z7200,Z1105,Z1105⟩,Z2166,Z3376⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z5770,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7471,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2463,Z3675⟩,⟨⟨(R u7 Z713 7),Z6786,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1724 36),Z7719,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2659,Z3881⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z6939,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,Z1963,Z2888,(R (R Z5054 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5458,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u7 Z1146 7),Z7261,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u36 Z2244 36),Z3451⟩,⟨⟨(R u28 Z566 28),(R (R (R Z5814 u60 60) u107 107) u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z7520,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2507,Z3754⟩,⟨⟨(R u71 Z749 71),Z6836,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1821 36),Z7779,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u36 Z2682 36),(R (R Z4723 u60 60) u124 124)⟩,⟨⟨Z982,Z6990,Z982,Z982⟩,(R u7 Z1996 7),(R Z2927 u118 118),(R (R (R Z5163 u60 60) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5301 u60 60) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1018 u92 92),Z7077,(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z2058,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5557 u60 60) u107 107) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u32 Z1200 32),Z7332,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R (R Z2318 u46 46) u61 61),Z3545⟩,⟨⟨Z628,Z6081,Z628,Z628⟩,⟨(R u63 (R u32 Z1562 32) 63),Z7635,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,Z2596,Z3806⟩,⟨⟨(R u1 Z814 1),Z6874,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1842 36),Z7811,(R u36 Z1842 36),(R u36 Z1842 36)⟩,(R (R Z2767 u118 118) u125 125),(R (R (R Z4874 u60 60) u107 107) u124 124)⟩⟩,⟨⟨⟨Z261,Z5374,Z261,Z261⟩,⟨(R (R Z1074 u69 69) u81 81),Z7166,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,(R u121 (R u97 Z2117 97) 121),Z3318⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R (R Z5736 u60 60) u124 124),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R u57 Z1242 57),Z7456,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u63 Z2420 63),Z3619⟩,⟨⟨Z679,Z6724,Z679,Z679⟩,⟨(R u97 (R u65 Z1689 65) 97),Z7701,(R u97 (R u65 Z1689 65) 97),(R u97 (R u65 Z1689 65) 97)⟩,Z2643,Z3854⟩,⟨⟨(R (R Z914 u66 66) u81 81),Z6894,(R (R Z914 u66 66) u81 81),(R (R Z914 u66 66) u81 81)⟩,⟨Z1925,Z7843,Z1925,Z1925⟩,Z2857,(R (R Z4964 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5398,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z7223,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R (R Z2187 u110 110) u122 122),Z3385⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u107 107),(R (R Z5777 u60 60) u124 124),(R (R (R Z545 u67 67) u73 73) u107 107),(R (R (R Z545 u67 67) u73 73) u107 107)⟩,⟨(R u28 Z1349 28),Z7480,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R Z2478 u46 46) u64 64),Z3710⟩,⟨⟨(R u7 Z720 7),Z6793,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u97 Z1743 97),Z7728,(R u97 Z1743 97),(R u97 Z1743 97)⟩,Z2663,Z3885⟩,⟨⟨Z970,Z6952,Z970,Z970⟩,(R (R Z1974 u110 110) u118 118),(R (R Z2902 u54 54) u64 64),Z5091⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5470,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),Z7265,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u36 Z2251 36),Z3456⟩,⟨⟨Z577,(R (R Z5833 u60 60) u124 124),Z577,Z577⟩,⟨(R (R u28 Z1418 28) u60 60),Z7569,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,(R u57 Z2518 57),Z3760⟩,⟨⟨(R u32 Z770 32),Z6851,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u36 Z1825 36),Z7787,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2699,Z4761⟩,⟨⟨Z986,Z7007,Z986,Z986⟩,(R u71 Z2012 71),(R u57 Z2937 57),(R (R Z5185 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5233 u60 60) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z997,Z7021,Z997,Z997⟩,(R u71 Z2021 71),(R u57 Z2946 57)⟩,⟨⟨(R u7 Z342 7),(R (R Z5497 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),Z7273,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2281,Z3501⟩,⟨⟨Z587,(R (R Z5848 u60 60) u124 124),Z587,Z587⟩,⟨(R (R Z1471 u30 30) u61 61),Z7601,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u121 (R u97 Z2547 97) 121),Z3778⟩,⟨⟨Z788,Z6857,Z788,Z788⟩,⟨(R u36 Z1830 36),Z7792,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R (R Z2718 u100 100) u124 124),Z4799⟩⟩,⟨⟨⟨Z162,Z5320,Z162,Z162⟩,⟨Z1032,Z7117,Z1032,Z1032⟩,Z2076,(R u121 Z3059 121)⟩,⟨⟨Z440,(R (R Z5579 u60 60) u124 124),Z440,Z440⟩,⟨Z1220,Z7420,Z1220,Z1220⟩,Z2336,Z3570⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z6497,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R Z1600 u96 96),Z7656,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R (R Z2611 u118 118) u122 122),Z3825⟩,⟨⟨Z875,Z6880,Z875,Z875⟩,⟨(R u97 Z1898 97),Z7823,(R u97 Z1898 97),(R u97 Z1898 97)⟩,Z2826,(R (R Z4892 u60 60) u124 124)⟩⟩,⟨⟨⟨Z287,Z5379,Z287,Z287⟩,⟨Z1082,Z7179,Z1082,Z1082⟩,Z2151,Z3351⟩,⟨⟨Z493,(R Z5757 u107 107),Z493,Z493⟩,⟨(R u28 Z1290 28),Z7463,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R (R Z2450 u107 107) u127 127),Z3653⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z6755,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u97 (R u65 Z1700 65) 97),Z7707,(R u97 (R u65 Z1700 65) 97),(R u97 (R u65 Z1700 65) 97)⟩,Z2649,Z3874⟩,⟨⟨Z940,Z6899,Z940,Z940⟩,⟨(R Z1947 u54 54),Z7851,(R Z1947 u54 54),(R Z1947 u54 54)⟩,(R Z2873 u127 127),(R (R Z5019 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5405,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),Z7241,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2207,Z3425⟩,⟨⟨Z551,(R Z5792 u107 107),Z551,Z551⟩,⟨Z1387,Z7485,Z1387,Z1387⟩,(R u128 Z2488 128),Z3722⟩,⟨⟨(R u71 Z736 71),Z6811,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1765,Z7770,Z1765,Z1765⟩,(R u36 Z2669 36),(R (R Z4361 u60 60) u124 124)⟩,⟨⟨(R u28 Z975 28),Z6978,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u7 Z1984 7),(R u128 Z2912 128),(R (R Z5100 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5273,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1003,Z7033,Z1003,Z1003⟩,Z2030,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z362 71),(R Z5533 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z7286,Z1182,Z1182⟩,(R (R (R Z2292 u100 100) u107 107) u124 124),Z3519⟩,⟨⟨(R Z597 u92 92),(R (R Z5860 u60 60) u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z7607,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,Z2570,Z3784⟩,⟨⟨Z799,Z6861,Z799,Z799⟩,⟨(R u36 Z1834 36),Z7799,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R (R Z2740 u54 54) u61 61),Z4849⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z5334,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z1051,Z7123,Z1051,Z1051⟩,(R Z2081 u100 100),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z456,Z5713,Z456,Z456⟩,⟨(R Z1229 u96 96),Z7436,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R (R Z2346 u110 110) u125 125),Z3593⟩,⟨⟨Z654,Z6529,Z654,Z654⟩,⟨(R (R Z1604 u96 96) u127 127),Z7665,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2620,Z3829⟩,⟨⟨Z884,Z6886,Z884,Z884⟩,⟨(R u97 Z1903 97),Z7828,(R u97 Z1903 97),(R u97 Z1903 97)⟩,(R u63 Z2834 63),Z4914⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R (R Z5388 u60 60) u107 107) u124 124),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1101 u30 30) u54 54),Z7197,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R Z2161 u46 46),Z3372⟩,⟨⟨Z518,Z5764,Z518,Z518⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z7467,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,Z2454,Z3663⟩,⟨⟨Z705,Z6760,Z705,Z705⟩,⟨(R u97 Z1706 97),Z7714,(R u97 Z1706 97),(R u97 Z1706 97)⟩,Z2656,Z3878⟩,⟨⟨Z950,Z6911,Z950,Z950⟩,Z1951,Z2878,(R (R Z5045 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5415 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),Z7258,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2214,Z3441⟩,⟨⟨(R u28 Z560 28),(R (R (R Z5805 u60 60) u107 107) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1391 u89 89) u92 92),Z7499,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,(R u128 Z2499 128),Z3738⟩,⟨⟨(R u71 Z745 71),Z6821,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),Z7775,(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,(R u36 Z2676 36),(R (R Z4687 u60 60) u124 124)⟩,⟨⟨(R u28 Z979 28),Z6985,(R u28 Z979 28),(R u28 Z979 28)⟩,(R u7 Z1992 7),(R u128 Z2922 128),Z5151⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z5283 u60 60) u107 107) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1012,Z7073,Z1012,Z1012⟩,Z2044,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z366 71),Z5548,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1195,Z7290,Z1195,Z1195⟩,Z2306,Z3530⟩,⟨⟨Z609,Z6041,Z609,Z609⟩,⟨(R u32 Z1554 32),Z7629,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R Z2585 u54 54),Z3801⟩,⟨⟨(R Z808 u96 96),Z6866,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u36 Z1838 36),Z7808,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R Z2745 u61 61),(R (R Z4866 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5366,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1070 u69 69) u81 81),Z7153,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,(R u57 Z2089 57),(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z479,(R (R (R Z5723 u60 60) u107 107) u124 124),Z479,Z479⟩,⟨(R Z1233 u96 96),Z7441,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u63 Z2404 63),Z3613⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6709,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 Z1614 32),Z7682,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2635,Z3837⟩,⟨⟨Z908,Z6890,Z908,Z908⟩,⟨(R u97 Z1914 97),Z7832,(R u97 Z1914 97),(R u97 Z1914 97)⟩,Z2852,Z4946⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5394,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1108,Z7201,Z1108,Z1108⟩,Z2177,Z3378⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u107 107),(R (R Z5772 u60 60) u124 124),(R (R (R Z541 u67 67) u73 73) u107 107),(R (R (R Z541 u67 67) u73 73) u107 107)⟩,⟨Z1341,Z7473,Z1341,Z1341⟩,Z2472,Z3677⟩,⟨⟨(R u7 Z714 7),Z6788,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1726 36),Z7723,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2660,Z3882⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z6941,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,(R (R Z1971 u110 110) u118 118),Z2897,(R (R Z5071 u60 60) u124 124)⟩⟩,⟨⟨⟨Z334,(R (R Z5462 u60 60) u124 124),Z334,Z334⟩,⟨(R u7 Z1148 7),Z7262,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2246,Z3452⟩,⟨⟨Z573,(R (R Z5821 u60 60) u124 124),Z573,Z573⟩,⟨(R u32 (R u28 Z1405 28) 32),Z7535,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R u57 Z2509 57),Z3756⟩,⟨⟨(R u71 Z751 71),Z6837,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1822 36),Z7780,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u36 Z2685 36),Z4733⟩,⟨⟨Z983,Z6991,Z983,Z983⟩,(R u7 Z1997 7),(R u57 Z2933 57),(R (R Z5170 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5305 u60 60) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1020 u92 92),Z7079,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z2059,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 Z370 71),Z5562,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1205,Z7349,Z1205,Z1205⟩,(R (R Z2319 u46 46) u61 61),Z3563⟩,⟨⟨Z629,Z6089,Z629,Z629⟩,⟨(R u63 (R u32 Z1563 32) 63),Z7636,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,Z2602,Z3808⟩,⟨⟨(R u1 Z817 1),Z6875,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z7812,Z1871,Z1871⟩,(R (R Z2769 u118 118) u125 125),Z4876⟩⟩,⟨⟨⟨Z267,Z5375,Z267,Z267⟩,⟨(R (R Z1075 u69 69) u81 81),Z7167,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,(R u121 (R u97 Z2126 97) 121),Z3319⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R (R Z5741 u60 60) u124 124),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R u57 Z1244 57),Z7457,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2423,Z3620⟩,⟨⟨Z680,Z6725,Z680,Z680⟩,⟨(R u97 (R u65 Z1692 65) 97),Z7702,(R u97 (R u65 Z1692 65) 97),(R u97 (R u65 Z1692 65) 97)⟩,Z2644,Z3861⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z6895,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z1928,Z7844,Z1928,Z1928⟩,Z2858,(R (R Z4977 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5399,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z7226,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R (R Z2188 u110 110) u122 122),Z3386⟩,⟨⟨Z546,(R (R Z5781 u60 60) u124 124),Z546,Z546⟩,⟨Z1358,Z7481,Z1358,Z1358⟩,(R (R Z2480 u46 46) u64 64),Z3712⟩,⟨⟨(R u7 Z722 7),Z6795,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u97 Z1744 97),Z7729,(R u97 Z1744 97),(R u97 Z1744 97)⟩,Z2664,Z3886⟩,⟨⟨Z971,Z6955,Z971,Z971⟩,(R (R Z1975 u110 110) u118 118),(R (R Z2904 u54 54) u64 64),Z5092⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5471 u60 60) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),Z7266,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u36 Z2253 36),Z3458⟩,⟨⟨Z579,(R (R Z5835 u60 60) u124 124),Z579,Z579⟩,⟨Z1447,Z7584,Z1447,Z1447⟩,(R u121 Z2535 121),Z3762⟩,⟨⟨(R u32 Z774 32),Z6852,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u36 Z1826 36),Z7788,(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2705,(R (R Z4766 u60 60) u124 124)⟩,⟨⟨(R u28 Z987 28),Z7017,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u71 Z2013 71),(R u57 Z2939 57),(R (R Z5188 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29647 ok29647)
