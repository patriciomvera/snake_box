import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s37696 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 855777391849898026) (lf 57349)) (node (lf 123708011454609) (lf 8633941012189639344172) (lf 123708011454609) (lf 123708011454609)) (node (lf 14430052547) (lf 963875881829974080) (lf 14430052547) (lf 14430052547)) (node (lf 131407411962059) (lf 134700241125398) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 106507) (lf 1053942375476805643) (lf 106507) (lf 106507)) (node (lf 58827831877675) (lf 9150449850652492824628) (lf 58827831877675) (lf 58827831877675)) (node (lf 1513254010252492816) (lf 1053952272424058952) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147479) (lf 1103486373450989606) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 1117015862219309152) (lf 14161191059) (lf 14161191059)) (node (lf 169328347856932) (lf 7896107283534492270646) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332287234073) (lf 8634112174264247173210) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326217) (lf 134704670638160) (lf 3326217) (lf 3326217))) (node (node (lf 119307280507017) (lf 8633977029991542095896) (lf 119307280507017) (lf 119307280507017)) (node (lf 1414164371814629402) (lf 109959619084346) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843297) (lf 1130514566271811592) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 7231979437793722482700) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597573) (lf 3416479) (lf 1071961177267748926) (lf 1597573)) (node (lf 15235113123) (lf 1116987273641623596) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 9150611986836148224064) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584176538181550126) (lf 1130496975293464602) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11611021453) (lf 8456192011) (lf 11611021453) (lf 11611021453)) (node (lf 26941055131685) (lf 1116991671688134708) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973385299) (lf 1117012562409111636) (lf 5973385299) (lf 5973385299)) (node (lf 8121147481) (lf 1130507971483648042) (lf 8121147481) (lf 8121147481))) (node (node (lf 12147925139) (lf 7084324427007554584600) (lf 12147925139) (lf 12147925139)) (node (lf 34638307581975) (lf 8486466144289054965814) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903761928345) (lf 1035951068054077536) (lf 136903761928345) (lf 136903761928345)) (node (lf 3277077) (lf 828744803935240200) (lf 3277077) (lf 3277077))) (node (node (lf 7969822190145161560200) (lf 1080981568514342936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 69823216705591) (lf 1053962166686400570) (lf 69823216705591) (lf 69823216705591)) (node (lf 140752589668512) (lf 1103473177566429196) (lf 140752589668512) (lf 140752589668512)) (node (lf 3547567) (lf 7969714098252183502870) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 1116976278524854283) (lf 8191327250706466537534) (lf 2483200005)) (node (lf 15369412773) (lf 1080989266438029356) (lf 15369412773) (lf 15369412773)) (node (lf 58829979607107) (lf 1035937872303784008) (lf 58829979607107) (lf 58829979607107)) (node (lf 1974510) (lf 134700912214048) (lf 1974510) (lf 1974510))) (node (node (lf 1187979) (lf 1026930672914726919) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 1080989266974900276) (lf 3154468903) (lf 3154468903)) (node (lf 12618104419557713788950) (lf 131957099675732) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 140754267570364) (lf 134704670638128) (lf 140754267570364) (lf 140754267570364))) (node (node (lf 84023517546408279781031942) (lf 7084369463003828371480) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 8486529194683838267446) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 1080992568865276006) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 7969849198544423469064) (lf 3178785) (lf 3178785))) (node (node (lf 12684796045) (lf 1035911485635477528) (lf 12684796045) (lf 12684796045)) (node (lf 141300197744801) (lf 131956831207482) (lf 141300197744801) (lf 141300197744801)) (node (lf 8634112179769926238370) (lf 1103464382010146836) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342673) (lf 882806692369694746) (lf 3342673) (lf 3342673)))) (node (node (node (lf 319495) (lf 1026919677798285319) (lf 319495) (lf 319495)) (node (lf 15503646887) (lf 8633895980591412068404) (lf 15503646887) (lf 15503646887)) (node (lf 13557596300) (lf 981894678385999944) (lf 13557596300) (lf 13557596300)) (node (lf 2023651) (lf 134701180649508) (lf 2023651) (lf 2023651))) (node (node (lf 5436088337) (lf 136347495596043) (lf 5436088337) (lf 5436088337)) (node (lf 1369121227842879504) (lf 1026920777309962294) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 48934106603593) (lf 1080989269256601686) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227907) (lf 138004682702958) (lf 3227907) (lf 3227907))) (node (node (lf 48929945346057) (lf 131951596355608) (lf 48929945346057) (lf 48929945346057)) (node (lf 16711622839) (lf 105558753935418) (lf 16711622839) (lf 16711622839)) (node (lf 69825364451415) (lf 1103469878763061256) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260715) (lf 7010429357724455305228) (lf 3260715) (lf 3260715))) (node (node (lf 1318945) (lf 8412535047308448284716) (lf 1318945) (lf 1318945)) (node (lf 1859779) (lf 9150485886046581620800) (lf 1859779) (lf 1859779)) (node (lf 15504007335) (lf 1103489670777962516) (lf 15504007335) (lf 15504007335)) (node (lf 3514795) (lf 7010528450110397169700) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155655) (lf 3391859) (lf 7231979454286396899370) (lf 155655)) (node (lf 2885984291) (lf 900814489111822380) (lf 2885984291) (lf 2885984291)) (node (lf 15503909065) (lf 1080983770221985856) (lf 15503909065) (lf 15503909065)) (node (lf 1126030764498763978) (lf 1130507970141470742) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 1155211) (lf 105557411708939) (lf 1155211) (lf 1155211)) (node (lf 90068884532267570048622602) (lf 8265042163909842763828) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 981902372551442516) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 1130514568285077542) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 1117018059967332363) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740197) (lf 9150485880549023481910) (lf 101716973740197) (lf 101716973740197)) (node (lf 103972048106303450790821912) (lf 1080992568059969626) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3260685) (lf 138004682096720) (lf 3260685) (lf 3260685))) (node (node (lf 101715094446217) (lf 963853888913047576) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559213) (lf 125351037141050) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018337) (lf 1130522262853320712) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522871) (lf 6272631656766815633428) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3441023) (lf 111063023091786) (lf 1335443)) (node (lf 29140078338053) (lf 9150548925446248644652) (lf 29140078338053) (lf 29140078338053)) (node (lf 5973352521) (lf 9150620994035402981440) (lf 5973352521) (lf 5973352521)) (node (lf 132507192090799) (lf 1130507970409906202) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 139275) (lf 105562445086784) (lf 139275) (lf 139275)) (node (lf 1351104630041640972) (lf 8486466143189543338036) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5973385285) (lf 1053965465221333076) (lf 5973385285) (lf 5973385285)) (node (lf 1153058410315284696) (lf 1130522265135022122) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12147925125) (lf 8043555118842196099096) (lf 12147925125) (lf 12147925125)) (node (lf 11437512780695877238806) (lf 8265123229802647207990) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1117012018962432152) (lf 1117024664016584800) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3227927) (lf 693629114774667272) (lf 3227927) (lf 3227927))) (node (node (lf 10404368998033136959498) (lf 1080983767537631256) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105565935550638) (lf 1026943867054456890) (lf 105565935550638) (lf 105565935550638)) (node (lf 7181475939) (lf 134699570036748) (lf 7181475939) (lf 7181475939)) (node (lf 3260741) (lf 828753600967917590) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10000343173) (lf 94561892663307) (lf 999906875724660804) (lf 10000343173)) (node (lf 1368103) (lf 1035922480751755308) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 109959619182664) (lf 14698537163) (lf 14698537163)) (node (lf 974931) (lf 1130507970812559392) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 1117002666804314119) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 1035926878798266420) (lf 7449468967) (lf 7449468967)) (node (lf 135804653084887) (lf 16107159636) (lf 135804653084887) (lf 135804653084887)) (node (lf 1720444884563509310) (lf 134706147213360) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 118209782145171) (lf 8412535036313332006936) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 1026920779055136822) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868826) (lf 1117019159881777254) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326241) (lf 8191237149027105013768) (lf 3326241) (lf 3326241))) (node (node (lf 103364428988556) (lf 1117024659184746520) (lf 103364428988556) (lf 103364428988556)) (node (lf 9445602264933595545760) (lf 1117021358502264890) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1603336999258325028) (lf 1130491477332590612) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408215) (lf 882790194729222170) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740205138888510980100) (lf 1116991671687872523) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416508069) (lf 900818886352912436) (lf 12416508069) (lf 12416508069)) (node (lf 6376005711) (lf 1080987069293789256) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 1130507971080994852) (lf 2056403) (lf 2056403))) (node (node (lf 10805715081) (lf 1035945568885194759) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 1116992771199549494) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 1035945570495938646) (lf 66526963769431) (lf 66526963769431)) (node (lf 3318163) (lf 1130522266477199422) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233353) (lf 864774696976515096) (lf 48930482233353) (lf 48930482233353)) (node (lf 136902151184565) (lf 1026926274868150330) (lf 136902151184565) (lf 136902151184565)) (node (lf 105785658228184424664121374) (lf 1103473177297993736) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457325) (lf 7969660049559096819724) (lf 3457325) (lf 3457325))) (node (node (lf 10625612834976808763408) (lf 819749698637578284) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 46734143692867) (lf 1008911876090396736) (lf 46734143692867) (lf 46734143692867)) (node (lf 1108016365720846502) (lf 1103500665894404116) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211625) (lf 7231979450987862016036) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 286731) (lf 3375481) (lf 118759604551728) (lf 286731)) (node (lf 11208532131) (lf 1080973873275011116) (lf 11208532131) (lf 11208532131)) (node (lf 117661570236610) (lf 8486511185782886891584) (lf 117661570236610) (lf 117661570236610)) (node (lf 1957999) (lf 137998776270870) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 123154631229498) (lf 1155085) (lf 1155085)) (node (lf 129204227498147) (lf 900818889976905780) (lf 129204227498147) (lf 129204227498147)) (node (lf 5839151171) (lf 131955757334612) (lf 5839151171) (lf 5839151171)) (node (lf 16712130791) (lf 1130522264866586662) (lf 16712130791) (lf 16712130791))) (node (node (lf 29138736029715) (lf 131957099675655) (lf 29138736029715) (lf 29138736029715)) (node (lf 103916265447573) (lf 1008906378532257846) (lf 103916265447573) (lf 103916265447573)) (node (lf 136904298930391) (lf 131956026097754) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211535) (lf 1130534363252768862) (lf 3211535) (lf 3211535))) (node (node (lf 119307817394313) (lf 1053925882802634776) (lf 119307817394313) (lf 119307817394313)) (node (lf 1548461) (lf 136347495596090) (lf 1548461) (lf 1548461)) (node (lf 6510223393) (lf 1130534357481406472) (lf 6510223393) (lf 6510223393)) (node (lf 3473723) (lf 855785094202769428) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1089541) (lf 774702701744422923) (lf 130854232637520) (lf 1089541)) (node (lf 11611185315) (lf 1080983768879808556) (lf 11611185315) (lf 11611185315)) (node (lf 14564270277) (lf 1053947874377547840) (lf 14564270277) (lf 14564270277)) (node (lf 131407411994799) (lf 1130522264061280282) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 253963) (lf 1053947873035026439) (lf 253963) (lf 253963)) (node (lf 103365704237196) (lf 1080983769416679476) (lf 103365704237196) (lf 103365704237196)) (node (lf 12544182333624451366932) (lf 1035953265466703956) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1153058410180837560) (lf 16443179056) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 30238650343447) (lf 9150359763266782461976) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 9150566945342316298294) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376087627) (lf 1080990369707769956) (lf 6376087627) (lf 6376087627)) (node (lf 3408153) (lf 828753600028393480) (lf 3408153) (lf 3408153))) (node (node (lf 119857170497674) (lf 1080987066072563736) (lf 119857170497674) (lf 119857170497674)) (node (lf 12819284142) (lf 1117015860944044090) (lf 12819284142) (lf 12819284142)) (node (lf 15772459235) (lf 1103486371706159116) (lf 15772459235) (lf 15772459235)) (node (lf 3244363) (lf 101165136478230) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074117765) (lf 131952938418183) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 131952939089964) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772377291) (lf 8486466154184659615816) (lf 15772377291) (lf 15772377291)) (node (lf 679987) (lf 137999447359520) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 119856096297044) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 131953475960884) (lf 16040452267) (lf 16040452267)) (node (lf 14967038163) (lf 1080983771698380886) (lf 14967038163) (lf 14967038163)) (node (lf 17249018049) (lf 134703329247300) (lf 17249018049) (lf 17249018049))) (node (node (lf 117659959230615) (lf 819738703521300504) (lf 117659959230615) (lf 117659959230615)) (node (lf 106115288719541) (lf 1035927978309894198) (lf 106115288719541) (lf 106115288719541)) (node (lf 745557) (lf 136355549003896) (lf 745557) (lf 745557)) (node (lf 3211559) (lf 5534689831825006821388) (lf 3211559) (lf 3211559))) (node (node (lf 4228128799) (lf 1080962878158569516) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 136347898544186) (lf 1597507) (lf 1597507)) (node (lf 1099004218327990436) (lf 1130494775867523092) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342681) (lf 972878685319921696) (lf 3342681) (lf 3342681)))) (node (node (node (lf 10268778629) (lf 864791188308672523) (lf 10268778629) (lf 10268778629)) (node (lf 101166211170440) (lf 131953475403828) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449862223) (lf 8634103157169387765832) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 1103500666968145956) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 119856096591962) (lf 1812111379) (lf 1812111379)) (node (lf 3959840787) (lf 8043645207327418089526) (lf 3959840787) (lf 3959840787)) (node (lf 66526426882073) (lf 131955757662294) (lf 66526426882073) (lf 66526426882073)) (node (lf 3514795) (lf 1130514570298343492) (lf 3514795) (lf 3514795))) (node (node (lf 88520954929301) (lf 1080969473886257176) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953526425) (lf 1116998268757737530) (lf 12953526425) (lf 12953526425)) (node (lf 123710025195727) (lf 134699301601288) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260721) (lf 6272568601973985820684) (lf 3260721) (lf 3260721))) (node (node (lf 10805780625) (lf 1008900880973905964) (lf 10805780625) (lf 10805780625)) (node (lf 125907571876035) (lf 131954280923200) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121000009) (lf 1130534358286712852) (lf 8121000009) (lf 8121000009)) (node (lf 3391851) (lf 855785095410728998) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 882809992917844030) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 981879282807242796) (lf 11476983971) (lf 11476983971)) (node (lf 126458200178882) (lf 1008911878103760960) (lf 126458200178882) (lf 126458200178882)) (node (lf 69826438291535) (lf 1130534358420930582) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1206988890464952330) (lf 128652189450298) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 1053937981860438154) (lf 1026919677798547508) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14430134419) (lf 1026940568519524436) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 1130534359494672422) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836929063844724740) (lf 128652189614186) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002839869819446395028) (lf 131953609834550) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762043033) (lf 9150612004428334268512) (lf 136903762043033) (lf 136903762043033)) (node (lf 3326223) (lf 630578717843881992) (lf 3326223) (lf 3326223))) (node (node (lf 7969714099905612644488) (lf 8043744270026546003992) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356211743) (lf 1035945568885194810) (lf 35738356211743) (lf 35738356211743)) (node (lf 141302345441441) (lf 1130485979237498892) (lf 141302345441441) (lf 141302345441441)) (node (lf 3375425) (lf 855765298430066708) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 1026904284635267079) (lf 7969876249829001691198) (lf 4630585349)) (node (lf 12148121765) (lf 1080987067414741036) (lf 12148121765) (lf 12148121765)) (node (lf 118760746287240) (lf 963880277192114248) (lf 118760746287240) (lf 118760746287240)) (node (lf 1080995317645164718) (lf 1130493677161185312) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 385055) (lf 109956800512007) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 8634085131775761973300) (lf 3288719403) (lf 3288719403)) (node (lf 52232775720983) (lf 125352782102612) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056381) (lf 134703328297008) (lf 2056381) (lf 2056381))) (node (node (lf 84022336846697872777953286) (lf 8412526029114077249560) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802102669479) (lf 8634085132875273601078) (lf 135802102669479) (lf 135802102669479)) (node (lf 6107521051) (lf 1053967665586847844) (lf 6107521051) (lf 6107521051)) (node (lf 3195163) (lf 101164197216264) (lf 3195163) (lf 3195163))) (node (node (lf 10403094669) (lf 9150611964845915668504) (lf 10403094669) (lf 10403094669)) (node (lf 175926223028256) (lf 131956696973370) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 134699570298892) (lf 15504007363) (lf 15504007363)) (node (lf 3211601) (lf 7969849206241004863510) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221798021) (lf 819754091852234763) (lf 13221798021) (lf 13221798021)) (node (lf 12282290339) (lf 7379517383576880857140) (lf 12282290339) (lf 12282290339)) (node (lf 13624713357) (lf 963880279876485192) (lf 13624713357) (lf 13624713357)) (node (lf 2007267) (lf 1103473179177041956) (lf 2007267) (lf 2007267))) (node (node (lf 2214731785) (lf 125351037140999) (lf 2214731785) (lf 2214731785)) (node (lf 1071961176664260774) (lf 100061195747382) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16577650839) (lf 8634085150467459645526) (lf 16577650839) (lf 16577650839)) (node (lf 1157561459784024256) (lf 134704671424600) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 13745439023113) (lf 981868287690752024) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526455) (lf 1117024661198012470) (lf 12953526455) (lf 12953526455)) (node (lf 53332690034775) (lf 1130484879457419272) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326247) (lf 6124985642184786214924) (lf 3326247) (lf 3326247))) (node (node (lf 6375596059) (lf 7084369473998944649260) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 8265042170506912530496) (lf 14161584323) (lf 14161584323)) (node (lf 6913024039) (lf 134702523645972) (lf 6913024039) (lf 6913024039)) (node (lf 3277151) (lf 7969849211738563002400) (lf 3277151) (lf 3277151)))) (node (node (node (lf 110511187435657) (lf 1008906378532012043) (lf 110511187435657) (lf 110511187435657)) (node (lf 12349390984) (lf 8265006135112823734324) (lf 12349390984) (lf 12349390984)) (node (lf 1827023) (lf 8634112164368642523208) (lf 1827023) (lf 1827023)) (node (lf 2007221) (lf 134701314867238) (lf 2007221) (lf 2007221))) (node (node (lf 5570224147) (lf 1035951066443415563) (lf 5570224147) (lf 5570224147)) (node (lf 12282388643) (lf 8633941017687197483062) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 1080987070501748826) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 1103500669518282826) (lf 3211529) (lf 3211529))) (node (node (lf 88520954929289) (lf 7896107267041817853976) (lf 88520954929289) (lf 88520954929289)) (node (lf 9150449853405433594008) (lf 1008916274136809530) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 123160269373654) (lf 1103486371437723656) (lf 123160269373654) (lf 123160269373654)) (node (lf 3391797) (lf 7010528436916257636364) (lf 3391797) (lf 3391797))) (node (node (lf 15100813457) (lf 864785692092792876) (lf 15100813457) (lf 15100813457)) (node (lf 125907571875973) (lf 8265105220901695832128) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030076604459) (lf 1130493676490096662) (lf 61030076604459) (lf 61030076604459)) (node (lf 3162479) (lf 972878685722574886) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 90117) (lf 3342703) (lf 855785095679164458) (lf 90117)) (node (lf 1008911880453030032) (lf 1080969475228434476) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15503794371) (lf 8265123235300205346880) (lf 15503794371) (lf 15503794371)) (node (lf 131407411962027) (lf 137998776008726) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 221195) (lf 131953609588747) (lf 221195) (lf 221195)) (node (lf 58827831894059) (lf 864790092957876276) (lf 58827831894059) (lf 58827831894059)) (node (lf 1513262256791076880) (lf 1117024662405972040) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8121147447) (lf 1130507971215212582) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 123154631475296) (lf 10403111059) (lf 10403111059)) (node (lf 169328347856916) (lf 8043681236124437119030) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526963769369) (lf 1080990369036681306) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178765) (lf 138003205521488) (lf 3178765) (lf 3178765))) (node (node (lf 119309428007063) (lf 1080973871932833816) (lf 119309428007063) (lf 119309428007063)) (node (lf 1414164371814563866) (lf 117653516222522) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510338137) (lf 134699301863432) (lf 6510338137) (lf 6510338137)) (node (lf 3359031) (lf 828744804740546580) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3359103) (lf 909834889216999492) (lf 1204363)) (node (lf 8338730055520019054755) (lf 94566456393772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 1026926276613275712) (lf 5973286981) (lf 5973286981)) (node (lf 110621361574202983892762670) (lf 134700509560858) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 11610988677) (lf 9329164346) (lf 11610988677) (lf 11610988677)) (node (lf 26941055131661) (lf 98964502904884) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972369429) (lf 119855223881812) (lf 48933972369429) (lf 48933972369429)) (node (lf 206716307161176) (lf 1130514568553513002) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10268876933) (lf 7379472332187444281368) (lf 10268876933) (lf 10268876933)) (node (lf 11437260579116744491030) (lf 1080981570527608886) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1117015867454570696) (lf 1080992568462622816) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3326229) (lf 7969669054559328321544) (lf 3326229) (lf 3326229))) (node (node (lf 1269787) (lf 9150548914451132366872) (lf 1269787) (lf 1269787)) (node (lf 69823216705567) (lf 131956025802810) (lf 69823216705567) (lf 69823216705567)) (node (lf 140752589619360) (lf 1130494775330652172) (lf 140752589619360) (lf 140752589619360)) (node (lf 3178821) (lf 6272631657866327261206) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 83572212875288) (lf 8781623061066245931070) (lf 4630683653)) (node (lf 15369281669) (lf 9150611975841031946284) (lf 15369281669) (lf 15369281669)) (node (lf 12175256455500754599946) (lf 1053952271081701448) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17181843694) (lf 137999447097376) (lf 17181843694) (lf 17181843694))) (node (node (lf 1433745) (lf 1026930672914726923) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 9150611980239078457396) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856315822102) (lf 1117021358502264916) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 69826438225983) (lf 138003205521456) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 100615582834835) (lf 7379517368183718068248) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322647) (lf 8634103147273783115830) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245001371) (lf 1053968765098475622) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 7453367386077380771848) (lf 3211553) (lf 3211553))) (node (node (lf 87971266199692) (lf 1080992563630784536) (lf 87971266199692) (lf 87971266199692)) (node (lf 141300197695649) (lf 1117019159478976570) (lf 141300197695649) (lf 141300197695649)) (node (lf 1876069) (lf 1130485979774369812) (lf 1876069) (lf 1876069)) (node (lf 3391829) (lf 101165405175834) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 1026919677798285323) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 1080963978207084596) (lf 127005875298467) (lf 127005875298467)) (node (lf 1605772) (lf 8412724213885960978504) (lf 1605772) (lf 1605772)) (node (lf 2023635) (lf 137999715532836) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 136348770959444) (lf 5436219409) (lf 5436219409)) (node (lf 1369129474381430800) (lf 1035927976698921014) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 66526426882133) (lf 1026938371241181270) (lf 66526426882133) (lf 66526426882133)) (node (lf 3252619) (lf 1130514569895690302) (lf 3252619) (lf 3252619))) (node (node (lf 18143619751945) (lf 1116976278525132824) (lf 18143619751945) (lf 18143619751945)) (node (lf 136901614297241) (lf 963875879145439290) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825364418639) (lf 1130491476527284232) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309867) (lf 7231790286609372577804) (lf 3309867) (lf 3309867))) (node (node (lf 35736342749209) (lf 8633895976193365557292) (lf 35736342749209) (lf 35736342749209)) (node (lf 14161633475) (lf 900825487046672448) (lf 14161633475) (lf 14161633475)) (node (lf 16577847527) (lf 1130514567077117972) (lf 16577847527) (lf 16577847527)) (node (lf 3391845) (lf 855774093315014692) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286727) (lf 3424627) (lf 855777393057972266) (lf 286727)) (node (lf 2886000675) (lf 7896107278036934131756) (lf 2886000675) (lf 2886000675)) (node (lf 15503843523) (lf 9150566950839874437184) (lf 15503843523) (lf 15503843523)) (node (lf 1126030764498763946) (lf 1103489670912180246) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 1269899) (lf 105562444922938) (lf 1269899) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 8412616116499787612212) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 1008923970718318676) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 134701315129382) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 125352782102539) (lf 14161240211) (lf 14161240211)) (node (lf 101716973740181) (lf 900819989488533558) (lf 101716973740181) (lf 101716973740181)) (node (lf 103972048137830297584074776) (lf 9150639022727563657306) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3293453) (lf 1103503968992739416) (lf 3293453) (lf 3293453))) (node (node (lf 119307280490633) (lf 1008889885857841176) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581245) (lf 126450682986554) (lf 1581245) (lf 1581245)) (node (lf 53332689952801) (lf 1103503963624030216) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 738671705970737172) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3473791) (lf 972888582535184458) (lf 1597587)) (node (lf 55528894341157) (lf 8265123224305089069100) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852041) (lf 1035933475868033088) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192058063) (lf 1130511268944838682) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 139271) (lf 1008911876090232839) (lf 139271) (lf 139271)) (node (lf 95119232770189) (lf 1080981570393391156) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973385237) (lf 131956428505172) (lf 5973385237) (lf 5973385237)) (node (lf 1153058410315284664) (lf 1130525563669954602) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 810731505810817156) (lf 8264916047727113371672) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512784544503480342) (lf 8412697182392592056374) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1117015867454455960) (lf 131956428750944) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3277079) (lf 7969714090555602108424) (lf 3277079) (lf 3277079))) (node (node (lf 10404369013426501148682) (lf 981868290106933272) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12886466742) (lf 1035951066443415610) (lf 12886466742) (lf 12886466742)) (node (lf 6778806307) (lf 137998104920076) (lf 6778806307) (lf 6778806307)) (node (lf 3342661) (lf 765694403246637078) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074084997) (lf 94563637493771) (lf 8191327254005001420868) (lf 11074084997)) (node (lf 56628540137507) (lf 1080992564972961836) (lf 56628540137507) (lf 56628540137507)) (node (lf 15772278987) (lf 8043744296414825070664) (lf 15772278987) (lf 15772278987)) (node (lf 974899) (lf 1103489671583268896) (lf 974899) (lf 974899))) (node (node (lf 1695919) (lf 1117002666804314123) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 1080992565509832756) (lf 7449600047) (lf 7449600047)) (node (lf 122610110881943) (lf 136347898544212) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884026638398) (lf 138004682096688) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 100065759912082) (lf 8633895965198249279512) (lf 100065759912082) (lf 100065759912082)) (node (lf 9076626847213796245654) (lf 8634112154473037873206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331803290) (lf 1117024664687673450) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195173) (lf 909801896888844296) (lf 3195173) (lf 3195173))) (node (node (lf 103364831641740) (lf 131951596912664) (lf 103364831641740) (lf 103364831641740)) (node (lf 1153027620231151776) (lf 128651317035066) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 125909316706469) (lf 1103472078591655956) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424599) (lf 828753601639006240) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205143286557491204) (lf 98964502642699) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11208532105) (lf 98961684119604) (lf 11208532105) (lf 11208532105)) (node (lf 7449747535) (lf 9150593976835685220424) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 1103489671851704356) (lf 2056371) (lf 2056371))) (node (node (lf 87970662154376) (lf 131955757334535) (lf 87970662154376) (lf 87970662154376)) (node (lf 3959857203) (lf 7379562420672666271798) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348761) (lf 1080992567791534166) (lf 53332287348761) (lf 53332287348761)) (node (lf 3350935) (lf 1130525565012131902) (lf 3350935) (lf 3350935))) (node (node (lf 10330573015638421454868) (lf 7896071238244798824472) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12416622745) (lf 1035933474257109050) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424395685918) (lf 1130494775062216712) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178801) (lf 8191020978444014092300) (lf 3178801) (lf 3178801))) (node (node (lf 10625756950164884619280) (lf 864785690750566444) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 11953868501719538221060) (lf 1026926274868314176) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121016421) (lf 1103503964429336596) (lf 8121016421) (lf 8121016421)) (node (lf 3228009) (lf 7969849213937586257956) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 286739) (lf 3408249) (lf 972881979022753840) (lf 286739)) (node (lf 11476967587) (lf 9150485875051465343020) (lf 11476967587) (lf 11476967587)) (node (lf 126457663258818) (lf 8634085138372831739968) (lf 126457663258818) (lf 126457663258818)) (node (lf 69826438324327) (lf 1103500666028621846) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9887652990688889487364) (lf 125351036928007) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 129204361715875) (lf 963869282075836468) (lf 129204361715875) (lf 129204361715875)) (node (lf 6107586627) (lf 1117010363385823316) (lf 6107586627) (lf 6107586627)) (node (lf 16712130775) (lf 1103503965637296166) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801122323) (lf 131957099675659) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973625493) (lf 1026920777310175286) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509721) (lf 8486529217773582450784) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244303) (lf 5460866824533992112136) (lf 3244303) (lf 3244303))) (node (node (lf 119309428072601) (lf 131951596568600) (lf 119309428072601) (lf 119309428072601)) (node (lf 1564735) (lf 8456405050) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 1103463281961631756) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522875) (lf 101165002522644) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 864774695634010119) (lf 999917876880851032) (lf 872488965)) (node (lf 12148056227) (lf 9150566939844758159404) (lf 12148056227) (lf 12148056227)) (node (lf 13490495625) (lf 1117024661869101120) (lf 13490495625) (lf 13490495625)) (node (lf 1080995317913796814) (lf 1130525562596212762) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 385035) (lf 1053947873035026443) (lf 385035) (lf 385035)) (node (lf 846771849111306380) (lf 981883683269722164) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1761367) (lf 1053967664244621396) (lf 1761367) (lf 1761367)) (node (lf 2056427) (lf 16845832240) (lf 2056427) (lf 2056427))) (node (node (lf 47832447000599) (lf 774702707247513624) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 981884782781349942) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376087579) (lf 9150621013826612281444) (lf 6376087579) (lf 6376087579)) (node (lf 3490073) (lf 765686706665242632) (lf 3490073) (lf 3490073))) (node (node (lf 10805797013) (lf 9150593950447406153752) (lf 10805797013) (lf 10805797013)) (node (lf 1581121) (lf 123153758814266) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 1130507969470382092) (lf 15369789635) (lf 15369789635)) (node (lf 3260747) (lf 855785094336987158) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221601413) (lf 1116987273641295883) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 1116987274044571692) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314800843) (lf 8634040106774604464200) (lf 129207314800843) (lf 129207314800843)) (node (lf 1666396739890462770) (lf 1103500666699710496) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214731789) (lf 123151745449991) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 1116991672091082804) (lf 12819226791) (lf 12819226791)) (node (lf 14430134423) (lf 9150566962934502342742) (lf 14430134423) (lf 14430134423)) (node (lf 17248952545) (lf 138002266783818) (lf 17248952545) (lf 17248952545))) (node (node (lf 117659959222418) (lf 864774695634288664) (lf 117659959222418) (lf 117659959222418)) (node (lf 12416639157) (lf 1080992565644050486) (lf 12416639157) (lf 12416639157)) (node (lf 794709) (lf 1103458883646619656) (lf 794709) (lf 794709)) (node (lf 3227943) (lf 5682263784414951669772) (lf 3227943) (lf 3227943))) (node (node (lf 6375612447) (lf 9150395803058917769260) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 900825484228100160) (lf 5033730115) (lf 5033730115)) (node (lf 134155788124324) (lf 1130496974890811412) (lf 134155788124324) (lf 134155788124324)) (node (lf 3293533) (lf 999900283084193824) (lf 3293533) (lf 3293533)))) (node (node (node (lf 110511187370117) (lf 100061195714571) (lf 110511187370117) (lf 110511187370117)) (node (lf 12349391012) (lf 98964502691892) (lf 12349391012) (lf 12349391012)) (node (lf 1695947) (lf 1080989268317077576) (lf 1695947) (lf 1695947)) (node (lf 9224480056518695862450) (lf 1103512761596231716) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5570207763) (lf 1026943867054456839) (lf 5570207763) (lf 5570207763)) (node (lf 12282405043) (lf 8265006136212335362102) (lf 12282405043) (lf 12282405043)) (node (lf 53332287332425) (lf 8412724223781565628506) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 134703328395332) (lf 3547567) (lf 3547567))) (node (node (lf 84122774184073) (lf 9150449835259330035736) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711688377) (lf 105561572507706) (lf 16711688377) (lf 16711688377)) (node (lf 123710025162959) (lf 137997836484616) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309873) (lf 675616913140924428) (lf 3309873) (lf 3309873))) (node (node (lf 12953329817) (lf 1026915279751823404) (lf 12953329817) (lf 12953329817)) (node (lf 15369543875) (lf 1116998268757901376) (lf 15369543875) (lf 15369543875)) (node (lf 197918938923080) (lf 1130488178931875862) (lf 197918938923080) (lf 197918938923080)) (node (lf 3441003) (lf 882806693175001126) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 104465953325118) (lf 1138821)) (node (lf 12013854883) (lf 1008900880974118956) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 8486529200181396406336) (lf 1646665) (lf 1646665)) (node (lf 69826438291503) (lf 1130491477735243802) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1206988890263601156) (lf 16106602507) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1053936882281627786) (lf 1035926877187506228) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14698569923) (lf 1035947767908483156) (lf 14698569923) (lf 14698569923)) (node (lf 16577650871) (lf 134701583302698) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981044251920580612) (lf 136355548954631) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002857884217955877012) (lf 1116992771199762486) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930377) (lf 1026943868799320160) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178773) (lf 828743704423596040) (lf 3178773) (lf 3178773))) (node (node (lf 7969822190145161576596) (lf 8265105198911463276568) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823350956087) (lf 131955757334586) (lf 69823350956087) (lf 69823350956087)) (node (lf 140752589668568) (lf 1130488178260787212) (lf 140752589668568) (lf 140752589668568)) (node (lf 3408193) (lf 7969849205141493235732) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 1026904284635267083) (lf 7969903271426765963326) (lf 1409392645)) (node (lf 11611185285) (lf 9150593961442522431532) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 981894675970031688) (lf 1663051) (lf 1663051)) (node (lf 1076488969238724782) (lf 1103473178908606496) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 647199) (lf 109956800512011) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 1080987067951611956) (lf 3288719399) (lf 3288719399)) (node (lf 52232641470487) (lf 131956831207508) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105589) (lf 138002265882672) (lf 2105589) (lf 2105589))) (node (node (lf 84023517438318590189256710) (lf 1080962876816392216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802102669463) (lf 1080987068085829686) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909905947) (lf 1117024664285020260) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244315) (lf 972878683709308936) (lf 3244315) (lf 3244315))) (node (node (lf 12684845197) (lf 1026904286380720152) (lf 12684845197) (lf 12684845197)) (node (lf 175926222913568) (lf 1117018059967332410) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 137998105182220) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 8781505945485701529622) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7231862348606289805445) (lf 98959939239947) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503515811) (lf 819754093865517108) (lf 15503515811) (lf 15503515811)) (node (lf 1654980) (lf 8265123239698251857992) (lf 1654980) (lf 1654980)) (node (lf 2007251) (lf 1130494776941264932) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 126450682986507) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622125) (lf 963870381587251254) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798002144061571222) (lf 1080987070233313366) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3187075) (lf 138003206307928) (lf 3187075) (lf 3187075))) (node (node (lf 48929945346069) (lf 1008889885857628184) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719513) (lf 131953610178614) (lf 106115288719513) (lf 106115288719513)) (node (lf 69825498701915) (lf 1103464381204840456) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 6272559594774731063308) (lf 3162411) (lf 3162411))) (node (node (lf 4228112407) (lf 819749695819005996) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 8412616123096857378880) (lf 15235326147) (lf 15235326147)) (node (lf 7449927719) (lf 138001058529300) (lf 7449927719) (lf 7449927719)) (node (lf 3293535) (lf 8191210140623480274976) (lf 3293535) (lf 3293535)))) (node (node (node (lf 13490069641) (lf 1008906381418037302) (lf 13490069641) (lf 13490069641)) (node (lf 12349374600) (lf 8412580087702768582708) (lf 12349374600) (lf 12349374600)) (node (lf 1958095) (lf 1080990367828721736) (lf 1958095) (lf 1958095)) (node (lf 2023543) (lf 137999849750566) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 131956428505095) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 1080969475899523126) (lf 12282388627) (lf 12282388627)) (node (lf 48933972287513) (lf 9150593986731289870426) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227913) (lf 1130522267282505802) (lf 3227913) (lf 3227913))) (node (node (lf 101715631349911) (lf 8043681219631762702360) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638576115755) (lf 1035937872303685690) (lf 34638576115755) (lf 34638576115755)) (node (lf 123160269373646) (lf 1130507969201946632) (lf 123160269373646) (lf 123160269373646)) (node (lf 3424565) (lf 855760899175481356) (lf 3424565) (lf 3424565))) (node (node (lf 15101075617) (lf 8265006130714777223212) (lf 15101075617) (lf 15101075617)) (node (lf 15369543813) (lf 8486466149786613104704) (lf 15369543813) (lf 15369543813)) (node (lf 1630363545429098570) (lf 1103473178237517846) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3244399) (lf 999900283486847014) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 101166478917674) (lf 155653)) (node (lf 1335331) (lf 9150449846254446313516) (lf 1335331) (lf 1335331)) (node (lf 14430101705) (lf 8412697187890150195264) (lf 14430101705) (lf 14430101705)) (node (lf 131407411765419) (lf 134702523662358) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 352267) (lf 1116992771199516683) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 900818887158333492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396644407632502259728) (lf 131954818138184) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800679) (lf 1103489671985922086) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 131956696973319) (lf 12013723795) (lf 12013723795)) (node (lf 1387137825643986964) (lf 8265042165009354391606) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426767385) (lf 9150621008329054142554) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195149) (lf 138003608223824) (lf 3195149) (lf 3195149))) (node (node (lf 88520954912905) (lf 9150485864056349065240) (lf 88520954912905) (lf 88520954912905)) (node (lf 1414162721943142426) (lf 119852807913530) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338081) (lf 137997836746760) (lf 6510338081) (lf 6510338081)) (node (lf 3408183) (lf 7969669061156398088212) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335435) (lf 3383707) (lf 107764488208452) (lf 1335435)) (node (lf 1351717) (lf 8265105209906579554348) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 8634112159970596012096) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192090855) (lf 137999044444186) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1155205) (lf 900825483422728199) (lf 1155205) (lf 1155205)) (node (lf 24741897609229) (lf 8265105214304626065460) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933445) (lf 1026943867054456916) (lf 5704933445) (lf 5704933445)) (node (lf 136905775325369) (lf 138000118448170) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12147957909) (lf 774702704428941336) (lf 12147957909) (lf 12147957909)) (node (lf 11437512784544503578662) (lf 9150548930943806783542) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008925627905540248) (lf 9150639026026098540640) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3162391) (lf 828747002958528520) (lf 3162391) (lf 3162391))) (node (node (lf 50031738740763) (lf 963853891597418520) (lf 50031738740763) (lf 50031738740763)) (node (lf 96111964126363120197550110) (lf 1117012562409111610) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859683) (lf 1103475376589717516) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 738672805482364950) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 810742494416699403) (lf 909834882237677636) (lf 4630814725)) (node (lf 125906229436549) (lf 1026915281496997932) (lf 125906229436549) (lf 125906229436549)) (node (lf 12175328513094792527882) (lf 131954817794120) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2097393) (lf 134702523744288) (lf 2097393) (lf 2097393))) (node (node (lf 1695889) (lf 131954817695751) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 1026919679543509044) (lf 7449468971) (lf 7449468971)) (node (lf 14564384979) (lf 128651317035092) (lf 14564384979) (lf 14564384979)) (node (lf 1720444884563640414) (lf 134705073340464) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 118207768879251) (lf 819738700702728216) (lf 118207768879251) (lf 118207768879251)) (node (lf 7010591510958326464662) (lf 1080989267109118006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 1117024664419237990) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244321) (lf 882780299124572168) (lf 3244321) (lf 3244321))) (node (node (lf 103364831690900) (lf 9150638986443679940632) (lf 103364831690900) (lf 103364831690900)) (node (lf 869299194305118368) (lf 126452293746746) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6778806309) (lf 1130488178797658132) (lf 6778806309) (lf 6778806309)) (node (lf 3490133) (lf 972878684917268506) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9739988966106397196292) (lf 131953475354631) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 819754096684089396) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 8486511190180933402696) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 138001058660388) (lf 2023603) (lf 2023603))) (node (node (lf 9731940489) (lf 1008923970718318603) (lf 9731940489) (lf 9731940489)) (node (lf 1369129474381414416) (lf 1053942375476838454) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 48934106603545) (lf 1080990368768245846) (lf 48934106603545) (lf 48934106603545)) (node (lf 3285391) (lf 134702925742142) (lf 3285391) (lf 3285391))) (node (node (lf 48930482233365) (lf 83571339903000) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953526453) (lf 981890277923356730) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 1103472077786349576) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326251) (lf 7453151215494289850380) (lf 3326251) (lf 3326251))) (node (node (lf 35736342700049) (lf 1080963977670213676) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235375299) (lf 963875879145603136) (lf 15235375299) (lf 15235375299)) (node (lf 16040911015) (lf 134700107169812) (lf 16040911015) (lf 16040911015)) (node (lf 3457381) (lf 855785095276511268) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548871) (lf 3539315) (lf 7969849217236121141290) (lf 548871)) (node (lf 3422871587) (lf 8265042159511796252716) (lf 3422871587) (lf 3422871587)) (node (lf 15503909059) (lf 981890280339488832) (lf 15503909059) (lf 15503909059)) (node (lf 1126030764498567338) (lf 1130514567211335702) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1400971) (lf 5637619723) (lf 1400971) (lf 1400971)) (node (lf 96218878664867) (lf 1080973873811882036) (lf 96218878664867) (lf 96218878664867)) (node (lf 6107603027) (lf 1026938369496236116) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 137999850012710) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 131956831207431) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 963870381587464246) (lf 99517816152213) (lf 99517816152213)) (node (lf 103972048137830297449857048) (lf 1053962168028708954) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3326221) (lf 1103512765085892696) (lf 3326221) (lf 3326221))) (node (node (lf 119309428007061) (lf 1026904284635758616) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685058221) (lf 128649974677562) (lf 12685058221) (lf 12685058221)) (node (lf 6510288977) (lf 1130525561388253192) (lf 6510288977) (lf 6510288977)) (node (lf 3391803) (lf 828753600833699860) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597603) (lf 3506559) (lf 118759604551760) (lf 1597603)) (node (lf 55528894275589) (lf 8412697176895033917484) (lf 55528894275589) (lf 55528894275589)) (node (lf 5436416009) (lf 1080992566315139136) (lf 5436416009) (lf 5436416009)) (node (lf 132507192058031) (lf 1130514567479771162) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253969) (lf 1008911878976176192) (lf 253969) (lf 253969)) (node (lf 103365704237220) (lf 963869284760207412) (lf 103365704237220) (lf 103365704237220)) (node (lf 48933972254741) (lf 1117015860944044116) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445854497302812229816) (lf 1103512761998884906) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1237015) (lf 8412490000317058220056) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 8634058111277509328950) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 1117015861346893920) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 6272631650169745866760) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897410068490) (lf 8412724187497681911832) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12886466734) (lf 1053965465221333050) (lf 12886466734) (lf 12886466734)) (node (lf 7181492323) (lf 134702523580428) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 7010528442413815775254) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221568645) (lf 981879282806915079) (lf 8781623064364780814404) (lf 13221568645)) (node (lf 56628540203047) (lf 1053936879261270060) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504387) (lf 8265105225299742343240) (lf 14698504387) (lf 14698504387)) (node (lf 811091) (lf 1130514567882424352) (lf 811091) (lf 811091))) (node (node (lf 113261375783050) (lf 117653516222475) (lf 113261375783050) (lf 113261375783050)) (node (lf 11745452199) (lf 1053941277307781172) (lf 11745452199) (lf 11745452199)) (node (lf 16577667287) (lf 8265123247394833252438) (lf 16577667287) (lf 16577667287)) (node (lf 17249018097) (lf 134702926594110) (lf 17249018097) (lf 17249018097))) (node (node (lf 117657945956498) (lf 1080963976328036376) (lf 117657945956498) (lf 117657945956498)) (node (lf 9076653869361651826838) (lf 1080990366620762166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020317460381850) (lf 131957099839594) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227941) (lf 972852292208951304) (lf 3227941) (lf 3227941))) (node (node (lf 2214846491) (lf 1116976278928293912) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231119008) (lf 136355548954682) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 134155788370116) (lf 1130493676355878932) (lf 134155788370116) (lf 134155788370116)) (node (lf 3490135) (lf 855785095008075808) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205143287027277830) (lf 100059450884107) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416508041) (lf 1008905279020417076) (lf 12416508041) (lf 12416508041)) (node (lf 6375989323) (lf 1008916276150272072) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 1130514568150859812) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 1008926172627337306) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 864791189650931766) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 9150639020528540401750) (lf 66526426882121) (lf 66526426882121)) (node (lf 3416479) (lf 1103512763341062206) (lf 3416479) (lf 3416479))) (node (node (lf 10330573015638421454856) (lf 8043645190834743672856) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16711622837) (lf 1053947873035026490) (lf 16711622837) (lf 16711622837)) (node (lf 105785658223678075989245982) (lf 1103475376321282056) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211569) (lf 8781316788803793485836) (lf 3211569) (lf 3211569))) (node (node (lf 10625756967207516225552) (lf 94563637608492) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 11953940559313576148996) (lf 1035933474257272896) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6913040457) (lf 1130525562193559572) (lf 6913040457) (lf 6913040457)) (node (lf 3309929) (lf 828755801064947750) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548883) (lf 3424633) (lf 999917870841004080) (lf 548883)) (node (lf 12013838499) (lf 900814491930394668) (lf 12013838499) (lf 12013838499)) (node (lf 126458200129730) (lf 1080987068756918336) (lf 126458200129730) (lf 126458200129730)) (node (lf 69826438324303) (lf 1130522263792844822) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1206973497100812292) (lf 125351036928011) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 783720904639398026) (lf 981883680853753908) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698602707) (lf 117656200593492) (lf 14698602707) (lf 14698602707)) (node (lf 16712130743) (lf 1130525563401519142) (lf 16712130743) (lf 16712130743))) (node (node (lf 29138736029701) (lf 1117021358502264843) (lf 29138736029701) (lf 29138736029701)) (node (lf 9002857885867424759972) (lf 1035927976699134006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043081) (lf 8634103170363527299168) (lf 136903762043081) (lf 136903762043081)) (node (lf 3260687) (lf 6051162634893771505672) (lf 3260687) (lf 3260687))) (node (node (lf 119309428007049) (lf 1116976278525345816) (lf 119309428007049) (lf 119309428007049)) (node (lf 35738356244535) (lf 1008923970718318650) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025179297) (lf 1130484879725854732) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277119) (lf 972878684514615316) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409359877) (lf 83568521052171) (lf 1071975470918910040) (lf 1409359877)) (node (lf 15369281699) (lf 981879285223211052) (lf 15369281699) (lf 15369281699)) (node (lf 14564270217) (lf 131954281267264) (lf 14564270217) (lf 14564270217)) (node (lf 1080995317913796782) (lf 1130534358689366042) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 647179) (lf 1053947875249963072) (lf 647179) (lf 647179)) (node (lf 103365704188044) (lf 8412724202890844700724) (lf 103365704188044) (lf 103365704188044)) (node (lf 52232775721043) (lf 131956696973396) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056411) (lf 134702925594672) (lf 2056411) (lf 2056411))) (node (node (lf 47832446984211) (lf 7379508360984463310872) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091735) (lf 8412724203990356328502) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107586635) (lf 1035953267077333092) (lf 6107586635) (lf 6107586635)) (node (lf 3522841) (lf 7010528434717234380808) (lf 3522841) (lf 3522841))) (node (node (lf 10805797005) (lf 1008889887871205400) (lf 10805797005) (lf 10805797005)) (node (lf 35738356162593) (lf 1035953265466703930) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 1103489670241091596) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 101165136740374) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074183301) (lf 1116987274916986924) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 819754092120686644) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314768067) (lf 1080981571735568456) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023669) (lf 1130525562998865952) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 123151745449995) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 864791188308705334) (lf 16040452263) (lf 16040452263)) (node (lf 16577716439) (lf 8412724221582542372950) (lf 16577716439) (lf 16577716439)) (node (lf 17248952513) (lf 16443179088) (lf 17248952513) (lf 17248952513))) (node (node (lf 1253401) (lf 900803493190123544) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 9150639002936354357302) (lf 101717107974297) (lf 101717107974297)) (node (lf 191321466421332) (lf 1130480481410842632) (lf 191321466421332) (lf 191321466421332)) (node (lf 3260711) (lf 5903624713299868942348) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 810742499382820908) (lf 2080595991) (lf 2080595991)) (node (lf 1614019) (lf 7896107289032050409536) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 134700106907668) (lf 1892455) (lf 1892455)) (node (lf 3162463) (lf 7231979448788838760480) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13490004101) (lf 100064886947894) (lf 13490004101) (lf 13490004101)) (node (lf 11141415048) (lf 7379562419573154644020) (lf 11141415048) (lf 11141415048)) (node (lf 14966972619) (lf 9150611991234194735176) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 1130534359360454692) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 1026943867054456843) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 8412580088802280210486) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 8486511200076538052698) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 1103500669115629636) (lf 3383707) (lf 3383707))) (node (node (lf 101715094462613) (lf 864774699795087384) (lf 101715094462613) (lf 101715094462613)) (node (lf 136902151184537) (lf 109956800512058) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245099727) (lf 134702523547656) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326257) (lf 7010501415318493364236) (lf 3326257) (lf 3326257))) (node (node (lf 15100813465) (lf 1053936877918699564) (lf 15100813465) (lf 15100813465)) (node (lf 15369576645) (lf 105561572671552) (lf 15369576645) (lf 15369576645)) (node (lf 197920146899016) (lf 1130491477466808342) (lf 197920146899016) (lf 197920146899016)) (node (lf 3457387) (lf 909828290939273254) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 972881985465417790) (lf 1204357)) (node (lf 15235080355) (lf 1026915279752036396) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852101) (lf 8634103152771341254720) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503516619794991923246) (lf 1130493676758532122) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11611021453) (lf 136347495383051) (lf 11611021453) (lf 11611021453)) (node (lf 1053937981793255562) (lf 1053941275965423668) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698569875) (lf 1053962166686400596) (lf 14698569875) (lf 14698569875)) (node (lf 1117028512710705334) (lf 138000118186026) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10268876947) (lf 136355548954635) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424645268) (lf 100064014532662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622395033) (lf 1080990369439334496) (lf 123709622395033) (lf 123709622395033)) (node (lf 3195157) (lf 7010429355525432049672) (lf 3195157) (lf 3195157))) (node (node (lf 7969822186296669536392) (lf 8412679151501408124952) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823350956079) (lf 117656200593466) (lf 69823350956079) (lf 69823350956079)) (node (lf 123709958062240) (lf 1103472078054785036) (lf 123709958062240) (lf 123709958062240)) (node (lf 3440961) (lf 8781505944386189901844) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 131951596077063) (lf 972881979022901310) (lf 2483134469)) (node (lf 15369347237) (lf 1008900882987483180) (lf 15369347237) (lf 15369347237)) (node (lf 58829174300739) (lf 1008916274136907848) (lf 58829174300739) (lf 58829174300739)) (node (lf 17181843694) (lf 1130494776672829472) (lf 17181843694) (lf 17181843694))) (node (node (lf 647215) (lf 963880277192015879) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 9150593965840568942644) (lf 4228259887) (lf 4228259887)) (node (lf 12618104422856315822162) (lf 1117019159478976596) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2105533) (lf 16442327088) (lf 2105533) (lf 2105533))) (node (node (lf 84023517546404981246148614) (lf 9150395792063801491480) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642841255) (lf 9150593966940080570422) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 131956697186404) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 999900281473581064) (lf 3277083) (lf 3277083))) (node (node (lf 10805747853) (lf 1080990364607496216) (lf 10805747853) (lf 10805747853)) (node (lf 106115691421857) (lf 125352782102586) (lf 106115691421857) (lf 106115691421857)) (node (lf 15772442819) (lf 1103500665357533196) (lf 15772442819) (lf 15772442819)) (node (lf 3260753) (lf 8781650060673777647638) (lf 3260753) (lf 3260753)))) (node (node (node (lf 73735) (lf 98965375107124) (lf 73735) (lf 73735)) (node (lf 12282355879) (lf 8264961099116549947444) (lf 12282355879) (lf 12282355879)) (node (lf 13557596300) (lf 1080983770758856776) (lf 13557596300) (lf 13557596300)) (node (lf 2007219) (lf 1103475378200330276) (lf 2007219) (lf 2007219))) (node (node (lf 5435957257) (lf 16106815495) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605713) (lf 981884780365168694) (lf 35737416605713) (lf 35737416605713)) (node (lf 1777753) (lf 9150593984532266614870) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 138003608961118) (lf 3195139) (lf 3195139))) (node (node (lf 18143619768329) (lf 1026904284635545624) (lf 18143619768329) (lf 18143619768329)) (node (lf 136902151184567) (lf 1116992771602710582) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825498701911) (lf 1130485978969063432) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195179) (lf 666609713886167052) (lf 3195179) (lf 3195179))) (node (node (lf 6375596055) (lf 8043600165833586163756) (lf 6375596055) (lf 6375596055)) (node (lf 1663171) (lf 8486403099391829803072) (lf 1663171) (lf 1663171)) (node (lf 61029808365607) (lf 1103486372243030036) (lf 61029808365607) (lf 61029808365607)) (node (lf 3318163) (lf 8191327234213792120864) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490135177) (lf 1026920777309929479) (lf 13490135177) (lf 13490135177)) (node (lf 1400875) (lf 8633941016587685855284) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 1035937873914544200) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 134702523793446) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 1117015860944044039) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 9150449851752004452406) (lf 1482805) (lf 1482805)) (node (lf 66526426865689) (lf 1008926171754922074) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260681) (lf 1130525565817438282) (lf 3260681) (lf 3260681))) (node (node (lf 119307817394327) (lf 8265042148516679974936) (lf 119307817394327) (lf 119307817394327)) (node (lf 34638576050203) (lf 131954817695802) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269340878) (lf 1103489669972656136) (lf 123160269340878) (lf 123160269340878)) (node (lf 3473717) (lf 855785093665898508) (lf 3473717) (lf 3473717))) (node (node (lf 123705863905425) (lf 8412580083304722071596) (lf 123705863905425) (lf 123705863905425)) (node (lf 1026930679425286276) (lf 1080981571198697536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1630363545429098538) (lf 1130494776001740822) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3260783) (lf 1071957877524906022) (lf 3260783) (lf 3260783)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 972878685991010346) (lf 286725)) (node (lf 2617548835) (lf 864785694911365164) (lf 2617548835) (lf 2617548835)) (node (lf 15503843529) (lf 8486484164185122619456) (lf 15503843529) (lf 15503843529)) (node (lf 129207851638955) (lf 138001058545686) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 614411) (lf 1116992772475125814) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 7896107282434980642868) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513262256791027728) (lf 1117002667207360584) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 8523800663) (lf 1103492970520854566) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 131956696973323) (lf 14161207443) (lf 14161207443)) (node (lf 169328347742228) (lf 1080973873946099766) (lf 169328347742228) (lf 169328347742228)) (node (lf 103971162662587912732344344) (lf 1035947769519194202) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3244301) (lf 134706147213392) (lf 3244301) (lf 3244301))) (node (node (lf 101715631349909) (lf 900803496814116888) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953559221) (lf 123151745450042) (lf 12953559221) (lf 12953559221)) (node (lf 53332690018385) (lf 1103500665089097736) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424567) (lf 7969714097152671875092) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3408255) (lf 999906881764573252) (lf 1597579)) (node (lf 55528894275619) (lf 1080981569856520236) (lf 55528894275619) (lf 55528894275619)) (node (lf 4899512329) (lf 1080990367291850816) (lf 4899512329) (lf 4899512329)) (node (lf 132507192090831) (lf 138001058578458) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1417357) (lf 105558753935371) (lf 1417357) (lf 1417357)) (node (lf 26941055082509) (lf 8412679166894570913844) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933397) (lf 1035951066443415636) (lf 5704933397) (lf 5704933397)) (node (lf 141303956054201) (lf 1103500667370799146) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 99516071190661) (lf 7895981166252251250712) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544503578646) (lf 963870384271835190) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867454570648) (lf 1053965466563592288) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3211543) (lf 7231817306008113594376) (lf 3211543) (lf 3211543))) (node (node (lf 10404224882845061103626) (lf 8265123213309972791320) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691372719) (lf 119855223881786) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913040483) (lf 1130496974353940492) (lf 6913040483) (lf 6913040483)) (node (lf 3227973) (lf 7010501420816051503126) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9463472261) (lf 810742500255236140) (lf 972885277557784644) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 1080990365949673516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12175328519692063694858) (lf 1117002666804412488) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 974947) (lf 138001058627616) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 131954817695755) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 1080990366486544436) (lf 4228243495) (lf 4228243495)) (node (lf 14967054551) (lf 136355548954708) (lf 14967054551) (lf 14967054551)) (node (lf 1720444884563640382) (lf 138003608223792) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118209782161559) (lf 7896026202248525037592) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 9150611981338590085174) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331868874) (lf 131956831404134) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3277089) (lf 7969876220142187741192) (lf 3277089) (lf 3277089))) (node (node (lf 103364831690892) (lf 1053925884144992280) (lf 103364831690892) (lf 103364831690892)) (node (lf 1153027620231151800) (lf 131957099675706) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 1103469879568367636) (lf 6778560549) (lf 6778560549)) (node (lf 3359063) (lf 999900282681540634) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760533807327459983364) (lf 131953475354635) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035927981531652258) (lf 864790088797077556) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5436465227) (lf 8634085142770878251080) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 1103486373316771876) (lf 2056419) (lf 2056419))) (node (node (lf 10805715085) (lf 1008923973604081750) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 131953609621558) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 9150621006130030886998) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293443) (lf 138001460625470) (lf 3293443) (lf 3293443))) (node (node (lf 48929945329673) (lf 7379562404179991855128) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288703129) (lf 1008911876090232890) (lf 106115288703129) (lf 106115288703129)) (node (lf 105784551419033653416149022) (lf 1130493675550572552) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391789) (lf 666609716033650700) (lf 3391789) (lf 3391789))) (node (node (lf 53330676293657) (lf 9150404810258172526636) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 981890277923520576) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 137998642053140) (lf 16577781927) (lf 16577781927)) (node (lf 3539301) (lf 972878685588357156) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 12348686384) (lf 155659)) (node (lf 6644097059) (lf 8486403088396713525292) (lf 6644097059) (lf 6644097059)) (node (lf 15503909071) (lf 8412724209487914467392) (lf 15503909071) (lf 15503909071)) (node (lf 1126029114627145898) (lf 134700241387542) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 1663115) (lf 9328820282) (lf 1663115) (lf 1663115)) (node (lf 129204361732267) (lf 9150485879449511854132) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107619411) (lf 1035945568885194836) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 1103500667102363686) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 131956831207435) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 981884780365381686) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622509769) (lf 1117024663613931610) (lf 123709622509769) (lf 123709622509769)) (node (lf 3162383) (lf 1130534362850115672) (lf 3162383) (lf 3162383))) (node (node (lf 101715631349897) (lf 1035911484024717336) (lf 101715631349897) (lf 101715631349897)) (node (lf 1548469) (lf 16106815546) (lf 1548469) (lf 1548469)) (node (lf 6510288929) (lf 1103512759717183496) (lf 6510288929) (lf 6510288929)) (node (lf 3440955) (lf 765693303735009300) (lf 3440955) (lf 3440955)))) (node (node (node (lf 873787397950750852) (lf 3539327) (lf 122058139484240) (lf 873787397950750852)) (node (lf 10773348923200854310916) (lf 8634058105779951190060) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973286921) (lf 9150639008433912496192) (lf 5973286921) (lf 5973286921)) (node (lf 131407411994831) (lf 137999044706330) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647185) (lf 1026926274868150283) (lf 647185) (lf 647185)) (node (lf 95119165653132) (lf 8265123228703135580212) (lf 95119165653132) (lf 95119165653132)) (node (lf 5704818709) (lf 123153758814292) (lf 5704818709) (lf 5704818709)) (node (lf 1121531563521802424) (lf 1130534359763107882) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 30238247673875) (lf 1080958478769815576) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107957927) (lf 1080983769550897206) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087635) (lf 8634112179761805312100) (lf 6376087635) (lf 6376087635)) (node (lf 3326231) (lf 738665108900970504) (lf 3326231) (lf 3326231))) (node (node (lf 14698111123) (lf 8486511163792654336024) (lf 14698111123) (lf 14698111123)) (node (lf 105565935550638) (lf 131956428505146) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504023779) (lf 138001058463756) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 8191120063133374562326) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000375941) (lf 1053936880133685292) (lf 8781650096957661364312) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 1117024660526923820) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15772246211) (lf 8412679177889687191624) (lf 15772246211) (lf 15772246211)) (node (lf 811059) (lf 134700912476192) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 117657073008724) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 1117024661063794740) (lf 12819226795) (lf 12819226795)) (node (lf 14564384919) (lf 8486484176279750525014) (lf 14564384919) (lf 14564384919)) (node (lf 17249018081) (lf 138001461477438) (lf 17249018081) (lf 17249018081))) (node (node (lf 963870386017198226) (lf 9150404799263056248856) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653868811560468630) (lf 9150620988537844842550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794715) (lf 1117021358905032810) (lf 794715) (lf 794715)) (node (lf 3162407) (lf 999873890375827464) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 8412526040109193527340) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620096901280) (lf 16107159610) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 134155788370084) (lf 1103473178103300116) (lf 134155788370084) (lf 134155788370084)) (node (lf 3277145) (lf 101165807829024) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9731907717) (lf 100064886734902) (lf 9731907717) (lf 9731907717)) (node (lf 12416491657) (lf 1026919677798334516) (lf 12416491657) (lf 12416491657)) (node (lf 7449731147) (lf 8486529204579442917448) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 134701180911652) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 1117012562409111563) (lf 1543675923) (lf 1543675923)) (node (lf 3959840803) (lf 7896071254737473241142) (lf 3959840803) (lf 3959840803)) (node (lf 48934106505241) (lf 1117024663345496150) (lf 48934106505241) (lf 48934106505241)) (node (lf 3449251) (lf 1130534361105285182) (lf 3449251) (lf 3449251))) (node (node (lf 10330573015638421438472) (lf 8412580072309605793816) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 136901614280857) (lf 131954280759354) (lf 136901614280857) (lf 136901614280857)) (node (lf 123710025195735) (lf 1130496974085505032) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244337) (lf 6051207673089068548108) (lf 3244337) (lf 3244337))) (node (node (lf 87046201075363972919787536) (lf 981879282807029804) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13490495683) (lf 1053947873035190336) (lf 13490495683) (lf 13490495683)) (node (lf 8121016393) (lf 1103512760522489876) (lf 8121016393) (lf 8121016393)) (node (lf 3342697) (lf 101166210220070) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 548899) (lf 3449251) (lf 1071975465952673840) (lf 548899)) (node (lf 15235063971) (lf 963864884029325356) (lf 15235063971) (lf 15235063971)) (node (lf 126458200178888) (lf 9150593972437638709312) (lf 126458200178888) (lf 126458200178888)) (node (lf 69826438324271) (lf 1130525562327777302) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9887652990688889487364) (lf 128649974464523) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8633859947400709554314) (lf 1008905279020630068) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134467) (lf 1008926169741606996) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 1103512761730449446) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801155093) (lf 1117021359777448042) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 1053942375477051446) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441666201) (lf 1080989269927690336) (lf 119311441666201) (lf 119311441666201)) (node (lf 3293455) (lf 6272523563778688778248) (lf 3293455) (lf 3293455))) (node (node (lf 6789122479188201341064) (lf 83571340115992) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823350956091) (lf 1026938369496236090) (lf 69823350956091) (lf 69823350956091)) (node (lf 141302345490593) (lf 1103464381473275916) (lf 141302345490593) (lf 141302345490593)) (node (lf 3350935) (lf 7231979442191768993812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 83572212531224) (lf 1071978769453793374) (lf 2483101701)) (node (lf 125906229436579) (lf 8412724198492798189612) (lf 125906229436579) (lf 125906229436579)) (node (lf 119310502109321) (lf 1116998269160849472) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080995317913600174) (lf 1103472079396962336) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 253959) (lf 1116998270033264704) (lf 253959) (lf 253959)) (node (lf 1433647) (lf 8486511179185817124916) (lf 1433647) (lf 1433647)) (node (lf 48934106587159) (lf 1117018059967332436) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105595) (lf 138001460478000) (lf 2105595) (lf 2105595))) (node (node (lf 47832447049751) (lf 8264952076524132401176) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 8486511180285328752694) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107586587) (lf 1080992568731058276) (lf 6107586587) (lf 6107586587)) (node (lf 3162395) (lf 909828288926007304) (lf 3162395) (lf 3162395))) (node (node (lf 12684894363) (lf 1080989265095852056) (lf 12684894363) (lf 12684894363)) (node (lf 175926223028272) (lf 1053967664244621370) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772475619) (lf 1130514566540247052) (lf 15772475619) (lf 15772475619)) (node (lf 3178833) (lf 972878684648833046) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221666949) (lf 94566456066055) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 7084369478396991160372) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058124478159274122) (lf 9150548940839411433544) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056437) (lf 1130534359092019232) (lf 2056437) (lf 2056437))) (node (node (lf 5435957261) (lf 123154631229524) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 900819985864540214) (lf 16040583343) (lf 16040583343)) (node (lf 14967038103) (lf 8486511197877514797142) (lf 14967038103) (lf 14967038103)) (node (lf 17248821441) (lf 16845832272) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143619768341) (lf 83568521330712) (lf 18143619768341) (lf 18143619768341)) (node (lf 136901614297269) (lf 1053942376819408950) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826911) (lf 1103463281693196296) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 6051198665889813790732) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 819749694074175532) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 8043681241621995257920) (lf 13624713411) (lf 13624713411)) (node (lf 7449927779) (lf 137998641790996) (lf 7449927779) (lf 7449927779)) (node (lf 3211615) (lf 855771895499833376) (lf 3211615) (lf 3211615)))) (node (node (node (lf 10268844169) (lf 1008906378532012039) (lf 10268844169) (lf 10268844169)) (node (lf 101166211170440) (lf 8043645206227906461748) (lf 101166211170440) (lf 101166211170440)) (node (lf 16040714443) (lf 1026930674659786824) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 1130496976098770982) (lf 2007269) (lf 2007269))) (node (node (lf 3422740499) (lf 1035951066443415559) (lf 3422740499) (lf 3422740499)) (node (lf 12148170899) (lf 8486367065097252634678) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332377) (lf 8634085152666482901082) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 138002265931850) (lf 3178761) (lf 3178761))) (node (node (lf 119307280507029) (lf 900803493995544600) (lf 119307280507029) (lf 119307280507029)) (node (lf 16711622809) (lf 963880277192015930) (lf 16711622809) (lf 16711622809)) (node (lf 1008928926708973774) (lf 138001058430984) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3375413) (lf 828753600296828940) (lf 3375413) (lf 3375413))) (node (node (lf 12953329809) (lf 94566456180780) (lf 12953329809) (lf 12953329809)) (node (lf 13490495621) (lf 8043744292016778559552) (lf 13490495621) (lf 13490495621)) (node (lf 1925227) (lf 1103472078725873686) (lf 1925227) (lf 1925227)) (node (lf 3539307) (lf 101166210482214) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 999903583229689918) (lf 1335429)) (node (lf 12013887651) (lf 131952938745900) (lf 12013887651) (lf 12013887651)) (node (lf 5436416069) (lf 1080989267780206656) (lf 5436416069) (lf 5436416069)) (node (lf 13503584176538449985582) (lf 1130494776270176282) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1187981) (lf 136348770959418) (lf 1187981) (lf 1187981)) (node (lf 1417261) (lf 131953475616820) (lf 1417261) (lf 1417261)) (node (lf 981902380672499858) (lf 131956025802836) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 138001058709546) (lf 2039929) (lf 2039929))) (node (node (lf 99516071190675) (lf 136355549110392) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 8265105215404137693238) (lf 1499191) (lf 1499191)) (node (lf 136904298930329) (lf 9150621011627589025888) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227925) (lf 7969660047360073564168) (lf 3227925) (lf 3227925))) (node (node (lf 7969822190145161576584) (lf 8486466127796380549144) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 69823350956063) (lf 1008926169741606970) (lf 69823350956063) (lf 69823350956063)) (node (lf 1153045214564909216) (lf 1130493675819008012) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522881) (lf 828750302432985110) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 131951596077067) (lf 999903577189777470) (lf 4630618117)) (node (lf 12148056197) (lf 8486529189186280128556) (lf 12148056197) (lf 12148056197)) (node (lf 58829979639883) (lf 1026930672914825288) (lf 58829979639883) (lf 58829979639883)) (node (lf 17181843694) (lf 1130496975696117792) (lf 17181843694) (lf 17181843694))) (node (node (lf 81605370723245044590002182) (lf 1008916274136809479) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1008905281033994292) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 126452293746772) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007229) (lf 16844980272) (lf 2007229) (lf 2007229))) (node (node (lf 84023517546408279848181766) (lf 819738698957897752) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642841239) (lf 1008906380545622070) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 1117018060370149476) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 7231979435594699227144) (lf 3293467) (lf 3293467))) (node (node (lf 12684894349) (lf 9150620972045170425880) (lf 12684894349) (lf 12684894349)) (node (lf 106115691389089) (lf 1053968763756265530) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772442787) (lf 1130534357749841932) (lf 15772442787) (lf 15772442787)) (node (lf 3293521) (lf 828753601236353050) (lf 3293521) (lf 3293521)))) (node (node (node (lf 188423) (lf 864790088797028363) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 8412535051706494795828) (lf 15503581351) (lf 15503581351)) (node (lf 1654924) (lf 9150566955237920948296) (lf 1654924) (lf 1654924)) (node (lf 2056439) (lf 1130496975964553252) (lf 2056439) (lf 2056439))) (node (node (lf 3288604689) (lf 16106815499) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 1008906378532044854) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287348821) (lf 1008923972731666518) (lf 53332287348821) (lf 53332287348821)) (node (lf 3219847) (lf 134706147819630) (lf 3219847) (lf 3219847))) (node (node (lf 48930482233367) (lf 1053925882802421784) (lf 48930482233367) (lf 48930482233367)) (node (lf 12416639129) (lf 900825483422728250) (lf 12416639129) (lf 12416639129)) (node (lf 69825498701903) (lf 1130488177992351752) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244331) (lf 828743704692031500) (lf 3244331) (lf 3244331))) (node (node (lf 6375858207) (lf 8264961094718503436332) (lf 6375858207) (lf 6375858207)) (node (lf 1728707) (lf 1080973874617188416) (lf 1728707) (lf 1728707)) (node (lf 16040911075) (lf 1130507970007253012) (lf 16040911075) (lf 16040911075)) (node (lf 3342687) (lf 828753601907441700) (lf 3342687) (lf 3342687)))) (node (node (node (lf 900803498022609028) (lf 1026920777309929483) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 32438747504683) (lf 1080969475765305396) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396644407632502259728) (lf 1080992566852010056) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147495) (lf 138001058676774) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 1117015860944044043) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 900819986669961270) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769417) (lf 1080989269525037146) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293449) (lf 1130534361910591562) (lf 3293449) (lf 3293449))) (node (node (lf 101715094462601) (lf 8412616101106624823320) (lf 101715094462601) (lf 101715094462601)) (node (lf 1414164371814629418) (lf 1117002666804314170) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610177982670) (lf 1103492968507588616) (lf 122610177982670) (lf 122610177982670)) (node (lf 3506485) (lf 101164465651724) (lf 3506485) (lf 3506485))) (node (node (lf 123708011454617) (lf 8486367059599694495788) (lf 123708011454617) (lf 123708011454617)) (node (lf 13893181635) (lf 9150548936441364922432) (lf 13893181635) (lf 13893181635)) (node (lf 1630361895557480490) (lf 1130496975025029142) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3285391) (lf 7969849215037097885734) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p37696 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44fa89ec0b70d721acc06080c3227a0ac48a0c2b5227f084c14e513d814202da89dc6b50afe15e406581fb075944e605f91378e7244d640f87108f6706a439c873d0dbe1b9438887b3017e003422140b7816e3b82899c6db22631d040f551018d721adc88051258e9e20743a04a2fa21e1d0205bca2f1b7e02dc765511b8db61bdc0324dbf877e0eb205bd1211d5e02dc1508e75145e395c1378dbf1b21442e07a80bf0e1e1c4438986db0dbe1b8c3a087390e5207ac0d48559027536fe15c83b1075a0cd41d98e1902ba36fa517c0b722423abc15b8ecb054239d451783ab07660efc72b90fd04de364287ecdbf02aa058c0ae8df11c3243e607d814a9b7f037c88d81e90e8e1b943b882e2945f448475780b71d960a8473a82a31b7e0b4c74c820b056e0c7c19a8e1904de36448648e57036a06f451750c980c2093c3a786db0dee036c88d90c902ba001403250c980c2057409c8a35849e28ce39587ff0ea928be71a80f503aa01846f8826f1b22056401a80db126704e403289298e4a215e40e86f6909b1d0c141c81f0e3902de14183ab21921ad442b8a3505060eb416983ab016e4484757866b0cbe0e4c70c834b21f20d841af8687146624a4363905d20b10a0e1d991211d5e1ad442b89ef0d6628bc141884d2249215e42b8932a0c3395c516c3bf1dc124ce1d590c922423abc88583ad05a60eac3598a4d13ee02dc87e8a2d0cd6197c70c834b21f20d841a9835f091e294c4ea89330d0241641759061102220944034857a2423abc88583b322423abc4fb86b3149a0a0c42b9125810a02dc89851218d66023489051238112022c0e3510b810a448c1d9910b016e44941d883411d32018416083b3226344547655125856e0b4c74c8ecb00c24452891d125221702dc35a8e1922163c4489183ad01960b3c2bf8eaf096643e689880ed01ea43e2891ce1900be02dc1d99133056e0b3c7658eaf010a4452885ce1900be02dc35a91070ac24414043853d1c6a022c0d8912301da3abc89883b3221644ce1d883591dc1442e05b80cb056e3b2c88591131cae03540da8dbea263017c1d583ad063e0adc16981411d3244be396820b049e44b63748756a20b1ad43599104a25707ec2d05129904e1fc641087f0a24f1d5c05f86e90e2d449686483aaa2331ad488c51238d6644861678298816f446c72b80b71c6a075470c8ee1223f0cd488ec3bf075502de88d8e57016202b40d981b51be236fc01d80930e0a1b7c3b680b9015a02dc1d683b305be3b2a88dc6b5039a073c71a8e19222f022c88c4f0f8416093a05bc0b9016e1ad406380cb05a60b3c88d8e991d5e3c44105857f0af612cc88e83ab063e093c3aa86e50e56445c71a81b101da040c07e8e191be2073c09e8e5702b61654787511783aa44268648e18a1fb1ad487e83ab2212031c06582b705a60b3c74c8ecb1d5e0184042911722363c442bd911da23a38d40e681fb1cad447635a81b103f6040c72b81cf1c31446e35a81dd03b2386471a9119820606c288bc3b3222b4434784511385be02fc888c76b221f2074387510d8d6a1acc07182df0ed61b6c38780bf08ce4412885c6b501be0b7c3b587710db61b943878747017e441c788857b0b0207b2884d0fd0761441e35a86b308da44168508efea207030c1d850fda1fa1adc32f865706c21aaa880c0c321ff0f3c1d650fd8d6e199c32b85cd21fa43fc31e83f5142143fe35b85ef0c7a43ec52350fd8d6e18f452750fb8cce197c13085e8a1f343d471a50f78482427a87ac6b521e7022c0d850f188f215fa877c3d50d6e104c23c859aa1930cd47704a2d8d6a28b42a88a1ca1870b5c1d647898d6e1912379c6f30f110876864878a8437086c10e8672946f430c51b50eda1a61bd637a8822a1d7051c1a550e9813e118a873c67d0d9142fe85f878aa1cb0bac871c6a30606438640990df90421de286dc67921b51f1e3e386f58dea204435150dd871e1b0286dc2f3062d436633e86a2a1af085c01750d58dea1e62869c6890d9143460f383b8a19f1bd43cc83b8a19b0ee419387838f321dee41287828ddf1dec1dc86ef0f39432e41190c9904a1dda863c2e9060543160998326a187154c50e480b9016194a860c10b0e67042433946f18de21cca85fc825102142f633a86a8a17707ec2d150b98dde1e1c19350b7904a1f1a85ac8170ef542ce04f81f9038d42c634784eb215f04cc25f50ad8cce196483450ab859e0a52854c2cd052d429e228845aa14b1a241cd8324a147135c268810ca143023c23983dd08ad427e33c8365070e0c52358c6cf0d614276170909b8e9e426640e876aa12f0e24360509588261a5c208509381d2061403f50918ffe1caa847c0c9005d085e10a82170ce5423634b84730825422e2398410a11311f406650878cc219b426d50858da21ac2841c6910d5d42062338482a0ff03a40c8843700fd1f5640e87d4a0fb146c358507b8cea1ac25e5c6b3179541e640e87b6a0ef360429e8d8ca0eb19e412085d2a0e7091411b802ea0e31a0c837c5030d4541b61c886c0a0d719a432d906987161b02833c21905291f8e41087e2a0cb179482850638202042c0e250618b52194a82fc6c720bb204482dc8251045416634084f10d45415e82b8cab09c6336a82bc4e909ea324282ac6830d45414e176839506fd414610c82cd04cd) (ReplayFast.packedGroup 6 0x176c3fd41a58416018435a86b31a122f1c8cb81a50db602fc3b5871305c61b8c1d987530756464e18f8f0ea31b45cc3fd8669016e46342ed8e1ea31b02dc8c685f90a72464a8cbc70f0eb602fc0d2828aa3271adc35a86b3232546568b88f04a32718fc684518da2e6454c05b86e5057e19a435a86b31cee388403090a122e246447518eab08de076429e80bf0e1e1c4438986db0dbe1b8c3b587af0ea64634127831f0756463e1d982e2a31b1acc35a90a11d4611bc8c647fba2e602dc37282bf0cd21ad435990a122e21fec8a78e771d563884751847122e23aac29e81d9010e01848c780bf2323038c752518f810e018438887130dbe1b8c3d7875304a2463600b8442a29f1acc04682cf05320a741d88231229d462e0428061041634048c3c2870ea2207c3ae47fb816e19a43fd86e4a2a345443a9491183f60f3a3fdd17122e60afc8c3846f0bf218743fd86e30ea6244474a918980c23402488c6b70c7e1ad435989111a12340429e8e1ea30f02148b886b30d6a42848b982bf1c5a3a2477e80611a0211c40ec87530dc61c4c05f80e31ded45be359916f1a8146167448d811a02036c84e518381aa0a9c170517f8d7245f403f817902e607128bec6b9008e01240e446eb817e1bac38c51778e2602fa8a7c33504e544ee23a857ea193081414e4d0184160942372c669016e44ec372917322fe389474e91711d8e39ec2ed86b50d66199c32f90a11d7617a42fc853d1a011b9686480ad227602dc3348e7b05920184701917f1d3a082c8bb8d7301b2390c0da914f1c4a093c07a87550dca1cac09c8159037a375a8bbc669016e44ec8bf8eb31cf63a7410591750592018435c86b70cce197c137863f0bd20ab42ed82510ea61b8c3fd8a470c3a45be1408bc0a2331ae435b866b0cbe0d2c1e783aaa19344ec04486691cf602dc8be917f1d3a4324065916f223245da8b7c20b059201848bd91731c4a45d416480610ea61b8c38980bf03b245bc76350c98cd239ec05b913b22fe3a74105808922fa45d416480610cd6197c1d683b106b20c7c864834b049e03348b987531c4a1b8c38980bf03b211e4763517f81121acc167829905560eb41d8835904e545f63598083010a389474e90f5059e00a414e5177a2ea0b2403080bf0e261b8c3a99177063e0ec41678e9d041645ea8bbc0610d66093c78782051d3a0b3c14e514f863e45dc1d55119811244648a79179836a390a89dc0b722ea19a473d82c900c21ad48a18dab2242020474e913b075645e48be80bf0762031c06591191c8645fc70181dd1d8e46060fd857aa23307340e78e252232380a8bfc6b522e638940ec916b1d8d45f610582c900c21c4c371875322f7176c1285179a2760eac6d580d31c8645de1df8eb2a27719a405b913b1d7d45d635a86b308de428475d513b9cf6450c8908e9d04160b24030831f049e1d54372872b0ea61b8c3898dab0102035c23580bf227645cc71281d922e23b1a8b9c08b223145c623c916f8d6a45ae26b857ea2770c7c73d80610cd6197c1a58e03229e0d7c1ac81cf03ba43d41d68e431d8e03b407e913b0186375c2598203027a16540ad8ec28cd302dc1698669228645ac1d683b106b209847598daf05461adc3218a4b8d66291c525861314a145b605f870f0db61dac1705155810a0a8c06a9154a2d719a48a1912105a63a7c19983b0a2d303b407a90f51c41459e8508e2ca2cb01940028138a2c7038c2359112a2c3024c16f87052293207c3b64669a29209a433447738ee602fa8afc80f0e5145763598c35185a184c613515b8d6e18fa8acc72922a3203c38947738e2a424409c466985a643248a48089145a02dc35c86b7075a0ec406683b3079e0d040da8669053e4542374c6e90ee545468a8847922af455c71981dd1be5455e0ea81d91c2d4546759915308ca45541359150a2ab0afc35a86b305be444c3b5800b00be1b6c6ff875b21420a1c2fc8e0ca2a7020c0428e20a2a3038c06d8d848cd3084402886b90cd619a43338657037a0c5c0868247211e0fcc2e6514985a6022451680b70d721adc1d683b107660ccc1a090c9079e03340da91491d3e381c7598e27058a0754041846500be444c0718ed6a29f38940ea8e02a29b38840ea8dfea2933acc8a2ce6505423a7a89ec81d0e49442e02f910aa21f0194884c0bf221e1bda87fc7ff0e79432635c86b701ce43fa516c6b3221102de35c86b3016e45140448a2d21920b4c156910984320a72864ca2d1cea3a641038061016e0a7c35c90c9015a02e476582ad059e0ec41d690fd863e0ecc84d50c99d9628b473a8e99040e451404480b7053e1ae435982ad059e0a7401490f51c6a020c864906101be395c6df8ee0a1930b3c8a28089227a119406650618576018405f91130e260ecc37183ab0ea60c7c127485790ae1d3a516ca2d063e451405b8ecb229a364406d805d2192395c1558eaf057241841d682d3037a3a646f88f0f006a1d3c36d86f700ca3b840ac83351c3141868649060945b432472b8a2d07554326864914d1b2143268a280b705563abc8a482d31d323b2c15c90c907560ecc87e50c9a28a02dc76582ab1d5e082c15c831f219244228a6c26f1dc1426e16f909b049d452e40e874ea293078435c86b707620eb41ac83cea28f207c39c5145816e450e35c86b3227f0ac415a808d059e)) (q (ReplayFast.packedGroup 6 0xb410c80cb056e0b4422b8e1f1c4a38d47168061049e021c23787570fba1c5c717864301c602fc1d18d4c86f709fc1bd8d9b20de0e5c8e88e27239209a46af8e1f1c4a017406d91d59e1e1d3c40e876b05c5474670e8e270cae199c35985cf239e2be45a1822b2385473e1ac835314fa08ac60e506f8d661adc3228d4c9b370dec1c986b90d6e1acc1d083951862389c1b283711c4a0f2c56689c70546366c0de8dc59b8a36be08b8cc4929708ac2e78d3886f70dec1c986b312960e841ca8c311a1a36bc3598371138e19ac84f8acd22e6022c32b86b50cce06c407e906f0b9e34e41158dcd1c7141be13e81b51b3e36ac1528e629b5f1ae435b83c9036a36bc1528e649a1b1ad43598d0d0d721adc59683c903f6153c6934b2d844a1ae435b86b306e60d941b883cb1a9e2b344e3830103f61e0469387a1103641c24a5d17306f60e4c35c866b0cbe1adc35991cd072e473c1128b2d04d20d3c57c91c306e60dc41e58b5512960c0433e878103f61e8459c881b20dd2cb68b986b90d6a19ac32f86b70d662cb28e7d1730d721ad4335865f0d6e1acc8e78b2d86922cb457c83c903f6153c59c51cf8cd61acc8e78353213e2be28e7d173239a195c33386b3239e298457c837306e22d544a5867d23a2474e11585cf1685474635983010f021e8440d86a309fa2c5a8e7c6570cd6199c32f86b3069e0d641b08261185e173c61285eb1839473632b866b0cce197c3598b5706920d3c1b0826904c2353c2e78d43239717ac69c51c587020e0c17882ed05d609fc38ec71d238a45346af8e27239309bc71282a11c3947167148d7b22e638248e48db3037206d46ef8e4902ae45cc70481b51c92073c0dc8ddf00be04e4392872b103a1ffc38d875502323c3c0208e8304d639a238ec6b5238a38a404591731c12472c72481b1036a03f46d98ddf01a2056438e51cba2e6382406c815d0e3b471c02e80650df2207c38e81191b6647261518eb6823306e408c8ddea38f00cc01a8db30372377a8e2d1ad229a0eb43598e2723870d641b28a60a35b0b5c0d2514da2e619ac32f86b3034a0b5c8a683b1235a0d2a8e0c2ed07420e028dfc15d02b237240da8d949047209441190e6a37b1c7440f86f8a37738842fc8e2ca20303a48805077a0ee357a8dcc6b70d6611f48d851b7834a46d616b91b38d6e1acc23d91b18c8a18da8d7c2b9057639da8d6c26123571e2431a51a988da1bb28d3c0fd21e937366e681571bf146960d282d72299468e19a814aa2f70bac8bd51a1817e44d43ae516f903a1d6a6cfd16f1b3e369a8cec6b50d6642847515061811a0b3c3598299053a0a7c1029060a337203c3a9519182b204e28c2c0db01aa35528b7c2a70546397a6dfc7450df7203c37d477980c21de2525c5f91d111fee0ae81e88dbf017c05f91590281069633486b50d66069437686b50d66428436f46e581c602fa36fc6df034a3b4a36fc061034a1fec05b86e5057e19a435b86670cbe1b7c525826f0c7e17a48cb8e0d1b02176c4de815d1c9a36fc1678ea322de46128bdc301043a0e02778c8250f15292e0d286e50cd202dc35c86b70cce197c31f85e91de245ec2ed82ad1cbe45bc5254ef18cce195c2e782750dbe3bc28bdc2cf229b0eb48a1c35907613bc635a86b3214245342ed8a4b1a62450c2e380e5008e3bc48b4c43300fd453614f82a122423a8a849c6b321411bb68508e888dc7037c06d8d62834b02dc0d285f90dda19a484946df86e21b6e1af83aa834b466c0d286ed00c202dc23780870dca0afc8ce912123221b7c71f81cf017e1c4c37187530db635bc1378e5f0bb6081c12846db80c2073c05f87130dc61d4c38786db0dee0574032800722f51b7e05b86e50ff6021c23786ed034a466c8ce9191234244848b48061057e19a435b86670cbe36fc1df80cb07560c7c1af86df036a06cc6d38dd3054e397c137863f0bd235bc2ed815913791b7e04386b5229a388405f87110e261b7c37187390e5206a40a0853d096615fc7555191a24246428d0d1212346073c8a691a11c7d468e03082bf22d9468689090f501fa374c15f81b51b4e467e01d809322334464382519d814e450a8cdc6ed016e11bc04387fb0dca19a4359919b1bfe02341678299053a453c14f8029040a37d487a80df1be60734830519b8bf2424a8aac75d2233452417050938d6e1acc333865f0c7e17a42ed8d40834b1fec70386690ff644648a780cb0cbe19ac1a583ab034a077435a91811db9069633487fb2232453c167865f0cd60d2c1d583b3016e11bc3728e9f22aa36bc0da8e27016e19a43fd9119229e0b3c74f85f90dda11bc04386e5057e1adc3218ed701c606926cfc2a11b3d396e02490928ddb19a43768e7e8ef300d403246ed816e19a437287fb233639dc2fc83931cb638f41df83ab06c20d4c35b86b30cce197c32b863f0bd235045e38d4b159645742f582eb077234dc3cd85cf0dda08943bc83009cb702dc33486e50ff6466c73b85f91bfa017c2378087057e1adc35980df039e02fc38786db0ed618fc8b682e305420ecc72d83ab04de0d7c6b5815d1385466e6fe805f08de021c15f86b3011a0b3c14c829d053e00a487a8e1f03aa453c71e918d81be45b28a7c66b0cbe36fc1a583b08ff719a48a78669231a1fec8cb8e88a333207c38251978d661ad485047fb816e) (q (ReplayFast.packedGroup 6 0x6405f91350db91d8e3ee8762a2c7132c0a647a7901e1e9a8a9c711017d44de1be80bf226e069a83cc0bf090a41e438750d59d3a0df475b50cf811a27d21ddca01077543266df81e8a1332d341d08d469b8b0174068809300ce36be37d87069a9b0df41424c31810a0a125e5c16702c2370a5e4c397076d27d635989f4977f07740ed90e707022d5e413878d90421e325a5c05d01b2073c0f48139165b457c3a247618ffe1d8257cc6b921ea03f40e5809122e646fc6e181631be929363e087970e1928b63b187dd0e15280640a879c8dd71bac3e049f584320b3414e46e78fba1b9a4e3c047039522d63ff87148f17433c3c54815902e2052459c717017d225e71491731c11213e3e687e110591f0e41087c28eb7055c181428985d60c0a08cc119236e0a248b988971c121d6c72481cf00be3adc42786b90d6a1acc0d8802b01fa072c4598ea1116a46cc77789c708ca11bc22b8ee2938f0ae4042918c92331adc35991b0916b3adc75082b9010a037c42786b50d66032c22b8ee3116a0b54741820b22aa0a1a45aceb71d420ae404280df1dde11bc8b648b3814e29823adc84f112e3adc35a86b3036206d401480fd1b66377c04080d50076024c3828703103e20743b6875b11660a7415b82e0916736cc0408eb71d420ae4143820b04123a0c73482691d9d226675b86b90d6a1adc35983b3079606c40da802901fa36cc6ef808101aa00ec0498705103e1db416f82b705720a747504897a2e6213c35c86b50cce197c35b86b3116622d444b8899078e0f2c1b98365036206d401482b1056a0a74134823d05a217a448c89c7159a2d5c1758b2c938f246435983a116aa2d0c2f58b4a92331acc5e48bb70bd62efa45ac84f0d7219ac32f834f06920974516826906b20ab44fa48b3909e1ae4335865f076627d4440834f0692097451690d491030ecc3598880851346dc3598e2911660a241d9888195f235345e54289823246dc71488b3112e389415e86b90d6e22641e382891c42454c48c82ad1c3e09bc1058d5f050e036c3ad909905bd0a2635b86b9236e38a44598899078e0dc41b282891c4a046435982cd05a2387c71a8061149a220456689c716ae0c846f9814b01f63712440c2bd0d660e841d1888122c638ba44cc6b3113122ce1448e25236e38a415e81190cd6197c18f825d1c3e0d1c030835906a60d7c45a827d05a238d471282bd0d6629345008c31074638bc4599162949b1adc3598643178d28063598397159a271c17583850f1620943bb8daf060527d635989f5149a0e5c50048b580c238848a9820b230e3c3a144d1b7023222d41448e1e916b38a442786b90d6e1acc5168919116a27d452683971402278e1ac83c6916b1ae445a49199c521ae444b88b5855a09a4713489995f22db244bc6b313c627d2144c119109e46dc35c86b704920a241d983c706b20dcc1b88896909f1ae4359808d01120ac442748979c4a46dc71482bd0232225c864874f103a1dac48c82de912f225c71291b71c520af408c86b90d660e841908a4d1a9e37cc0a58029053a3884156918b047a472a44bce25236e38a415e81190d721acc4fa8ae517920c846f9814b00520a7471082ad231608f42f58bb68513387c71291b71c520af408c86b90d6622d45e589f51132225c5b6839b21921d4c407875f0512388414e821321c3029c15a48b5a36e387c7128e29023222d448cc0e31c5d22d657c831f057a1acc45a839712324274864c0610d66432245ac0610d6622d416f876f101e1d4c864cf0f049e432471050d584d20ab2837d1ad0759278e52683a113c52be63598af9072a0e846184af98d662d5c1cb8af89cbf0edc86a878a9a9b0e6c5724119823235326cdd0e10601353635b86b30c8a2f1a177cf0f07360b8a08cc66b0cbe1acc08c91ad05de35348b9837b069609848d581a49a9b0bbc713471d8d0e157436442efa34a04661778eb702320bbc71491731c120a7c5308ea104fe366c3c588250eee0a841518db30372377c077871d12970bac180411985de366c3c588250eee0a7c18f82ed12960dec5308ea102323a0c76782691a9a39a208cc31f06f60a7c5308ea1023235361508eb69a1b3b8c2378eee94c3022c3598a6082333b3c045829f0d6639a4180826f1af63adc08c8db305463a84109829a8233036c8e391731c1206e46ef80ef02b21de48de811892970c7c1778e2906f746b41d842ef853e1ae435b86b307260dec177831f05da0e841ca89191862252c710829b0052086470f83c706420dc40a58df292971acc48c8393053e19ac686909f159a252c530c29b005243d24a5c6570cce1acc4a58e5e85df0dec1c98d9b0f1620943bb86b90cd6197c35b86b305de41bc1cb8a611a9a45cc1a483c715f1353614f86b31c4235340468a7ca0df0dec1c9829f0d6624648e691731c42353453ec2050535298632b86670d6629841ac835314fa0c0411285cf239d298632b86670d662be48e18301044a474a177c37b072619ac32f86b305de29826cdc66b0cbe1acc8e2839306f60e1417782ed14c30bac6a69173239a0e5c6cd8a6104d2470c1a78af894c345cc04586b90cae1ad4335865f0d660d24530831701fa06c26cdc66b0cbe1acc6cd91c3213e0d245304d9b8d72195c33586b314fa2be41a983149a9b0a7c35a86b70d663884046829b0532) (ReplayFast.packedGroup 6 0x48dc0eb856ca46f1ad435980b71d42428491b456d8106017405f87150ffe1f64388881f0f5e1d7439c90cf0dda220423c91e30ada005a684c479245e1acc35a88810dda1adc3218ec32142479c06580c90106017491e80b71dc634248b685f9053e0a64750523d91021bb435b864308f2032c06486b3247a0a7414c8205053e48fc74c92351d2948fe041805d017e1c4c40787531102444c127831f236d48f6041805d017e1c4440f87af0eba1ce435b86ed0c8622048f19235002f441400b8eaea46b1ad491e4ec38d6e1bb432188810106017435a8eb71d9648d40eb82cb011a27d405f8e7b0e26203c3949241247e1ad42bf84d70966131c7614717817e1c5c3ee88010d861882920c8810d6a11e491fcec7247b1b0c68846eda36a1bb491cc47b23891bb635a847b0dda45ae0eb81d522d51bb691e847b1102020c02e86b50d661bb474190a124260aec7718ea1017e1c4440f87390f5e45b4223828103551bb635b86450106017491e82bd017e1c4440f87af0e7211ec44086b50d6618cc91c837d035a0054009920b08861bb291cd23d08f61acc31b82d1085a48e291ec0830d6e1acc75b81d708f6484c8e28e9d1cf64854105920b2477191431952398106017405f8713101e1d4c388881f0e721c3c40e876b0dee220473b8ea100d2001400381ad049e0e5417152379dc617e468452358d6a43545d152338d6a1acc6888d090c26340a8d7d1af058239ea918c6450c6947e635a837d0d862e9a8b5d22f22d63822754c4b300ba135c2638dff1d5203d40b0813aa3c71ad43598eab1e2242841be91e31df93ba6044808f08bd15b686780830d6a1b0c2b68ba70ad212cc1be858b0b0e46748fc8e3f1d5237fc0be8ee9029948be0eb81d91dd545468a880be802f005c221520f903e1eba8f2c6b50d6611a423391e4a3c305f48dcc4cf029946c61be81aa9e07017405f870f103a1bdc0348007224d15b6361856c9dd303b40d448819df6483c4408ee905a646e433448819e064784781861111021ad4359922f21423432781cf03110202dc9168ee991023b9c78188812362471405b846b0cd23adc15f8ee8a36322048d880b708d60694917d1e71dd3483c35a8f030afe12cc440808300ba45c42638e091dd203d40ea816123b702fc8ac813aa3633c0c35b86b323b60adc8d851db91023c0c35a86b3245a476c85084671dc548b635b86b305ae46c28edd20f0d6a3c0c2bf8881010601748b884c71c123ba40ea81610856476a913c6b50d66115e0478456a43b1edc23f4f0388f2483a440c8811df7036c06e8ebe91031ad435990a111012db635b86b308d6441416a91b092bf108423f4881a43a0df40eb920f0106017435a922708ca15fc259888122e2131c7068efb01ea058409d8729101e1cec0d34881a41e4874913846506fa11bc233843f1102471478448818d6a11942bd857f0726155c35c866b0cbe1adc3599171098e0d3c4408b6d079607fc4af922502c23c0a915c3b516d901b603692299b7e07ba913d21d0586075c907808300ba1ad405f8713101e1ca429c917108f238342bf80f50966131c09d81611df548968ca8e10a4170174905521183ae020c90852238b02121290fc47d1e11487635a86b32142487c90e846b08de3bda90ed21f0596075c907808300ba1ad405f8713101e1ca490e90cf22e211e46ff857f01ea12cc263813b02c23aa290ed21f0596020c0eb805d017e1c4c4078729241e1ad4748853922e211e490e8e0c9d23017435a917108f237f42bf80f50966131c09d81611d213b0e02e91ab1d86380c0b0813ea43f483c90d8eff243e48862338f08a43f3abc04689f51d320e4c8f381d701061ad48b884791c3248762bf80f5064212cc36f521b88fa486c8e2c2d52389486e35a847d0afe075c90a9171098e484c73b8ea91bfe48660b09217864224ca90ac2bd058e39ea909c6b70d660b448d8521181ea0c8436f4eef863e0ec205bc0b71ddd025e0198096a41f1ad435990a10a6614e477e520d81b603446d551f19b6e0ac415191f0a417175489352099c323bbc07a837d03591c6638c80bea40f385c29e8e0ca40b470c75082c51ddd480e05f870f103a1bdc034520180ba057409d51bb823246ec71a51c38586470a8ffc58b20f147f640e87b7090147ee37d87baa38b1acc8e2401785860df400a8017035a110414551f981ea14f40d451f78a722e825a5c15d169547d61508ea0a3e71c3c05f51f1876a0df44f551efa3920af47505111a22202fa8f6c6b50d6611b48b351eb817e0ed4888d11105c547a68508ee2a3cf479c16482cb1d05479e74c82c71ddd47968508efca3c717e45d05127a24e09428f0c6110349202641088090ca546de35a91b7072a0e6c5d351df8d6a2bc460683a116c9473e02e91ce874b0df41d251dd8df61dba8edd10900d947661ea8410a3af05748e9c0d923a3017403651cf806e01928e6c15d01b20aec49951cb80ba443a8e4c2c305723ada88dc05d223547162f2863a9b4700cc01a8da3037237428d4c6b50d6646a28e1c2cb1d5d46fe1da82e2a37b162c242493380ba45943ee8757049e004c0038932a2cb017437f872d22c9441e2389106a2a3454412a51b78d6a2ccc1cb8adc945f02fc51781eea237446c38751b388da02fa8d5ceb70642380a8c3d15f0e7544d64408b6c8dbb)))) (q (q (ReplayFast.packedGroup 6 0x1c961778eb7002e225c71486b5011606c407e8ddf02b23a343bc86f7103a1c9438782bb010e03b402e80bf0276119423684b30afe3baa177c6b50d664284177491988ee4712177c01702320bbc48c90cf237645cc8d882ef1232433c8dd86b5011606c407e8e8d22e6470c02e8bcb1c1a378c751803502b2021488d80bf08ca2db477b4bcb85de246486791bb0d6a022c0d880fd1d1a45cc8e1805d010e2f2c6d180be9797005c08c90cf0e5a0174387881d0dee2f2c2fc916b1ba52f2e387881d0dee01748b58df092330bbc8f3891922e62f2c0ed81d11bea34060da845e97970bbc8f389190d6a022c0d880fd1d1a45cc8e482ef23ce24645e58d011b4711bc9104d0194c2021c35a808b036203f40768e8d22e6017405f8713101e1ca4680808700ba3b0a680c05d1c06375c8c88e7a97971ad404581b101fa03b48b98da7225d246600b8e35237638947168e1f010e11bc48c81db1d222e9e8b88df29233036c046801700ba1acc05f870f0e261c5440e880f0ffe1bdc3b587530fb224646f98321049e0814882491981b6023400b86b322e238cc361891900520a6c14f82e09233023400b805d1232473c0328e1d006200e4109802f07aa38aa48cc01722e238cc02e81550296053418f84b3099e093c2b58e31000e14040344789876a07a2396d19d1c311cae75d8e9d0bf23b2a177c47b238a11ec00b86b505de022c8b981b101fa2464168872b0162076c0ef81d11d22380c6e18dff1bea15fc2638035036a38546cc922517960a8c2158dc48e5711ec177808b22e63a3435a81b101fa246416880ed242a01743c4857f09661cb473b8dfd1ba23a24042815902761c94395881d0ffe1bdc38a8da3017d1cb623d86b70d6648ec23d86b50f1215fc25982ef011645cc74681b101fa246416880ed242a01742ea8ba71a020214105875724161f7437f872d1b46383419081409b47119c6f3478988f60bbc04591731d1a1ad40d880fd12320b4490a805d0f1239dc6d18dfd1ba23a5404281592352443a3c4c47b05de022c8b98e8d0d6a06c407e891905a248545d3878922ca46da3c4c6b30f1218ca8b2c20b010a01742ea920b1a0211b43ab8e171bda1f74190815922c92e9e6e991791bfd0bbe90a80170d6a38947168e1f01b60bbc2bf84d7098e37cc71881db24310bbe00b92131c4204640438e2501b6017435a8e911c6647b4177916d050214c45d351c99d1246de7068de322f30c840ac89329d1b036406d9179241938468e491ef1d39379e77d8e8d1c22379c0ac8778a25f017470c8eaf1d32076c190912f236d369e35a808b036203f40769173002e046402e808708de17e473b8dd31bfe056419081390e561ffc38a80bf01b2034471f81b51b4d46ee00b91baa3ab37fc5a58e3ea36f017470c8df123223a628d8c1db1c3238348cec5f91bfd46461909190a32b0b1c73b5175817e47f4387516b806a05640324e9183b6077c70b91731c65005e77d80168ddb11ec0664017802e069437680170d66119416b87890c6d005e00b8e9093eb0ed45b24881a2e20d3a00bc9f50dda119400b88810d6a19ac32f86b31dce47141be8e8d21423bdc2369225232a0c841a78adca13746dc8ef49f593ea3a42787c3b523bd3aa61af83469d231bb400b86b50d663c2423790a11ded34268ba8eca93eb1bb43d78ea1233a11b490d8eaa8f5f119490946ed8dda069400b87af24723a323d7c7af13ea0ae43768a7d85ae0ec418f83ad076601748ea49f58dda0b5c3d7801707620c7c1d683b300ba1acc752808d13ea448414e8e8d053e081415d909a94971b0c8f146ed802e3aa4041805d0f5e1bb486791ef017e1c4440f873914963b9c44080832361292e8678ea48ddb005c75487af0106017453e91e7017e1c3c3888713103a207c40786f70ed61ce43a986ed1dce22048f386b50d660df45d091971a12292c74c4d09802e3aa4041888106fa06b400280ed0d6a2e9c02e8f0f1a02019418f8d0902aa052c90446ed802e3b9c00b8ea90106017453e91e7017e1c4c407872911021adc8b58e991d221bb474a516b802e3aa4041805d14fa479c3d7888122d5478e31f8d109a131ad435986131a122e828b5c6b71d4a190c784916b0baa48ca8b5c08d017e1c3c40e876b0d664544893831f040a46dc14d829f05bd441614d8ec3853e45b2177c05d017e1c4c40787530e1e20743b582ee94fb005c754808300ba29f48e480bf0e26203c3a9870f103a1dac3d788811d1a3b9c787831f236e0b8a754c1d71dcd29f63d780170d663a347528ee7058e0234168829d0532075c102829f247d1ebe00b8ebe8ddb1b0c31f86b51a2115b62f48d06802f1adc00b846508d6119c8828b6d245a19142358467220a479423288810d6a19ac32f86b30c6e0b448ce90a122e23b8c744834f1c1a0df41908adc802f1bb40d286b70dda190c440808300ba1ad42b68a7d219e481491b81d7017e1c4c4078729002e48d45d191e306fa3aa42bf40178dda29f486792050106017444086b70c8648dc0eb80bf0e22207c3d7875d0e72005a53ec56d0d6a45ac37691e71d861adc321888101060174359923d016e3a0c91b9233011a17548b69127053e29f291ec6ed23ce020c02e80bf0e1e20743b58ec30d6e190c44086b51a222e8c684c39705c515b635b86ed0c86220468490cf240a) (ReplayFast.packedGroup 6 0xe9414286670cbe0bbc2b687af1d2a1c4e31f85e90e251ebe2b686670cbe1adc1ac863f0bd2176c84c8bc08e2714f4919456d8ada0ecc90a81d70106005c35a86b71b223a64788818f00c214f41ac863f165e0c8470c808d0d66052c014829b053e44522b6cecb1d8e14f43618ecb1cf61ad4333865f0bb615b2177c3a5002e0bbc6f68d6a85df0a141d2866b0cbe0bbc1a78dd10e250bbe1d282850f5e374417747af802e37446b7472b854227ba2b4ce9900c2444a1d2c6b7050a48540eb8083002e1ad41d28d811d123aec7268061076a037c2b4872b1dfa369c02380e5179611943d7472b9c9a075c0419107017e1c3c40e874103da162c77b45699d7639341da86b70d720f2c751837d0c862dba1d2c6b70d720f2c14283a50ad21cac335865f22e20d3c29c909a8f5f018404686b301960a6414f91128f2b018404686b30196487c14c829f22191cae142872b0d6e1ad472b8e550a7a292a395c6b70d720f2c35a83b50a72456c60445698d6e1ae41e5921503ae005c35a8d731cf6390c6848ecb00c215a4763872b08f215fc259879522e2380c8d580f5146a05023cac08d0d660814103829b0556398a39cc06104a11cae35a8dab01a619a4065857f096637c2334c08d0d721acc8a082988ad348540eb80830d6a19ac32f853d0d8636cc84d8c0d069e05fc4d581e703ca15a405f88b50fb10e9635b86b907960a1416c872b074a19a46d3808901ca11e40664669802e1acc6c88d6f1ac617e41be922a874b0a1435b86b907960e946d389f5242a29f43348e948e571ad4359872b21aa47da142c6b90d660a1404682d105320a7410982b50e72039c3764739850a0b44359808d05320a7c90a81d701061ce47448ebb1c9a01841da80df0f5e444a39cc2850d721acc04682d105320a7410982b5053e48540eb8083002e1ebc39c847d019a03943ca8d728e731adc35c83cb242a075c04187390f2a03943764795802e35ac6b186e300c20ed488947398d6a1adc7218ec70a7a168475f858b18062e7c1cb8cfc874b1adc35c83cb07490a1600b86b5050a36047518b7308be1ce423e87950af51ce61be8e8900c23aec90a81d701063bf439c881f0e221d4c77b4ba1831e3b4a3a9c0e308d202fa39cc0830e7206f43a98de296e73a8c1be80171b023aec35c86b50d6e0f2c72683b51be603940238da30d6a2d945b980171b021adc77e85610ab62d8c5b38ba10b3d37ce7518ebb0d7247c26f8d21122e2380a6f3c715017d369e35c81c693eb005c35a8d6f1ae6358c83b837d13e90a1635a82851b4e37c46f38ded9bda3a526f8cda71cee0df473d82850d721ad435b83cb08be38f40728047076a2d9429e8da31d29369e14286b51b4e37446f3c47d0af61e5422f46e588ce1b923cac04701d207d43ca4dd180c248540eb845f1ba20df46f68f0508ce379a6f6c45f008e03a429e8db3031e1e563ca807e9bcf020c76380e3017e1c4440f8739037a1d4c6f64dd1808e03a490a81d701063a747558ea501c611b429e80bf1b661c3c0c7881d00fe1edc20d84809b671ae4335865f0d6e0d1c1e3909a9b4f0a1490a86b90d6a1adc1e5845f01ca011c53e8da388fa2f2e2bd857f0b462e86289850f00fd29f603081d701060e941be8ba10e22207c39c8a7d0356069c07a920697432be475f8e511e0a037c8d94af988ce02fc07180e11c8529f6072917f0f2b10cc22d43a58d6e168435a8e9d1c7e3aac75283b50a7a162c6014285a42a075c04180171ad636146b78d7300c2038c233837d041602fc3888715103e1ffc39c875d0f2a0a141518d55074a06f46ac875381e2069a1d2c37d03ae005c35a86b71ac61d4c1da847d0af615fc1d285a30642132c6ae49198bf244d2389c0170d6a35ac6ae8d9120ee363419087128cd314f48fc86688ef314742d147538d6e168400b86b520ee36346c28d630b162e7a392d1711c111c4e3618b328cd33c4435b85a11e121ad41be91f9173e162c72b42ef802e1ad43598d7b1b0236441be85f9174245c483b40b981720b0c1608e828173465475040178172005c33482ee81730bbc8a682ef002e0b4c1d88341219e1c4c8ab8b6d2375005e8cb801705de02e40d247218ffe1c8205cc2ef22e60b5c1d683b1229e0ecc18f80b908fa48b205cc6b5011606c407691730e2602e45a581dd1ca902e66fa81d31c2d005e38980ad01720bbc00b805d0d66387c7128725011a4484167829d053e0eb41d8820521f91c9600b8713015a02e417791bb14fa3882334c9190cd11c4e8cb82ef0e2619a48da82ee8e273bec17786b50d661c4c15b83ad07620ecc18f8725011645cc0d8914f005203b414e91af23a91c9600b8e1f05763892389c2ef034a1c4c232922d05dd1c4e1778725235a1ad404581b101da00a48b982ef00ba1acc1d683b1229e0a741d9831f15f2475404280bf0e1e1c4c40e880f0e821ca40f481391be91c9600b8e251c5a387c39284671c5d1c9600b8e2d010e0bbc02e80bf20c21c4c8dd8e21101e0b5c3a9919307610bbe35a86b305de47a400b82ef112e38a435a808b036203f46ef81591d1a471c08c80870e4a3a0c8678ea11c2217e405b8779239607747758b6d88fa47123bcc46523891c96043801705de225c71486b5011606c407e8ddf02b23a348e387790df2207c3828725039e39240da80951b65)) (q (ReplayFast.packedGroup 6 0xf1615e80df076a0b7a1d2d1490eb90a162ea841684a315ec2be84950a9906c63b0873c82330f3435e83c4817f1e5c3da40b7903a1cda04dc09b1da60a14680809b1d9e0a1404d872b010e068c335865f22e60d2408c86b70d720f1c84d843f016e433c1358e11017e38447598e4703b6017c06f83b5228a444a05fc08722e637d470186e5076a1c5205bc2850cd6197c8b9809b06921adc35c83c70e5602fc8b981a3023248542b683a5213610fc392808b0d72195c35a866b0cce06c401480ed01fa072c18b80e5014e091c2e683f500fe055470381db027245643ca409b850a45cc00b809b1b023b8c75d8e0d04da09bc90a805f1d1239b41908207049e1d5c3ee870b016e06d46db80b981020354153803d012502de142809b002e36041368e8904de39b41038ee3242a45cc706805f0642093c3a7881d0ed619ac32f834f1d76068c08c86b90d6e0f2c72680df076a2b5416f8281053e2984751409b834604648b9808b0d72195c35a866b0cbe021c371826d04de0d3c1d280b7036a03a40c781b1056a06cc00e8a61063601fc05c82510136367c21e83b303f6226404386b503b61104889846508da10fc2bd8e9506422772220c0e301aa36ea21ec6570cbe1adc10183790a361aa204dc0b9074a021c73d8dd71b56398c74e91ab00820a94103824f0eae1f74385809a84a3380c6cc8dc31b3e03548cf40b7a2e60e940d180bf112e3a0c7248eb71cd2073c06f90f5040e0aec04381a3023203b407e8ddf008202dc8938251087a07a205bc0870bb602dc23d85691dcd02fe35b86b9079645cc335865f069e021c0d18119213610fc2209173074a4854372808b0d6a06c407680fd017e38f471c8dc90642081c020824f03d300643738756817f1ad404581b101fa076c90a9173074a1c1406f83b5017e444c387829f103a29843a081e902ae37341508dd28e0b0e9473d8dd71cc646ac1038a350ea51b968b98df51c0637e40e880df076a444c14f82a114c237fa371c0171af635cc37282bd0dc51b9604381b3036a45cc00b8d731aba46146aa8d59057a017c0ed803b0e52024c382881f0e221b946c24729802e0a7c1518a611add1c5686786b3116248e439646e3a2e6005c6b986e31aba358c0ed83b5234e35640778157002e45cc6ae805f010e1ad40f487450e8e203c3ff87290e2a04ec05f84b308ca11b42bf8d8c8fb7037c04386e50b2644cc3874795810e2be405f8ebf01be39423a9c0ef02ae04e22b6c56d1c0d1cae00b8d768e4b012435c89c68adb0c8473f43a580be01846fe4285802e0a141d28d5f04da389a1d2c285002e1c9414290cf0d7219ac32f86b70ea615b4136826b078e0ab4769872b16da45c41a483a48e570df435a8eb31dba14f44f782a11cc915b63a9837d050a433c00b856d0f2a1cac1348d768e57005c6b986b90d6a359c156872a8f5f0cdc0a54795802e2db483b456d802e360435b8d910c8615b23a9c285219e005c6b7826d1d3d1c966bd826d1d9d14e61ea83fc874b22d477043a3a3420a2a142c6b7050a38a47168e25242a021c1d287251c5e119c07185390c86389c71a8e1f00c2005c6af86670cbe09bc70e85e9040e176c6a3912707462f0229cce251c5e387c03080871c5248543ca85390ea61b9229cce2f01c6119c00b8d5f0e1e20743db85388f2b1ad423e91808ea7076c5d34725874a0a1470f80611c5248547488e331c5a021c71280171abe38bc07187530e1e207422f845b0f6e011c83f90810b0e38c229cc7af1c4d0e961428e2d1c52485471286b90d6e0f2c70d83a51c52387c08c866b0cbe14e421f88811e1d14e604380df03a201848f543a5850a38a470f92151c4a386c06f8e2d010e07440308e3323da47aa142c083050a3b8c7418eb70a7202dc68683a51dce038c3928ecf002e35ec1378e69040e0aec0308918874b0e9429cce831d6e005c6bd85391dce1e54734826f1d9d1e5623e80830ad21c960ea87248ad3081c07184670576018435986e5224e1c3c2ea881d0c761dac16891f505c114e67418083245e3bac2368ecf1d6e005c6bd826f1cd2081c15d80610d6e1acc77380e3224e175429c82d1246114e675b80e31cd23a84150916c874b3bac29e80b70cce197c35b863f0bd248ca177c2d10c750a16041801703ae485414283a505de36047448ebb1dfe3bdc030846b01c602fc387881d0ed61edc29c8ba101d21e5229cd18f1d750bbe14283a505de15a429c87da9233176c89348b58d660df448c47dba42a075c0418ecb1d323c24030846701c602fc387881d0f6e3b8407180171b221ebe074818f0f2b080c8be858100fe106c24245698d6e48540eb80830d720f1c29c85688e27354469e85eb1a8d14e635b86430cce197c2f48539246515b600b86b31ade0df42fc8bc68ad30ecc35a80171b223b2c74c8f0904de119c0718e750ad20a8475781fb0f2a15ea177c28505de3bfc77e86c31dfe3a24333865f0d6e15b2177c2ef074a0a143d787131d2a199c32f86b70c7e17a42ed915d17820e5c6a347138cce197c35b87128f5f48540eb8083002e19ac32f8d911d323c440748061220e14f46d9909b031e09bc18f834f1cea081c101824f0b021d5c3ee873f0fb606a42b380ed09660532177c2850cce197c35b82ef1d123bfc77e86c30adb18fc2f485db1a8d0bbe35b86b9078e) (q (ReplayFast.packedGroup 6 0x43ca84ec3bf0751426e02f91daa1330164017508d8d9e42f2845c5b90d3219ca842c0c5018618da1d2c2b905be0e946185083854e446404950818206054a83fc4c720fb11e420b4ee788e63b9a83bc2f3071e0c5a833c2cf0751418685a879c9e230e848764f0f814e072a1b7c36f062d3c2628f86b09e0b147c2cf4eff86e61c5277ec125062d3bee11c83149def1b443604eeb892a1522771c6751dc53b9e1ee84129dc71b343604ee18f020c0276ec66f0ba1243e0f0859e91f3114470d48db921e236c2a9843f11f13b4e1cb83829d9713fc3514ec78d360d22761c6d50c7d3afe36b859a9d771b4c3604eb780fa0682759c6d30b453abe174839b064d3aae1c386c09d4b0bcc18c4ea3870e0c5a750c4510a993a7e2ab90e69d3b07d42ce4e998f1e42d41444e958aae1522748c5b10c113a360fd83c89d1311442a34e838b6a00ba73dc6bd0c7939de03e84389ceb1b541e74e6d859e0eb2734c8130d45399633b86c09cc71b543604e578b6a16cc0174e559c9a1682728ca01077139360fc80cc9c9316c42e74e4785d60e12721c213052d38fe04380851c7138f640a86a29c7316a42ff4e35859e0ec2719c08708de1f32718c08901ce0332717c3d508621042716c47909a215040fc85769c5744f43814e298072036c21380689c4f16dc30445758aea389624a85469c43031406189dd0b6e18da70fc51d0b39195e1da81d10cad38760ed83210271386e24a856f0a8d35ce1ea84d71ae526ae15082091355386605381c69c2f00dc03445698b7e15a270ac5df0bc619ca708c52d0afd383602a82769c1303ec26b814c87c30f841ef86729c0f10b40344e03810a0b0c89b4dff871e0c521d1c08505860df41d14dfd90ae1ce26fcc31f029537d617983149be710d403f4df188f210626f6c4690f99378e0198421102e019a6efc7610909375e32986f3064d374e3c183b69ba316c42e64af98582082c042806122ee466c57c4dcd8b4e17226e4c37d058602dc8b78dc500260a2a6e2c37d03ae069a3afc209050e1d7c1174d5f9abe18e26e1c5b70c1d36fe31380cc9b771e5c3ac4db78baa104a6d9c14d005610426d5c1eb1b4f02548cc87429b470f6c1fe4d9f88fa27726ccc2bb0bb618726c8c2d7211136362d8860e9b1328cc12a4d85a3f611fa6c0c0fb237135ee215859323a235de6df81ea9ae711e42084d6f902e01926b5c2eb06fd359e18090df0f360eda6b1c59303d5357e31b85df0c1d27d64fa87389abb15342bf4d5981860eb2596c589097207ac596813a9aab0aec2ed8d4da13a1ce2686c7cd226134260148246981b0484119802e979712b408d4bc786e20eba5dfc13b230e06a25d3c4cb02a12e8630785b10b7e091a5b9c3b307552db61ea841895f3093c53ec31f0751292e10b8246946b1bec034489781b610ac44b49f58966175420c49ef8cf219d41bc49dd85ae18e24e3c2d70dd926ae15c9155050d257e0148105062e091a48cc3b3075122d6379865291631e7c1dc43db87b60f64339489983b21f3244bc46b0901220616b83ae904b0c94410c77b0eed1d7e3a6875e900f035401e82a7100d0d361a6814c903f0c4c40ec0550255205e37c880fa33202521a6c69b068d0d161a286650699203620d84109017076488547b3810e1eca036c05d00d9201e0409160900b0184893480380c24542400c1d5177d1ffe84684da8ff302146a647f581ba257a3f7c46923791fb615e91be8fd70b1c90847e5810237123a9c1cf0ea51f860e792008fbf073c8e640978102025a3eec2c123151f6633a907c80d30174034406580ba0192035c05d00d5019e02e8066834f020c0d3424f80c2093a143c085050d06a604181a8835b020c0d640938102024a222c087088906ae04181aa84a70184129425780c2095a12ac06104a9050602f81408277017c09d413d80be04f209fc05f027d04e602f81388887021c2214447810e111a04ac0810129026604080988517021414547d382f61eba3e8c81710151f2e40b87ca8f0f205c3c3476790421d9a00cc80f00311f3e40787ea8e9b203c3a6471f901e1c7a3e6c81d23e51eb640e87f88f4320743d6479f8f421e7a3c9c7a10f251e063d087808e6b1e8439a47c58fc21f323e0c7e10f891ed640287f48f5720143f246e1904a1b823cbc79710051e963cb87ee8f2b1e5c3ef47698f2e1f423b0c7970f811d763cb87aa8eaf1f74400474f8fba1fb23a5c7ff0fb11d1e3ff87ce8e7b1ffc3a34737903e1e92396c81f0e95194e40686528dc3201c32945558fa6155200cc6e10031195e06c805d0cad1cae04690a88e53023485546b18cea1ac2392c67521051c5633a90848b9f19dc2e743198cf20c6218dc6790635182e359860a853b023414e4295811a0a5214bc08d052d0a6604682988e230234833429b811a0a6a2a4c6b50a91183e359860e8a971ad42a5454d8d6a15322a3c6b50a8d173633b85cc8ba719dc2e945d18cee1742306c6b30c1918263598608862f19e418b431d8cf20c7218ac67906291aae33a86aa8d5f19d435746ad8cea1ab2387c3dd21151c2e026907e802f005c6c44705802e3602373c0171add1b9600b8d7a8dc705a40f546a982f6052a32bd0c900c915b60b890f880db164c215806c8ad316f4017444185521df44028768887f1b4c322443d82f2052a1e6c4d702a1) (ReplayFast.packedGroup 6 0x91a91ec8952477020c0428e46a47311f491bc2d1019948d623c84c71c5d48ce11582a8a463043c183522f86ee41ea916c01d00560ff2915c2a107894896271848b09811a2e34586810d0e3522910c69b0d321052637cc75223631ba2a0c10b0a81487e0728d90a43728cc09f5219840e0b1c12752158b7600ba395c2190e550fb6022841f0b8e0fb2909c4750a8615ea908c103234548362de844f0c11482e1c88ebaa41300848c582f3025518d610882668c6718cc0658634a40f139427584f1195948162a484568deb1bd43624dab807636aa900c1cf01be426a8fec533035147e60df86c0a3ef076c8e551f58a86117a3e3c6810f8e12f26bbc1cf01b235da8f9c0d3012947c619087de9aef05746bb8064a3df11b440251ed8ace1e5439751eb8f8612c2375c6eb090547a6103824ea3cf0a0482951e58d021a8a8f1c0db05761f3484d86f7000a01928efc20b1009462616091888e5b1cb43b651db82be073c0f751d59026437c86351cd8b5e173a8e5c2c7242d472686f8306a38f19f436251c588a218228e1c0a708c546fe10391a8a37b0e5c873514d83aa45321aec69506ba45ca6b3c2e91acd46ee8ee82e0a36f095c5198140a36b0e6c86991b3876e46c63cf882e9e1f0e4478751afa1be0c0a8d6c22504e946ae76e8314a3530aec40250cd83aa075c86651a1821203fc0e2519f899e06040a6519d840e0b2439c519788fe28d651a87ba8f63011c072807e8887119c22183eb0f4e1ec28cad08f082528b623d84128ff30314061863a8e7f0afc06a91768a83150487941a786fa0a8c39f81a7000a004c516473f8e7e43fc3b187090ff2001c04951938a7a06b2516c2b9145946460ea80f50281463e02f81dd1165462e24b918787ca19ca8c2c0c107ae015c017417182e205328c0c10709a6054a8bfc1db028145f62248574a2f3075407a8157177d425e287859a9f8f027c22f4faf83460e027bec43b0bf53b8634d86729bfb1b5c84b490386aa41da480c4951dce151a476c45108c1239e2d785cc91c7112c22f43f98722029c15843f187e20fe401748d786d601f40ce48d187360ee2467c08f011a370a454cfed1fea17e47fe48918d2245ca3f3cee10fcd21ee11c831c87530ea443d90031121223e6fe806890f7154c4474875a16e12fa1d4d00310ea0ea4480855311c521561c3831487530ea442a887b1152235a43dc3a910aa154c2a788d087530ea44738553119d0ea61d4855711da210e047808b0a950ea643d838b09663df436883a90192031c1d8857d079207cc42148f18d221aaa421c08d01163f1c80f83a106fa210c0998fae91db240c476855d11e1240e2ac8561120545ce36886aa90f7400c43d50718a22456a43ac87520e145c60ff83cea16301f40cf5071a006235c85c88a98aa223b243ac875011e022c45485530a9e20dc468907110aa152c2a68811119e155c24490b7216122a6044808b115145be30886c6a2d709042e751658a2e136a8b0c4fd22bb045c871515990361a8a882c7ab0ef94376044808b0391400e1c580890116400a85cc0c9011e022c42a857d0a9521ee43d88758aa621d27bdc2a505423dea7f1c81321be252a7bacf7505463f8a801c1fb038d3f9634790c49efb0e2c04480230036022c1b8836522093aae3da8790910f1a0c44348b78f1a1e12456d0b9105121be4378326910f0c9c351886f8de6206a42ec6791d552156047808b108f12542a643a990ba008c0a5812d0112022c8ac888710aa0ea442386bd10dd0ea6011814b018e022404583a911530e2c0f981c6908f211c1c581f3079121be43781c6908f023c04d8847114719e486e4847811e026c45188470722227c45b8ecd0d81227e044808b03ea071a423c8a31fca211c45484f5122e22b2423c68305da0224046808b072a227c8018f7d064e07843c287870386437c3ce810f076e0c0c15188469fcb21d427a887b122f07d42d148b7916e13d4454839510e922de456839510f5228e046808b1f8a401c1be901c913f1a0c176888b872a433242ac0230296221c8ac885d02a6031c44586bd07220e2c1c783a910a9221e044808b02f605d40e14855811e022400d808d22b6221c45b8855072a400c7be8281054a245c5d08fe491170224045912310df15b40e4485d8046052c0a98089011645648ae81750ada217444f915b0d7a071a42ed15d0ada022404581c70046052c8ae812510ba21bc34182e9021e04b41c5830311161ddc3bd88a3064d4576011814b111e022404581c303ea154c448515b8d261ab28acc089011605dc0be81c2a2af1f4441451558d26146436886ac91470e6c451421f843e08843395151810a0ae4459514f8b2a15f28a6c0f5213545267758456a28b021c23687cca283049c18e51378b0e15aa89ac6850d8d44ce23d8416a263084c14a512f809601fa893c6d30c7d44862f88c7aa23717bc2f58c72a233154468748239046204288ac55118bd444e2d485c89ca3394482a508d8d264232886cf6902c23d42195c0e71ecd0c8e191864b065530c62fc89aa945b0a8c51647658f2e1d92516c093145a30c2885c5e504cd441e3848094a20b04ac0e4508d8a224232841c03d210543f60198094a1f336bc0494bcb80862f2a876c5f90c3d435604682cf0199433e30590a0a19303bc07a8f52a1570c7c88e50a98212))))) (q (q (q (ReplayFast.packedGroup 6 0x33f465753a19456154450d539f84562a929cec0a5039549fe93f8d2a9967154c659539ba58e287a9ccc2e9022e0c0a9cbc553197133162a98cc4a72b068c0e253938aa62a8a684c0551a1122461b98890a723043c112831a8a2b1454357538f86ee1aba2e4c3e70b914e362ad855d19a128662a7855314314e2e8b390cb2589110611584409333156c2ae8998a63f156c98f482b905616a42fe538999fe154465a534d8aa64d3264cc55319314cfe2a9933e953b154c54e538782ea05ec0e25385803e00a40954c998a9e32629c1c3e108314e0626d937f88f215ea9bec1c5038e13ae027812a89cf139c61c84eb12ed4dc69b88c4d09ca25f29bdc0c50af9417e82f86a2a6f31404623537786d63bf29bac3671df94dce24b8672a6e3138427d899a89cf139c2808988a6df04a4122831aa6db1aac83d86930a494dae02981c8a6d30fc42e6536786c21aba651c54f0aa6328a9b2c68518a14d8e16e82db1bcd4d8624a931ca6bf0d7c87545d18b5e17429aec2e9064d4d6e1b881a0a6b3013413a53578aae4bc29aac2430ba54d2e9a59336a6a713d427c84fd12f911062208300a5f715442a98b28a5db4bb497d535187ea1732934c0a524d14d3e2d686130bf94d362a78c3aa69713dc27d8c6aa69332bc27f8c48a68f2cf42798b08a68b09249a1c2e90d060c929a0d34117d1491e9238a8f157a13cc5505247a686491c27f8a84a6872a2427c8a96a68313fc5e9533b962213e458253398aa615446015337936626142798994a4f711d42be4a95a6762abc2a78a94a4a74ce4929927b266d4cfe2a78c9ea6734d0499f9338a683322c65684ed18794cfe27184f918994cf661e855118b54cee5578a96a67331ac2708cdca66f324c2738c46a66b19f4341867f16a14cce0a68344a663140c27f8934a65f090418d51238a0613a427f8978a07f030410191229fb73f6c278850518993f6e4be84ed13353f5e7eb903f0b263f6a7ebc5890b0e3f5a7eccfd9207a162c820532d838a07240738202a657090c2e85329823621340f5532784d21aaa992c1f707954c8e34c8261264316bc2f4531f8aba2fda8d9d1b30d8d4c762f4931b88f6104298cc5190e49327698c85530a9e327298cd2f519514c5e69b85f118fd4c5640d9054a627184431f531187361c72987c5610ab63372986c2e921c54c2e2da82350b9d4c2634b8672a60f4414889530588ee1902981c39b2602163c2c183b92362434a980c39b20aa4a94408858520b6434a894c613257e44a489a52ff961e153c58852fd84564a761cd8d6697cf4a745f352fb9942153c65652f99932153c65252f7a57e44a497852f58aa2154c67b52f380b20ff2978c6130d0a1b12977c2e9101239a2976c5530aa233ea557c5510aa62aba67ec5510aa633f2559c55115654bae24586e0a5d3157436252e785d21a3437052e589ea2ada741c5d30b9e0fec74152e38daa1912970c6110c8144168828306a5bf17c461e52dd8aa6305a96dc5531a494b662d482e90d124b143be87770f561b842529112a5af08ac95bd2b720a94b562a98c0ea5a71a8c40987e321be444c2578306a5a3154c55a52cf8d9a4b22966c69b028e136a965c4f920a94b2634a83610d554b1e11592c585d20c028c3c3e3230d4b0e11291cca583138c27a8cd4a57f16b430985fa8c7b45bc31e52bd8c223b0a95dc2e925750f961f285c0a577089418052b983463baa458c8b1105d4ade1748d9aa513030c0629288a56b0a2418182e915c14ace1c482b4a393472435152b18be22a32957c133110d4ab63c78e3d8cfa38f2955c35906894aa61c4926ea54f0e5472852a587363942951c02900560a740658456a54300ac010812aa53f00a4879529d8a9e2fa294dc2e906094a660f083b8a52f19d436786c0a52b125c01743bb87761a8a949c68907361b1a948c10f03460722416c82d0d894a3e10e8d6aa51b0f941eb85cca517088410985cea5130a74016845698cf13d427c8c66a50f13d427c8c68a50b432c363528387ea239a940c61318f549fe3098d1ca4fb184c65d4c898ab61574644525189ee494293dc4e909fe30e28e4d1c9102549e624c8672a4ef158466b4d0b9a4a156c685527581c645d2939c55119e549c632a86c0a4df19d477b4e479c8e08744a5482390461a8a936c7cb097949ae1fb8462a3ab475482a482b8f6a20ac363526987f6118a933c5ef1a2549963c69052a4c70e5c8bd5261847a174a92fc4f309ea31d292ec23d0b9d496e11e82b4a4b3066c21b8196a4af01f40cc525584320b3414e525389e613d426f8c56a4a313cc26f8978a49f13a44c4524d87424704925cb570d8d49261688636a48f13cc27a8a8e9ef703748cb41a7857a069a788c6891e21303611f8c0c965b074c5964e0383ae380a6bdc0dd1af50e8e0eb83a280db0374036495f81f6257a6d5c0d31b55110e1e984429eeb3dec7ba473f81021cfa922c0e305c51b8e06c86e2a26f11a489b52258d02489290fc089243d464e0ec91929e0b07d478251218bd64482921c0d70129378e06b8de28fdf03843f747ed81be1fb23f2c0330fc93bf61c78efca3e700ec8f952418206467a885c2d52215459e1cd90d28ea7017c3a9409781a2025a3ecc6cf0fb1455604186b30d6a021c8b350718d9e41c2481c12512050dd61ba91548e230b34388523f80a2) (ReplayFast.packedGroup 6 0x19f46734ad394a62b4a9a0c5570b3d24fe1cb893e8aeb15d40664b3380ee03aa559cab3256e2cca99dd33b2681504e312862d05394c3e0e581c701fa207267dc057025532269878c8919f54dcea398c36a0e71a6c9b9468b8d16504a122c24520e54a161cb928512953b4e1408ed2a91715bca4481b70b3d52262b78eeaa90f0a841db54498a2615bc2cf529f8c4a182a93cc2a11ad5412e34b9278a03f16c48e686252082182c38894809817154c51d4a818d7a072a362ca8118162dc4a2486c4a003412c81c4fe198162bf480f8b709ef34a7c14a4f759eea40047bc82a71fc13e1e0478f86a51b4a34982845693f71ad44fd548587360e5c4eb5483872e0e024fdd3791dc127e64fc855313f5413653392b715a92b361c78121035e07224eaca7315922b344ea85ad050217fa825d04b0d864132532c39514c94d863319360a903503c3875415835e5052770c4951dc151fe140837ea8fb01642e65243807e490a4e2c2130535258e081814a927b258c4e2893d12620a047235455838e469c0e54f8787ae00ba7c2cf8516f213e45c34f8589ea5152791c2d707613c7e7918f871e3e05747c24fa18276003c3e64f2b81de04ea791cf2b1e46058c7d04f2b82ae05647954b339666154458e547b859e0a72913d227013551e60a6834aa6774cec27f94628ddf1bbc18054778f1a202429d838099cf1a2c6735073871e41ca93dd27b0a9951d616b863a9a9f11e42094a539a9e294a757c6891d5d51ce5e8839516b951c61cb83b8a893432c4a550418b623a44307821328910d3648182f306994056226845a869b0d341a24fdd9fba41041da9014a8df2bc42ad8af2a8db032c209546b945a1902a34d01d28cf40cc3619034a8cb4b144108eaea8c72bfc58284f5161121be33e886f21b1517e140941ea0e741cca21945ea8c31a649bc8672a69750ac9a5545f82420c5aa2ec39715ad4b7696e8bf2a8b719f435186f51022155c82d8e2515b9516662494578aa631b2891c3d528852ace5598aa29fb7448c7ed545589fe2dd267ed0131fd60a848064ca3994633f2a29c34b28a3041c339544fa6f20d1a6a7cd4f05022f42a26c69b24f1512e2e7866f062951263078629052916d62e7866f0b6616d418d9447824200baa22ca0d09ea2822a21c2f505ee00ba9bcc2f926f151068798145032d248e4919336a6f30bec017505fa0be25dc2818c3ca0bf13f427a897c8d9719f482f46c58d8a1b2c3428bc3072e30a237ac67d0de9478e03091e29af705a46bd534b96e20e8457e4cd3a036164c7e64c898aba334a4d3cc89134d4cde9a5933726f232b2a1fc1af0a9925ce1cb86c916ae0e0a4b4c96912e550ce34d849905f619ca98fc6c70d8a0e8498f4add8d8e2b743625431a1e607229a4d43328624d2256ed293072e2b7c2ad8adc974b2ec42a78ba4a87b1a6c875543b9726252c5514ad397a2391c5695439814e117aa1bc147068950d6092831ca68f0e5c925838295b70e5c1cd8adaa6834d1c58d4c1789ea2b62279d34117c22fcc2798c16a6834d0427c84f517b150ce6438ccb09e634b2a18c4f909ea31b2574d29315d21b1aa17d01d20220ed47e85251872e0dfa4b2c39512c9269e6458561192d26664cc89a70ac2266a273d25109cd50b65b083a115d950ae1cd8ae9872e2ba2605cc0b0ab6305aa14c7871051509e07f81010ce54f7633e93dca84b0314101542385f60d1aa10c1f10199507e4a58397251d507617582e915bd407e1d0901e8387080c0e1531fa63e2d9aa0dc5b124b9506607e81c68747082c1d15417813a071aa0ac49d0a91504e33f8ce8a823295c1d08a66957b2a842a98abc9bfb1acc6fe497392e62fca4b4c96909c625a427e896aa16307d40a3835f21615036278899292d32f94278896889c3503427084fb09ca315a5ffccc713921394677497397fe13944b949918aa23172491c99109f213f44914991941214144924981932213e427e89809323310c2828990a7cb13e42828988942f008c9f24927942e138c27e8926942f285c2788924a81f1a5c2f4540d992626542778c4689c3261427089a2a817288451484e51261502609989e6a80f19f43408cf0a80b19f43418b5aa80742040e254018bd62b1a673c68519cd4ffe1ea8414a7fb16a42fd53fb84f244bc13953f98bda35129f5c56127d54fde246848b19a14fd61b28e74a7e704cc7db463d8cfa209c31e4a318aa228c29f8c55115614b4e34092d2a7df4ed418a53ed87360eda9f5c48f215d4fa628e8eb2a7cf143c2d153e5803604ac86e53e3949e08ac56753e18ece0aa29efc07d0a3a10e29eec6870d122c929edd1b10d8d4f661cd88b125254f5e34893d58d9e146c85e53d38d9e146c2d153d1818a15fa9e7c50313192ca65948b10a79b156c41153cb8be229d29e4c45903914f1e34b8673242b16e490a53c584564b4a9e1c4e319bd4f062a889a6a77f13c44da53bd909e12fa411c67d10454eee2a98c9aa7731b541e34e3d8e3a38f441453b789d213d450b47e78fce444a220c2e908814ed6119823f005d4ece1b88e74a6bf1a6c9af508b892e422a9d8cd190aa632da9d7c1b908b94eb611f831aa60f15446664b298aa22ca2977c68325dd4b4e96984a909564c1a9d5c4fd09c6266a9d4ccf30aa232929d3c2db274b379c3a58566a74733e42a88caa99fb)) (q (ReplayFast.packedGroup 6 0xbaa8dc27304ea01f41bc4c2588fa11d471349ff93fe30941408b6a83db162c0f642df85be473aa8cc6b50d81545e2ad91c6a77b1a1c9de86c8aa2b122c343871d0aba137c9de532981de073c994551387420bb41bf529f8b6e4a7aa88c751233202e2a87c3531be954363128e26aa171afc0e25509858e0952a83cc2b16d60e8457b550581a201a2a81c2d10539397e82983951cbd53061ac94c08f971e1c3e583270ca213028d8d1b111a154061c38313079d53fe16b86368ee307b439e8770a9fb03d409d54fb81ea06a2a7cc38b038d477610f829485bf477416f54f78066019a1c0c2ed0701502637487eca2230afc88843a584120a841d24a299262502451454f582ae3d7a3aec75d0e194d9e34a93669fb30e4494b4d6381c2358a7ebcfd71fb153ce081814ca9e3012409554ef81d2080aa76c47307ba1062a75c5db233a1d643d285f2a9d311c4311432980be018419454e7a2be00642488f2aa9cb0dc49dc54e381f6053aa70c117235d537e0a3819ea377036c8dd8068a9bb0b5431a54db89164bbc2e292b6a76707cc1c593b2a9b3119c24054d780b2091aa6ac62b0bd114563498514a9a7097c0664e3d89d238f2a68d443005e047c18b54cf8aae46d2a05c3250652076c09d5157a2ae1b22495c6b51dc52496a05892b09ea2492a66ca21147613dc498540b8a0613f450d4927924e502a3ebc5670352451c3eb54cb8d6649baa64cba907422cd2a63c5b70bd152e61c394b8a98b092413954c3870e0904a5c445588aa151aa60c26104e552fe114894aa97b147474e54bb86a2436aa5cc3511be952de1c486d5079552d61fc91c3014e0e441fb82b5042600baa59c0591f0d52c63449464a95f303ca56c55317d522b634488ad21a552ae0718480a407017490154a981c60b8424087610ee951ce01a80f101b206a4a398066a94f077425c8f2aa94b023416680cc878303c40e681a884430a6414a82210c110ef61e083bd0d81528e25683eaa9431814924549f8b62182aa25d44b0f3552767fc83212039526e06d8068a9331a0487254978dfa019aa4ac687115a1c72a49d467069d51be8658288a8db0e54a1a4faf85da3ebaa33c3931045512e3c6943585d60e02a15c48b09794fd60d191c0a7931e341bf538182ae0ee29b7c5b126a14cf617586e0a4330bb41ca832483d3081c0f49218a48b0afc922528d82ae4a32995c38f28694c7e1c393f4a2571b5c8954f058d9e3c120b8c0fb02e1401e34a86cf06c6401a3b9c05f0ee543360e690cc9017020c405528d839e3caa92dc4210072019a8d0c7550dfa01940038738a29b020c8a650d78096435a8b5c04900fd3bee1c68efaa09b097c2f450418b9a4c2c1f8502b871a1b02803c51f0d5939a63408e689f8b16bc8b54f9580fa051c28b819c9e3f0bec17c85af08060fc4995937898cf319c62184ff19512cce7ca8f3b02b23eda569c55b21a5070e33b81c3071e0904a2585cf06ca0dac333866f1d764dbc81f85b48387070c4ccc391014e496a0e1c43f0385239e044808f08c1070e0e188e70991248e045808f0a991fe64cc8ca289933b9c22d41c389924b8c934930b07e61fe42d785cb0cc219b40e1852b1246105249ed34d2679248ea3689230292353c26d492386f2099c13947f989921fe4985926925c60fcc0e1849d035e1534a0a86771a9e1c3c0d786b50d2e509c49e484382920d2a3fcc5cf044a1324971884312464c2c421829b0ff2173c93492e309920fcc0e180ed0a5619dc78f85d5166615e4a47837907563f148039033203a371439d919b23123fe4135928d20223cec815805d01b62b4a599c4990d2e41040a4810506f22cca820c4992701407e1a48269069d3c7e1f9946a956713643394981a6f2513249ec6c526591fe62e7822509924b8c42187f91247491c2799349266e248c4c0945f1f091fe6985884324d24b8c26483f3038603f408185cf044a2acc2958ca30af21fe4a47837907564c6ca3447f98346173c32082250c221fe489782031e3e266437a893c96673b6c3394ab38216040c0d1852b27021a6c34b8379075640745598d4f145a519a421c5cf203e3b9c82041c3805e33ec04580890182070a264d269261613242e6866d0cce19bc2d98b33209a00bc847808b011e09444214b3389922ccc8d04add95ba4c7ca3751a1a142116a826c11d282a06bc086854d028a11242be4fe182860d2a264c4c907e616bca3544c99dd21322763c53321cd2e96316864089931324362c6bd0c8906ee0dd845e899349a498583f3005e0474264849d035e4f242a644c987e613243624ad388da380a362d31b0c811326934930b07e600bc2e78b3325c619dc0a28ad309920d7c9bc8ec720de5132264c02f0d8a117c2648145093204740da810d0cca4e043858641221609e2264c3ab0136051424c811d044a07148d0819b034619cc26e84c90c821844559904d174a3f82362c22504de117c32086110d8a051424c811d036a064c086866527011b161d5809b028a126408e81c5234206640d1867309ba1a5c559904d0d8a2e96a158ba522f62af2569cb3321412ace5598ad2966716c42e685cf208211642259491011e0334a108b32a92318a4320548f8d32098498e545b871607ec73a41a781aa069a826c6f50d96516ca3783a1209952363378661069151ce8a386f899cf) (q (ReplayFast.packedGroup 6 0x1c3a447c0030022223a24fc5d508f217947ac82bb1dd2561c0668f6701d23c4c21688571eca127c8554857810e119c781449f9ece03a4789842d0bca3d642ea8d951b2656247b091811ea2127c1908f632a12215c71451818806102477485df0baa460418f950922961bdc8e8806902aa00c40a6810728c1562620480e908f236546c9914f27a215f421c853f03fa127c70a833f02a142ae23c8ee92b0e03340748f130bca3d6415d951f0e1e135c7a89217221a24cc7b090ab1ebd561e2f28f590576175416b82d11ec23d6c042820b231220143ac919b0ec21dbcac38f6708ce0b847b28f5f0542547c3878f5709ae09bc90b8f12ab0f11e420d84090afa16042438f66893f3d442f28f591eba0aec2ea8d951b263d9c07195871ec2076c24f558785ae0ef41d6449f811e17947ac923507ae11d46ca8d931ec2561c7a9854308ae127c3189217019a03a478955879ec217947ac923507ae11d46ca8d93093e3d4490b80f506423c4ca84804d01d210cc3aa841100fe424425981550275127e6b985df07ae023c1fb840923025184083853f093d46060a99181020a385290bcf51221a485a6ddcdbb0e7156161348f5ea9571d84a555581ab023d5435481031ea6075cac1d11d1ec156060e681d31ea63dac26b90808ffb0b2c2358411082612cc26b84cf0baa3dac7b486c303be188489b874b0ff9541e1e28771876a07443b85353872202740e55337a66e417e82f93530a0a13fc4c5548589fa140c652537397d60e5c5c44a07940e2b8c9a585eb26e54d2ea838bc5072a2d42571cb4918460e545de4a07a69627de4f485eb13d727ac57a83a116d127ae1cd839715c127a6a83839b15c5133626684c50ce527664f489d913d60e8450349e9a90a27a41ca89f6aaff134426a821a92cb24fc4b28974927f24fc4a84fa5a6964dca7b9d0551691305e7b983972ada0e6c60b4f73a85a13d457983a116cd30de5fa8c1909ea30da3fdc0d90ff53dbe7b782a505423dca7b7cf6f05463e92a66cd71076a35e2492c925299955f624a8e88aaf71a6c26d4a3581ba28d4a6c557982ba04fa907d4d90bf21ee49078444aaef0b247815575949a1202a63c05328c943b616290ec92831894a63493f927e2502ab9ca5d13be08ac59a557193162fa454b8b110736459c17488ad104e20bc86f879f0eb60ee2ab7c5531a3555b61cb839b15bd55ae2bd90b9019951761cd945caad32c745c9839517e92e765ce8b27072a3002ab3c6290c7d4d96343936495c70e5c57155658d9a1912ab1c01f005a0ff29f4c1f527d15586115945eaabf098413c555d824a4372752c3551d4946c682a90bf20a53e2e8d891669e5f205482c4f198d7a40fa78bc2a505463e2a78acf171e5e3c541508f189e5f0a8c1528f2eaab71e943ac55599eae171c7b155578daa2172aaac0c707593cce047808d0c1d3cb677894349e2f3c5c79682a71e65554e773845eaaa308e4995554f871a08e415653db872e4f6ca38554d8d76144c2d14eb78a2e3adaa95c6750cf22b3ca958cc6aa9703a489755498bd626f2aa3c9290279551633b86792a875004560554181de077409d553f81ba036c75e553d840e08341805097844a43825f9cbf303f21aec84b80ccaa770aec39c52e78b4e4b9aa9cc1db1e5554ce06e925aaa5f318c92f8c3ea8171e348e0406b80d6044ca05546d809a14e2a32c6770a71502ea0584ab279d502e33b84ab188a17c465a488b89fa260a035d52f0cea19e403584090946044c44593cf8cea331a84bc573212d2fce35d85a2894719dc5f984fd279e10fc25189b6a79f13f427a89af0bd626b25f9c6772a6e10fc56185eb279e3292561cca70a06263a445c88b159d26be27a84fd135d128ea9b85eb09452a8627a84fd1361222e33a952a894713f44de406baa5e102433a806b094612ac65e44a3822612aca9b41138d761912035c10f2a5e3e5433a953900d612ac58d406b8cea19e403584ab154101ae08784dd00fa4d6c34695332a5e3e5444585a70cea0ba4a32806b1ad2176c6c782d7158635e43bb86e109462fcc1ca8b9080d7043c26e807d26b6055420d803500d61bf43a385090946044ca0554658d7619d416a863f0956331a9adc1f326b5502e346807d2a66043c26e86bb0cea502c0ce812d28da39f416a863f04f63544619822528c951b61248278a8170ba4346841b00fa54cc087952f1f2a222c2d381550d7e1aec33a86e110121ddc3c2946d2816424437e806b1ad20b3413486451ae235b41568d650542293aa36c249158719d433c92bb2a35222e08784dd0cee19d433c8cb715862d1c25182e90d1a222c1b88c2117760e54a36819903c20ee43cd879d10121e1c2ec9218a8db0e5417486bf025a4e1c19381a30f0a1e34a36488b8cea19dc5a3868d0cf22b0c174819d034204b40f081f31842222c5dd4f9586be3e52a9cc5eb2a721aec3229536aa73043c26e807d0cee1aec27a95390c8a345aa9cc6bb03ea066426b859eaa6f19dca9accb50bd632eaa99d52f080a043ca9986bf21b954ce066809f28421afc0e5553184ba09e2a97c4ab0d761914648552d89fa2672a95c117139154a635d81fd0b4544460719110aa4f1a641a7438585d60a041c2552586ca4ee2a91c373078d5486829827d0559547e263870e87c70f8c29f8456aa3b509c01749819302) (ReplayFast.packedGroup 6 0x135c8a74de7835a188c0818f5303ae45347ac80610106041c08290991b2a364c6f38df11ed63d9c2338f6509ae3854a764df188d23d9a0d6c1ad0c4756947b341ad9eda040c7a981d7229a3d640308083213206b40f78de70e96188c25981031ea6075c26b84cf1ed63da436191371ecd188e0818f53010642640eb914d1eb201840f788b30eae188c7b585db0d864264a7485f72899188e0158df083df0414081847108de3dac7b290a329d906b67b6914d1eb2018408185d52b121a5c34c8151289a561c2fb85d51eda3d4c0eb8083213222cc6f3875721fe1cf431186c31ed630940aa81d701da008c066857f0afa14b42c081fd035a3d541cb81eea89b040c7a981d7229a3d6484c8029289956262ea8f6d02063d4c0eb914d1eb2041c0829099005236546c986730b6e513614e8f5b2b0e477a8a6d58f020e04140148d951b26099c2f3c5e10bce19ca84cd5b7213236546c995891eca4534300c02b0052442c2f2860105f65132ac4d0992b72562417d95b7213200ac6ca8d9305960b0c7b68f5b0bca180ca26d44d229d56e621d95b721320adc01482672216389a8a6d14d1ed956de15b8029053a3d6c15c8f5ca13342647ac514988ee18048a455b583be560419a8f60ab671c043b087f4ab63074c399512d88d60b2c8bb43ed8836164cad2848687a30aec0228f5501be11ec0e78061086a1cdc2ea84131dce41fc1e883d51eca3dac7b191450f460fb239bc2bb01be073c10387390ea21d5489687370e9656c47b58469231e162c8ef80871eb63d94302870f214212cc2968566ab6311ec263923508223d8c1e883ec9b1303640b480668a8315041ea83dd08c1150623c80451eaa353c20884b3098e135c7b48f510a823d642f28f6d229a3d9c2358d88a29b0afc7ae4d89839e017cad2859308523e8424245419b123d9c0228f552132353c2ea8479082212cc26b8f51039e486c7b095a523be45347ad85411ea536267b380451eaa11e420884d71ea2073c2598d4f0baa02f42358f6d24363d8416b8eef1b11486e190921b2a1156be010807eab5b057c7b455a581ba0384ad255ab92524742a55c2c9295556a62db86050bd155662169558ab4f037c06d95a59eaa01147895595857e0b8aac4d58d1ec155662349202a46f133c29451a98e5a3c4a8b4c0851eb5271e77480cd21aa0b4c7ad8f591eba021410589c701b646a4ac4842d1ecd454e2f2914f88f61062864c46707a61112022c0450e5b09b47af40459ece454c8a790c91eb63d647ae80e32422082c1608f631eae556402282a12b221cb4117514fa29e454eaca804d01d245a28a7cf591eda3d8c8a98f69084648448a751539eda3d8c7ac9153229e107c7b35153832203a421a912ea29f3d5caac94ea9b13362409f50cf898e453a864c47b01d2023491b49c79dd2176c4e38f6c8ffb0b347ad80851eba0b547b6805f056e032c071846b0e32454c3cb91470c3a18842fc86c31eca3dac2bf852d0a863d4c864837d035914067b6846b01c6175415b80cb096610243fe8f5100be076c12b8f59059a17847ad91510eae187431085f90d863d947b590cf098e140212bc1db00be0c848db91770dbe466c0098256a36f003c00891b68ffb10343fe4501ab4612cc26b8f510a863d4c7ae8f69010a0adc7b381d500be038c93a86eb0a024532ad1d5871ed90d067a883411ec151460829450ab4312cc9c15223a44615f2acfcd951b26119c2348f651ed655fca76528982aa05740a58f50923312cc7aa85171ed206642c984d71ed611a40e9856a85bf0ae4150891905bd47fe21780db0dee1edc8e881691eaa0cac23485872b251f6e26b8f6a8e6711a48ff45418a823d72303cf5f04d23d5a2a0c54108f243546ca8d930fb63d9438785432512135487986070e651f6e23c90d5019e0b3c02f808708ce1c6405f87db1ed248d42638f6308220f4c222802d0bee0a723edc05f02be1f6aaced2111ead3e863dd87b722be3e82a27c073289e56740bdc17b1ebd127e05780bb08ce11a42358f651ed63db4a76849f1eb9513e0c18f5ea1330aec7ae40739ece05fc0a3846708d63d947b6808f07ba53b438790990d321794039944eab3b068419b8f591e26051c0aa831f015e11947b48d951b26068419d8331066a3d847b3842b23a24e0c37b85d52296542284cc465011e11a42358f6b1eda0f7420880791b210f6e1ed9098a2c73da40c09162ab3700dcacb55998026093aacbc0dd00d156560c78f5eab27038c242559185420b82ac7c3371ebd1d9616282870eca1872ac6c3331ebd477e04291de8fbb0a843ee558b8a864282ac4c0ad0bb646243ac87972b1217e48c08f64ab133664ac3c46b1ecd55de2ed82bb040a02140088f5b1aaa1ce4167829f0eb20a643cb85f70c39081615d8061100a45b4102820b053e1ca47ad54ab8bb6223cabb521184de3d7a8c0c5db01763d9c23994ab2b0e3d848c090d51eb648448c4558783be075c7b585431ea552ae1ee847308ae17dc2408d9923e31d5c3df51819ece11cc2ed80bb057609248c08f53039a07540ec8f551ea23dac26b91f102a20c7c12a9211a9561d628f8c0e902f609e28c0c5431ed607740e98f511eaa030c774942124223d7a855cf670baa0aec4478ee900c636546c98f0308d611a47b68f6b093e3d540758d911ec247c47a884d72302)))) (q (q (ReplayFast.packedGroup 6 0xc843b98f60815f0e9405780bb08ca05042ea80bf1ea24264076802b23a2106c20884b3027642448d08f590bca568a1d2c0630176119405f8f5101da1bdc89e914b027612cc7b38467093e3d941d28f5901d605042ea813d017e3d4419091891ec243547ad414182823d9a1d1cd910eb1050601581410826106405f83a31ed6131c36f8f13221a271c05d8f131ed2569420d91d10e021d842c68484938f00ac0a0841907463dac26380bf0dbe3c4c88695a50826106c2598f5101da2206ad5813a8dbf00ac0a0841907463dac2638f69082612cc05f8f5101da01141a18f55039e04ec397876107d90e8ead2802b0282104c20d8419096602fc7a8805f2132077423483a31e2601141a18f551f421fba1d1c02b0282104c20d8419096602fc7a8909901da0e8c09d909b2122000ca4b43a380560504209841b027a0c7c05f8f51221a05742188f5f1eaa3d8c01c86df1eb20c841d18f611eda1dce1df88808dbf42648288f5b010a480a0a0c13d063e02fc7a8909901da007401480cb018a119423c847308f6099c7b58f651ece3db47ac81dd010e56941908f611ebe050484d8155074601fc88e8f1302ba3d521d1cf5108360d0ca558f1282833d9cad280bf1ea2017c23284791ed6077484c84731eca021c3e686f7027a00ac2598133097210547b48431086a3d8c92d8f12827b02fc7a8805f213203b4015813d08ca11e42398f6b1eca3d9c0ee80872b4a1c6436f87610966050420a841b29b1050609e84791ed602fc7a8846503ba3d9cad280ed213211cc7b280870dbe1dcc0aa805f0e321d84459875708f63db4062801d0baa101c03f8f13085a12142ae8620827b3d9c0158141082202fc7a883a31ed6131c7b486011e2604f47ae4601808a15040af8f54827b00ac0a0841107463dac2638f69017e04f4848910d08561bf41f143a3ab4a00ac0a084130baa104424c84b3017e3d4484c80ed1b2a364c0ee84690dbe020c8db8f531eb204242f34141817e106c0a090910dfa0e8c7898f5d07c644342188e291ec50f8ead391d0874b02fc0148d951b2611ac2348f6d1ed6442c30082fb2b160f8c08643a382821cbc3b08045086a3d547b383ed1ed107bea4d8007049d050620d80bf1ea200ac6ca8d93074a3d840a080ad017607740e781d51ed63d547a980450212042c78981ef1eb204f420c83a31c2a0cac3acc9c71ed904f605f8f5101da12cc263910d02790e8e84c802b0832175412a87590ec2488a0f7c0ad05a607ba0a0c3a51ec2106c05f8f51213203b40158141027212cc1a184191e261754886815d1c5e3d547af8f631ece00e4ad2849f07463d6490185e50666190444143a5883602fc7a8909901da00ac0ed917f027212cc20c85d506863c4c886815d1c5e3d547b18f67093e00e4ad283a31eb21794901864104c2220a1d1c88f10050d0e02284352b5a3d520f7c023019a02fc7a880ed005636546c981dd039e07547b58f551ea6011471681091e26179c20c84130966131c20d910d2a8e47420d6c26708320c7c2599190820f0c8412740bfa13203b40158d951b26040c08281071ea6020c05f81ad03de3db416b82d105aa3d747b08f5b1eb2569c1be80610686428c7b58ab31eca464c2369138868707bc9028f6c83df3d741a18f5907463c4c02e81031ea602fc1698f61059a3d6cad380ed04be07bc70143a382063d4c05f83431eb20b4c7b082cd1eb60df47b080451eaa0ed4ad383a504d63d5a1a1d5a7035a040c7a9808306863dac23883a31e26176cad391bf2b390e8e0d6806102063d4c041909922ee1bec05f80cb074652ac20d8db3099e20362178f68874700ac0aa8145101a47421a1d58700c2569c0d681031ea6020c84c88b30dd20d0c7b083a31e2601143f68f54874706b40818f530106426405f80cb0056135c20c84110baa106c7814343ab4e55da0d6c0bf0196030c0818f53004602ec0ec81cd03ae3dac7aa8f611b2201147b689c71e2502fe0818f530056008c8a68f59017e033406783431eda0e8c7b28f5d035a07647b584d70822106c8c041ad804602fc0668d5d1eaa0cac1a18f6d1eba11ac06781ad1ec245347ac81031ea6020c6f382049abb0d0c7b695871ab9379e1a18f6d229a176c7ac4d5d82063d4c0e6914d1eb20d0c7b685db229a3d640818f530106426401180bf019a033c0d68de71ec10e8e0d68f61074605241d843a386863db4237843b004602fc06680cf035a3d848a68f5902063d4c0839099005610642ea90ff1aba3daa1a1c1ad1ec2041c082802b1b2a364c8a483430ce60ec40a483a2868706b41a18f60a40b364c6ca8105020e38528a4c0bf035a3d8408381051b2a364c70a9474a1ff020c0ec8de79dde200a1d1c5b7229d0d0e1a183b0817f45347ac86231bce3d6c232806102063d4c041909908f211cc23d8f6b1eca3db40ec853d0bf21c6405f83a29bcf06b47b08de71ebe0cd4ac04de788e6040c7a9914d1eb200a414e8f6508ca020c84c80610e3202fc2fb83a30a7a11e47b543a388ca111a0d6c1ad08f606b408381051b2a364c70a802b035a428c0d6862302063d4c8a68f590056041408391491bce43fc07680291b2a364c7b583a31eca464c1be8f5b053a180c33984d9229d0e8e7a9920500c217dc30283a31eb545266ca8d9321463dac2368f651567453c8a48ab2a147) (q (ReplayFast.packedGroup 6 0x10841329203111e1bdc37f8087002217548a587d50dd23d9477394ed049e11cc18f90d5019a3d8416883211eda3d7c7a8924502961aa41cd8918827f082c7ad808d1ece04247ae80af1eb20aec0228f132b4e01741ea813f22ee021c7b2847321aa03347b082d11eda08142ea8501111e106c3874205815e3d642ed88da827f082c7ad808d1ece3d741a0813f0826435406684111ec20b44280413f868204247ae80af1eb2569c2398f65010e0a2c20a85d5027e08147b0428b808a3c4c02e8f5d2b4e02bc7ac82bb08e63d9423c8f6b228a1dac17183b304163d6c259828b1cda3d82145cf5d015e3d6415d95a7008a3c4c02e810908e63d9404387190f2a11e47b591450ed63d9c23d8f6d05c60ecc36187ed226e15ac7af8f551ed216040c9942484173d9c0848f5d015e3d6415d80451e26569c02e80850416477c8a891770baa1d8c3ab86fb04ca3d8c1ea83411dce28b42098f651eda032c2fc91110516187c1d9839715f23d821a0c0451e263d740578f591ece1bec1328f63083610c409e426580721084acb41ad839e3d5209fc1091eba02bc7ac82bb008a3c4cad3805d015a20144018007063e0c8488783411ea104267b38df11ed63d740578f590576569c0228f13027e04240768f6108d6119c7b68f65011e3642084c3a5246a131c7b18f67008a3c4c05d8f5d015e3d6423384211eca0424a76413f815a06b409f814c835b02b4a278153027f135c1d240af835a04fc7ae8f67059a3d6cad380451e2610b42a0825f1eae3b9c05741ad827e0b547b68f5d1ece11ac1668f5b010a0b4c7b082b7018e569c0228f13015a106c2a08f57042206b47b580bf0baa102413281531ea2076c3fe41ad808a3c4c02e80ad03be55643e680310f6e06b22a0c03700d21bfc3748540815f08447ae80451e2604fc15b80cb018e02b47b280af1c523d8c02c846f87aa00ba09fc13f1ecd106677480cc828311bc7af413f9dd203340a080451e263d7405685e508f211cc2078f6d1ed63d941308153083204fa2a0c2b92b2111beada841983ba3d421f6c03907c7108451a43d1a5123d521a1c42b0b0e465a1a0c15502950b3e3ed8f50835b00bc1ea83dd1ec63d9420f94d880e70afc8bb40459eba3d9c2c680451eaa02b41678f51035a0d043ba8761233e3da421495930fde3dac26b815300e605321a0c0451eaa02b43f68f611ebe05fc8d142cf859e01147aa81cf05760184ad3834106863da421a83e311661ba43f68f611ebe55dc1378f6d07a23d5a1f1c46708d23d94a8f8f6a86870d040228f55039e0aec03095a71dd210a43998f6b0c0201ec1a1846b1eda36441f68f6128121efa1a1c2bb00c241e21a0c0451eaa073c15d80612b4e021c05a80111eca0f7423983411ed210a40af95930f763e848cd89f48683021c7b280851eb602d40228f55039e0aecad384350e1e3b9c25985d5236e095c18f8e351ec10b3e90880451eaa164c7b4858b1ed616041248273032a131c21a8524835b01147aa80ad0b16164c8b18f6a82833d74ad3847b08e63db47b28141042208647ab8c311eb505062398f6508f23dac23d8f6d04ce05048d4813f885a04fa0a0c1dd03be0d0209fc05d010e0afc2329274817f04fc7b4842b08f201746ca8d931eba050420c84d72afe3d4488683e30dee1bec89e82cf035a3d4c04580bf01990b3ead282d3059a0b547b08f5b1eda076c042912c82830f547b1803907ba3d9409f8f69085628d209fd235085a131c7b194ed007228d47b240bf828213740568f5d1ebe02fc0aa87af221902fe1348f570dfe1ba405682cf1ec204fc7a883370fa602fc0e88f54827f1bdc1678f6104d23d5c37f86e9227a03146ca8d9303b602fc18f8339065e568409f40bf819e030c05f826720a2567c7ad832b24563d52167c0c304d23d5c067833320a20b7c7ad41418c0e00dc0678068827b0aecad380ad0df6466c8e881ef02aa37e488641098576569c2ea885721563d92076cf5103b6485a05fc05d20a218d47ad8f57010a0b0c01b910e815f52947ad86ff0dd21bdc3d6805d1dd2033416a82d31eba3db47b095a708de38ccaca839f21d902b605f8f5100be42646ca8d93027a05042ea80af015a3d642f28f6d01da3d4c04181d50c4622cc374875702123d847ae959502770e6c3104109828202b47ac825f1dde04f2076c1090216179a056c3431e2605042ea813d063e02fc7a8802b064203b47b08f5f015a07740e781311ed63d5423c83bf20ce3d6c8c4914b0dee474420d8411098e2032076cf5d017e3d4409e8f5f06423d841a18f13015e05042ea909901da00acad3854108f60b3c1df8f5502ba4684848813b0966104420d888f1e050b3e0a09099015e175405f8f51027a0c847b082cf14f91506ad380af017e3d4409e83211ec255dc7b642cf859e3d747ad95a723bd0d0e09e80bf1ea21b7c2c68141015e02fc7a880451eaa073c7b395a50baa36546c98f5f04de3d747ab91bf2aee020c7b68f530bc6177c86040af815e3c4c09e80bf1ea20d0c2a086df9ec20c842c6c72d1eb115060578f1308ca008c2a080cd05ae568a2a0c07b0a820e967b384691ed50d0e0578f13008a3d540a085d5017e3d441a1815f29ea3da4136826f2b0e3d747ac8f571ece1cdc7b640af827a0c7c05f8f51005202bc0ae95871ebe3d547b6910b1eb2) (ReplayFast.packedGroup 6 0x2afc1c782190d2e337c1058699167e19ec33286a3102242dc9978125136a32bc0999224849f1a5c34c8b3f05d219ec66f820b04321a8c40990df25860c0210cc69719be082c7348699167e1a5c66f8d1b049e2afc651820b25ae28f410c8d2a850b16a4977421b984a15f210cc3910fe2346c10d90970431095e17494e110264162127c69719be082c34c8b3f20aa328c34b8cdf0416204c69587f10f860e3c34b8cdf195e122c68d8665043612c49c882188437346c1f390a708b6470c693843b147a38e41408bb284331f8c8898d2708a25432105c4e3195d0816228860e83d319bc3308346835b08f48e6414b88d2077c3e641418716398a039c0df00e504f649f896507360e844a9413b81de0c840f4410986421d4c519950881db0e2c1e540bf809237ca058c0e11bd902be1c394ba815b31bc8908c82808b18cc31c84770c1d00c67ae8031057a3d8415c8f5b057e3db415d8f592b1a4192018c109015e033c0228f13006202c405f832b093e11a40568f6b1eb2131c07695831ebd02fe02280eb015d02c6018831f01623d6405f84691ed602ec0848f51015e033c0228f1301d6127c49984c7221902fe0848f51015e0114789832b1eaa1f7c7ae40b19ece02b60228f1308d211ac7b58f6d0bca02fa018c13d1eb204ec0848f51015e030c0228f13006205747af8f5506664272018c1091ea200c40d68031027604f47ac80ad067a02bc19581091ea207747b581d51ea601147898d951b2602fc71685e6815b02bc09d813d1eb23d7406780c3008a3c4c0568f5b05be181a056c1f720cd00c609d813d1eb202c405780cf008a3c4c02e910f006200e401b80ad1ec502c60848f51015e033c06180451e2636546c980850162000c0078f5b00ca086437b8729227a04e49a983bd14f904f609d80451e2604247a8813d1ebe05747aa83bf029504f609d81091ea201147898205076604f437e820b0e7a3d540e787fa827b02bc06780451e2601940a080030279082e1df8f5e840b04ec0a5cd59015d050605781091ea2073c7aa832b03ba3dac06780451e26496c8e88f63085648d47b4413d9eba04247a880af019e03140228f1300ba1f348bb910f23c61bdc8cd80070966474439c841b050904ee7ae80af019e0114789805d02123d447b081db027645dc8cd915f0f9a1bdc09e80c502823d8c0a58f590642200c08385d5002645fc2598b6c829704f40848f511ec2076c0228f1300ba02bc067813b0f9a1bdc0a08f63029600c401b80ad9eae084405780c1015a11ba0a5c13d02123d447b081db008a3c4c02e80af019e04ec3e686f7015a443c9448f5504160caa0a0c0451e2600e40a0413b827a3d840848f51015a0214043800300223d6c7b2813b1eae084ca598f6302821bdc8a581072b0a3d620a0c0af019e011478980ad04ca019419583d0827701141128275015e3d8409e81411eaa0cac0228f13010a3d6c00181091ea2033c82885d50276058421680690dee1bfc3d686e90e9e179417185f51eda190431092a5110504ee2ea80451e26003c0848f5103b602bc06791cf040a1bdc37f87ad0dd217947b6813b248905060228f13000604247a8815d0cad04f60848f511ec2076c05780cf008a3c4c056831f027a3d640a08085010e003c7ad8f650432052c7b194b31eae086c1958f5502ba081210dc0ad010a3d6c10c80871eca02bca598f57001e000c18f81091ea2076c06780c5008a3c4c102910d04161bdc89e917f096638ba105c0451e2602bc0678e06840b04e449491ce82973d740a0800f063e04247a880af008a3c4c0a5832b1eaa0ed45a5414b815e033c0228f130842052c0bdc7010ec212020a5c04504ca3c4a0a0c1091ea2076c05780cf008a3c4c02e87cd0dee1d040a5814104ca3d8a0a5c1091ea2076c05780451e260cac7aa8f5d076a1fea0a0c1091ea2076c0228f13015e033c06080ad1b2a364c7af832f067205047ab8037085a480a0a0c21107b504f60848f511ec2076c05780cf008a3c4c8e5831f02123d447b081db015e033c06280451e2644340ae8f55065604f40a08e2f1ec5050601c82650842480c37b80112296093a09ec0451e2602bc0848f51221a09247b081db019e030c06080ad1b2a364c259869b0fd6095c1a78f530baa19c487984c70a8e24041ee841b08624de4018805b0476480c8ee9168821304242678f69008a3c4c217810909ae3dac2678f69008a3c4c7ae81411eb202bc067813d0f763d9c234858708fd050605681412b1e052a0a0cf5d021202bc06780c30182011478980ad1b2a364c0a384cf09a6136426b8f6904363dac133910b0baa10347b6802f08e20afc01891ff0f5a18841a186c306563d845e381a0827f13a427a8be482130114056814d015e05ec07540af827e02bc23c81411ed502be0228f13027e02bc7a881db1ec2042414540af840a3d9c7ae80af1eb20aec0228f13015a054c0a6831f02aa082c37b914b049e095400385d529da2db47b283e31ec5082e1028f67008a3c4c7ae95a704ca47447b1841b23b108161028f61027e04240228f1304163d44145c1d503ba3d4c7b5808b0745082e7b38109015e3d647ae95a7008a3c4c26784d71ed23dac2158587027a1eec23f4205827e076c0ef82ce827f3d9c0848f5d015e3d6415d80451e26569c056820b1eb6023409f8f630072))) (q (ReplayFast.packedGroup 6 0x271e669901c935f16bc984430585d60c124d3cfcb1f52057479842d385a6099a1abc3571be91e0e3c183249347049475b496585da20223aec03f07d61d7404a46478b4a191c8b7860a927f08143368ea092530e5c86c88231036161449449338a064362494c79f28e124664568827105e437c3c6879f051251c48bc948292033f8c86c47fb83d217a23f5c4e923c91dc63b887ec865b0b5c861838b065a450c73a432d865a1aec33c87fb05ae1fac861838b039603f423e89011232484c6af84611c6a33ec1ad83ce923319dc35d867927ce55343d68462920347d49e8432d85ae0cb41d8433d987e13f44bf432d85ae1fac861838b0396469c23e832d0afa1b5c360432d85ae1fac861838b039603f487987fb234e022c7318d9f1c423b8419e832d081a27ec0248e0c91cb2e4c2a98bb2911f2e442a98bb090ef331c42bc5531a51213669585531991203623e8d9f0b1a51d23fec1cf03d51fee16b8d9101161faea7c83ac8fc705945e547db82c651ca3eac66f05f60be49b447d38d9a18fa3d7c3f50ba51eb602b92a107f91e560488f6f1f460a9c7d5477587c210423b9c029005a3a0c1fe47638252048490a475980ae368a39bc39507422f8a399c1651ac621345e5410182024a52138c35f04e117f62fe8eab06fd1636369863484e31a5c13090eb028e19c4335865d0cde1034a3080710b1a09c2396cadb15dd0ace3078459056502b6056872d0be217bc698472da7f234ea36fc02d052a0a6c168920c8d5f1b34917465786d64caa31ac6b30d81188e820930b1cae0fc49aa45218a421a54357461fa58a432c94946078c5236fa300c38d28860c6a2fccedd21ed0d561c394b900aa52ea18cc2f306aa049c18c45ab872207122c6c055009606722b5c2f306aa50f22a0c38d0472543a25fd207097e13f42818c8a8a0326bc5614475811e11d406644bfa40e337490384f71925127e7da8f9302b23ce2237c55919e10f8e667855d19e90f6e67c938d1a210f4668e855b1a8d0d0e1a189b3132a137c4d143a596660e947c181671e410e960b0815b1e350d0e1a193ab13150d0e27a924e8683198c3388348865f1b5c1c58e8c850f0b048ef424f83460df42a6843b2251086e33c902a84171c7c08d4135849e082c34b86990d22198c09a82870686086c5c3832f21b2204c3c683408437198c34c86970416093c09a821b050e0d0c34884e321b2204482d83a507a2434a1d2c20b0cc61a6434b824f026a0a1c1a186910aae0e941e8c3a12506070c5d743a5850e198c2a481a30a8e082c10d84e321b220443bd86650d321a5c1278135068619843658611074a0f441249343064629b4099937712b50f469419480874b138c86c940b10250d0e6528ba929924b0486c88231026155c3c693f50a910a1e09a93a90d2e1a44143832fa506494a143c20b21b2204482d821b049e19ec0d682870ac2439c1d08551170d0a1e5158b9f1022416c409878d07421b1ca89861104fa0a04a4f8cf684371a5c09a8cd50d224a0c0e18cda826b093c10586970cf619942ea81350f0a1e6c40988270d46415c10d88e519164eac9bb8aa505d22e541d08327064a1b1c8698801059211c414393b317f10a1e5e4947101be46fc8ef941e843719ec351866509c641644c59377152e0ba40d883a1170d06c619384b921a504d6127820b0d2e19ec3c6832f0686086c17683a1074a138c24590d910de208c3658809102204dc09a85610b5216ac3bd83250592544c8e08287036206a21d2c24f0416086c1d082ed0d2e0d0c3c686630aa233341d281552382068c2a483d10aae22b21e8c80101ea2efa1d2c697049e082c1d082ed2756266c43788230d9604c409784710fae470210dc6970416093c1a183a5043615445cf421b849e1a5c3328b9509c6122c10d8bad0b524bbc9bb8a6c874b1a5c105824f065e0d0c1d28b9513e2122c85c820b0d2e4eac86c8811216e093c33d866312b6029c0998257097e29b42f88557159a2de42a3844d29690e9634b930704161a5c9d590d9049e0e942b08b9e874b122c40890b70cf612fc09993c08687437c6458343192e269c2478b870cf6199417683a10672455c4c585c512964ddc54b434399161e343318b8707420ce44c58343152e50d40d183a3a4f615221a1c66526ed0ce61d082ed026613c4437432f8f1a437c127820b0d2e4b1c1978a970672086c654832b170d0ce66458665192e0d0c2788338868719ec33290d9102242dc9f58339a6ee262a197c24f21be4b1c3c68697065e2a942718aaf049e082c331834114d90cbe197820b09c6436440890b709161fc43c6824f0d2e1a64348867b0cc21994331833904360d045d693770a4e256c09984bf0aae50542a3814f08763edc9fe83650d860eac7dc4341a3820e840d18e9510450ce62a88b9f2a260e8413e82810d964bd4308860a865f093c105878d0d2e1544666821b19b22e54195c2812a250b7e0f281e308e24e9a167c39b05174b84365424f8d321a5c58f820b1622138c1278b350be22cec5d2828b04362ca2145d2e321b2204c3f18b3905160e4405391c3056a0f9c112911285172ce457990d910361e7c409878d10ee21e44ef8adf2ada0eac14c8ed328e20a045e486cb2016073416d861524e9093e34c86912506070c59d421b8d2e198c10d8e888433500c0cb420b849e) (q (ReplayFast.packedGroup 6 0x4d3431882ed10de31148e088010aa203d43eb51cf84724382854c1f51607071488b819a8c632bfc2a88b028c5f18bc31880cc9ecb42a439b84e123be2df417691ce8e6f3d9439b8aeaa1530dac85492530a460eac8ef8737203942a69bb8125071e07d485481c49aef00dc6bb47379eca1cdc5af51e38c5e11cc71351df96162c245758ad716062c042b08ae29ecb3d941ca945d1615087e10f829aa39f320c62a92af1305472e06182d500fe09d28dbcb7f235e45ea89cd139256d06760a9819ca35f2a3c1158a12a353113c4fa51a7843a4b1a8d1c679071e18d28d0c55317b1467e2a98c68a32f09f41fc51958aa6318a8c9c55316f146461c58ee2a3034ecc99b4f859f0a2dfa8bfd3b312a945e692f8c62a2df0e2ca6551698b5231fa43dc365070e08e443d827b1cb60f3a8b1cb0b25ae285222ad0ab08aa00ba8a8c233276a16f4860514d8252511a8a5c0fb02994526a28814ca28b1994355514386ce0e1c36b81ff079144e611290e092231b5c1c58910a26f045c87251218262077c443511d844a392288ac1a31ead444e8a586f729353dee0198f7aa2230904724510f872a521c829510d87220ab23f3c2e90fcd43861c890e0a21752747db4875891604cc43a5101a38a19b474450ff89e2436287bc1f7282d43b602b936aa1d7182430782d123b9433e11287ae944b1464349938e94374edc51284e3143541ce0158fa1181a543a20ccd1505022ea2064c4190e1e032422d44198832022412f8077081e033220cc25f00ee41cc20c50cba62e352a861c08b019941ce064847308b9126635d859a84c734a49438caa819309b4135804d08660f541318499086601341ea826b27fe104c06480cb018a01fc0a390c284c710cc02683d504d6098c83984130192032c861c77304cd41ce219804d07aa09ac24cd1cd07f9098e219804d04c601fc026843304b20f54130919527fe1264a3584131a9e4b3428c851322fa3ec483990c299eb33d42a88ca6a187340c2a78d1ca0e717bc694854f1a1d3ec662e85511889178688a8c4684c70f542199221009a519406080c526f2104c208834904c617848808fb0964f4b046464621a13247c423582bf0c4129363408b268127119c23f8a4d01253ece1d08b6e9f6341cc4c04343897e0d0a7cfcf9f1f660ed47d850c18d6a19cc855c49d215516ae0fa85aaa157126c01750a396b230cc1ca8bcca13b073c6b1509988d6121284bc5b121273d6c51641fd83fa03aa843cbb9183e46f469e44dfa0ae34a467784df198d22060b08880a1074144305487b871a21ea83bd27f1a45419e271940ca0cb1274086505da10e503a820c08d247122660418898a057415482e9292961b353c843494f809254724a3c49509b525164a28b0d129e138c4a34b0d89ca13f45924945928a2c342788b1a9fc711ac93a4f179e2e00c27ecc3ab20353eae1f790149f4700d406c816300c915d62ba8d509f430d4c83b4f8386ca516a7b8c6650cde17a27b7c29104453db62288e269ed7068c7b14f698d0a156c36447838f060ee27b3c3950f163d5a325c64b235d3d96a2e8b809ec7512c1dc4f5f8d7a166c2d185571ebd3d8635e879b104e0ee453391bc9ebf07847c54f5d97ae17c46024f5b8c62389a7acc231047600ba533c1e1268129561cd839714a929965328a7294af299c8e08a569eaf0e541c04f5583b6486a7a9d2b1159d3d462a98d2a9e4319bc17d93689e3734a427b8cc69e274ab4755482d905a436248cc39505da24648b34f038ade2802777c26d069d0b0e16382c31fd93b86a3791bc9dbb08949314ae3872e208a4f5c9eb15c53a560d18e949d570e5ca1a4a3387020dfc6378a3323113a3608281529ceb19bc332866b0ce2087c92a95030bd139b62358f7a891f123c2b084bc9cd30e8438e4e638742434a593c6830cfa2c9a499c1e7126517e612085f88fb707343ed4107858e041a71ac1cf2af138ce34392e89c5b0e2c9924e298712548a710c0db23a138760ec91fc99ef19b467b41a783ae069a290c42d2b350d8e1b185209c1b0ddc98c40bf831602fa703c479219d380e1b595509bf31acc7ec4df5aa6e4f3a6f8c0d129ed37b601995049bcf05e4a774dbf8a3a54a223bc477294136560ad94a68d171a7c3454d938d6611ec35a90a129fe026a6afc6b52126026a6aec69b241116d61c785b499f30beca2940d581aa420a67bc49b26c1337635c945499a71af4a45406d82d201b24afc01d12bd28ae35a8ee08d1719f434544e19456138262dc4f52755312e6258c610aba316a666d1ed1e55325e387845e98df0754a7e4c31a2be466cacc8e1c978f084c3944b2d82be2cb238bc1df0e2d2efe1fa845a94031b4c2cd4933a8e228044994b6d872a2cca5a5c78706492b2e5b6843895730e841769494953b2b2c54e8ab896670bb47f24b29821e4e5258fc359065d2be61fa9260959710fc5654aefa61e0ad2566c6910b5e4734993931c9587147c1bb86b0956707d42d04aaf89e24fca416ca0128e11f1636985a08ee31a1c24584bd0f8a20b22ddc0df0ee115d66a286131a95114e2ba845301990a762db85bb053929f62d89351038528d664a84fd134928b6307860905a218e2515ca2b09da4f92515ca2b09e213f461c4a2b92ee138c4bc44e789ce4dc461e898b09de322a4fac05707f91e563ca8f6f1ee1) (ReplayFast.packedGroup 6 0x2ee2575cce112f631cc27691e51022416c5828aeb19fd2c1682d8d3d0ac2421a575ca591582098467b8c1f1a7a2ee48438e951e252b5e1ac891092f70d7c4bd4a7594ea345a559c9ad226e2ea224bc4970cfe19e43518551102233fc82d86b522a2462c69b93570a8d2a3e0d7906494b31a64481838f05e63ba47d0907306a6543c1308a5918192a2e1c98e3c94eb154c65a4a59881a51e23fdc6991c7a251c30883930ff5284e2a98cb0941b154c54c47eb8fd62064378840304c23ba40f3827500c601d40b69379025a549a500c553131926162a98b8892fb0e5c365497b80fa557a4bcc2f3015e250c07d834a92ef33e4a3c4319847e0c624a3c55d09d21bd24a1d3b5297124f663489198aa6311248bc497278d080610083ce91970dc448845e186e20dfa16bc1572651098e31888c90ea2098c3188c750bc2321c5bf89111f062a3c0fd838b0daa2c241d082d7142646dc96381a30eee52240e2877b18ae2ccc2d1818d13090b5e0fd94b707620b5c76145e18c6217823a8c6310ea223266358553188d1d463188917151e321c5f08b7f07562c2417683a118ea232446582630ea2317c35a89191d9a406c9058a13235e46dc6b3861f0dde073416d8fe292332a3c3698be116120de40fa8ab31d66155c0c6938b1e1e46ba48bc67904c618c41c787512236317a31ec6d30c79230e1c39524917315bc4a3488b8da6167a3ffc2490c22503a318c8b904c618c48c082630c6222e44619459122e4ecc788855721b2204482d888b0ffe24f2445c68311161ad4aab89191cd225e45439137187124664be83391899245e45c8b790aa62dd2461c8b911832bfc2a98b048fff3bac24a87ff1c4922e631882631172245c46081fb0daa25dc0fd88c2918323045ba891909fa45fa48cc1fb23fa208a48bcb8118924ecc4c388c105da3e0c54882570aa2045c62c8c61060652243bb81a31e5922e6318826311722b5a460c39310dd22e658593b30cfa250c7c18a589117312c2ad8561189918c631886830e6e0eac1318aeb122e22e4460888b09e62f6478886a31c7a155c2ad881317aa2f5c3c68faf1dd5222e48c8c3d126638f44458c3912f625fe2c78f8a92f7155c2c4855b1ece4ae461d49199232137427a933724a625ec5448a01104e3a7c4bf4a01a1be1e34963894b2a262834112827d221925ee48c812512f525fe17686830f0a209c90c83270bd61b1c124812d20ba31924bdc36b1c39246617690551e2240ac41688871116204c23881d312660ce4097878d0aa21f5ca4148c1987e2f6c63191791266222a45cc91704c60eac39b863115d61a0c36988c1117224645e98a75226e259c0fa88c312ef13742d1491991721b4c2c082ed12322a144bb815503ea222c26e859f0aae22b48da8f8b1dc24e2c06f822d265125de542837912ee3b34767920b141208ac96b94b102be1bba48cc6d305da1a0c48c815503ea222c26e84e30b3e155c36488ad0bd6209c414878d0f0e28cc90c488b85da4154788902b105a221c409881b08e21e343cf951329062f2415c888a9177437c96348b98da6160417691a312f622e44b38bd309fa0ce482a8f110d96221c890881308e204bc2a8878d0fae0e0245cc58105da246445d88b9188625dc2d4897f09ba2804456815f1f1528062ab8a0092ff0ce4176868320aa3c44815882d2242204c238861703ca51dc9d2497b871e481248cc91909ba13f427085511e0625ea48ccf1123e220b2460c683187e2f6c4608a8b226e25fc0fa86d30aa2230c26e84e30b3e155c48c48c3a3fa3c42460c8c311821b4c2c0838f234631c48ff897f240b07d409281c5034647043c78793102a20bc86c90e709ba4d028ffc4fd06723c44815882d2327074c238861703ca2d7e2a893a4922f098c39b863115d62dd448b91928fff14ac4b187ff081a3b9a48bcb5f0da647fc26e84fd122e25528ffd2a5104647c60f091fc95d72e0463b8c4915d6515a8b8c3911c312bae3698aeb15221a0c89b898703ea15446309171289231628b8c4e329324b5c0878f0f142944de27e913695d71b4c2a88c610d6a228a318c26316162b5c33e8aeb23e245c452c894303ea19f44a186d315fe18c48ff9449160147fe2718ae323fb155c3e2494395fe477c89b8942a3e3518c4948b04a2e30e3c33c863122371ad475d4f91850220aa4c8c1330ac222b2445c0df101521be36b81fb01d9098e1318c828ea31544623437f8dae45c2131cc4516fa098c6428c73160e26447a9911b06fe137444584e3250e31542b78e9c86ff0e84176867d0d46438c43788131022045c3c6877b29b628cc9a142639906098c5be8c85160e31141d0837f111604941b58e1d07561d449434e1d89563e421bfcc85160e0dfc0564b0387420bb433e902b20aa4a9c409881110363c440e9878d0ef61e7c2389513064a2f2406f82868ea313744888ebf06ce15bc270426384c602b45be8c85160e0d9458185e106ff1a241d082ed0baa1a8c4438f11102620443c6877b07020dfc19280f523121d448a38e1ca3bf2bfc27e894296070e1c26e8911266e07cc0928b02a153445c0e24f6592224cea131cf6523be178426e838f188a222c27a81252152098a8efc36b0bc2222e4458c44a0bb184482e4f65990a2df47b291df0bc147b62069442a3bf12cc39b90d910461b2c40984710f1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64038849714b22a4a24bc497003201c452c8aa28987303c2f88bd8803300640388be5098600640388be9092f09842748496898700640388bf480332834038801909861fac64685f118711fae7ed807104c2125c96f80711949125e86c8811216e416c33e8e3d1c6615741c984968fd3346c2f88c6c8987006403884bd989217c465c43c1937617c44c34019941a1a7c1a1801883d307a466f8503134907a627493be8033283403981e900320e4c145401980e20f0400c8c8b131224cc5c14019a1b2204485b905b0cfa12f44698b871316235400c44bd84c238cc2ae84978c223dc4a93812d09850f0603883c1172e3354499899c8783175420d85f30fd2451c86c881120b6125c5d48f13105a526425e83c0892f4dcc71e41e9941a07a41c98071195e32548f2881b0f3e43444cb420d844a366a0f4ca0d00e23254657899723ca1fac409822521be252c5c9411597c617c4611407180e64b8c038811525aa17c48d04071822a01c4039869904c2250424b81e906a62a7496885f1041a2a445438a8b151107a608a807104c21a640f482f304e30d1c6ac93fa83d307a42f88270892f01c424b867d12b6154c5594497988e55ba08ac805022a25e41a9855314f10456402849700e2316c49b867d21b2204c08a8b63226e25aa08ac48b022204544a9493792ea04446004805892e01c4039869904c225044bc835312b62a74106839318b60a2c625420d84c217542d4869f0a4e316c625867d21b2204c40d87f10f3e38fc2a98937154a29b4245839715c620b45e488091ffe1b2c238856503ca0aec10688049897154c55f4c4798b6154c4da811119bd25e6038807312f22e941d6407184c21a640398ee906be0bec5828a0d074e557c03b8071019a4854a6a4a0d80e6283458241e995122a440f48a86960b0d7c13086991dd23aa47b8847b0c5a033403b955e941b0d7c130869905f63ba4aaf8071242a17a44cdc62d0759256e2a98c5b12b6266c66f867d1609256e3408111179e256a4bdc76f05c125e6130869928464cca24bca59092e25e45068ab492f3045c960855319aa52645d4449792f6154c4d64271958a2ad40f48aa680e71a7c24b807304e202b44bc85eb1976143c2f58ee917c226f46a384fd0cfa2c14a00954505e60d4c1c78fa11bfe41cc76d8c0d1aba154470d8d0292f3125c13885eb12f11fee2a98d1c84e301cc24b85f10ff609c42048c851306311433e869f09fa2c1452c8f528ff7125c2f88c4718d21fec24b4c47881201ca5bfc5511a0501ce0398497189650041a982f30bd6339462389bd20b2204c3e184f11dd20e3c7d08dff20e64fbc0878129197608cc2a8848b1a0612c48558b7e9897125c03985eb19ca311c4de84f1022232ea623c49700e617ac65d8073092e17ac5e084970bd601cc6729407179e240ca004bcf8916138c8f28115102512f62b091bc80e701cc56b84bc80e7125c2f8807318aa25ec4d08bcf09fa3242458c8b10d8d2f3e4d08a591556501c6488b05822e219635185c5a392438c40985c70ca247aa039cbcf097a29640398a7f14e2125c52c8ad1127641644098a9f10361e7c408905b0f1a13c443388650d0217ac4168ae3072e2f242a881e103ca078c2ab85630d8e0afc55885a1282a45b445986bd26fa1d5c0d18ed30c3901ce0398496803313c400c882c80e7419c0394115a1be0bac4a585c5101101ce039897117e2044624581170d02479440987c3188d01ce6258073171e20b466440739896237c46e899319922e3c00cc1e323ca206c3cf881120b6204c86f868121ca252c8de839717922c1408a8111044e158c363807309220062625d1e510261f0c86f88110d02122c5828c47022e2582623cc4b23912f3e24b85f10d3e25ec6228a5909c63d4c4bd91e51026437c40884970be21a04622848b16fa2c164a585c52679246648c8d1c897b125c2f584bd12f334742f589198aa632ea427c54f1a0512f624b85f1097a31a43fdc5f1123107a6245855d09d21a640f444bd92f62f3c3fd8b0483d312f433781e906960e4c0969514897b19f434c85e90c2212f442791c68ff73ba41ac869904c2100c4bc867d17361fec55d8cab136230f689b8bae9737324455589a1226e2e6a582cbcf12f629641308b0517af30ec54f4b058936125c61e90d910261f0c34c8c470c2217a42db8bd719b632ac4d8848b022e2c14625c5c709612f5e5eb899312662e3a623cc3d0d961bd41cb8baf0aba2e6a5e7c97b14b2501c56889cb179e44dc6644c3d987a336c27889b0987b140c27489a097af2f5c61dc55315752f5e2a98cdb175e26c43409136960b154c66d92d31a45126e5f885531829125e24d8a750d3e2f5c0568d311dd234f45f089b7196a13f433f869b160a2b04179838f1f420d4c090950f0252125c9f74be18a1e42c25ebc49b14ea29645608cb504e226dc69e867d16092e060fa819e84e3144c7748270891f1a0485b848e96670d7c77482fb07c200ba584c4f109c6263217dc2fb1fc12bae4a590611791126e575869f015a1a2c6708a751dd24e2469e8b33136e13c482c88130f862c2456082f3071e3e84839835327de043c24d8cb5091612c45bfc3e7089a4ebc2a64b3383ea0d7c28e807d033e32d409684e321b2204485b922495d729d456b8ce115d626dc52c8ac10d022c2665a8b05a26e) (ReplayFast.packedGroup 6 0x259ca5983d921d501de0a3869b003219dc7748077048608d41e88be100fa3e5428b810122ca101420093790af628ac2e5843887a3006403b82350486051c345898b0cee3ba413b85130bae0f442e648038bde2b1c65d8d47178213e448043d1a1de0f544c042778d1600644c589190bde24f203bc35f00ee01f413b825d100501de1af81470032173ca4683930d16262c2eb851309ba01dc1e885ef18d232149e68c5c87a3351c68183d1104501de00c85cf0cde4d7c12e835f1dd245f4066807704f5262e33b85af264610346c99433130917462e88987239526167748979a39a259e9858243005d25561fa8bbf1ba242824a9c5af0d3219dc2f4840712810cee19d914892831a64a7f91492a4d1a2e21f868a8e7f1a7c0e1468b8d16006434f873e926b45347d049298cee1acc2d8943287e33ba41f88e570b991fe61d287f9206513a65c184e9170d23de27a84e3172a2a94a2f8cd8908732bc2748c94827f04fc5fc84e317d11cfe77487d507ea4a0c9a887af0cc2188c22d873f087209bc135884329d91cfe1fa8dd108b63ba4311873f1077149c85084c728291cfe9a885b30cc20fd41af8e7705f6145c8a986408de33ba42e983f31d051a2e34f81c30031175e2d98b0c891f436440d879f10261e341cb890124f22f2222acb092a5a3232129cc1b0bde2f6a00cc25300310b162f8926680e7153c9dd4019803201cc39f8ee9058a1a2c68d8c0f194a335496085d7135a4164408905b091e33cc33f8ba915660e5c5718ab50d8e155c1a982f31f4237fc3099415025208cc22a8d148baf01cc3458ca5058a335424592c11a361cfc60780190cfe2ea41cb8903156a479417586cb1022175c370468b80e60b1434593970de22e245cb84f50aba122c3e346f1872e24a471e8b268d1701cc37842c5803217bc039869f0d165214a9782c5103326b427a898c8d1712cc00c85ef00e61cfc3458ba91a3623cc47a8c0f18c632941cb82c5135a20b457186cb03c6079430d861916bd1a2e039868b272e1bc4500893313091bc639f94ac8d1700642f78073058a465461f42c586be01f4a988802803301cc00c86f080e70b142f5873f003201cc3458bab18223484280839705151a2e16285eb00321a2c2f580191032154c4c78933171520662f5873f003220623f4cd210d17154c65f42c586be1fa403e95310bd6006440182c50d1633a45e2890315922f3c65f42c58fd20d7c03e9531100617ac00c82c51076335c2718ca6907717ac00c84e909ea323a162c7e906be01f4a988803003217ac46d883b126a4364409881b0f1a1e7c4a08bab11ee335c1cb882d15c624046b58bc90d96074c2b1822b058a46324a0c5eb1252154c5c549358bd600644818ab70aa62a6a487c553191d20ee39f85eb0032304440cc55317d9200e03e835f1dd2145ca6f840528411fa600c85eb0be231f400c85f10bd631945bd85f10bd6006439f8bdd125213d4620473fa5c601ca378ca131a251b0e2f78d348443088430644c3953a4ff455a439f8daa1844315862d0d9603341c98e2c873b0d2c1798335029a03ec18b4271813e0332037cfb502ba3ce2025c5510aa62e7a00cc07325c601cc00c897904e201bc02587eb0aa6125a025c04b12f201bc039801904e2256c038867d21b2204482d839d0c22254c363439da24e01ca025c073003225e4138806f0096094c1ce4271809609c21ced3310fd50cc627e84f9126901be039843f00dd05ae48783b880df01bc4bc80730032012c82f406f82d6094c037411597a617c45f5406f92f20454039806f0c810a1e4b785f112cd01be4bc84c300e6006402590d91022416c33e869f0c221b1c37a95170726155c7ae852b092a18ac20692270d323ba426d899726f20cc4037416b82d6094e21f807282db25542f8895c82d700644bc869904c20e747b887e902d6155c26b949282d701cc00c804b0d3e14ac130940f0cb219b487d840d0d323ba426d814902d60cd4aaf90d704e505ae0398ee900320984a07866d00961a7c295869909b6052490a8987025a436440d879f1026437c3b385d5063e4004361816b1ffe404c41186cb21a20ee403082c92a7a094c06f847103a635548cd828710061cfc91988f482d7436440c86f1072e0e7c0b5816d022e109c5ba46c38d3e14ac86c881b0f3e204c86f87670d863ffc80988230d960ee403082c92a7a094c06f847103a635548cd828710061cfc919883a8d870e5c3618553131a17c45ba46c396f217c44d6439f83c20ed47ee86c3202d0e760398019009625e4130840d0d3e3ba4308862b0c5a1fa436586f521b20e4c1cf839d1026489c86f898b2a4e033426980cf0c56103434c89410baa14ac70a899708ae3a3c77c953d010e47ba4cbc495022638524c5c0730032012c4bc86110dea155c206869f1dd219c49bc806f066214acabd47e992f21fa42a984bc930f01649ac406f8c5a18ac77480cd00de557a4bcc409003125ae5fa85531831012e130835f26be50dc025899b1ee1256e9e58a7a92a70e5c49bca690be229ba138c2610d3209c246aca3509c613c44cb48059c9a3aca00cc07325c610fc00c404b86b2557ca60804b04c21a6477482fb160a01dc90a83a729aa0332138c2f306a609c23f5ca890be22ad224bca850be22a62038ca910be22b1200cc019092e01c452c8a96892f)) (q (ReplayFast.packedGroup 6 0x27f458189f292fb25f44c2c0190d3e18c42f88b89160604524bec0190d3e18c42f889410a2640724a9cc1d16062eda4a0d2d516064c045d4493980321a7c31885f1110f2c4c401c553087e2cd22d9c0190d3e18c42f888c3228629d224bc497097a01c42d986a109f231dc64093c5142916ce03885b31a7a154c21f8d1a8b6700642f89162892f200c24b833d8d16251c19e4497892e006434f88870c620e4c365861121b2204c3c68ec30b65200e00c869f0ee2125c00c869f110e200c131488780320eaa401d3b3255a16ca345c0190c6f1a7c2f88262892f006434f82630d1612cc2ea80190be2251c86c89411022416c31b849712722a7452f886310c229ec81592a522ce4c048c94637803212cc401867d05d2438c86c88110ef6204c86f801913d61b2c41188870c6e1d6c08b92a50229251e28284f91319250600c85f10cfa0e7c199cac1168a32d419989b6926f273c1958936873f3ba41cf8ec29007436440990df12922c4c08b92b48d17006434f868b0ee31dc413147f38d3e18c23b8c5f10eab13e427f8cb5087e3292345c0190d3e098c259857a8cff037c9d2457b8be205542ea801921b2204c40890df0f1a1dec2d9833b13d61b2c41185d10c6e15ec49b4637a56e4d0c17492b5233a221c3aa81dd21223caa2e8cae115ea297c24789e08b6717c400c869f21962d14520832b177115ee5818a7a86771b14a72433385d2457218ccbc10bde2df217dc5b30bad0b9e2f78a10848728649d0420d84f60ccc13a419f94e22b444be8a7e823f2a342f78ac680ef068c1c240198d1600640cf82e71c92090454f811f09fa00641738dd11c9209040aa868b033e01dc568820d158e17bc1fa8a8c841b006472482431ba216c435986771dd20984991820d0c220f54365937907260ceca9342e7803215ec00c868b00ee067c08f82fb158e2aac2f78a8d07ea2b445638a9d0c26174479787f2841b37442d886b30cee1a641308cf907aa261208fc01905ce374472482410d16067c1068ac70bde0fd408f42e7833e1a2c03b82e700320c642f7898b023f3ba4546811f13050c667748ac7137a047e12083191d4a173c08f8e568ba317345df85a51ef90bee2d782fb046913c62a98cd682874de40178143023a2a3a173c0770d16006417382fba6461a64130847b29fe364c7748f1f1d52254a173c0190b5e01dc11ac5d7291d067e03b868b0032501c0cf8e49044a08d413b8cc9192213c44808b8e84ef045c27e91c8846b00640cf8dd10d16083411a8cbb0bde0fd46224235803201dc3458ee9046a09dc26e84e309f231544d0862306be01f40a18b8084ef067c00c8dd10d1609dc2f782e707ea3212173c0191ba20fd400c8e49044a1a2c4808b7c84ef08d40cf820d00323744724822500ee1a2ca0382fd1dd226f41af91c9021e07d413b92590286188a13bc68b100631ea11ac019033e3744106867f0bde1a2c1fa919e841b00646e88e4904864c2c2d886b300ee1a2c33b8ee90d320984991861107aa4de48608b33135226844c989cb0ac2138c3b8419f846a1a2c106819f00ee3324660927d1922251c2788cab0d960e4c58f8bf1072e2e3a11ac20d033e01dc34594070032045c27e823504ee0b9c86791c885cf17bc3458997190909de27e8117280e351c67290ff0916472413b8812846b067c2a9868b00ee501c61e420d833e055403b868b280e0bf400c86771dd216bc13093231b2611ec31b894105ce3c7c2e88b9b041a41620cfc68b05f601dc00c8235033e32ec2f7898b1889067e3459407131e33c44e58d4709c6122c1af85ef190a01f428e91e5102242dc0fa84c1025a067a4c7c68b0032263c2f7899b09c6262c62a499b931e00644c589978bde1a2c63f868b2502006433b855118ba1ad44948bdf0d960e5c5be498f8d1626f467284e300321a2c33b85511a061ad40fa8929184e263c11e8f0f023a1bc24c7ca47091e2f02494c6d720d108d617d868b00ee24a46558cc9198249f411a49298d163d4403b82fb0cfe24a400c898b87ea2606a76845a925317bc3458c6918aa31fc30989468cff1a2c48c42fb80ee1a2c00c86770d3216bc1309323035a364c23d94ff05f626844e5892f22924aac4b08971091e138c4c942fb8d3209842d78ee906be0bec13989670baf0f542e64235928e32420a3c2412a1d01de00c868b046a01dc4c585d70bde051c2bd8a8c8baf2b1c2bdc35305e609046ff4277844a1f0c4c041478a1e15ea03bc235003201dc345898b1dd2175c2f7814709ba09dc27e8c450af71a6c77489550c46052445c42779326260c2a889a90ade505431141478d1600644c58077046a175c33f8147047a089413b86a32392204c08b90df12962e3a13bc9cb04ee24bc2478960828f08d400c814700ee1a2c4c585d70bde24a42bd84fd0f5e31122bdc67f0d46204c40887f120b6263c6648cc1257e4bc421d85310af5263e35188130f86045c8718651130312c41f385d292531ebc4c145d79976351c4de81170cfa13f48728bc08af7386c64f427795ae25c211ac0190d1615ec1208bd70d16006403b85030af608d4112827713163ba479086230292246433f85cb2392043c08b8cab151e4cfa2e5c9b10aa6264a2bdc2770f5e0062281caa11956140c4c943d196fe32ea0a3c69b0cee3ba435985b11c923744494925d2616) (q (ReplayFast.packedGroup 6 0x163c5ef45d798f2283c2c78bdc80ef13cc038811f0b6613cc39f8c4500e218c4341831900ee175c98684a725de16b463f407780e218c434181fb07161dc4173807718fd1dc663c8077141d1cfe2d9873e8c63006458345d798f2283c5bd87eb17b916ce27980710bde16cc27c843f197516ce2d984f300e2047e21f811e8b6717bc27980710b661a0c2eb8319148e35043f58c2703f60e2c03b45d78b661a7c97181c304a717bc2f88071147e34bc5da87eb04a516ce2f785f100e2006434f8b4103862d32279c0190d3e16cc2eb86a1288a491c99d8f85266e319c0aa858f09e64ecc9438c448b1f0a041749053072a397c3c7878d05ba42d43c3879b051252fc19383b90956163c99445d78b66175c54285531511175e2d985d700321a7c31891d5256e089439f85cf0b4a4bbc2538c448e7f0064345c69f038618c22ebc019118116ce03885b30bde01c439f89188ba32c542a98b368b6717bc2f88cb10af7154c1624077a1ca1a8c0878813038a1e3403b45058482195a1e0caf5166a2d244a4893315c10cc69e48826850f27f460e828116d105b633e86c680e301c40d680711f8a0a1c1988a09150a006457f83c1044a4b14621816d18910a1e0388fc506620a1c6608a1f00322c6446f88dd00e22a7c2bd8bf10b6616041e08225258a4adc86f85050f36332494e938b0c3e234416e82db03a6185468645b3995613fc2d9457b850e0cc454f801916321a0c03891cd044a4b143c0881b0ba215ec95b45d19d9632aa2bdc50512220dc44c94331866201c412083c086630cc403882870ba2154427e84e309ba16bc33b928718aa260c62e86970b9a0fec35a88b9092a386c8e68145042e3e1a198c2870ba22a340388287066215ea2e8c3310ba200640388287066216bc7748a6314fe4b2c408855120b62ac42eb91cd12ce50542ab916715a1174627c828700e215ee2bd85b3a5864ada2bdc01916b6279457d84bd891e2b9a24bc55316750cc624b84f900e21a7c25e857b0b66491c46583308b674aec8e6457b89f213743bb8ef10af61b5c85d457b8d3e319c9a4944506563e1225ec0190d3e477c1b88f64892f0a1c00c83c1044a01c433b84970aa22ac435a855312522aea24bc677256e154459786b50aa624a459d43c1a39a01c21bfc7770ef64292199caa3256e2c72143c73f00e105b63bb8ef106562dd208ac6111cf501c619980190d3e01c413190cb0be2045469e8ce1196a2d14483890502da0a7c1438c1f06770e6c815833b10450a1e5a283890aa6345c36b887b1582095c2f089b682db006434f807104c617c469e8333022a16ca038c3330d3e01c421f9252822b17c427684f9191901c6345833300324b8c0388b13097a323408a839b205638f43089127194901c6199816d0d160dfc03891cf078101c63b8828700e10dfe199816d0d164b8c24b829f00322934351881120b6154c1bf902b22ce184431f86d31a2a23d4479833a86ff10fc6074287871a0dfa142c48b050905b600c869f0c621a2c19985d5105a15ec00c869f0a5217444f5886502da0a1c71e88230aae2c0c72881e111162ea2143c28706722da22e8c019110d15ee199868b0af620b400c869f06d621f429185d090fb19e49bb838f0cd63aea416c57b003220b22bdc68b00320ccc34f92e30af614a41bc85d1875627ac80e457b8d164b8c00c85d10af621966118d39148a2ef43f5c281236115ee00c8333149a4b8c1d586a310221dec409878d0d1617444f585d50af61b2c71e8985091618443f5893715391fae9a192ef049216942f49127026917462e88b488783006467184bd00e20f0412b8b488677185c1cf43338fd60ccc19d83910472553c15a87b124aa09d23f5c33b07220ccc774823906d60c7418a812723d90e7e82a881b0f3e40ac23892a527da074c8c6437f8cf208e41b5954f1cea0c52199c37f066612f403883c1073e006419e8b48873f00642f88b0b067b1a0c174916086670dfc19e867d06fe0cec00c868b066621941cf913914f640ac308863f0da64c043f54865803219f452f8949162644dc5704803a18e3abc0ab92a486ff0cec00c869f06fe12f4038877109f218c23b8c0190ee244e45a44771803217c46408b0b0b521a0c4328755894e4bba1bfc0190d3e1dc41bf463d8b0625fa1bfc68b067618f486c881b0f3e20443bd905b1026437c0aa829f09660dfc8b3902b08e24a949f681d301be0afc170876f22be1d54431886122d91d568638f2b1d5d0dfe19d868b06fe18f489c895a8c7b00645898b45092f0064401437f87220dc4971837f14e90cee00c8497067618f425e83c109fa1a2c69e8a451a722d245de82810eaa20b649c88c28c7b0cec19e833b092e12cc34585d5003216cc0b6836511860ec4061825f27f505b62d9801913d620b44c2898f12a625042c0816d06561e3431e416d96d205b444a889320564a948c98822905b2bd44a4887f10fa2c4c5a18ae115c624cc41691930d9516ce00c869f21962d145208bb920aa42fc195433b80321a7c31885f10b662d2469c8cb9148a2ef469e84f9050224e419d8755a362308a2d9c0190d3e18c42f8875500321a7c24b86310be20dac2ea85b3075624e465a85531222345a49cc3ab076218b476145b380321a7c31885f10b6627ac49c8c1f168a2c0c5dc49398b660dac4be8938931f) (ReplayFast.packedGroup 6 0x95e69b8d311a7a184c81541118cae047c00c857b05be04444a689c3136e2684142893a82230b7c08f857b0cae0444178825720aa0cf44088aab0ef62db453842f1823e195c16f81110af60064a02912b0aae0cf43518aab10ea2042088c57b0032298c5a281111645095e12b8a7e85bf047c2bd8019280a195c16f894d138626dc4d085a909164154409896512c10b7e08f86570af60064a0282df16a62d1459185a90916199c57d90591026204440d85510f1a1fc4404905b0f3e2d6c8e78019023e2d4c2d489e515ce0e5c8de8bc91da60bc414086cb08e2159416d82dd0f6617fa16fc071023e15ec774905510261f0c3f882df0472470ca1c910d07ce0fdc1f7843b04fa180408784b10c9a122c2ff8cea85bf047c32b857b20aa204482d86670032501440d879f0aa2204c3f8868b0b021b4c5138cf117fa23ac468839b27da439c16f86c68da7415440890b709161a8609984c08d17244c71f89068ccf0d9448846578cae047c31e850300e200642f087af044a199c4a692b71275199e08f80190aa62cec19e8aba8caf047c31e850300e2006458c85e1153e433c95b463d80e24a0c0388ee90c7a188c4aa81af291118f64c5807084af095c5fe463b82663aba315c0fd0255178603882410f5d16ce60f85eb184d163eaa489b6896f287c5c7832b199112d61cd84b7097212d46eb44b7a2ae12dc45641ff8dae07fc3bc457ba0ce324427e89a08a03345c2f58d1c89d300645a285eb169913561c485e0898732d42718ce0897f1a043418b2289530ba45734419937625241cd896e85df006458c42a98b8e53aa08fc11f055250e41fc8641260a0bba154c11f014e0e44154864083d317ac0f4433392964b145704319827a4072154c2b5056208c4a0942998e9e17ca0f4c9e9269504fe0a29256823f10fc038813f06320a6400c869f1dd21ebc1fa935124d22efc11290e90cce395c21d82a902820eac1208379066613740f485b3186e428408f94150406135c4e38fcd1f3e057c4da4333a66a1a8c19988130fe227548e492b7022e254218cc43f06310f8e1f1855b24ed0c6609f829900e2006477483f526a249a43338e5702820eac83a83f5177e4d4433382a9028243a434f83790632428432094150c22080c2ab86f5182e40644e384a92ae10c665df869f10750aa673b8517130104fe14c8071027e0aa42c793e90c550aa614c813f055210642e98019063217ac5248d4318561fac5e244198da60e2c0fd912b01da044c406864085530a6409f92e300320c642f587e8827f10fc09f428ba8ce21ba09fc13f05320a1c971828a850f14042f582e6827f01c4774813f06d60fec1f7845b202a428209fc01900e24fa49d983ab00fa0a6431e86e5266a1a7c32b84dd08720fdc09f84050c8a1aec35e86410c2218ec36382d5104e20bc13c951b0ece437c3c687f10f3e0894a6b8029050e134426a8a4a850f01c41f784dd003212fc22b824321e6117c9c38091055210640f083b9050d106626e80711fae495c20c810f0bd60c1c27444bf9dd638940d1843b08b212fc0f083b914ae4b144a58ad4897f3f5c0e5923109850a1e4ff85eb050d04fe09f84bf0af5195e14c828b851618f600c89f68c5718ac2f58631997213f44dd462b997e13f44e045d380322d242f58b508b1f163c2f58cb909ea346a2c7ccbf09ea3482274d2e515350c664328b4885cf521440c429980e24a0c14c41418cee050214cc0711dd20a6426e85d3053201c434f82e709d1067609282f703390b9e774831905cd13a603882990d4200642c744bf8d3e04fc25f84e91435163e971858f0812210c2a993c28b1f1a7c204813f097e286c2bd84e98c7a18ac2748ca90b1e2a5a315c4e325824e7c47b457b943618842bd8b1309d2558452d45fb8456507a2bdc5532ae623da14cc43f00e215ec2fd8ca308121904315857d05310fee279823f04660fea310cb390aa62c5a2fdc0710af619f400c92e321b2204482d85fb0c82184437a855715ba0a66a0a8ee9080617949da8275053201d4a2145fb881201c22bdc69f00324b8c0388409149a1a8c409881121be1dec2fd862112d613fc2bd82492a3608949628c4b2875188652686a31026437c4ec89eb2ad22e743108553091616a455f941d101117ee00c807125c6102452686a310261fc486f8ba51dd21904308862b0d9627644f586210b5217ec21d827108bd188654e822b256e252c57245d7814a49aa2e9cba5080e20122dac36b134516ce59f84f5163915ee90c934314e513fe59f855316390a66774838f06361d8c201914d04b6088c5d2829889e70e3c6ff831d0252510a1fdc38f229a510c18b438d8806453219dc93927710c669bb865705ea0bdc11f8403005d0b9e2048342858b038c310411f872a55a427a8bb280ef11c438b407180e2047c03b869f015a094e1208ee90ba60fec2da411f80321a2c03b8071023e17bc2f880190d3e070c5a092e304a613fc21f82c4823f00641c6954f0472414415a827504e60dac3d8407780321a7c03b811f1332098a08fc077053e01c400c85f10bde236c08f8d31169a32ec6a0890d0cee497427c8667123224a4613833b1a8d047e21f807700e2047c2f785f1133232c208fc69f038601c42bd407780e213cc2d98077023e1a84038843f0c620c6462284fd1306232c2eb82e718fe)))) (q (q (ReplayFast.packedGroup 6 0xfca42ec40d015917e63499172896b12d48914017a66e005a1f9c52b07932174217842308523d121b4c6b30b6e412c48b802e82a70e1c1b4836502a60dbc4754237aa9623ca0a9c36512220d941b4852302a6049409081291cb61ec403f80c30232118c22f82370791054e1b28369070e02bc18e831705ee0fcc1e78a8102a6139e0cd87b087e707ccaa543c9a9720ec21b4c3f309ce1b441e4836912221492273c3f30a461b5c1e4852887e7237c27383650bf20fcc77482449193016429c45f9870e139c1b284b50a71139e2fc88d70dae494c42e84e71192296405648c98fe623224a0c12526b524e658d85531679235e1e484e109ce217413180ad06a20e7242ec8d7083e109c7a644e789ce1b541e48f830a49139e36a836507922444273801710b90f260f9812507910ce65dc8d3d136e2d1419c8ce0873b09841ce49378e1e1172443c88718fd24ce047844f0339244e7fc81611f51243690685bd11f6183a022c0450c1523ee168829491ef182c306808f0ad123d61c383690da20f3a479ce5b0639235e823842d1e8d0d9e2f29132830b0d9c36a8387030a0f1c86d8f230c810f261b3838711ae0f22069c0d3145d23ae368917326da1994100912f06290dbe1b383870e2a45cc0c5866506dd237e1b4871491b70fcc8d5439d870e0bcc34c834705e61a641ce4237a9660f5c11b83fc91af0c5c3458196919700d40198030918309e416983c6912b11e48ec488b99de343c2b08d5084031b5c100446f840e5444a9d43db88de0f6a443d28119090f6e66d8d2b0ac20f6a237d38d08de0f6a43ed145062d21ee2be887581960ec23b8c5750ee106160c283ce90cb348c2a98cc090871a441b686aa907743841fc91c32872084ca599415254520b64f08b49091e2b8240cc9db0aa6277a406d33917cd201697c8c9924e50e66535855314d904de1cc8137064d1fae0628aca8fd31bfc37482e48faf150c89d462b8c56071a3e5d1c31f0e50e23e1cb11162a2c747b48b0e8f672bcc2a98aec8ee72e342a98bac8ee318cc81a47678802510a3acc0e105ad1d561cd8fe48e7f0e2487b4717871e41ca369c0e32131172e32e8e74804b00942e541ed81c207b235cc6d11c511a2e19f8e8c8caf1ae415a41b18d0e06c2326c0f929cd04ee030813a8c7b119c9074623857e3f8a300c68f0f9517860ec87d68b97007c3b941ef857607ba058c1d30161171606f950689e7143c5f941ed83a607b2122c24509e516d6a71814f05ee3a8a2d5cc130aa62fba2b7ce4d0389016e052805a8acb55a4a16839b2ada24cc56c44f58cf21d649d68da2822301f4088434b8aa233fa0a4c2f30d320d4c130834b0cf2052484593b48987331469344b7aade32e225ac23f00ae0c721fac4dd0b460d0a178c07d024a044216fcb850a9e2e1a142d2fb25fd095e8e884671b0906761b59443033908665e085eb1771047e59a8553162504461c5837103e60862015c11f003200ac088810d9676154c58c4071a0ae102428084f52a6900ae038811f0222043412b82df023e00ac0388111021a095c34186a31026204420490df050a154c54f8cb522724e6a16fc40920ad0a166918d1719562aec66d85a905d24baa015c10d022200ac08f80711dd20dac1fd840304af14042a99534821b01c40158111023e3ba412b84dd20ae0fd42e686230cda19bc08e814524ae04340da846284af178403886830222047c35188130f5e2be43c68225050a4adc61d419da9a200a49f74111823e01c400c81110c7a13a458c819d08122c8a0cec019023e04440ce863d168a298ca028bcf15cd067608880710056147408f80190bc213a403e836b1dfa10240ce411180e200ac28e811f04ae0b7c0fa863d05e21024a5e95432a6a16cc26b82e924ae043c18187770aa2416c08842df84ae00ac03881f50b69095e31e802b04ae006408f940500e20bc4a5e855705be33045f88c91153e32d466485a905d212d425b42df823e0b7c26184e319d62aac5fe8cf10b520ba41cd84a122ad0b7e08f86a3102242dca158ceb19c22aac2d482de896f07d4a02851d261a4b5c0878a1f24ae42042d542f180e207fc0154285896e330212bc0710056147400c812503ea0e3c0e2908111ad04462ab856f22ce3442015c11f00e2195c0888503050a0bbc65a85eb197600ac54f92b725ae08948708a1e80571024281869f13264154408877b0a4e3244015836504ad00ae00c8ee907f62abc015814e850b044408f801905e2047c0888019092e044408f85cb0cae0444142811f0a06415440987f10d1615942a98d2311f6305469591ff175d15960388ee906ca10041fd42858222047c00c828505e3125c2e5833d18750a160888019023e172c24b811f02221a7c293850300323ba4142905510221dec08f855319b630545b68bae850b0d941fd802b029e154c5578cda8223195c08f8071022232d42f58cbb0812047c0888c9113260bbc6648339171d095e5f88b6d171d044632b811f00e2044412b828485bf0ba43aa90e284af095c08f8019280a195c27e82df14c62d145ad81170b8a436216fc25700e2047c0888657067a1024aa1425780e2047c088865704ae0a16204858e84af047c03881110cae095c20484e884af01c408886670cae102408f84fd20aa204c3f8868b0b0216cc12b85eb1a8224346a391ff1781) (q (ReplayFast.packedGroup 6 0x1e540ac8f14843f1b9410f8a4f05020e92227c4fb198d102e2f8833887ff14a4270838687df0f24266852887bf3e5c79f81631fa90f761ff89c8874b3eb40ac8f3486df0e3c100805328610d9681e842d1e810d36013836d015e1b6433c838f0c6a0d3218ec6070c85009e1c7802686333e6c7a09043207a00d473642f1a30a117a14dc71104e508e62df808c832f3e1c22f4185876200ba093c02b123d031e2db8f5b2262183a046c569018e023447b40278d3a10fc3b880af024e00ac34e81850fb23e941d5802706c9061634e81850d9e21f434e81850d9e41c401383dd07aa41f422e81bd0b41061601381270c6602bc01583ab06dd049e34e86b3252e1dc409281271bfe090401380ac824f06147018126830b19bc79983fb0042065c0c24237a0123fa41528f80830b009c3378f3307f60bd40928184832f08e4100418584f609cc14d8184824b0fbc227845a804f1dc401387c31df637fc7e28efd0ab202bc1d5869d108619e409283df0806357c27085290bce442c3fc4125804e1f0c77d8dff1f8a3bf42ac869d108602bc33c83df08060bc42708529046d009e05783ab0d3a210c3e180270a0a380c092889f03ea0fec0e29081032e01f43a885f90dbe0f540158fa521962f34527828120120c3620f900a804f1dc417b87c3029e1a7442180af004e0c7412084030ea21384294835d074a08de11b8318804f009c17b87c3029e1a7442180af061a100c20584e10a5209cc12f8e4d0631132e2658fa486330eaca178319075640747d2832f155e2bea421c6cf10851fe60158b588f8710343b8cee907f50ebe06583ae8ecf0f6c2bc90368e5b1ca42a990768e53332493e8cc08d5b3e6478e84211f2d1a7605783dd0c720fec1ea845a8c73557481f43dd811e0f741fd460387f616f62de83b18dbe0ec21f1c0c3018a18e2063c6330ad2180c06383e2865f0cbc5ce466b940e4072333c6890d8e2d2c414432f8e5a0e8456d8b62862b31f464385eb18ed098e1978262833b3fac2e39038824f0c544998ee9024e0674119890c8bf30c5449985b7024e08cc2b945b5aa6a331a2b5d569285a0e5c1cd8ad8862b08fc8a041278d660c7418a81270ce21994337856a8ae7183c47d86088ad719e449990ea8ab3257c0a744cb92d225141cd88d486cb18cc1b2433b867632fa25ac63500550d761ae89c887ff2d640998cee873b1b3c3564387a072109c7a0436f9f4a0d962ba902086bb17c44db4317a0fe1682178c6b30bce09e214dc0c304cd0806a2186df040109c64b789b913760b3c4a442018cde0ec4a2140af815e240c057805100fa250405780510a2e0bc402840af8cce4b8c1b2838704e20c5c3329173040208e405783a9047e510c337823305361ca41d8834d805621da1a4c55313290a6e1b28271015e0d242da8051070e0c5c3329173040208e41d4823f288619bc3358671046619e4293834308060f741ff90eb053618cc08c81f7019a15f416c854704d61fe21a4c38706ca09c418b8201015e0ea411f876700a109c6971812100a20dbc1ae820106ca12d41ce852706863ba400c894306920e9c138434986ca0e74090835d061a08e4119834d06921dc21a6c25d06990d2614a834884e30fbca7683ff04e211721a4c3490cc2011225ac05106de0484774840112850f8e2de88f7211e18e21d8c44f0c1d0d2608c817106910dbe97183b104020ea4119914d06de0c3411f83650cf20f8c35a90ab074606cc08c88f510f61a748c3854687c70d941d88201075208cc8a6836f061a01441c3867907c63bfc34e83ef096a21d44ee81a507c112d61e384b50d6e461a25ac119037a11821f1c365076216d410083a9046645341b783870a4e1b441e3887513ba48342bc83db267e2cec4d8907719b604cc7de43b184020ea4606840100a10dbe02882010752100c60643559e36272219dc7c3194e2b4c64d432f87c6341c2ac8ce884c70f8c6904245a232331a100c365070e52e442a82f50402230c139833b05a50806870867906ca0e1c18e88550cd6199433782f529720ea4100894f00a219c41318273048a100c13382d3019604642be81b30a9109161b282730e22014442a866522e6098ca5c820100ea0bd417b832f04ce091416a88f6865f0d9433c8387063a215433586650cde0bd4a5c83a9129e100c02842458686149c31985790489098e028836510aa080433c8387063a19ac332866f05ea52e41d48401129d091601585751aa23224827420186ca09ea0a9ca31143d01460288152830b44bc03f80490639014633586b700a20e1c1b2909f062e396ca80415386ca01440a98387030a0804a5c80af06aa09ac72d88f50ad601fc0a380c1029202b2100c18500a2054c1d483fb04020dbc282885c84030ea41fd802100a20e1c11b807f01860ec408c4185a63e01441c38185046d01460a9836500a2091419783a704010916028890304c60d741224263aaae0144a61805102a61a6c17983550cf2368c473805102a652e40a4835d015901461b2891100a108068018387040203342b9912a848b14ac00b405187520d940288245070e090446d4051870e0d94028831702524dd40a985f90a56098c1f9c539079101461d4836502a60e1c1f981f3024a4cac4a08197079e2a042658051038a510ca20844d1c490fce1d4836502a60e1c2fc8263096a) (ReplayFast.packedGroup 6 0x1fc482d871d025e2d545a389e7164a16a41408ed30bfe068c2a7843b108e2cc2097c1e707721e6482d871d0f3a1e1c3cd878d0d120bb47b38f8b2a2648645699293064e068c8668557025e06a439d919b2312184c6858eeb19d908fe013836d06d6049c01583488447009c1b681270056154c5c8421f815e009c1b6812700564b7210cc15f077107a65e889cd16ba079c3c59052824f473c093413581ea1782093c0250d66009c1b680af06d6228c78c8127026a0d0ca4881ad25d904d6057802706da0dac093802507563e9435988a31e3204d49769491083617dc296845103d240f481d8467088e1e843db848101c6404a0f4c45108be149c04f8452835b11447e38452826b009c01280af06da049c085836b0ea204d42f68bc3137e30a45a78d491a3e079c344854f1f164f6c02d8d04826b3e9469989b9168e34fc6108d1917761a340f382ed27b6176c3c14127815e049c4f581e9015e009c1b5813d004a4a7ca8687112b5204d42a98564824f009c012836b02160a1c0938027004a02bc085836b266a1a8c40d879f0bd606b41dc86410c221b2c4e081e71a4106b699a86a310261e346088af716d630ac2a795130702301c0cec27d034624fa093c027004a02bc085933506d60db41e082e70d4609c4408905b024e394416781e71a35049e6078c2310461b2c56985570c224404602410b8c4a1902012c02706d60db405780250482042c0158d4b139230cc5ac8d51179a049c2ba9293104e1e34195838f2a42293a093cbcd16b21a242d781ad149e0cac3c787930f0e20bc5b6921915d21ffc677410ba2220096057802706da0094085802b0aea3e946a58d451a7630cc5ac8d51179a16b48948685226a20ac413878d12ca3d5c2448535049e343a085c02706da0094057836b02161c4c7d28d450d0a272469d8b59198e2f3412285a70aa60bb469488f919de3f9424588b48217009c1b68025015e0dac3898127021617ac65a83390aa623e468b410b8b1e16d427485b302160862093c3d10bd60d2c2da410b89fa2c0a03ac0c307c6088202dc5570c224402012d1cf015e016c0158025004e0db403a83ab024e3e940ce810b015e0db41b5841b0baa0c4c1378269138a087c9ee86e50a4e088c30886c7104e20bc3c6879f047e0c241878679080638549da929920c508fe0158c2f15fa28141958b7084470c3c134831300560db416c8403080e4ed42b781af0489087e11b8222821710240124075815e009c1b6805b021600ac012836b0756049c7d28075043e096c136825f0812272411f8527071e0c6c17b814f080e10c472683df0b8e0f747d3423f824e0e3210fc075004a10d413a419d8056354203ac38f015e009c1b6805b00563e9409383ab004a0dac03a825b0e560e3418d82f70812053c11b819c80eb02bc013836b06da0e3c02d802b1f4a049c1d5802500ea0c6c0908409029e08dc10f40758806510c03a8274843f0f747dc419d99fa28a47dc410b805634ea02dd1cf004e0db41b5867900b608cc184819d071e437411f83690216149c2c084dd04de08942db86b3004a106c05783b10ae618d49da84510b32072c0e290630122027c22c81a30ce618bc33d860b04fa087c4ec8fa50d464f84409421f8756087c12286a310261e341c182af07be12bc5c742af92b215444ab410b8cf2016c1198027061206741c790dd047e0da413780af075616dc359802508360db41b585730c6a114436c8581087211640e581c903c2042c1578fa50ad6132c2a88c09165e4a9468842af846e0c6202dc025033a16dc02d42939472154c50f405b871e0c6c17b82f5076243741ae802f00ea016a133c5b70c161c442f442239ffe3e6c8098f41201a00d48899188821719e42018e1502164ed210fcf1d1f323e747cb80391cd90676013831106160c4c2db802506d60db405786790c6a233c36c8125229a096c1118293043e0abc1338409017e10cc20d845b08c6429c23b81bd0b3a155c11b83ab033a3e942b5832f27ee1f1a0ced0431fd63ffc0ce94ea855f027c859845f08a23de2133c25b04e908de2bd8bfe804b009c1b68025015908060658266804b0d34013836b06da02bc10087b104de09b41c7802500560bc40e5831b07561d447d281f90b9601fc157804d21962f345278281061a08da178c7b1009201fc06090850ec6520429c845c804b0e3c3d8802503960c6c86e81f90c5e3dc2012c7b10092048403f90e9004a0bc2100d1cf06de08041c7802706d60db405783c900563e941d587510dca0d9418d838709e90d9633c834d071e08041b783c9015e009c1b6802b1f4a0eac372875121ba0dac1b29123273a1664360436587de13841b243ef85ee19941c7840d07fa43b40298963117250c21e4c20106de0e3c2db83b106ba4eb41fe43878d2e08fc29483f286df0804094853886bb0bdc17a866f071e43742b9845106dd08068e78200843f16dc12d8f6e84030e1c05782010056009c1b5836d0cf20eac3a88fa507920d741ff86ad099e1a5c26290cb043e2f321c3c0af040200ac013836b06da19e4185812902420eac3a881271f4a1b941ae844f07fe0e1c26293c684030e3c013836b06da02bc33c875107de43741d58201046608fc184836907fe102c7d24201871e0c6c86e805b04010fbe013830b015e0db43a885b70d660dac33c83ee874b))) (q (ReplayFast.packedGroup 6 0x168c35e889f1d3a048c12980170b8601f40cc8125059e4f7c22c829a824b048426e8071005607d42d186bd0246049444f8e9d04a601f40cc802f0ad24f7c0ff829ba1e6071a0ffc45904ea096c0634199823a42a40cc412183fe0484053801700e21604145802b0d3e3ba414d8379058a238c14742c5814e0e4478781c7261e3f4407e94f112c63f9c79d8d771f6d0a6e09080a7072201c401581f502463c3c0e380fd004715a41c891c300461f2a0ffc121014e0e4400b80710056170c774829b1e1e071c07e81ff19f60d320ffc0a7072214740ff429ba872112c147ce4d051e0fe20ffc45f08c646a40e5412182a60a2c34f801702420de401585c3058a114485383f7059e07fc2db829b04090b3e123821317410b16038841b05161a7c00b812106f216040158ee903fe17542db82d9205a0b3c0fc862f0812389c30590352022112c86a82c50afe51a2167c071205a175420d85810b3a3f442ab80e1090e1efc3ab828b005617dc1d582cf203a11ac165861c85b30a2c01581ff00e23ba434f801702420de416c81f90c5e389c225835c85b301c428781ff00560db435e82d8859f0a2c0cf86f5059d0db60ff828b0d3e005c09083790b860e0c00b83f7086e0db431581ca86db005c1b6827a87070a2c00b81210d3e00ac0ff83791dd243a41b5835d819a097c21a827885b31684612857e83ff005c0ff41538b8618da090c5c30c6e01c40fa801700561de4a5e86bd1dd2048c12994050d46204c86f8153024208ac1ae425388a215c422f809f019a424c3368569035e3a8209fc11d027d031e129860880e3170c2f887f300e2031c01582d906df1144a1c42d98b86005c2f887f3018e0b6420484bf0d46204c86f8bd721c208941ae42d98bd6170c4278500818f170c2f887f300e2170c34f828b0056005c2f887f305b216dc1b78451040a031c388827086df005c2e185f10fe60b6420483db050a328c788812e86db48fc12d827886bb0c6c18042c19b5e37b2145c0170221086e05386d7043607ec66e41ff8b860b62088c1ff06724b8c0ff86d703f604442f885c30fe650149f3912b0af6155c1458a9f15561a8c2458811216e0b02145c1ff0be2170c3f9912b0aae044436b81fb27ce15ec14582ce83ff04440158ee903fe029c959838b06ba4c3a0ffd2e30222140c0888bd703fe125c17741ffa5ae475450f8117125d04462f885c3022207fc3f94111a76617ac2f885c30fe6044482b84090ff654d2088c3710b8617c43f981f30222043c08691d517ad0dae225845a82233adc0884369a1d201fa06dc0e301b63ce21b2c0fd19f50d760fb83f9051e0334225943886af1b5485643538cbe49c2091c12327390d3647690f2869727c42a989ec869307ec05391f529f10ce605381fb0716135498792b282530e2c1b88128865f0a245949434804708c401142f5847e47143c9861105e9016e949805b22cd0c6e17584a8862b416c3bd81b085eb20bc94942f384fa494216cc5eb2a8613a496b8a46859f294496b8b5a85832aac53190af12750ace34f83150be21b0a0a4c32102910abe1768a3285230e5c7b04271802e546a122c05f0c99090600b8a4a846729848ee4077859601da09dc0410275087e07095b083fb0f4c31e41858196425a0a4c2c71861051e3c68d6a826b11c409a407980f207f2049c0d7012504a60f983ce82434fc454f40af85821d7a012c1dd1999008e14882b2802f005c0118697015e00941a982f304c20d1caaa801705e602bc34b835304c20d1c8378149059d008e0128903002e009434c82f3043e0984a3c80230e2d023645a8b6c802f005c1b6808d0d2641c401280af071e18e41fd82f30cf24b2435b83e0811b005c1b680af071e00942a092cf1f420d5c0948233061e18e412083fb0c660cbc3968766802f02bc33c838f024200941a982f312063e84a87869b025208cc046843f0c7224d4200852b05ea005c1f0408d84e2331c42b8271011a0e3c012950f028e08cc17981210cf20b64122408d804a0d4c2a082af011904861c78271015e00942a0835312063e840a3950f025204841198185063610fc31c83fb25da0cbe855844d0a9a06e422f431b8aea35446198bcd149e34ec6a58ce7072e3e4218cc7c909810bd613582f500fd0c46060807e861f1a5436786aa861b32dc27b8d18861749943c24101805e040407d84da8613392401542f79e2e3e2217acd59068d0bc64878cd685b328ac1f28e1a855f10fc1204185855e0612167c2f31bfd06162b48184855f5554799814d291902361798dff04663e8409481211dd202341d8893484e30064012425388fa28b2120c38f015e18e4301423f9eae0674829422384fa24fa10fc353004907a62a98ba8825f2ebc2a98b8e824f2d9c2a98b6080e701cc67a4027a67e4e8a012c253004e10fc0124027815e009c1b6812700563e941b5821f025e34b40f4827d2a9e294a097c21f015e009c1b6812700563e941b5812f1a4a2ec459e88fd1a3226cc47f868905da088c51d954f04fa544c72f882b0f1e1e443c9878d0c2e18543c387b5105e1e6c7f283271c72434c1dc81310a6219fa111c2ed0d120cac140878f0f221e4c72f882b0f0e1ed441782dd05b618547f283271c72434c0988531274904be8e78223043e02bc013836d024e00ac7d2823f03ce0ee43cd87990f1a) (q (ReplayFast.packedGroup 6 0xa4eab28292847706bc24e8ea084070b7cab2820284630e841cd8126840742e4101836f07221ad433a8999014e08ec7d59439089243841188f59107617040d7857d03921a4ca13423ba17226648e19439245a0f5c22542038d220dbc00b90b907f2495411d85b9053a030c065844f0afa38341018330889f5054225cf5921c108ee2f4847b2491028e11d839101460ad216fc24319462034025839707ee111a025c04b05bd111e00b8a94881b0e5c1fb440b8d120e847c8419d8d120e8436388270f1a544c0ce91c088074b14200c22506110ffe1218805101a2a5414292fd19450fee34886970a510fde1fb810f05121ddc77891971ad50fde05383911e1e07240f08f6a87e7505416243e587ca347c21f8d4487df0e5c05383ef0f36437c3c68289252250d21f7d47103c2386487081a31db90b6633b82d887cb154c65e43a5919e18ba17bc63305aa4144022428f874a0a3c17b43e18d3e00641458378865b487c19643df9b220224196431188f215f211ecb5902222d12096c12d190600643f9802b1c92089433b86b3160e231c462893d0b0224a45ef8c45062213f4642839b002e08f45468a1105d2187c9c5929d0dde11c415f81d305ba3432188c12d190600643f9802b1c92089458386830d46204c86f92c506210dd6140816ba51e0a22096cc45233e1b3c1ba812d18e632145be832f160e1a2417683df046a0f3c5ef83e102d6260c7828c450aae122c2a8915718ba16942d482f518fd05ae0998fe5115a1e1c2ab879d02d50f860968c7316fa0cbc58383cf17be0f7c11a82ed190a1a241ba851f130631147f2899109161e1462e878d101208fc8b443cf8d9e0e2c0fd8373079d0f7e33a86cf0a223ec435a8cd30d810dd66428375160e0e845be4375865e24f2096c3e1130604b4803893c825b0c441f08983025a289411a412d990a2c1c5be83a107c2260c1f28b7d06ea2f7c1d58c85160e0e8417683e113060f7c80e83150eee1e648639471021e07840cd812d157222b463485571e090dd66428b0716fa0e841f0898307be1b441ba823520f60f96642868909ba147c6228c690916157438e926d10510f861f0831087c71a24192942921a50f865be83df190a0bac49e832f20e22c1c11a83a11fca1e14a708c4487bf0d841f083df04690f861f08c85160e005c5468377130604cc1b98bdf1d5e52c43798225105e3924443929287c347341ef8017151a2c1c11292c50eee1dec1748c85046a0ddc44889830eaa2f7a1efd08d12790c4600b8a8c846b0c441ef8c5916ee08d49b282eb072e0f8494286c7044a209c417878d0f3e49445e4827d0542443450543e187c2313c11a8c510c22184c62985b1293e09f4a0f82250b9d0f8611a8c5118b24d945bb83df0bd6315c62a86cd07c208ac989928487c33154505823518a231645bb83df0bd6315c96787d31602184430f9293044a209c3c683912a410f7e5ea92e318a90c4600b8a86846b3154188862507be0c4431682350722029c771866907f108d611a8c59189e0c443088a0b002e2a1c11583e11602187c5ea828b1122315a1f0c01918ae0d841878c4d0aa630e211ac23518aa16bc92e8b0106223164344862518a618445058b7706560e84925431186223154387950c86230c441efc02b18ad0c463e98c548037006c18843dd94ba154c52d4065919601921e8c2bb23d1072e0e581c701fa53c20a7c4cf029d0f2622f845b014a0ff21e0c01900450ec679b8f3d0a7a3c9219cc213002e091a10dc21b06710bce32782f30c8d06166c681852261026e1d5809a874f08ac6e6439d87160e3636b8e648713119c3fa438788f2353c84a93208707105c20a80c52b5d0db634a839c86bb1ec4a788e5b28310d36a778a8083ff198c0ff433b80520074123430587222bba10ec21d060902861c48119227e0e9c05043318246470a197c6cf25910be619886c685b31acc49442c5a61649a417d802e82874c2c93482fb028508d62d78234856316c48e2429ba5b6330a050c0a101990a3e0188f17054e3e3a143c38b068a046492a81b50561098e696855319950966a7983a284a70fdc05288ec84431144052845e83ff19b4338897683e3471474486270c524decab541999d121144063405580aa091a0a9ca3d0aa6288a092d393157d0486a3d9255068d042e01482f904b251e2038c1f50ef1008e038802300560fe4a1c86050c8101c6011843f00e1027e2b491c480e301c434f85c3013e0d0c99b8409050d027e2e185f10fe60a2c34f85c30056008ca48801700e20de404f852702160eac335409f851600ac34f85c3004617ac7748409035a281c99a86a31022416c40990df0676190430886cb0ba627049cc8ac880e7437c3c6832e80e3008c015807303e23ba4a489421089601c2039c5c30c6e008c015807d2922027c09084091dd217ac0d6807282433ba4015810b29221faca768070813f008c36280230056145ca4885eb024206340e5810b013e3ba44c0845900e1048628b807d0216175c2e1812108a215e41318cf51fa616448174121802e0b3c13d40718c0e0882011c12100e200ac0118ee9002e470ca1c844b051e048e05383911e1e0d940e3402380e200ac7748121072207d40918f0f023a008a090c153024a04842bd84090d3e170c2c784fd0b6904962e18637005601c409084dd03ea) (ReplayFast.packedGroup 6 0x16c01580a10222327414d84c3035a24ac11581150c3d044608680270096028c02d802b0142479c3c78793216a20bc9638805096e4ec4495811525250436013804b00b6027c050884d09362194ab08a74804f012c02d809f01420434013884d09362194a2f824f044a473448c410d8096028402d80a3013e0434406896b019642e4118832b0f2620bc869855707e50436050805b0146012c015810d193a0a6c362892a821b479c3c790b5129608943d795650385012e097810d03d2028c04f805b0056223c17d804b12560e3c1cc8773024e239485c82c5261649a4a0a844b0aae10ec97b938b25860482086c0a30142016c025812f013e00ac447892b071e0e643b98127258e08ac3bb90df20b61e6c472916725b223442c28b8680b7028c050829f00b604342288111021612dc2d88d8d251615ca088c10d217208ec02d82c503d1043602d8ca30096201422380a30d12027c40683950142043413e949f0c22187c15091b2821b027c406911d283d016e04f80a3063e028414f85c300b62034651804b072a1a24176810d2a263d5c042827f219a005c54a83ff258e08ac37782dd0eee4e2ca58861f0b0a1dec238853300be202c5b693a4821b028c050878f216a4b1c223405b8146027c050805b021625ac11f878f216a4b1c00b8124821711441d0819d0c224404306855704fa434c5ab951280b7028c04f80a1024e239402d8017104e22ec1cc40a38146043408f80a3002e0f7427f818501420444085945f0c41047e051801707ba050c0a080a1044a08ac8e6811e8287050c0c2c0a3013e1eca0a1c0a3002e0f7414284ff0222093c08586208283028c2e8410b81460a1485c823b058a047c01195651271028e04f80a1053e028c00b80272172126c097884d17ae050448c824f10ca16f411d810a8283005c5eb80a1025e027c24d814110ca517c112822b239a29d20a0c01717ae028414f812f013e126c2de823b0b6e25e41028a7504fa17ea085c18502821a541b0814304a60d8c28a810b005d050e22880a1053e16f41e441418476027c36c81410472094c056414188a20664063865b0a9606ec31a40cb813e16aa051c0a3259e028404f801904c6223c96e80cb002e050c55e93b1045645eca2f8140828742e404f81c305f64c2c934814314fa0cc416287af26a21f5422581af0cc2112432286bd265a03ec80f94750c810506a0f81a304460a6a065c09f111e0e5c96e40a3a59e028a04fc1410032032c85c809f01420a7c0d285bd047625e4065809f034a3db430881410516047c0f884b6834b00ac0a0409f8196027c0a090b90349027e0a081f30032027a0f9c0cb01420a7c0a0802b030b114411d81850de1027e0a0828b023e0ea425b81f1013e032a0f8c0cb014207a41d0814102da067441381ad0f1a0caa04fc6110e5a08ec110809e834b1b5483581a5005505060a0845301961ad48c8814102a7005c5eb414181961ad40a9814110ee032c35a867707163bda0a9c1532762032c35a919114e906b66598d1482a7032c35a838b24de21dc1c580cb0d6a49bc44782eb01960e2c35a926f0daa41ac49180a1111e054c1c981a5053616a414092bd0bf906961ab86d50349054e06586d520d6248c1ab8153034b07c4ab381ac82a70e2c06586b524de1b541318ec30142223c14d838b0c22102c4f1893882432e2c2a98baa82232b642a98ade81970e2c06592ed0da20dcc1a991728197005c065880500320442065c69f005629f401340a18196069405080a380324bb2050c21d0196080c0a980a10d760d64053838b227e0f1a050c21d0196080c35a8153014e0e2ca8c81f3014219b4337866121c2085c09083f88143054c0508449287102861018153014e032c1c5951903e642e410e8243089a094405080a313f507ce1ad835107860c12050d0b901421ad40f983bd04b20a1c1d142518716546435a80a7092a151470c81c9077a0f0c0b88340848750e40a9421d86de054a065c153043a0dbc065421d8406054c4cc81a525da0a2c40240cb8406054c4cc81a5019612dc1458262819706941018293051624e4344829b0b52223c1d0821d0196068c8e08793105e1b1c3088ec310ed08760d2893907420bb4344821d034647043c787930fa220bc25090d30b0632b210ec153034a080c1c58e1903e64cdc1a18847081210ec89483e48197069449c90b90d6a054c05382030716386439f81c903e6043c2b68243053a032c12883f9051a4384226827d044a45344478abd043a544a14ec47528710a4e0a98999034a00ac9d841e983d22e22121c20303ee1ad40a981a50a92152c775865b20d6112429383bd0786033488582cd07f1054e0d2820304860a741a5829310320a2c51b815300560ac4308819c8527069400c829c834b0a4c101916f2552224497186b90c660692101c20305be0bd496e801707222af444783ef04c5114e00b8abc889f0e541fb444ba15650fc01742f580560bd41b7880c85eb006417a89990046201217ac02b00322664011811f096e4c0c02d8ba9104e1e3411f42df84060a74121834b13f2054c16f855705ea006440c4331a506070a17ac02b1d1219b417a42df84060a7433e8243069627e41cb86c9104e1e3400c8819047e00aa14ecc0b1441093e17583970d0a184c2d691350bfa209c3c688091d56122412742038406))))) (q (q (q (ReplayFast.packedGroup 6 0xd0a069c2b70199033e22c82571fe9032e7158c6e801b03ec0248173001903060c5916a81170ba41bf90c680cf062c033405780ae14e404580fd07aa06e44bc9552814712cc25c841108f23fea050c5871ff611e42bb409f98de3ea2025c9b70bd62722017cff7009600bc7e581551cfa39fc13c87b1008e10cc21a8ff31ff206f47c6815b095a3ea40da81bf013e379c35880a102a207fc00c8c930146165c36040a39ff6152465085611995028673e8e7f09b2134c26b8eeb238625541208272813f012c0178fcb0006055413c87b1086a06f47c68ff902b63ea40da8fbf010610cc7f984ad083602240fd87150686101426b80cd1ff60adc7f7846903b2161c4699274812f10cc72d404b80963fcc13c800302aa10cc9fd40798a060d52036c0d72aea0252025c3e708c500be001802f1e62012c7d4815f02ae3fe405f8f8c809700bc79881550006012c7c681651ff246e400e8df280cf10dc9fd404b805e3cc40aa80fb002e53c2017c1e102aa018c0b18169134e00bc7c6400d802e04aa001c00d00063fec0258fcb1fee162c234809f019e020423f87b90f6e1ef48cc873d03da025400080b11fde0b6c04c403d820a4782002c4cf1ff1000e8748003246a3fe2001c0671e62000c1ea803c80073fdc036804b1f96000c00280791ac61d0c8cc80671e6203940518f7680f307440e78ff10d163ea201ec0e51eee000c3328671018239f473f803d00763f7c7c680ff21ad01b60258fcb000a000c33786651cfa39fc0aa815f22923ea2033c04b1f963fdc031806700da3ea40e7923500f23fe2036c063009600140018105029a01b491a81a080db000c00281050d163fc40a6804b1f9605dc7fc81d11af63fda033c04b000a000c33786651cfa39fc0aa9149134d012e06180c51c623ddc0748f311fde000c025829f054e0a8c7ef8fed042a0a52002cff70966019c7f9806d012e3cc4a9986f70dfa44f439e84c709ae3fe47d4800518de3fc47df953903b63e3405080bb83663f2a050c5930dc5025e03680671fe63fdc06780e501d23ddc7e584c709ae3fe47d48593012e1c2439e87fc812f490c7fb406d80da03a47e584c709ae3fe40af8fa880db3cc426384d71225019e2598067017a02ec91a84d71ff23ea4036834501423cc4489809681433fc404f80e90866046439b409780061994338809f019e03140618e7d1e62025c7e58e311eee3fbc0198881237603d414f82a31f7e08cc7f640979e623fdc03cc593012e3cc404f91d280db3fdc26b8fa9246a3fe4259809f019e0284798891300f200147e5872f22be164c3b487450a16476c00c8b7280cf032c036800309ba0284798806702d2244c0b38fcb067e15b47c640a18006030402683d526f2440a033c06d00063cc40338fa9067e440a033c0791f96027c00290910dfa474a002c0791f96073c259809f1fee033c71a87e1063e00141d583b300cd01e606181f7075901b67f8806d1eee01e47e580e91fde0af406981db0141034e79880330102027c067920280f33fc40f0811900f2032e2638ff880f33fbc1da82bd03a201b47bb809f1fee164c03c815f0143135c7d440798102034c45588a500f220ca04bc6fd0e7a1b8a036cff701ca039c7988fef1f960ed40e884c700da3fe2033c59302d248a46c44003801a030c7f780a11e62025c7fc809f1fee000c6f887e50e020a7c15382a30ec23f7c7f688971c863ff430280670173119c7fa40038006028479880971ff2055448981671c123e32051c0cf012902860728f771fee02847f980971ff203a47e58593013e033c921870d0ec2121a050c003013e031473e8e7f07aa10cc6a7841109a23854320812c812f025c006c00d1eed025e00192351fe63fdc0488e7f1cfa0314263809f012e10d479880eb00ce16542bb83ed08d63fd47fe94ed0a7e385204bd07d0eea04b42f1864080073fdc06280c31ff611a4001858b1f9603a47188f311eee019e04f8ff7019e05ec6f6404b813e0b0404b400d81ca09e2001cffb00063fdc23480670f761ee437d9199001a3fba017cd811ff1003604f8ff71cfa39fc15e82bf05723fc47fe8fed001a3ddc05c8fdf0426490c7f980591bda3cc4074802f00963f2a017c0c501820f54219802f082642542ef9426801b3fb47fb80e51e6214847ef82ab178d000e7fb8ffb08d200347bb80e501ce019c798805d1f963fdc234809f019e1edc001889902aa05a44d38fbf1ff2024e26794f280cf027c7fb80cf08fd000e02e87bb0f6e1bec058800300cd00367fb8ffb08d2027c0678081001a3ea402f81dd20f100367fb8ffb08d2027c0068fcb01d23dec798400d81023fdc7fd8469013e030c05084b301461e840588001001a3fbc0658ff50126111414f82a7054617dc7ef8e431fd9032e02e8f3100f61c3a051c09f1fee033c90e40a19ff6074c0408ff708d2027c067907903c2027c02e8f3100f622f445f84cf0b39027e7fb809f08523fe204fc41b1fee03140608e7d1cfe10b420f8f311fe60394074804d07aa38bc91a8fef1eee3f2c20984cf098a3fec2c581d31f52017c05082bf1ffa177ca30809e81433fdc2348081019e1baa04fc2bd22063fc202dc1772295012e8f98f8c804f009c0a980272aca016c0158452804f009c025805b0146027c050810d12d6032ca5791a70655043608680270146) (ReplayFast.packedGroup 6 0x362204bc0971fe6019c7fd81e100ae02c62198d7309cd025e0338ff900ae3e342568097001202c405cc00f1fea0f4c02b8f8d008600bc1f587a90e42046a058c067019d025e0338ff90846019c7fc808f1fe2025c04fc0df1fdd025e0078ff5010e074416583d300ae3e34256804322ee1e9c1f5408f80ce3fe40078ff500ae3e340178ff7000a03842c98f77011e3cc401a8115085636247f987010ec202e2047c0671ff23fdc7fd80051eee078404880e10b26000c0448d911ffa003c7fa8479011e033486a82b71fda3fbc36987bf03fa1d5c7f9861d07aa10cc6db40919ff2015c20d841d0f623fcc6b9819a80cf019c7fd408f801e000c90f90d51151019e2638067098e0c4201dc0051eed003e0488fcb001e3fec0e98ff70076003e0488fcb001e015c7c6951f098e023c20d84351f7e3cc43ed852d21e100ee0488fcb01c200bc7fd803b0b1607aa047c4c70fad00ee01d8ff3001e00bc3a287410df6023ca998f31086a1c3a04ac52d08ad024613c80051eee003c0018047032237ca047c00f227a131c0658ffa8077003c22c8f77013e03d2007c0051eee00ec0078fbf011e3fec0ec80571f1a03c47fc802f095a2f2c38d8723227a02dc3b48d9503523ea47fb841d0b0e1ccc2838fcb096615840868cae811f00147bb84591fe639f473f808f1f9647e42cb8026811f015c7c68ff9001e3efc07881cd0e663fda007cff71ff200147bb84591fe6015c7c684ad0086003c7d481b51f96164c3ac400f801e02447fd400f9fee00147bb8ff9036a3f2c007803b88b23fca007c0e10b0e00bc0e981eb0e8a1c7c3a0808f0876015c7c680030fc60024007803b01a602c2048c543222d00ee2398ff4802b03446b74005802a015c7c6803b005e02440028095020a3cc204ac0150122001404a843302590246048845e802b3fdc02b8f8d007600bc7f98de324863cc4383871f002a10747fc8103095e046a00acff71fe600bc6f18f3100ae3e3404880151ff210d404b89368207015c7c680ef01e23ea49208fbe802b490c383871f01ae12b45e580150eb902567fb80d700ae3e3401d802f012a3fe40818ff3083a12b4921875d0e0e00541054103812a3fe47fb80571f1a00ec0818ff508ce10a403641039fee015c7c6803b000a040c7fd846900d9040e002800308ea040c7988433174a3b9a081c0571f1a00ec0178104812b3fdc04a809781ae015c7c6803b098e3fec065880f0e4d025604b8ff701ae015c7c6803b012210d43878ff508ce025438687610906040c38592351f96162c7fd4103886a24da07ac4310e1d032e02b8f8d005e12cc26795411f51027e21884b300ae3e3401780052a3e133c7fd8fa903ba3cac393909123321bf46f88f310e160442002c41b000a547c7fc84291fed001620d870f09663b9c1eb808f00ae3e3401780031ff600147df80cb08b201347fb8f7700fe00ec06b809507fa1c1c4bc915f028a027a002c41b0e1e12cc773847307ae023c22c8ff71eee035c23481191f520014081804d01e9046604080571f1a00bc00180ef03ba426c15b90c2822347cc7e540cb9e62106c38784b300ae3e3401a802f1f7e11647fb80051eee035c7d480cb0129037606f8788817710fc09640678006019c1ea8279009a10cc03f83fd0e1e4c6c7488387224e3ba49858f0900563fec225888a80cf03747f985811fee02ec2ca85991ff611a40338f31086a064429488f1070502ee7f980571f1a12bc7fb8fcb01c2037402b8f8d1fe6010c2c0802f02223fec23481d301763cc421a8dab1eee1ec40c082d71f51044606e8ff30b023fdc017847902223ea408c8f31022a3fd4a8f851b0a3a265400c8ba6823310d40c08db2822b54cc8fd838882233fdc7e580e100ae3e347f9804305ad037602b8f8d1fe63fdc7fc80dd1f5203bc0888fcb039e1cca088c1f501ba3ea47f98ff900ae3e34256802f0006262441b84b90d623fec4ca859700560c744c940dd9fe60374086cff900ae3e34256802f03ea05441b68019132903767f98ff71ff2107402b8f8d095a010c2ce84790b461af40e2857f0a5a150c2218ff4819f108c7fc40bf805e106c2198f3101ba033a05dc58100cf00bcad9953280af00bc0338ff31fee015c7bb81bd1f9606e47df81cd004e160407081eb0e8a1beca998f310e921d843a191470e82070473e8e7f1d7602ec7fc859d08b6107423f846b1ffa487c23b8ff11fda37241be85f7035614b485040bb805e019c7f98ff700ae3ddc0de8fcb03723efc0e680270b0203840f587450df654cc7988003017d019e02b8f77037a013c044802700060f5405d8f3100ce10cc2ce807f1a9e047407ac9790a7102ee02b8f77037a3f2c0dc8fbf039a009c2c0802f1fee03840f587450df602ec8e940b988b202e423f40bb885a3fda02bc057012d00167fb8f310856001204bcf311fee00cc017842d0209015e05d8ff300ae025c7e54057804e02ec7f9800300ce02440f085a30d7a071c2198056817702ec06b8ff68177000c05d8ff9017e00bc7988de31fed02ee05d8fa901ea003479840f5807e00bc2128104817700fc0138581005e02ec25984b91ff603d40d9810c81eb11e401f8fbf03aa03d404a8703016e38440d440bb807e441c0138581005e424439e8c6f0ffa02ec7df410d9f96369c3fe41059be2034440b40eb80fa)) (q (ReplayFast.packedGroup 6 0x6ae949916708e20e6c174879f0f021bcc1db83b9258a429406f81d3035507a60f581f7133e07cc5fd801715520bc42c0832f164207b43bb90df20b61e6c0f481f083ef009c56181ea83e7323c27883cf03d707ac1f241f191d233a48b3839b11a24a4c23883b701be074c15f81ca83db4e6464741eb991e00645908ce90aa2333c015810b173107a62a88c8e83b3027c5f841d5a21e4b12008c011073d07360088d0c80ef004403b413b802204ea0a5c0110295072e00893a4838f004489641c38022087a0e0c0110c4506ee0088244835f004436e41ad80224d8a0d5c011237d06a60089200834b00448c741a18022426a0cfc01122e906760088718833700443e64199802245da0c2c011116505ee008916c816702cc76c41799f6630d20b9c511004d054e6e99342829b506c01541459586009a0a1d4e1063104de04f8d10816b02d415282a71d3502d672e82a31cc102ce0358dd881531aec35f83cb13dd024e40f83131a11021e0c18092810b19449de40838d124932040c09f13910146053930e8023014400c80871142050c04280810106414c3c790b500a2397c09b86830f0a48640548011016602d42f592c71a9902d604280510102020c829878f0232242a041c15300a2020c042801710b2391c11280231c9221fa043c145010e020c042808100a219f49a38611026e209c8de88130f364364a3885891106449c43c40878106021404080510cfa4d1c09b878502a617dc00880b5016648640438e5e828b009c09b8827010221b49498611224e226a09bc017026e08940a2413780a200643c690df0102020c09b4145829a051209bc1731eae48ec09b417390b64b1443641458f1a014400b83c10289054e0158050829b0c240284137802e2162040c153002e020402180508103054c0a6805101020a2c0288083010a00ac483889b026e39220a9d2e30101053600c8050828b48f4431408180a2006404082fd10e201440a688af02321e3c0a2414d804601420a2c85f247622220a1c01710d5050628f86ae826f0894723405180a2009c21f891c80a3014401340879b32176c6dd4081802e217a028c051002e1b3c040864510cd02065618087211a1b3c0404087810e10fc4334087810e045c09b843f1135021e21f883e8103229c41a88cd111a48ec3c7878716da4b244394051804e1b5c0408eff0a36147c0288141071607ec02b8087109621144188117026e2122043c087010a37e40a186b522aa1b9c38292a321e9050e33a906c82833bfc28f851b00a20a7c1c581fb00ae4a5c042915514c21b9a040c081004e050448a8dfd0cb623842a888ef06923a220a0c01710d205044848e3f0fee1e4c91d889c82832664040c8530102245401386d7002e21a40a08777122204a41ac8841110a4e64470414181063bc41c2889c8103214c0138081010a0b64484801715ae21a42208884826f3a6491d40e59cb601fc07281c6825f37646ed86c0825b0a2486389d6805b105420b802d0401049e00b80e0824b012c00b800f022e16d2025c04b137904861748825218d047e04f8960823b005c1bc4119a16a100a08ac5a50b9d044688283a6821b1a0c9ae410580660412081c3d907f903d60ea94fa81c3010c56740dd9eaa0aba06cd4850619035e347813681a70e5c17940d188024a72067c03722260f42065c09f025902fe1978026817335441cb8c328163006400780b101720f9205dc93113a6045c51040b9822e012a058c019198d028e2f7812c814324ec04fc43f004d025ea3e85ce81231a148d9408f8cee26ba033c01714c5015e3d881ca80872a7c9f880270056019c228805700860ac4308819e80cf010c35a839c80af010c54f84f9177e04b2021c3c1158100be2c08026804b00b40108246801f550c56740099042252a002cb6d116e479a001c2791fee019c7fc8429008610cc05d80430866019c7fc83d5000a3f2c001804d00fe05e47d480a3046a003c0048ffb09a24dfc680854c8013010c21980671ff20f540028fcb0006013403f81791f52028c0078ff51fee119c02b8f8d005e161c6ca80250e5e14f43b08fbf08fe035c004404380ce3fe47fb800f1fea015c7c6802f1fe6010c1e9841d095a0fac22187a30f5214b43d08747219217dc015850d0a12160425980a080cf00147e5800f086a0644385803b8f621172004c1b51eed00160028f77007600247fb858b0aae0784033805f00ba3ea479887b103023fe42ce8429117d019e0048ff70b1603840078ff508da074c043802f1a1a00147bb808900060adc3768ffd057e3fba01dc0091fee162c070800f1fea11b402b8f8d005e106c01d8ff300860f4c08a847f1e621eec21a87a729463fe201dc0051eee00247fb858b017d00260078ff50012119c7fb400980ce3fe47fd81e1001210bc7988ff7000a02447bb400980763ff40478ff103a2019c7fc8ffb001e3fd404380571f1a000c0048f31006a036405880ca801300ec7fe808f1fe23fec001809f0012025c058d041058500260338ff91ff6078402b8f8d001200147bb80b11fe612b405c4097811e3fc40e8800f1fea021c3e68741005e03747f7403b812e00ea065c05d0195025e0338ff91ff6078404b80cf1e6202447fb40cf88563fda04bc08f1fe20b2c0e880671ff2003c7fa808700ae3e3404b8f3100ba00d406c80cba212) (q (ReplayFast.packedGroup 6 0x362c6ba86770cea131c13a8527012616042ca829f060a02746b085c507be35e205bcd750132355c022800f1ad20aec6c180e300aa19dca548481053e1eec3df809323361ba46b282e307a20ecc036c31f13dd00fe23481c31ac206f46a9803f00d9026633a867901c201140078d69057601846c180e300aa02dc26e80992a5603c4073846902361b2c0ef819e8237026400786770cb2195433a8611020b17a409240e78cea026433b80e7024903c64e581171991039e04c952b016e137400786770cb2195433c85e904f2184437a80b187c234f204cc0b70162026205bc04f00aa10e406540b1832635d204cc055001e35a46b0804f019609e421c835f06e2060c6ad83ab1af253341908afa809f02c46c1804501c6013c6a98059016e003c6b482bb05c21db48cc8098816f19dc14f82a3067235b2058c0b11b0611646bf8467008a003c6b482bb00aa52a2058c459009e016433b8679053e0b3c19d80b1009e08941f3800f0cee19d433c827900560d7c0708d4b1a761f9c5ac40b18cf220746ab802b2a5501560078275083619dc02a80b1119235f2058c1ff00ab10b402a820b1de50156216841b0cee003c745804507aa531c97995531b7239bc2ea846e809f003c13a40459d7a35c42168ebd1ae254fc02286fd0e7a003c73c80cb009e01540878eb1016209d433a80810cf202847588677044a012c1f080190812293422a91c8816306340ba81871d82380484e8e40810f168c01340559d7a35c40078e792a7e013c02a81051b51015675e8d71001e39e4a9f80550196019635d8071004d015602786750102375401a80450dfa1cf437c82830dee02dc89e86fb00ba015470091f701de3ad408d8065010e31bc9468e23036a3902043cec10cea020475884b30d02149c2c087fd1c820eec0da83bf0b2a25d47118ec50ac203d2032c4e300d501567588dd500aa53cc04384b300d63b0202aceb11baa02dc711950b01e2039c88f8eb5058e075c0a58dc5038e3b1474d90411d91013e02286f923321bdc02e86bf02aa3ac40278dd502ce058c0ac8ec11c823804043911f1d6a0b1c0a58ec5174e16541ac932c809f013c87e8da8809f055433c84eb037a03ec720815d1c01011633b80451c2e37b403491d11cc236a401a81551baa3ac40538092808b099475c8677083610ac76083d5298e27d464b8dd500ca133c0ac8e00801f015433b86750cf20114007821f0466085c097953f00aa19dc33a8045015a106c02782331c2e1bfc37482691d7a1afc33c8211056a0ab4828820d06be02c47728de5078a06f4727404f9daa01160978055008a080c10a829f0e2202d410f821d009e0d7c100404f8cee19d433c804b024a372c0de804f025638dc07d815d1bed087610f86790cee19d40078217845634ea10ac203008a015435f821706b2414410a42178406011409780550cee1afc33a8679042e4144106835f066e37d410f82110162012c15a8221043a30cc6e58e67076a06f471b42219baa38040de815d1c81087629087010ec200dc21691bb017a154cac94217808a015435f8215855a084633a821f149d080e022827a8403414432c867505ee182c10b41fda37602f42404045825e015413481fd1d6209a410f825d085a0844a9f8203053e19e433b8675001e089432c87130402011413e82ab179a36b4a0f87e91bd9080e33b867929ae48fc23142018cea08020fec2690422015432c86bf0d7619d482894dd05a62304305802b042a080a097c12f04d235d2097c055043e19d433b8d711b0634ec48d8679001e038c35f827b1aca08749f1822b056a0ab422c90511afe083419b84671af2356c15e81db02f50156097805504d23ac2097c0551ae23af421680cb0baa398429086ff04f61d3c11d405584421754111841b00aa0afc0978269047654fc3d287011c2e1794739412f80aa0afc2f28ede80ab17541108223083619d412d826104be19e4070953f0cee08c4119823504f604bc3e787a50ede1c0417095971bda0a7c01a8054825f106c77485d50d7619d42f985f5005607f401391e31c9a16040388e551c8a04bc1fa85570b76208c4e54235883654fc33a8235047717d42f982398d7619e4013807107c108d63e787a50ede1c041718e210766055408e42339cde09a476a4231806e526c8dd86ff04560a62111c6770196082c2168ef30a721794a6380591e0e36e41118e6e844319dc11080cb041635f4a6385390bca354c02c8d8f1aca088e15f80d48443098433a86791b06038407185d5049219dc20d82211b0e088ca0282310be62d1469e87cf0d461dbc408881b20b61dec0d59343057a0b8a118c28b004e14744f78d748447361c33b86751a7635d413484310439088677486750812101c11b84df1b7e534a10fc659003200ac17b9082843b35942e38d7c816b02d46d48d9d0542369210bc5751d9239cc1508eac80a3014404942158cb219d4828860b0ae9084e20f80ca8417109c0ffc41f1b0504be72286bf0d7635d40ff8163229604ba101cfa51dd907fe0ff8e04840318cc2ba8ede83ff35d40ae8e4483fb17c401384f3019507de2f680ca83e71a1c1d090c483e30e6c174830321be035e3cd83b907361e143cd8827214a3f9406b83b722ce4a4c16480df0ac607320f6c4bb035102be8d8910f015e48620f5d10f171d015691f80550061) (ReplayFast.packedGroup 6 0x19dc35d8675003e00a473884330c8a00c677a85c71a7500a60138025003e00a4003801d086e00c40068037007306f423140378d7600fc2d04031800e007421a8de88053001c0ca8038803f137400e80070d7e19d400f8037056a00c403d80290686249c05a9041093100a600e80070d7e19e403d802504da53c407d8029142e4a8402482b509ba195432e867502023644820834f016a27bc437892480631afc01b82b5003e003c33a8031124a10fc52740378cea003c00f80810cee00dc02280471b96171c06c843f1a75011e00380470112137432a86bb0cea19e495081bd29e20034014803f0202167c1a14045800e37840de800d1c96057c7054037800e10cc00e401f80ca00760038025003e065400e86bb010d00c66e58dd5054e00c200fc051003b003c01280070d7e19d433c80e9031e09bc72d807f0f62007c02682b5003a02ec05a82d1052e1814230401d8d7e0ad433b86751b9637546f080310b8e0a9c521400f804a001c01b81e1031e003c00e800700c619dc33c801907c2011465c89bb158a2d2408b816f0e6a4c5200ec01d004a013c30886cb000e00dc0c780e90cee19d4774802b003227bc02a805700d206f46f48607074a0492034c3b31d8236f415e880680af10d40034055800e09bc21a8e70803b1844012804f0d96001c01b826f031e03a40658e5b00fe1ec400e804d04da006421e85ef00aa015c735841f1cdd015e02b8eb91c02375473c83e90275015e15e805701aa368202bc2072a76466c3b791831b6a12bc018404f801e00940038037031e011626e86770cf200641f089ef1d7e0b9a007c025000e00dc0c780e90c22155c02286f5001e00aa022c025000e00dc0c786770cf201141f08630808b1afc0128007006e09bc0749041055a063c33b8679008a3b047388ea705420f845224037809e015c01b85570c2219dc06580690dea00ac2f882b30c4a34f2034c4ed00d5015e0128007009e032c0288195031237a427c80558cee00ac2f885ef196a18946584051800e1afc33c8056809f013c012800700a205fc0c4925680a300dc003832d004a0064054404f806e01162ab80250c22001c26e81950dea1aec32286770cf202c201fc025000e195432e832d1dde02a201cc1891bd100de01386bb0b41009601280268067001c33b946c804b001c33b8ed5004a032c20f946d1da1009600384351dd2044c00386550cba1afc35d86750b463b642cd80e91b2242241e38ecd05aa0d1c851802b00fa003e1d284a2800f044c0078279004a19d433c80e1007e54fc02a8045001e19dc35f86bb00660aec01b83b306b20dc41e582e3047a0e4c3b782e90df6466c70b8069000e00d401c953b25361a343bb877b064e475c71b8dc71c96048c0494037808a003c02a803f004a00cc33a803713de0c7c067804f00a201b400c8c3280a319dc35f86791c6e0064a9580511b8d01b618f82bb00ba032c0e187df076a006433a86bb198e02040b481e71a52168c2878cef09164ef46a8404f863e19d472787df1c1e0cd400c8ee5076a30ca01bc045001e015401f802500660aec33a867901c254fc065867702aa0d7c8e886ff0dd20b84171829f009e00dc2ab8e1f004d00de01b8d3b27c64e2c6a8404f8cea19dc5ac8239168900de01f953f008a003c02a802500660aec0aa91d10dfe1ba4171835f019646b433a867901c219dc9c58d3d0bd608d2019d53f1d1638ec027806d006a00e401980371b9e3a146d08155031a11648e88e8f1d0e1c042c984671bbd01b603486f70dfe44f437487ed1d021b6c33a867901c227bc18f83351bf6073c0ae87531c6a02044c9813909c61a0407b90e2809f38ec06586bf0d760ecc1ac837107960ea401b80690dfe1c04374876105c649143f780bd1d2e3a4c2428d911b3e1604204937a806f19dc01a8033006e373c6d08e59037245c40494025807e54fc02a8045001e19dc33a8679009e00941d9835906e20efc11e809d053e026474082bd05c61dbc37d8ded00d200d403640998cee19e415d82e30ede1bec8cd8e171bda01a400380350132372c6ee833b06421aa46e0409daa7e0174172876f0ed61bec8cd8ded00d2001c01a806d057602646f28ddd0642052c6e083cd1bd502662b681bd1b2e041c6d8406d9b4206f46e74025801e09d4027800f0cee0094036829f013227bc04980192a56373a04cc00f1d16013c01f953f00aa19d40aa8187032647446e78e8f0e0201ac3b084b309be1604243406d809e003c0128e8b007e54fc02a804500da05540c391d11b9e1c0401a876103f901b64f780192a56373c0de8da1006643e46f64025809e00fca9f8055008a0aec01282e10ede1bec8cd91d103de05540364025808a0aec027822503c219d433c80e1007e01540658677053e009419d8099198e34ec04e8b5906be207ca9583070efa154c3d58d29016e17d4aad8254816f015406585d50bb60e9c6f783e7229e143c21c409d8cee19d40228055019600fc0f0804f013234ec33c80e10576089418f92c5023a08d43be81930bb21eac2e4843881330aec33b8019046a08e42ed8c1f1a7a4f645a2404f801e09e201fc0991aae00fc02781871ae9013e6ba803f0132355c35d818d010d00fe6c1803f1b1e11ac05b403f80aa013c065843900aa360c0078d6900c2011415d804f1afa02646ab8679007e)))) (q (q (ReplayFast.packedGroup 6 0x4c5968972808b0bb43cd87990f1a416c18a804501b9024604f8d3a80471b540114089840a0092043d027204614f47e0404193ea33ec2d8804080d7261c13a810300d501f6793853d1e85016602c922d032d01ee115811080f3009435a805680e3027c5fe406da7ae07a2003c0070c6901ae003824080d3001c75d4065800e163202bc00720d9014600391f88083001ca134037800e4e0a011c0070d81007e184800f8046003a008c2e90736204c408881b21be416c3bd879f03564a4c8b3810d27da0ee430c861b0eb6077416e81cc801f011c065800f002e00ac00881d9184613e44f588230d96155c308855122020092008c1550022218452f8ac515320e6c27c92cb1ca2208c36588131022206c2ab81d308e21e3482d879f27da037c15f81cd2622156c55380251dd644545374011800e00440aa802b13d6007c26e84f9004e2c4c65c8a1d171207d401b82910b1a32d201bd0df0f1a01cc19990530d7a0a84a67859e803f27ac01585f7006e204c408881b21be1e343bd879f06664ad402082ff105a0ee41db80df0d0604349a18329039e0aec0578bbd260640ac411801d88e20732008c02b0d660a7c1c889eb003a00dc40988111036437c3c6905b0ef60ccc11282ad04fa35ac5708893177a06ac9a18823049a004200ec00709f2009c9058cb4801f011c0658947007e007402380cb128e00fc00780470196251c01f869f006e204482d801f254a459c0f08557002e009c3e280e0803f011c0658947003e00fe01b88110ef6204c86f804b0cfa014414f8057007e2c4c40181d880af00dc40d879f10221dec82d8949107210644b7916726864fb415d801080a3012c01b881b0f3e204482d8051129220e420c898d125a25bc8b383b70d9639440e982dd05b611c42a981cc80a319f401b881b0f3e20443bd881321be00fc0ec8b131d5e23440ab90c680972d244dd833d1971011e003838b008e009a01fc0371026437c89b939915c100de86c8f72804b01440128c09007e0144012804b028200da025c04b004a0144578801714ee0ba409b896d00ae2fdc0ec94e10f0a07cc5b2405780a2009401f908d006d014601383cf007d00de601855303b1009600b809f004a2ac2017d007004d00960128145007d0096017809f004e327c0258037007e1b3c0288117026e4e64045803900c214440f8802480ab0ba41cd86ee80a3027c4d4404d81be072a025c027065e00fe09b804d007e00ac02a8a7d009610fc679404b809a00fc0258051005629f402a8c0526062caa02ac03f0046014600c803e809b00fc015803f0032013467f8023007d01360258c09007e013400c8b2e809f4dbc065404d826e00fc00b8ab102321e3c41492930c22527c13e95131745012e0138007007e0e2c023c6d70969011634483a11cc607cc8e086c7026a0c9a01fc09f1a1d00e61cd877721be416c3cd916714ce0ee201bc09f165d00ce06f817a804b027c668401f802e29ea00ec0171589006e06f861d0f2e1d5c0ce81a500c20c8a007c01714bd00264f5869f01c22ee418d801d168a1a7c0708c1f13d619f400491b3001e054a004c69f13d6307c0708bb9168a0c6c00489050cfa00ac2fb82db05ba006c007816d250a209c1508146801f0924015869f13d6307c0708bb9168a002469885b7091e1844a07800f19c21ddc27694eb0665006e333878307c611c430e81d30eae0612004c67d005617dc34f80a300360b7400f8025135600249a1401d968a241460f802b003a028c019801b81220edc2ed801a806719f434f801f05720094333878307c611c4018c0df0053074c0bd40258492176c13882252509007e34f8d6b283e1e3c1128787268a09c200ec67d0bee34c42db801d003e35ac0b591b10f1e1e4c3c68787105e1e6c9a1810d0d8e439c0d883b90576056c07784710351007e2fb827d0c16184494287dd0ccd007633e91b315d6397c8da847104121d9200dc79d0f0e4d0a007c0e119c22d1418d8314801b10cc9ff40078036001c00786bb0c8601f4006867500f2003426e801f003a1aec01c85a2803f001c00d807d001e19d435d8643001a007c2598236803f001c00d801d0836003426e800f00d602cc6f78de104de09b46e582a91b9d007600384330037044c00d800f000e19dc32c86550cea02b413685e88037032c006803308463b42006c00f0d7618fc00d800f000e19dc32c86550cea007402b807d001a3b646f4826d0209007600d80070cea00740c09236803b003c00386770cb2195433a801e8037003c00386770cb2195433a801d0036044c00fc0ad0bd209b476c401b801e1aec31f801b003a007c729800701d219d433c80e11dd2018c33b843308f20334012807d024a012c76c816f04de1cc439a80290c964562012c00f0cb21954826401f801e00747868ec10836384c02f81cf03823c0200ec01b000e10d491a951f08b5006e00f800f000e196432a86bb0cea015c00e80250bd2103c064801b0a56168412f8e4c804b00cc264401f801e1aec32186550cb63c347608e1309b6166c7858f01057e11c402f81dd01c60f6c2a3870f0836067a00ec0070d7619d4294852303221682007c007004a09bc00e8007086a007c00e800f000e10cc014806b09661aec322801d001e001c33a80eb00e254aa014c6bb0c8a19dc33a80311ce1007e00e800f000e) (q (ReplayFast.packedGroup 6 0x7428c870e8057002479c8015003a146401780a9005a40948e6853900a6325a00ec0090e4a40b400e93ff013a409200ec009144a00560048007003a005400b802b1e721ec41c1907122b61af41ae834c8057005404c902c803b00243928015806600ac00e8f930e163ce401a870b1e72008470380151efe11640da80428057002401386cf062e002483880b4803b002476b80172542007434886ab0d9e1494262802b006740940548f3908c602941b4402b99f61eb407f808e803b005c83f8ee70056105406280c11e7202a4022902506ca0072015d2a108250086015803d0e1e00cc7e7802b006e008424f8081008216540d98043803a0092020c03d005600dc010849f01020554292403d800e00240108037093e005c0198fcf20e206f40aa9425254206cc349802b01023ce476b80a9098e1314812800f08be010404a4037801200dc8388026806f00cc7e780211e7205540b881511f26059c81680090056055418785248067008479c816902c601bc8168f93099e016a015c00900423ce476b81550a2a1f6401580331f6a127c0b081bd205a10c42314033800e0024a1281510d2a4d9caaf803d006d00ae0048515002e008479c81551f9e058c037802b1f2653cc96480fb0d7a4df2010c009008e001c00b8021006602ec7c9804902aa45ac3d880c31efe403ca78938501fa3f0c0728391075a0a5480d81a7200900ce004803302e6002402180478fb2009a021c00902aa00cc292830f02a100ce00b80211f9e0554816815f02ca3ed47c980fb29e10086003815529de0024187800901d2055401986cf20e21f640a8916b00fe3ed47c9802102b640b405984148067001c0aa94ee8057018c0aa816902c601bc8168f9301f6053a00fc0bf001100661b080088027004c00c801f015201ec794401fa08a14f47e44019815a084c03e4013802602b41098f4880273d3c0549048800f001c0134009804e001c04f802b013e049c04f80430032007c032801f002600cc175800924a2520c13e81a30aa202346e180908013007c1fb801300660bac17e878f216a252c2a88225008e01cc049800880270bac17e83f70026517ca3f8281044a011c3c880090f6a4d3c025407380560bf405e808d00ea02440d1807322f6011c0044091811a02c4048866d018d02f604685b71c4e183c308827d05f102e60468a2c815f0c2c5b64087810e02bc1d840938d0a012a042c2e90d121e0a040cfb5205a05840af8f391cb63f3a03dcf4b0a7a3d3a039c5b1034602343078e9104fa184482083a5268e024c673404ba39a012a011c11700f5007605c9028800f244400b83cf003a1b5c1c5821b000e21bc0198393234a008c00980e106ea007a027c085115901160408044803b07ec36b8ad701da0e4c1bd810f079e1b5c0948073002e086c02792e303f60e2c0e281a3071a0024070822b022e45ec00e40bb9f6a055c7e740b9a05e14f47e140b78c0220a205ac5290d9e02ce29483fb0d5502c60468024815f108406540ad885a032a054c4270195028e27d80ca813b108c0654099885e032a04bc4ef019500962a5802481231534012408d88a20092040c495004901a61cd80d6807f1a3c0464033807e009401386b500661b14034403f8aa200fa004c009012101ce004808080cb002405c404f801202ea025c00907c9011e00493e280870024619403f8012330a019c0091a9500ae0048d50803f00245e6401d80122e4200cc009198d004e0048a4e801f15240124009801e05340218009008e0f04009896f1376003c206895c8027002402183c10026006402540138086004c27e90d91026437c08b83c100324ad2009c027078210fc65a4009801e0534004401181be0afc00e400f804e003c01582d9001e00ac0088013087e010c00c8309044a00cc00f8afb007e2c8c27184bc807f0c24112867d04ee006421f894d03ea16c404b8513007e032c27c84bc807f4c2c09f83f0803f0c24112801f256d00ce50189e510a2187c06894b100aa4e2c23882bf03ba00ca00fc4f9009d0046015800f003200441128043087e2d6c96287811036004c965804e8027004c21f8cc88027003c00981d905b200aa009c0130032003c0218011044a4adc4808ad88027003c21f82ef09ba010c08c839b0f3a20a41dc916703c2155c2ce40118f5e007a007c0430782003c50e8cb911b2004c5f58019162600ac01385810022436426e8cb51ebe0192009c019004e0f040078b891972010c58983a100264364409838b03f601ca009c0270dae137485d400f8032010c1e080470132002401f84fd023e2524009896e8013009c00c800f27d2026400c83c1008e005c004409980320f0400780270086012c9f48d3c8087005c04f8042812755f4012408380d2009a003c38b000d01162a380248037045c4f64013873600ac2fb868305da024c022878724320c9c4008013010647047b382c90f261e34417879b21ce2f24238801a80271a0c02287872432205417690d901264c0c009839b0f0e0c9c2998537236a3e2c3e880df02be083c3fe91252a7501161cd878f105201141c090e70a660092049c39b008a0094049878f10523b1c1c04093808a009417686830f0e48642ec85db0fa214dc0414045821600aa009c2ed07364864193804517920ee406f82bb02be1ff43a287432336451c39c918901ea) (ReplayFast.packedGroup 6 0x12c4324848b065233c486390df0f361ddc3bd905b1d5e022c8b39293073604c423882c9076e01341dc4001804e0054863877720b61e0417483e7094a002c00180190036022c34492930492194c30880010b4a17a40f4401b804e005467840198eee42dc099868f0981002e013805d218e1ddc85b803900c6014c330867b0d42009c00a81e90b9a4b9c67140078c221904003801f0002184c5a9800b26de2d12005c001003e184c5a9800b0002007c58c8001003e019c4f2861316a600844a680070baa008c01383e700f61544330836b0171001e00f8001013e001c0fb8b44800f001c000801f013e019c3098b530c22527c724827d044a507c573400b80fa009a003c001003e027c01b4001802e001c00092e10085001e0078001002e0084050800707364b8455580270266025c02e804f0c02155c3ce83b903c21682003c001002e1844010800f0c82009c0378a9f063e02845558133073613940a8800d1f7100062ed800105d2186c003839b214a02143c2878721be1e749628025076d001e00085a705d21a1400383250f0a2024024848b0035001e308808f000d000600580010c22006200dc04b001f0054013400b8002184c04f803d0c22527c13e800b0eee3bc4a89802c8017447496240018c2617540058021001e0ba43bb90b50ef60004852400f813e4b141128e4913864e6439440018d0a186c30c800100c21774125800f1d5e0e6c3ce882907720edc8b382dd03a60ba42c2801b218e1ddc37084bb0a5e072a00dc1570399003e1cd82e90f0a1bcc3c390df101220bc3ce92c5218e03cc8b383b9076e08a40e982dd035a06bc3a58491092616142b3400b80020ba4308800f214a002c017400f87360ba430c861b0d0a1774007878f0f1a42d43c3879b1d5e0ee43ad801a801f1a1430d8619000201842ee8029004200c408f9513001e0a848da40318d0a186c30c800100c21774014839b0c22004c8b3800f005f023c5dc400f8aae0e6c17491c1221e068c3cd880928ee1224007402985d20c0402a94b127164a743bb81d305ba3bc437080f9097606840f381cb0a7612348e08b8880370e6c174878f0f261e3485a87d1105e1e6c86380f322ce0ee40f683b680171e143c390df0f1a1e740ea40018c261844000800b0033023c023400b813e00f4a0d803280030ba430d86850736006402f8001001602ac19494b10f0e08bc3ce874d12f60eda00cc39b05d2186430d86850032176c85240198de61e1c417879d0d920ee401883b680270ba44138829105e437c3c3879f06064e04757400380b6000a004c09300a6009c03d85950012006c0148019002500a6001801b004e0024049819300a601ec01d401b804e024c032805300f61c3a00cc1b508b90026001802703f2024c029807b001200bc774801b003218bc133401baac6015c05380590cad00660018019012600bc00d803500a1006e0208053004e01ec004922d01261c2c87a801b0e5601aa00dc003036e014c013800900f648b487a808301261c2c0c9801900ca05440f080172ac6535c3d680030346006400b8029051e020401983b90f36437c3c6801b13a101060018053004e002403d80190126005c0c987ad00ca01040df8c96808301d40e4803588b20242004c5af26a2000c049802f004e019417d8008803750d400d812c80530034050808d023e3dd47b180348043008400140258b4e0094113822d01be0104115839b05d21a240148061065204843c2880905c21ba42c284a70a5e1552014c0df00520092020c1d305d21a24238855f2526209c41490df10121e1c8638eaf02ae06ec3a287fc804b169c1cd82e90d124e2c8b383e3115a455c7c58227045608b4413824d039e037c86f90c70eb606ec4bd401180aa4e2ca58861f253a074c02f80108027004c0124003804e01c404a8041000601bc02e831680070104001859500da01cc0378099036a1c3c043802481330104039806f126d01b6020806f00da01cc1c18095808201cc036806f016901c6020807300da01bc02e80b327fd01060388026803b007453280408127014c031805d004d001e00381788123001c04d4009959a0022047c7d300110236003813c8103001c4ec407f800e15aa03ecdf9001101ee9ea800880ef4f4c0044075a52e0022039d071001101c6358800880df146c004406d8a3e0022032c5110011018e85e800880bb1b3c004405b8d4a0022029c6910011012e00380708093001c0ec4047800e307a022c00712e1010e0038a7e8083001c541403d800e30b201bc00715f500d600389208067001c501402f8d4e0022016c00716dd00ae004908d00d900861bb8008803b001c52a9410802b4234004400d800e0eaa001c009008e0024001802f0029000e003800d0006005400e802b0302062c0c88fb51f263f3c01085d502123f62010c009003a00540108519082d00ae00682788043001c232900f00420ebc80d40218056003400182bb00c2007400a8021005a066c0cc86f702923ed40c0817702fa3ce47c98fa31f9d00b600e801503b607447da817d1f9d00ae00e801501b6037c0c88fce801b0024003800d002a007428c826b1e72017401585d504c2403c06d80a906ce409481891d9112a0ebc8178077203500ae0048519005e00b2006d4c50006005401580c9001200ac00e80150a32003422d8009002a))) (q (ReplayFast.packedGroup 4 0x1e0008003022e0124009929321a611c417488dd0f0a1e1c86f878d0f3a0c041dc83b703c6079415f81eb02f500160018001022e01fa001c003003e0072001c0010006001400581e1001e009c03d867b0032006c01180070c2222c2003c01b02b6055418f81510956002454d8007001a3eea011c04909ca012a00dcaa309ca2ab200cc003063e0034002802700de0554001831f001e05447dc81331555002e0138077000b000c013805d002a0064005800502662b4402785570b41006605180971525002e0138015000600245688ac71556001c09980b72269000e00f8a628003005c0008a9f004e006c000801714e2000400b89d1003e019c0018005801e2aaa001c2ed00862a7c2a8848b015e001401f827d153a16940444001803e000c00080368007009c005800f0006000400f8b230032006e02e855100f10066343848b13ca2b9c18d8397051253840b58777104e0a04778933d01a62d4a005c001003e2c62001c001003e2d6a000c2e900020124007804b02661a3c24584e502850006863877721be1dec3cd80010016431c3bb80010006139405180270942005403d802b25ce19849a88ce280173abc1cd821880030004001d0c70eee1dec0138015192204cc5b68eaf17250006863877f0f821ddc3bd82e90aa2009c2a980150002) (q (ReplayFast.packedGroup 2 0x840008993004e00544d0848b13961a1c41e8581002e02840028003003e2534174801100d2089408a8808800b000402240038002005c05089cb0006007c4a64003808a000c227811e800726dc0228993125e08ac2a980108003005c00f80030002045c66480030002045c02480051632001c31d800f1921) (ReplayFast.packedGroup 0 0x27087e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37696 : (runProg 6 (evenMask 217) (s37696,get4 s37696 0) p37696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h78 h79 h84 h88 h93 h99 h102 h104 h106 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s37696 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R Z7634 u88 88),(R u1 Z3 1)⟩,⟨Z804,Z5243,Z804,Z804⟩,⟨(R u99 Z1793 99),(R Z5624 u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2757,(R Z6190 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4355,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,Z5350,Z1032,Z1032⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5704 u127 127),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3021 57),Z6414,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4668,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5445,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2260,Z5828,Z2260,Z2260⟩,⟨Z3359,(R Z6674 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z581,Z4845,Z581,Z581⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5531 u93 93) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2454,Z6008,Z2454,Z2454⟩,⟨Z3570,Z7001,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3875,(R Z7740 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z5275 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,Z5641,Z1831,Z1831⟩,⟨(R Z2850 u56 56),Z6248,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4419 u93 93) u127 127),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1077,(R Z5380 u106 106),Z1077,Z1077⟩,⟨(R u46 Z2137 46),(R Z5766 u106 106),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u52 Z3079 52),Z6460,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u78 Z472 78),Z4771,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1358,Z5476,Z1358,Z1358⟩,⟨Z2288,(R Z5846 u127 127),Z2288,Z2288⟩,⟨Z3417,(R Z6754 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z598,(R Z4873 u56 56),Z598,Z598⟩,⟨Z1566,(R Z5562 u93 93),Z1566,Z1566⟩,⟨(R (R Z2504 u104 104) u110 110),Z6050,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3620,Z7198,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4043,Z7791,(R u1 Z43 1)⟩,⟨(R u84 Z905 84),(R Z5300 u56 56),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1888,(R Z5667 u106 106),Z1888,Z1888⟩,⟨(R (R (R (R Z2927 u88 88) u104 104) u116 116) u118 118),(R Z6306 u88 88),(R (R (R (R Z2927 u88 88) u104 104) u116 116) u118 118),(R (R (R (R Z2927 u88 88) u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z318 71),Z4489,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z5405 u56 56),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2213 u35 35),(R (R Z5783 u56 56) u106 106),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u126 (R (R Z3210 u110 110) u118 118) 126),(R Z6518 u88 88),(R u126 (R (R Z3210 u110 110) u118 118) 126),(R u126 (R (R Z3210 u110 110) u118 118) 126)⟩⟩,⟨⟨Z519,Z4800,Z519,Z519⟩,⟨Z1384,Z5494,Z1384,Z1384⟩,⟨Z2334,(R Z5863 u56 56),Z2334,Z2334⟩,⟨Z3469,Z6852,Z3469,Z3469⟩⟩,⟨⟨(R u78 Z695 78),(R Z4897 u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1642,(R (R Z5578 u56 56) u93 93),Z1642,Z1642⟩,⟨Z2556,Z6102,Z2556,Z2556⟩,⟨Z3696,(R Z7354 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4289,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z952 84),Z5323,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5686 u127 127),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u121 Z2955 121),(R Z6358 u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4583 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5425 u93 93),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2244,(R Z5804 u56 56),Z2244,Z2244⟩,⟨Z3321,(R Z6568 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z555,(R (R Z4823 u56 56) u93 93),Z555,Z555⟩,⟨(R u84 Z1429 84),(R (R Z5511 u93 93) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2413,Z5970,Z2413,Z2413⟩,⟨Z3522,Z6892,Z3522,Z3522⟩⟩,⟨⟨Z758,Z5216,Z758,Z758⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5596,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u99 Z2655 99),Z6138,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3763,Z7503,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3835,Z7652,(R u1 Z9 1)⟩,⟨(R u1 Z817 1),(R Z5248 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1799 99),(R Z5629 u56 56),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2766 u118 118),Z6200,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4371 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1047,Z5356,Z1047,Z1047⟩,⟨Z2083,(R Z5753 u106 106),Z2083,Z2083⟩,⟨(R u57 Z3031 57),Z6428,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4687,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1316,Z5452,Z1316,Z1316⟩,⟨Z2266,(R Z5832 u56 56),Z2266,Z2266⟩,⟨Z3376,(R Z6688 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z586,(R Z4859 u106 106),Z586,Z586⟩,⟨(R u126 Z1541 126),(R (R Z5545 u93 93) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2461,Z6016,Z2461,Z2461⟩,⟨Z3579,Z7083,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R (R Z7754 u28 28) u104 104),(R u65 Z31 65)⟩,⟨Z881,Z5283,Z881,Z881⟩,⟨(R u52 Z1835 52),Z5645,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2855,Z6260,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z302 7),(R Z4432 u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5385,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u46 Z2147 46),(R Z5770 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R Z3118 u116 116),Z6480,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u78 Z483 78),Z4776,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R Z1365 u28 28),Z5481,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2292 u106 106),(R Z5850 u56 56),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3425,(R Z6774 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R Z621 u14 14),(R Z4880 u56 56),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5566 u93 93),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u57 Z2512 57),(R Z6058 u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3637,(R Z7217 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4199 u93 93),(R Z7809 u104 104),(R u65 Z63 65)⟩,⟨Z917,(R Z5306 u127 127),Z917,Z917⟩,⟨(R u102 Z1899 102),(R (R Z5671 u106 106) u127 127),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2940 57),Z6316,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4505,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R Z5411 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2221,(R (R (R Z5787 u56 56) u106 106) u127 127),Z2221,Z2221⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6530 u88 88),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z535,Z4807,Z535,Z535⟩,⟨Z1390,(R Z5498 u127 127),Z1390,Z1390⟩,⟨(R Z2344 u110 110),(R Z5868 u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3475,Z6860,Z3475,Z3475⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4901 u56 56),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1655,(R Z5582 u93 93),Z1655,Z1655⟩,⟨(R (R Z2585 u54 54) u58 58),Z6112,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3718,(R Z7372 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4307,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z998 84),(R Z5328 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1986 7),(R Z5690 u56 56),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2959 121),Z6368,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4601,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),(R Z5429 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,(R Z5810 u127 127),Z2248,Z2248⟩,⟨Z3326,Z6588,Z3326,Z3326⟩⟩,⟨⟨Z564,(R Z4828 u106 106),Z564,Z564⟩,⟨Z1433,(R Z5515 u93 93),Z1433,Z1433⟩,⟨Z2425,Z5978,Z2425,Z2425⟩,⟨Z3531,Z6897,Z3531,Z3531⟩⟩,⟨⟨(R Z779 u14 14),(R Z5221 u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1714,(R Z5610 u106 106),Z1714,Z1714⟩,⟨(R Z2661 u116 116),Z6154,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3794,Z7531,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R (R Z7693 u28 28) u88 88),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z5255 u56 56),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5633,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2825,(R Z6216 u104 104),Z2825,Z2825⟩⟩,⟨⟨Z247,(R Z4396 u93 93),Z247,Z247⟩,⟨Z1056,(R Z5362 u127 127),Z1056,Z1056⟩,⟨(R u57 Z2097 57),(R (R Z5758 u56 56) u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3046 121),Z6436,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z443,(R Z4709 u56 56),Z443,Z443⟩,⟨Z1326,(R Z5466 u106 106),Z1326,Z1326⟩,⟨Z2274,(R (R Z5836 u56 56) u127 127),Z2274,Z2274⟩,⟨Z3384,Z6708,Z3384,Z3384⟩⟩,⟨⟨Z590,(R Z4864 u106 106),Z590,Z590⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5549 u93 93) u106 106),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u46 Z2469 46),Z6028,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3594,(R Z7128 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,Z3983,(R (R Z7762 u28 28) u104 104),Z35⟩,⟨(R u84 Z891 84),(R Z5289 u56 56),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 Z1846 99),(R Z5649 u127 127),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2864,Z6280,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z308 7),Z4453,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5394 u56 56),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R Z2160 u58 58),(R Z5774 u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3123 u116 116),(R (R Z6494 u28 28) u88 88),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z499,Z4782,Z499,Z499⟩,⟨Z1370,Z5486,Z1370,Z1370⟩,⟨(R u46 Z2297 46),(R Z5854 u56 56),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3433,(R Z6808 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4886 u56 56),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5570 u93 93),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u121 Z2538 121),Z6066,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3665,(R (R Z7238 u28 28) u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4241 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R (R Z5311 u56 56) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1905 102),Z5675,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2947 57),(R Z6332 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4560 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R (R Z5416 u56 56) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u99 Z2226 99),(R Z5793 u56 56),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 Z3303 126),(R Z6538 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z4812 u127 127),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1421,(R Z5502 u127 127),Z1421,Z1421⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5872 u56 56) u127 127),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3500,Z6884,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z713 7),(R Z5205 u56 56),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R (R Z5586 u93 93) u127 127),Z1659,Z1659⟩,⟨(R Z2611 u118 118),Z6120,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3732,(R Z7449 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4319,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z5337 u56 56) u93 93),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u7 Z1997 7),Z5694,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z6386,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4648 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),Z5435,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2252,(R (R Z5815 u56 56) u127 127),Z2252,Z2252⟩,⟨Z3337,Z6608,Z3337,Z3337⟩⟩,⟨⟨Z573,(R Z4835 u56 56),Z573,Z573⟩,⟨(R u84 Z1437 84),(R Z5519 u93 93),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2429,(R Z5986 u88 88),Z2429,Z2429⟩,⟨Z3548,Z6905,Z3548,Z3548⟩⟩,⟨⟨(R u78 Z795 78),(R Z5228 u93 93),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1741,(R (R Z5614 u56 56) u106 106),Z1741,Z1741⟩,⟨(R u52 Z2680 52),Z6168,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3803,(R Z7588 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R Z7733 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R Z5269 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5637 u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2842,Z6232,Z2842,Z2842⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z4408 u93 93),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R Z1073 u93 93),(R Z5376 u106 106),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 Z2125 121),(R Z5762 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3059 121),Z6448,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4720 u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1338,(R (R Z5470 u56 56) u106 106),Z1338,Z1338⟩,⟨Z2278,Z5841,Z2278,Z2278⟩,⟨Z3390,(R Z6720 u88 88),Z3390,Z3390⟩⟩,⟨⟨Z594,Z4868,Z594,Z594⟩,⟨Z1559,(R Z5554 u93 93),Z1559,Z1559⟩,⟨Z2499,Z6036,Z2499,Z2499⟩,⟨Z3614,(R Z7140 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4025,Z7772,(R u1 Z39 1)⟩,⟨(R u84 Z901 84),(R Z5295 u56 56),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5663 u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2876 u127 127),Z6296,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4473 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),Z5399,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2196,(R (R Z5778 u106 106) u127 127),Z2196,Z2196⟩,⟨(R u126 Z3199 126),(R Z6502 u88 88),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z514,Z4793,Z514,Z514⟩,⟨Z1376,Z5490,Z1376,Z1376⟩,⟨(R u46 Z2304 46),(R Z5859 u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3443,(R (R Z6843 u28 28) u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z683 78),Z4892,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5574 u56 56) u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6082 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3690,Z7261,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4255,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z945 84),Z5315,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1957 102),(R Z5679 u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2951 121),Z6350,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4565 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1177 u88 88),(R (R Z5421 u93 93) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u99 Z2235 99),Z5798,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R Z3315 u127 127),(R Z6554 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z548,(R Z4818 u93 93),Z548,Z548⟩,⟨(R u84 Z1425 84),(R Z5506 u56 56),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2402,Z5960,Z2402,Z2402⟩,⟨Z3506,Z6888,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z720 7),Z5209,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z5591,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2617 52),(R Z6130 u28 28),(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3754,Z7457,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z185,Z4343,Z185,Z185⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z5345,(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5698,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6406 u88 88),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4655,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1276 121),Z5439,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,(R Z5820 u56 56),Z2256,Z2256⟩,⟨Z3352,Z6658,Z3352,Z3352⟩⟩,⟨⟨Z577,Z4840,Z577,Z577⟩,⟨Z1443,(R Z5525 u93 93),Z1443,Z1443⟩,⟨(R (R Z2450 u79 79) u127 127),Z5994,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3564,Z6973,Z3564,Z3564⟩⟩,⟨⟨(R u78 Z799 78),(R Z5237 u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1754,Z5618,Z1754,Z1754⟩,⟨Z2735,Z6180,Z2735,Z2735⟩,⟨Z3818,(R Z7593 u28 28),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,(R Z7643 u28 28),(R u1 Z4 1)⟩,⟨(R Z809 u79 79),(R Z5244 u56 56),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u99 Z1794 99),Z5625,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2758,(R Z6192 u88 88),Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4359 u56 56),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1038,(R Z5351 u127 127),Z1038,Z1038⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5705 u56 56),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z3022 57),Z6416,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4672 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5446,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2261,(R Z5829 u56 56),Z2261,Z2261⟩,⟨Z3372,(R Z6676 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z582,(R Z4846 u56 56),Z582,Z582⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5542 u93 93) u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 Z2455 46),(R Z6010 u104 104),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3572,(R Z7043 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R Z7742 u28 28),(R u65 Z28 65)⟩,⟨Z859,(R (R Z5276 u106 106) u127 127),Z859,Z859⟩,⟨(R u52 Z1832 52),(R Z5642 u127 127),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2851,(R Z6250 u88 88),Z2851,Z2851⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4420 u93 93) u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1079,(R (R Z5381 u106 106) u127 127),Z1079,Z1079⟩,⟨Z2140,(R (R Z5767 u106 106) u127 127),Z2140,Z2140⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6472,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z477 78),Z4772,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1362 u28 28),(R Z5478 u56 56),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2289 u106 106),(R Z5847 u56 56),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3420,Z6760,Z3420,Z3420⟩⟩,⟨⟨Z599,Z4874,Z599,Z599⟩,⟨Z1569,(R (R Z5563 u56 56) u93 93),Z1569,Z1569⟩,⟨(R (R Z2506 u104 104) u110 110),Z6052,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3632,Z7203,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4048 u127 127),Z7793,(R u1 Z44 1)⟩,⟨(R u84 Z906 84),Z5301,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1893 u38 38),(R Z5668 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R Z2928 u88 88) u104 104) u118 118),(R Z6308 u88 88),(R (R (R Z2928 u88 88) u104 104) u118 118),(R (R (R Z2928 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u71 Z321 71),Z4491,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),Z5406,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2214 u35 35),(R Z5784 u106 106),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3231,(R Z6520 u88 88),Z3231,Z3231⟩⟩,⟨⟨Z522,Z4801,Z522,Z522⟩,⟨Z1386,Z5495,Z1386,Z1386⟩,⟨Z2336,(R Z5865 u127 127),Z2336,Z2336⟩,⟨Z3470,Z6857,Z3470,Z3470⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4898 u56 56),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1651,(R Z5579 u93 93),Z1651,Z1651⟩,⟨Z2560,Z6104,Z2560,Z2560⟩,⟨Z3708,(R (R Z7357 u28 28) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,Z4291,Z141,Z141⟩,⟨Z958,(R Z5324 u56 56),Z958,Z958⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z5687,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2956 121),(R Z6360 u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4584 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5426 u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2245,(R Z5806 u127 127),Z2245,Z2245⟩,⟨Z3322,Z6580,Z3322,Z3322⟩⟩,⟨⟨Z557,(R Z4824 u93 93),Z557,Z557⟩,⟨Z1430,(R Z5512 u93 93),Z1430,Z1430⟩,⟨Z2418,Z5972,Z2418,Z2418⟩,⟨Z3524,Z6893,Z3524,Z3524⟩⟩,⟨⟨Z764,Z5218,Z764,Z764⟩,⟨(R u65 Z1703 65),(R Z5597 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u99 Z2656 99),Z6148,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3776,(R Z7513 u88 88),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3837,(R Z7655 u104 104),(R u1 Z10 1)⟩,⟨(R u1 Z823 1),Z5249,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1803 99),Z5630,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R Z2767 u118 118),Z6202,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4372 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,Z5357,Z1049,Z1049⟩,⟨(R u57 Z2086 57),(R Z5754 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R Z6430 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4691 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1317,(R Z5453 u127 127),Z1317,Z1317⟩,⟨Z2267,Z5833,Z2267,Z2267⟩,⟨Z3378,Z6690,Z3378,Z3378⟩⟩,⟨⟨Z587,(R Z4861 u106 106),Z587,Z587⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5546 u93 93) u106 106),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2463,Z6018,Z2463,Z2463⟩,⟨Z3589,(R Z7084 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R Z7755 u28 28),(R u65 Z32 65)⟩,⟨Z882,Z5285,Z882,Z882⟩,⟨Z1836,(R Z5646 u127 127),Z1836,Z1836⟩,⟨Z2857,Z6264,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z303 7),Z4441,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1108,(R Z5387 u56 56),Z1108,Z1108⟩,⟨(R u46 Z2149 46),(R (R Z5771 u56 56) u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R Z3119 u116 116),Z6484,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z490 u106 106),Z4777,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1366 u28 28),Z5482,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2294 u106 106),(R (R Z5851 u56 56) u127 127),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3427,Z6789,Z3427,Z3427⟩⟩,⟨⟨(R Z623 u14 14),(R Z4882 u127 127),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5567 u93 93),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2516 57),(R Z6060 u88 88),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3641,(R Z7227 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4215 u106 106),Z7812,(R u65 Z64 65)⟩,⟨Z932,(R Z5307 u56 56),Z932,Z932⟩,⟨(R u102 Z1900 102),Z5672,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2941 57),Z6318,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4507,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z5412 u56 56),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2222,(R (R Z5788 u106 106) u127 127),Z2222,Z2222⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6532 u88 88),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z4809,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1391,Z5499,Z1391,Z1391⟩,⟨(R Z2345 u110 110),(R Z5869 u56 56),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3489,(R Z6869 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4902 u56 56) u127 127),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1656 u88 88),(R (R Z5583 u93 93) u127 127),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2596,Z6114,Z2596,Z2596⟩,⟨Z3719,(R Z7413 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4311 u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z999 84),(R (R Z5330 u93 93) u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1987 7),Z5691,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2960 121),Z6370,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z386 u88 88) u104 104),(R Z4609 u56 56),(R (R Z386 u88 88) u104 104),(R (R Z386 u88 88) u104 104)⟩,⟨(R u57 Z1242 57),Z5431,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2249,(R Z5811 u56 56),Z2249,Z2249⟩,⟨Z3328,Z6592,Z3328,Z3328⟩⟩,⟨⟨(R Z569 u28 28),Z4829,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u84 Z1434 84),(R Z5516 u93 93),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2426,Z5980,Z2426,Z2426⟩,⟨Z3545,Z6898,Z3545,Z3545⟩⟩,⟨⟨(R Z780 u14 14),(R Z5222 u93 93),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1734 u38 38),(R Z5611 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2668 52),Z6158,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3795,Z7535,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R Z7701 u88 88),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z5256,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5634,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2836,Z6218,Z2836,Z2836⟩⟩,⟨⟨(R Z268 u14 14),(R Z4397 u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1062,(R Z5373 u106 106),Z1062,Z1062⟩,⟨(R u57 Z2100 57),(R Z5759 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3047 121),Z6438,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z450,(R Z4711 u56 56),Z450,Z450⟩,⟨Z1328,(R Z5467 u106 106),Z1328,Z1328⟩,⟨Z2275,Z5838,Z2275,Z2275⟩,⟨Z3385,Z6713,Z3385,Z3385⟩⟩,⟨⟨Z591,(R (R Z4865 u56 56) u106 106),Z591,Z591⟩,⟨Z1553,(R (R (R Z5550 u93 93) u106 106) u127 127),Z1553,Z1553⟩,⟨Z2472,Z6030,Z2472,Z2472⟩,⟨Z3596,(R (R Z7132 u28 28) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3997,(R Z7763 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z892 84),Z5290,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 Z1848 99),(R Z5650 u56 56),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2872 u127 127),Z6284,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z309 7),Z4455,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1127 u118 118),(R Z5396 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2189,(R Z5775 u106 106),Z2189,Z2189⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6496 u28 28) u88 88),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z503,(R Z4783 u127 127),Z503,Z503⟩,⟨Z1372,(R Z5487 u127 127),Z1372,Z1372⟩,⟨(R u46 Z2299 46),Z5855,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3437,(R Z6818 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u78 Z679 78),Z4887,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1606,(R (R Z5571 u93 93) u127 127),Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z6068,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3666,(R Z7248 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4247,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),(R Z5312 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1911,Z5676,Z1911,Z1911⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6334,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4561 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z5417 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u99 Z2230 99),Z5794,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 Z3304 126),(R Z6548 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z4813 u93 93),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u84 Z1422 84),(R Z5503 u56 56),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5954,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3501,Z6885,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z714 7),Z5206,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),(R Z5588 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6124,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3747,(R Z7450 u28 28),Z3747,Z3747⟩⟩⟩,⟨⟨⟨Z182,(R Z4331 u106 106),Z182,Z182⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R Z5339 u93 93) u127 127),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5695 u56 56),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2964 121),Z6398,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4649,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1265 121),Z5436,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2253,Z5817,Z2253,Z2253⟩,⟨Z3339,(R Z6610 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z574,Z4836,Z574,Z574⟩,⟨(R u84 Z1438 84),(R (R Z5520 u93 93) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2432,(R Z5988 u88 88),Z2432,Z2432⟩,⟨Z3550,(R Z6906 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u78 Z796 78),(R Z5229 u93 93),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u102 Z1744 102),(R Z5615 u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R u52 (R Z2689 u20 20) 52) u56 56),Z6172,(R (R u52 (R Z2689 u20 20) 52) u56 56),(R (R u52 (R Z2689 u20 20) 52) u56 56)⟩,⟨Z3805,(R Z7589 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R (R Z7736 u28 28) u104 104),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R Z5270 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z5638,Z1818,Z1818⟩,⟨Z2843,Z6236,Z2843,Z2843⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R (R Z4411 u56 56) u93 93),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R Z1074 u93 93),(R Z5377 u106 106),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2126 121),(R Z5763 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3060 121),(R Z6450 u88 88),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4721 u56 56),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1339,(R Z5471 u106 106),Z1339,Z1339⟩,⟨Z2285,(R Z5842 u127 127),Z2285,Z2285⟩,⟨Z3412,(R Z6738 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z595,Z4869,Z595,Z595⟩,⟨Z1560,(R (R Z5556 u56 56) u93 93),Z1560,Z1560⟩,⟨(R (R Z2501 u104 104) u110 110),Z6040,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3615,Z7141,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4027,Z7783,(R u1 Z40 1)⟩,⟨(R u84 Z902 84),Z5296,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1871,(R Z5664 u106 106),Z1871,Z1871⟩,⟨(R Z2877 u127 127),Z6298,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4475 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R Z5400 u56 56),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2202,(R (R Z5780 u56 56) u106 106),Z2202,Z2202⟩,⟨(R u126 Z3200 126),(R Z6512 u88 88),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z515,(R Z4796 u56 56),Z515,Z515⟩,⟨Z1377,(R Z5491 u56 56),Z1377,Z1377⟩,⟨Z2308,(R Z5860 u56 56),Z2308,Z2308⟩,⟨Z3445,(R Z6844 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z686 78),(R Z4893 u127 127),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5575 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z6084 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,Z7264,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z87,(R Z4259 u93 93),Z87,Z87⟩,⟨(R u84 Z947 84),(R Z5317 u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z5680,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2952 121),Z6352,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4571 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1184,(R Z5422 u93 93),Z1184,Z1184⟩,⟨Z2238,(R Z5799 u56 56),Z2238,Z2238⟩,⟨Z3318,(R Z6556 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z550,(R Z4819 u93 93),Z550,Z550⟩,⟨Z1426,(R (R Z5507 u56 56) u127 127),Z1426,Z1426⟩,⟨Z2404,Z5962,Z2404,Z2404⟩,⟨Z3517,Z6889,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z722 7),(R Z5212 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),Z5592,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2620 52),(R Z6132 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3755,Z7458,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4344,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z5346,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5699 u56 56),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z3018,(R Z6408 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R Z4661 u56 56),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z5440 u56 56),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2257,Z5821,Z2257,Z2257⟩,⟨Z3353,Z6660,Z3353,Z3353⟩⟩,⟨⟨Z578,Z4841,Z578,Z578⟩,⟨Z1458,(R Z5527 u93 93),Z1458,Z1458⟩,⟨(R (R Z2451 u79 79) u127 127),Z5996,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3566,(R Z6983 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u78 Z800 78),Z5240,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u102 Z1757 102),Z5620,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6182,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3821,(R Z7594 u28 28),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R (R Z7647 u28 28) u104 104),(R u1 Z5 1)⟩,⟨Z811,Z5245,Z811,Z811⟩,⟨(R u99 Z1796 99),Z5626,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2761,(R Z6194 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4363,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R Z5353 u106 106),Z1044,Z1044⟩,⟨(R Z2055 u56 56),(R (R Z5706 u56 56) u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3029 57),Z6418,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4681 u56 56),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5447,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2262,Z5830,Z2262,Z2262⟩,⟨Z3373,(R Z6680 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z583,Z4847,Z583,Z583⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5543 u93 93) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2458 46),(R Z6012 u104 104),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3574,Z7049,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R (R Z7743 u28 28) u104 104),(R u65 Z29 65)⟩,⟨Z864,Z5278,Z864,Z864⟩,⟨Z1833,Z5643,Z1833,Z1833⟩,⟨Z2852,(R Z6252 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4421,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1082,Z5383,Z1082,Z1082⟩,⟨(R u46 Z2141 46),(R Z5768 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3107,(R Z6476 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u78 Z478 78),(R Z4774 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1363 u28 28),Z5479,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2290 u106 106),Z5848,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3422,(R Z6769 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z615,(R Z4875 u127 127),Z615,Z615⟩,⟨Z1574,(R Z5564 u93 93),Z1574,Z1574⟩,⟨Z2507,Z6054,Z2507,Z2507⟩,⟨Z3633,(R Z7204 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4191,(R Z7803 u104 104),(R u1 Z45 1)⟩,⟨Z910,(R Z5302 u127 127),Z910,Z910⟩,⟨(R Z1894 u38 38),(R (R Z5669 u56 56) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R (R Z2930 u88 88) u104 104) u116 116) u118 118),(R Z6310 u28 28),(R (R (R (R Z2930 u88 88) u104 104) u116 116) u118 118),(R (R (R (R Z2930 u88 88) u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4501 u56 56),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R Z5407 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 Z2217 99),(R (R Z5785 u106 106) u127 127),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6522 u88 88),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z523,(R Z4803 u106 106),Z523,Z523⟩,⟨Z1388,(R Z5496 u56 56),Z1388,Z1388⟩,⟨Z2339,(R Z5866 u56 56),Z2339,Z2339⟩,⟨Z3471,(R Z6858 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4899,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1653 u88 88),(R (R Z5580 u93 93) u127 127),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u52 Z2564 52),Z6108,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3713,(R Z7358 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4301 u56 56),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z961,(R Z5326 u127 127),Z961,Z961⟩,⟨Z1977,Z5688,Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R Z6364 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4595,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5427 u93 93),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2246,(R Z5808 u56 56),Z2246,Z2246⟩,⟨Z3324,(R Z6582 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z559,(R (R Z4825 u93 93) u127 127),Z559,Z559⟩,⟨(R u84 Z1431 84),(R Z5513 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2420,Z5974,Z2420,Z2420⟩,⟨Z3525,Z6895,Z3525,Z3525⟩⟩,⟨⟨Z775,(R Z5219 u56 56),Z775,Z775⟩,⟨(R u65 Z1704 65),(R Z5608 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u99 Z2658 99),(R Z6150 u104 104),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3780,(R Z7522 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3841,Z7656,(R u1 Z11 1)⟩,⟨(R u1 Z825 1),Z5251,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 Z1805 99),(R Z5631 u127 127),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R Z2769 u118 118),Z6212,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4383 u93 93) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1050,(R Z5360 u56 56),Z1050,Z1050⟩,⟨(R u57 Z2089 57),(R Z5755 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),(R Z6432 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,(R Z4697 u56 56),Z436,Z436⟩,⟨Z1322,(R Z5464 u106 106),Z1322,Z1322⟩,⟨Z2268,(R Z5834 u127 127),Z2268,Z2268⟩,⟨Z3380,Z6698,Z3380,Z3380⟩⟩,⟨⟨Z588,(R Z4862 u106 106),Z588,Z588⟩,⟨(R u126 Z1544 126),(R (R Z5547 u93 93) u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u46 Z2465 46),Z6020,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3591,(R Z7097 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R (R Z7759 u28 28) u104 104),(R u65 Z33 65)⟩,⟨Z884,Z5286,Z884,Z884⟩,⟨(R u52 Z1837 52),(R Z5647 u56 56),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2858,Z6272,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z304 7),Z4444,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5389 u127 127),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2151,(R Z5772 u106 106),Z2151,Z2151⟩,⟨Z3120,Z6490,Z3120,Z3120⟩⟩,⟨⟨Z493,Z4778,Z493,Z493⟩,⟨Z1368,Z5484,Z1368,Z1368⟩,⟨Z2295,(R Z5852 u127 127),Z2295,Z2295⟩,⟨Z3428,Z6794,Z3428,Z3428⟩⟩,⟨⟨Z625,Z4883,Z625,Z625⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5568 u93 93),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2518 57),(R Z6062 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,Z7229,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4221,Z7814,(R u65 Z65 65)⟩,⟨Z935,(R Z5309 u127 127),Z935,Z935⟩,⟨(R u102 Z1902 102),Z5673,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2945 57),Z6328,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z4555 u106 106),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u71 Z1167 71),(R Z5414 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u99 Z2223 99),Z5789,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u126 Z3301 126),(R Z6534 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z4810 u56 56),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1392,(R Z5500 u56 56),Z1392,Z1392⟩,⟨(R Z2346 u110 110),(R (R Z5870 u56 56) u127 127),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3491,(R Z6874 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z707 7),(R Z4903 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1657 u88 88),(R (R Z5584 u56 56) u93 93),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6116,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3722,(R Z7444 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4315 u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1004 84),(R Z5333 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1992 7),(R Z5692 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z6380,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,Z4624,Z387,Z387⟩,⟨(R u57 Z1248 57),(R Z5433 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2250,Z5812,Z2250,Z2250⟩,⟨Z3331,Z6598,Z3331,Z3331⟩⟩,⟨⟨(R Z571 u28 28),Z4830,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u84 Z1435 84),(R Z5517 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2427,Z5982,Z2427,Z2427⟩,⟨Z3546,Z6900,Z3546,Z3546⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z5225 u93 93) u106 106),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1735 u38 38),(R Z5612 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2669 52),Z6160,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3799,(R Z7568 u28 28),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R Z7727 u88 88),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z5257 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5635 u56 56),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2839,Z6220,Z2839,Z2839⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4399 u93 93),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1070 u93 93),(R Z5374 u106 106),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2121 121),(R (R Z5760 u106 106) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3048 121),Z6440,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z454,Z4715,Z454,Z454⟩,⟨Z1336,(R Z5468 u106 106),Z1336,Z1336⟩,⟨Z2276,Z5839,Z2276,Z2276⟩,⟨Z3386,Z6717,Z3386,Z3386⟩⟩,⟨⟨Z592,(R Z4866 u106 106),Z592,Z592⟩,⟨Z1554,(R Z5552 u93 93),Z1554,Z1554⟩,⟨Z2487,Z6032,Z2487,Z2487⟩,⟨Z3610,(R Z7133 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4011 u106 106),(R Z7765 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z894 84),(R Z5291 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 Z1853 99),(R (R Z5651 u56 56) u127 127),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R Z2873 u127 127),Z6292,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z310 7),Z4456,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5397,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2190,(R (R Z5776 u56 56) u106 106),Z2190,Z2190⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6498 u88 88),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z509,Z4787,Z509,Z509⟩,⟨Z1373,Z5488,Z1373,Z1373⟩,⟨(R u46 Z2300 46),(R Z5856 u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3439,Z6820,Z3439,Z3439⟩⟩,⟨⟨(R u78 Z680 78),(R Z4888 u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1614,(R Z5572 u93 93),Z1614,Z1614⟩,⟨(R u121 Z2542 121),Z6070,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,(R (R Z7252 u28 28) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4248,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),(R Z5313 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1914,(R Z5677 u56 56),Z1914,Z1914⟩,⟨(R u121 Z2949 121),Z6340,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4563 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z5418 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u99 Z2232 99),Z5796,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u126 Z3305 126),(R (R Z6550 u28 28) u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z546,(R Z4814 u93 93),Z546,Z546⟩,⟨Z1423,Z5504,Z1423,Z1423⟩,⟨(R u46 (R (R Z2370 u14 14) u38 38) 46),Z5956,(R u46 (R (R Z2370 u14 14) u38 38) 46),(R u46 (R (R Z2370 u14 14) u38 38) 46)⟩,⟨Z3503,Z6886,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R Z5207 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5589,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2613,(R Z6126 u88 88),Z2613,Z2613⟩,⟨Z3750,Z7453,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4332 u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z5340,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u71 Z2018 71),Z5696,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6400,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4651,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5437,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,Z5818,Z2254,Z2254⟩,⟨Z3341,Z6614,Z3341,Z3341⟩⟩,⟨⟨Z575,(R Z4837 u127 127),Z575,Z575⟩,⟨Z1439,(R (R Z5522 u93 93) u106 106),Z1439,Z1439⟩,⟨Z2438,(R Z5990 u28 28),Z2438,Z2438⟩,⟨Z3551,Z6950,Z3551,Z3551⟩⟩,⟨⟨(R u78 Z797 78),(R Z5231 u93 93),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u102 Z1750 102),(R (R Z5616 u106 106) u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R u52 (R Z2691 u20 20) 52) u56 56),Z6176,(R (R u52 (R Z2691 u20 20) 52) u56 56),(R (R u52 (R Z2691 u20 20) 52) u56 56)⟩,⟨Z3806,(R Z7591 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R Z7737 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R Z5271 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1829,Z5639,Z1829,Z1829⟩,⟨(R Z2848 u56 56),Z6240,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4415 u93 93),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1075 u93 93),(R Z5378 u106 106),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2128 121),(R Z5764 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3069 u127 127),(R Z6452 u88 88),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4723 u56 56),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1340,(R (R Z5472 u106 106) u127 127),Z1340,Z1340⟩,⟨Z2286,(R Z5844 u56 56),Z2286,Z2286⟩,⟨Z3413,Z6739,Z3413,Z3413⟩⟩,⟨⟨Z596,Z4870,Z596,Z596⟩,⟨Z1562,(R (R Z5558 u93 93) u127 127),Z1562,Z1562⟩,⟨(R (R Z2502 u104 104) u110 110),Z6046,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3616,Z7144,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4037 u56 56),(R Z7787 u104 104),(R u1 Z41 1)⟩,⟨(R u84 Z903 84),(R Z5297 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1883,(R Z5665 u106 106),Z1883,Z1883⟩,⟨(R (R (R Z2925 u104 104) u116 116) u118 118),Z6300,(R (R (R Z2925 u104 104) u116 116) u118 118),(R (R (R Z2925 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z316 7),Z4477,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),Z5401,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2210 u35 35),(R Z5781 u106 106),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u126 Z3203 126),(R (R Z6514 u88 88) u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z517,Z4797,Z517,Z517⟩,⟨Z1378,Z5492,Z1378,Z1378⟩,⟨Z2310,(R (R Z5861 u56 56) u127 127),Z2310,Z2310⟩,⟨Z3446,(R Z6845 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z689 78),(R Z4895 u56 56),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1635,(R (R Z5576 u93 93) u127 127),Z1635,Z1635⟩,⟨(R u121 Z2550 121),Z6086,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3692,Z7291,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4260 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z948 84),Z5320,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z5684 u56 56),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u121 Z2953 121),Z6354,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4577 u56 56) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1196,(R Z5423 u93 93),Z1196,Z1196⟩,⟨Z2242,Z5800,Z2242,Z2242⟩,⟨Z3319,(R Z6560 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z551,(R Z4820 u93 93),Z551,Z551⟩,⟨Z1427,(R Z5508 u127 127),Z1427,Z1427⟩,⟨Z2407,Z5964,Z2407,Z2407⟩,⟨Z3519,(R Z6890 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z723 7),Z5214,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5593,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2626,Z6134,Z2626,Z2626⟩,⟨Z3756,Z7483,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4345,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1023,Z5348,Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R Z5701 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),(R Z6410 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4665,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,Z5441,Z1288,Z1288⟩,⟨Z2258,(R Z5822 u127 127),Z2258,Z2258⟩,⟨Z3355,Z6664,Z3355,Z3355⟩⟩,⟨⟨Z579,Z4842,Z579,Z579⟩,⟨Z1461,(R (R Z5529 u56 56) u93 93),Z1461,Z1461⟩,⟨(R (R Z2452 u79 79) u127 127),Z5998,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3568,(R Z6992 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z802,Z5241,Z802,Z802⟩,⟨(R Z1762 u106 106),(R Z5622 u56 56),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6184,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3822,(R Z7596 u28 28),Z3822,Z3822⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R Z7648 u28 28),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z5246 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1797 99),Z5627,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2764,(R Z6196 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4364,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z5354,Z1046,Z1046⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z5707 u127 127),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u57 Z3030 57),Z6426,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4683 u56 56),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5451 u56 56),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2264,(R Z5831 u127 127),Z2264,Z2264⟩,⟨Z3375,(R Z6686 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z584,(R Z4848 u127 127),Z584,Z584⟩,⟨(R u126 Z1539 126),(R (R Z5544 u93 93) u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2459,Z6014,Z2459,Z2459⟩,⟨Z3575,Z7078,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R Z7745 u28 28),(R u65 Z30 65)⟩,⟨Z873,(R Z5282 u56 56),Z873,Z873⟩,⟨(R u52 Z1834 52),(R Z5644 u56 56),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2854,(R Z6256 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z4431 u106 106),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1088,Z5384,Z1088,Z1088⟩,⟨(R u46 Z2143 46),(R Z5769 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3116,Z6478,Z3116,Z3116⟩⟩,⟨⟨Z480,Z4775,Z480,Z480⟩,⟨(R Z1364 u28 28),(R Z5480 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2291 u106 106),(R Z5849 u127 127),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3424,Z6771,Z3424,Z3424⟩⟩,⟨⟨(R Z620 u14 14),Z4876,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1584,(R (R Z5565 u93 93) u127 127),Z1584,Z1584⟩,⟨(R u57 Z2509 57),Z6056,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3635,Z7206,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4192,(R Z7808 u104 104),(R u65 Z62 65)⟩,⟨Z915,(R Z5304 u56 56),Z915,Z915⟩,⟨(R Z1895 u38 38),(R Z5670 u106 106),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2939 57),(R Z6312 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4503 u56 56),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z5409 u56 56),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u99 Z2220 99),(R (R Z5786 u56 56) u106 106),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6524 u88 88),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z529,Z4804,Z529,Z529⟩,⟨Z1389,Z5497,Z1389,Z1389⟩,⟨(R Z2342 u110 110),(R (R Z5867 u56 56) u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3472,Z6859,Z3472,Z3472⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4900 u127 127),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1654 u88 88),(R (R Z5581 u56 56) u93 93),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u52 Z2576 52),Z6110,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3716,(R Z7359 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z163,(R Z4303 u56 56),Z163,Z163⟩,⟨(R Z969 u67 67),(R Z5327 u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1981 7),Z5689,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),Z6366,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4596,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,(R (R Z5428 u56 56) u93 93),Z1235,Z1235⟩,⟨Z2247,Z5809,Z2247,Z2247⟩,⟨Z3325,(R Z6584 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z561,Z4826,Z561,Z561⟩,⟨Z1432,(R Z5514 u93 93),Z1432,Z1432⟩,⟨Z2423,Z5976,Z2423,Z2423⟩,⟨Z3528,(R Z6896 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z777,Z5220,Z777,Z777⟩,⟨Z1712,(R Z5609 u106 106),Z1712,Z1712⟩,⟨(R u99 Z2659 99),(R Z6152 u104 104),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3783,(R Z7527 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R (R (R Z7692 u28 28) u88 88) u104 104),(R u1 Z12 1)⟩,⟨(R u1 Z827 1),Z5253,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u99 Z1808 99),Z5632,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R Z2770 u118 118),(R Z6214 u104 104),(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4384 u93 93) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1053,Z5361,Z1053,Z1053⟩,⟨(R u57 Z2095 57),(R Z5756 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),Z6434,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,(R Z4699 u56 56),Z440,Z440⟩,⟨Z1325,(R Z5465 u106 106),Z1325,Z1325⟩,⟨Z2273,(R Z5835 u56 56),Z2273,Z2273⟩,⟨Z3382,Z6700,Z3382,Z3382⟩⟩,⟨⟨Z589,(R Z4863 u106 106),Z589,Z589⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R (R Z5548 u56 56) u93 93) u106 106),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u46 Z2467 46),Z6026,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3593,(R Z7107 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3886,(R (R Z7760 u28 28) u104 104),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z887 u20 20),Z5288,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u52 Z1838 52),Z5648,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2863,(R Z6276 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z306 7),Z4447,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5390,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u46 Z2154 46),(R (R Z5773 u106 106) u127 127),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R Z3121 u116 116),Z6492,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z496,(R Z4781 u56 56),Z496,Z496⟩,⟨Z1369,(R Z5485 u56 56),Z1369,Z1369⟩,⟨(R u46 Z2296 46),Z5853,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3430,(R Z6795 u88 88),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z632 78),Z4884,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5569 u56 56) u93 93),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u121 Z2535 121),(R Z6064 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,Z7235,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4240,Z7850,(R u65 Z66 65)⟩,⟨(R Z938 u20 20),(R Z5310 u56 56),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1903 102),Z5674,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2946 57),(R Z6330 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,(R Z4556 u106 106),Z334,Z334⟩,⟨(R u71 Z1169 71),(R Z5415 u56 56),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u99 Z2224 99),Z5791,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u126 Z3302 126),(R Z6536 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z543 u67 67),Z4811,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1393,Z5501,Z1393,Z1393⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5871 u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3498,(R Z6875 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),Z5202,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1658 u88 88),(R (R (R Z5585 u56 56) u93 93) u127 127),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6118,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3729,(R (R Z7448 u28 28) u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4316 u93 93),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1010 84),(R Z5334 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1993 7),Z5693,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R Z6382 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4643,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),Z5434,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2251,(R Z5814 u56 56),Z2251,Z2251⟩,⟨Z3333,Z6600,Z3333,Z3333⟩⟩,⟨⟨(R Z572 u28 28),Z4832,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1436,(R (R Z5518 u56 56) u93 93),Z1436,Z1436⟩,⟨Z2428,Z5984,Z2428,Z2428⟩,⟨Z3547,Z6903,Z3547,Z3547⟩⟩,⟨⟨Z783,(R Z5227 u93 93),Z783,Z783⟩,⟨(R u102 Z1739 102),(R Z5613 u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u52 Z2674 52),Z6166,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3800,(R (R Z7578 u28 28) u88 88),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R Z7729 u88 88),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z5268 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5636,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2840,Z6224,Z2840,Z2840⟩⟩,⟨⟨(R Z270 u38 38),(R Z4407 u93 93),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1072,(R Z5375 u106 106),Z1072,Z1072⟩,⟨(R u121 Z2123 121),(R Z5761 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3058 121),Z6446,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z456,Z4716,Z456,Z456⟩,⟨Z1337,(R Z5469 u106 106),Z1337,Z1337⟩,⟨Z2277,(R Z5840 u56 56),Z2277,Z2277⟩,⟨Z3388,Z6719,Z3388,Z3388⟩⟩,⟨⟨Z593,(R (R Z4867 u106 106) u127 127),Z593,Z593⟩,⟨Z1557,(R Z5553 u93 93),Z1557,Z1557⟩,⟨Z2490,Z6034,Z2490,Z2490⟩,⟨Z3613,Z7137,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4012 u106 106),(R Z7767 u28 28),(R u1 Z38 1)⟩,⟨Z899,Z5292,Z899,Z899⟩,⟨Z1859,(R Z5652 u127 127),Z1859,Z1859⟩,⟨(R Z2875 u127 127),Z6294,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z311 7),Z4464,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1129,Z5398,Z1129,Z1129⟩,⟨Z2193,(R Z5777 u106 106),Z2193,Z2193⟩,⟨(R u126 Z3195 126),(R Z6500 u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z512,Z4792,Z512,Z512⟩,⟨Z1375,Z5489,Z1375,Z1375⟩,⟨(R u46 Z2302 46),(R Z5857 u56 56),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3441,(R Z6842 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z681 78),(R Z4891 u56 56),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5573 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z6080,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3689,(R Z7253 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4249 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,Z5314,Z943,Z943⟩,⟨Z1923,Z5678,Z1923,Z1923⟩,⟨(R u121 Z2950 121),Z6348,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4564 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R Z5419 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u99 Z2233 99),Z5797,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u126 Z3306 126),(R (R Z6552 u28 28) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z547,(R (R Z4816 u93 93) u106 106),Z547,Z547⟩,⟨Z1424,(R Z5505 u127 127),Z1424,Z1424⟩,⟨Z2401,Z5958,Z2401,Z2401⟩,⟨Z3505,Z6887,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),(R Z5208 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z5590,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2614 52),(R Z6128 u88 88),(R u52 Z2614 52),(R u52 Z2614 52)⟩,⟨Z3752,(R Z7456 u104 104),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4341,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5344,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2019 71),(R Z5697 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6404,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4653,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1271 121),Z5438,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2255,Z5819,Z2255,Z2255⟩,⟨Z3351,(R Z6656 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z576,(R Z4839 u106 106),Z576,Z576⟩,⟨(R u84 Z1440 84),(R Z5523 u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2449 u79 79),(R Z5992 u28 28),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3563,(R Z6961 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u78 Z798 78),(R (R Z5234 u93 93) u127 127),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u102 Z1751 102),Z5617,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2719,Z6178,Z2719,Z2719⟩,⟨Z3809,(R (R Z7592 u28 28) u104 104),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R Z7738 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R (R Z5274 u56 56) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1830 52),(R Z5640 u56 56),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2849 u56 56),Z6244,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R Z4416 u93 93),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1076,(R (R Z5379 u56 56) u106 106),Z1076,Z1076⟩,⟨(R Z2131 u106 106),(R (R Z5765 u56 56) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,(R Z6456 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z469,(R Z4724 u56 56),Z469,Z469⟩,⟨Z1341,Z5474,Z1341,Z1341⟩,⟨Z2287,Z5845,Z2287,Z2287⟩,⟨Z3415,Z6744,Z3415,Z3415⟩⟩,⟨⟨Z597,Z4871,Z597,Z597⟩,⟨Z1563,(R Z5559 u93 93),Z1563,Z1563⟩,⟨(R Z2503 u110 110),Z6048,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3619,(R Z7192 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4039 u56 56),(R Z7788 u104 104),(R u1 Z42 1)⟩,⟨(R u84 Z904 84),Z5298,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1885,(R Z5666 u106 106),Z1885,Z1885⟩,⟨(R (R (R Z2926 u88 88) u116 116) u118 118),Z6304,(R (R (R Z2926 u88 88) u116 116) u118 118),(R (R (R Z2926 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z317 7),Z4485,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5402 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,(R (R Z5782 u106 106) u127 127),Z2212,Z2212⟩,⟨(R u126 Z3206 126),(R (R Z6516 u88 88) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z518,(R Z4799 u93 93),Z518,Z518⟩,⟨Z1379,(R Z5493 u127 127),Z1379,Z1379⟩,⟨Z2332,(R Z5862 u127 127),Z2332,Z2332⟩,⟨Z3447,Z6848,Z3447,Z3447⟩⟩,⟨⟨(R u78 Z692 78),Z4896,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1638,(R Z5577 u93 93),Z1638,Z1638⟩,⟨(R u121 Z2551 121),Z6100,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3694,(R Z7322 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4263,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z950 84),Z5321,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z5685,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2954 121),Z6356,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4579 u56 56) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1203 u20 20),(R Z5424 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2243,(R Z5801 u127 127),Z2243,Z2243⟩,⟨Z3320,(R Z6566 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z553,(R Z4822 u93 93),Z553,Z553⟩,⟨(R u84 Z1428 84),(R Z5509 u93 93),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2409,Z5968,Z2409,Z2409⟩,⟨Z3521,(R Z6891 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z725 7),Z5215,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5595 u56 56),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u99 Z2651 99),Z6136,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3757,(R Z7491 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4347,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1025,(R Z5349 u56 56),Z1025,Z1025⟩,⟨(R Z2052 u38 38),(R Z5702 u56 56),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3020 57),(R Z6412 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4667,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1296,(R Z5444 u106 106),Z1296,Z1296⟩,⟨Z2259,(R Z5825 u56 56),Z2259,Z2259⟩,⟨Z3357,Z6672,Z3357,Z3357⟩⟩,⟨⟨Z580,Z4843,Z580,Z580⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5530 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6006,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3569,(R (R Z6996 u28 28) u104 104),Z3569,Z3569⟩⟩,⟨⟨Z803,Z5242,Z803,Z803⟩,⟨(R u99 Z1792 99),Z5623,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6188,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3823,Z7601,Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37696 ok37696)
