import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s38784 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424627) (lf 7453376393276635529224) (lf 90117)) (node (lf 88858040197222780681601030) (lf 1026940568519524376) (lf 999907975236288582) (lf 88858040197222780681601030)) (node (lf 14698537163) (lf 981894675969933364) (lf 14698537163) (lf 14698537163)) (node (lf 16040943791) (lf 1103473177566429196) (lf 16040943791) (lf 16040943791))) (node (node (lf 900799099506311300) (lf 12885426187) (lf 891813891221798932) (lf 900799099506311300)) (node (lf 12819226791) (lf 119859250413626) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 1117009263874179126) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121531563521933496) (lf 137999044706330) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14161240211) (lf 128651921014836) (lf 7453250302382673575962) (lf 14161240211)) (node (lf 69823350956091) (lf 125351036878888) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241869909) (lf 981890278728876096) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 1130531061228175402) (lf 3260687) (lf 3260687))) (node (node (lf 12819112095) (lf 11543085080) (lf 909828290939273254) (lf 12819112095)) (node (lf 13490495621) (lf 1026915279751790636) (lf 13490495621) (lf 13490495621)) (node (lf 1099005867797004452) (lf 9150639022727563657306) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3547567) (lf 7453151213295266594824) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 3416479) (lf 7305577262904345001996) (lf 1335431)) (node (lf 1333122667058069512) (lf 13422362664) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 5436465223) (lf 119853613269044) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 1130485979774369812) (lf 811059) (lf 811059))) (node (node (lf 9887652990688889487364) (lf 16644104312) (lf 972858889278717972) (lf 9887652990688889487364)) (node (lf 12550824083) (lf 119860189937736) (lf 12550824083) (lf 12550824083)) (node (lf 12618104422855913029654) (lf 1144039658134208566) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 1711434936395595868) (lf 1130514567882424352) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 2080579607) (lf 900822189115768890) (lf 747685504442744864) (lf 2080579607)) (node (lf 864796144299262110) (lf 1008908577555300392) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1144037465621479630) (lf 9150539933640156676168) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3293467) (lf 134706147819630) (lf 3293467) (lf 3293467))) (node (node (lf 123708011454623) (lf 105557411561496) (lf 101166478917674) (lf 123708011454623)) (node (lf 109964519030918) (lf 7822320301741961707564) (lf 109964519030918) (lf 109964519030918)) (node (lf 108203214782563297027211302) (lf 9150639028225121796196) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178833) (lf 6051225685288554807304) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630618117) (lf 9060532235) (lf 1044912086343876620) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 123156845821996) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412361) (lf 1117021358502264884) (lf 53331750412361) (lf 53331750412361)) (node (lf 1728691) (lf 81372115501076) (lf 1728691) (lf 1728691))) (node (node (lf 1302663) (lf 123151745089547) (lf 828752501456273430) (lf 1302663)) (node (lf 1573049) (lf 14630568026) (lf 1573049) (lf 1573049)) (node (lf 66526426865689) (lf 9150539925943575281722) (lf 66526426865689) (lf 66526426865689)) (node (lf 1148555360443547838) (lf 1130507971080994852) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 48930482233365) (lf 109960223309896) (lf 972865486348484640) (lf 48930482233365)) (node (lf 12953559225) (lf 1117009263874179112) (lf 12953559225) (lf 12953559225)) (node (lf 123710025179297) (lf 9371999941716876279880) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522857) (lf 1130514570432561222) (lf 3522857) (lf 3522857))) (node (node (lf 11476967587) (lf 136347495333912) (lf 108863999836230) (lf 11476967587)) (node (lf 44535120437257) (lf 9150566939844758159404) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080077512) (lf 1130485978969063432) (lf 136355080077512) (lf 136355080077512)) (node (lf 3391835) (lf 828752500516749320) (lf 3391835) (lf 3391835)))) (node (node (node (lf 319495) (lf 9060532248) (lf 8191075026037589147668) (lf 319495)) (node (lf 103915460010125) (lf 16643981364) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 1008911876090232886) (lf 14295916691) (lf 14295916691)) (node (lf 1040503) (lf 1130514567211335702) (lf 1040503) (lf 1040503))) (node (node (lf 1187981) (lf 1026915279751708683) (lf 7969876227838769135638) (lf 1187981)) (node (lf 103916399648939) (lf 136355146301546) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398212635) (lf 7822320312737077985344) (lf 51133398212635) (lf 51133398212635)) (node (lf 3383707) (lf 1130514568285077542) (lf 3383707) (lf 3383707))) (node (node (lf 981886983952621706) (lf 119855827959898) (lf 1071957877390688292) (lf 981886983952621706)) (node (lf 14161600707) (lf 864785690750517292) (lf 14161600707) (lf 14161600707)) (node (lf 1053967672365564066) (lf 9371972926716181774420) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3359031) (lf 1130534363923857512) (lf 3359031) (lf 3359031))) (node (node (lf 55528894275589) (lf 954873077803057176) (lf 8560181067388035842110) (lf 55528894275589)) (node (lf 119310502109321) (lf 125351036895284) (lf 119310502109321) (lf 119310502109321)) (node (lf 1126030764498567338) (lf 1103500665089097736) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3359079) (lf 101164197216264) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 155655) (lf 3252619) (lf 8560181037701221892104) (lf 155655)) (node (lf 95668720124038) (lf 1026943867054456856) (lf 8560289158177139441734) (lf 95668720124038)) (node (lf 15772377291) (lf 1053952271081603124) (lf 15772377291) (lf 15772377291)) (node (lf 140203773485231) (lf 134702523580428) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1138699) (lf 14227767307) (lf 1044936278552674324) (lf 1138699)) (node (lf 1581231) (lf 136351925076026) (lf 1581231) (lf 1581231)) (node (lf 1098995421161226388) (lf 119853613269046) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1040507) (lf 1103472079396962336) (lf 1040507) (lf 1040507))) (node (node (lf 29138736029701) (lf 102258474139659) (lf 882790194729222170) (lf 29138736029701)) (node (lf 69823216672815) (lf 139646432870440) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701915) (lf 8412724209487914467392) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 134703463465030) (lf 3195157) (lf 3195157))) (node (node (lf 14966579355) (lf 12885426200) (lf 1044936279760633894) (lf 14966579355)) (node (lf 14295801989) (lf 1144008871808253996) (lf 14295801989) (lf 14295801989)) (node (lf 57731273482311) (lf 8634103170363527299168) (lf 57731273482311) (lf 57731273482311)) (node (lf 3260741) (lf 8559955857719852957704) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597579) (lf 3539325) (lf 7305631306099873546252) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 15301640232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 1026943867054456884) (lf 6375989323) (lf 6375989323)) (node (lf 2056437) (lf 738671711003901972) (lf 2056437) (lf 2056437))) (node (node (lf 11610988677) (lf 9060122664) (lf 8191327227616722354196) (lf 11610988677)) (node (lf 1387172460461703188) (lf 128656283091016) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8120901717) (lf 1117021358502264886) (lf 8120901717) (lf 8120901717)) (node (lf 2089087) (lf 972865488697360416) (lf 2089087) (lf 2089087))) (node (node (lf 84022336846697872777953286) (lf 900825487650652224) (lf 101165807829024) (lf 84022336846697872777953286)) (node (lf 1144019871287591070) (lf 981890277923356712) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1144037465621381278) (lf 9150566955237920948296) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244321) (lf 1130514569895690302) (lf 3244321) (lf 3244321))) (node (node (lf 123158188531870) (lf 6845431832) (lf 891817192172601406) (lf 123158188531870)) (node (lf 44535120453701) (lf 8633977040986658373676) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498665) (lf 9372063010803357253738) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375445) (lf 693629114774667272) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000343173) (lf 94567060045848) (lf 828744804740546580) (lf 10000343173)) (node (lf 1351139264859291684) (lf 136350985551916) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1513262256791076880) (lf 900822184887795766) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 958565) (lf 1130488178931875862) (lf 958565) (lf 958565))) (node (node (lf 1695903) (lf 136348502523944) (lf 7969741119849947774998) (lf 1695903)) (node (lf 16644571321) (lf 125359358771296) (lf 16644571321) (lf 16644571321)) (node (lf 123709622493385) (lf 8634058113476532584506) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195139) (lf 1130514568150859812) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 1144024264971190283) (lf 828753601907441700) (lf 1269787)) (node (lf 869299194305118368) (lf 1117012562409111592) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123709958062240) (lf 981901273845153876) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260715) (lf 138002265931850) (lf 3260715) (lf 3260715))) (node (node (lf 12013854883) (lf 116553870131224) (lf 1071965575314260038) (lf 12013854883)) (node (lf 57730333810761) (lf 8634085127377715462188) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030076801099) (lf 1103473177297993736) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539291) (lf 8560027915313891016712) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1368199) (lf 1105960) (lf 7305649324896429572116) (lf 1368199)) (node (lf 4228243499) (lf 13422362678) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 954873077803057206) (lf 1744981) (lf 1744981)) (node (lf 974903) (lf 1130525562327777302) (lf 974903) (lf 974903))) (node (node (lf 1204243) (lf 102258474123275) (lf 8191246163922941165590) (lf 1204243)) (node (lf 102816351084699) (lf 94561624227880) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357961290) (lf 8633977051981774651456) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260681) (lf 1130525563401519142) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 123154362843232) (lf 891802891542118436) (lf 2214846491)) (node (lf 1613893) (lf 1008900880973856812) (lf 1613893) (lf 1613893)) (node (lf 59930430971941) (lf 9371999948313946046548) (lf 59930430971941) (lf 59930430971941)) (node (lf 3359035) (lf 6124949611188743929864) (lf 3359035) (lf 3359035))) (node (node (lf 94569074278532) (lf 109958008471576) (lf 891820483728162884) (lf 94569074278532)) (node (lf 972888033719779464) (lf 139646432886836) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315693613) (lf 1044909888193232904) (lf 7315693613) (lf 7315693613)) (node (lf 3539303) (lf 1071957875511640072) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 972852292208951304) (lf 77978150488493595035746308)) (node (lf 95668720124038) (lf 1144037459110920216) (lf 1071975465952673872) (lf 95668720124038)) (node (lf 13624713357) (lf 1008922871206674484) (lf 13624713357) (lf 13624713357)) (node (lf 1007735) (lf 1130512367516958732) (lf 1007735) (lf 1007735))) (node (node (lf 614411) (lf 15033491552) (lf 882786896194338836) (lf 614411)) (node (lf 1581201) (lf 119859653066816) (lf 1581201) (lf 1581201)) (node (lf 5973270551) (lf 1026943867054456886) (lf 5973270551) (lf 5973270551)) (node (lf 2089211) (lf 1130496975696117792) (lf 2089211) (lf 2089211))) (node (node (lf 10000416900) (lf 116557292929078) (lf 1044919782925271066) (lf 10000416900)) (node (lf 96114251527134608588390430) (lf 116553870131240) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 8523604047) (lf 1144019866924924992) (lf 8523604047) (lf 8523604047)) (node (lf 3227927) (lf 16443179088) (lf 3227927) (lf 3227927))) (node (node (lf 8191210140627843104918) (lf 15033171992) (lf 7969876236634862157862) (lf 8191210140627843104918)) (node (lf 1630279) (lf 9371783753541599313964) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 1117015860944093280) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 6124994647185017716744) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 828755799320117260) (lf 7158066364012550996100)) (node (lf 129205167038635) (lf 17046683688) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449862223) (lf 1144037459110920244) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 134702523645972) (lf 2056439) (lf 2056439))) (node (node (lf 1187979) (lf 105562176487464) (lf 828750302432985110) (lf 1187979)) (node (lf 30239992635415) (lf 123159530176596) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288921) (lf 8265006138411358617658) (lf 6510288921) (lf 6510288921)) (node (lf 14093884496544902529086) (lf 1130531060557086752) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10604437638) (lf 105562176798784) (lf 7305793446681575456800) (lf 10604437638)) (node (lf 175926223028256) (lf 1026930672914726952) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690018385) (lf 8634085142770878251080) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309861) (lf 1103503967247908926) (lf 3309861) (lf 3309861))) (node (node (lf 1335331) (lf 954857684640038936) (lf 999903583229689918) (lf 1335331)) (node (lf 48933703852103) (lf 8412670155297269645356) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738633) (lf 134704670924888) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490133) (lf 6125039683181291503624) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074117765) (lf 102258473893899) (lf 7969669061156398088212) (lf 11074117765)) (node (lf 12684992683) (lf 12885426228) (lf 12684992683) (lf 12684992683)) (node (lf 6107603027) (lf 1026922976333217846) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 1130494776001740822) (lf 2007269) (lf 2007269))) (node (node (lf 1140957193) (lf 94561490010123) (lf 7969759134248457289750) (lf 1140957193)) (node (lf 34638576050203) (lf 139653010145376) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117015867454554312) (lf 9371954898024021098554) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260675) (lf 1130531060825522212) (lf 3260675) (lf 3260675))) (node (node (lf 10404368998033136959498) (lf 1026937269984591883) (lf 8560036937906308562980) (lf 10404368998033136959498)) (node (lf 5570601027) (lf 1117015860944044072) (lf 5570601027) (lf 5570601027)) (node (lf 7181475939) (lf 8412724220483030745172) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 138003608223824) (lf 3457325) (lf 3457325))) (node (node (lf 8338730055520019054755) (lf 139646432886808) (lf 127555697705040) (lf 8338730055520019054755)) (node (lf 99135754527523827993837576) (lf 9371972904725949218860) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 109412288176133265261609002) (lf 138001058430984) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3490145) (lf 747672310303211528) (lf 3490145) (lf 3490145)))) (node (node (node (lf 22541666230281) (lf 11543085067) (lf 828753600833699860) (lf 22541666230281)) (node (lf 7449600047) (lf 15301640246) (lf 7449600047) (lf 7449600047)) (node (lf 51133264076821) (lf 109958008471606) (lf 51133264076821) (lf 51133264076821)) (node (lf 13872496543863466164312) (lf 1130493676758532122) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1812127763) (lf 116557292929076) (lf 1044917583902015510) (lf 1812127763)) (node (lf 9224218816401005428890) (lf 1008900880973791272) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066955) (lf 8265096213702441074752) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 138001058709546) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 1144037459715145824) (lf 1044925280483409956) (lf 2080595991)) (node (lf 11953940559313576148996) (lf 1116987273641361452) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076773038304280612) (lf 8634085152666482901082) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244351) (lf 5534689829625983565832) (lf 3244351) (lf 3244351))) (node (node (lf 1026915284114751620) (lf 981901273039798296) (lf 8560199085085080240196) (lf 1026915284114751620)) (node (lf 1663051) (lf 1053944574500094004) (lf 1663051) (lf 1663051)) (node (lf 61030076833871) (lf 1103463281961631756) (lf 61030076833871) (lf 61030076833871)) (node (lf 3457387) (lf 8191210127429340741640) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 8560262102494514708488) (lf 1335429)) (node (lf 57727112224777) (lf 426024) (lf 57727112224777) (lf 57727112224777)) (node (lf 13557596300) (lf 1117009263874179124) (lf 13557596300) (lf 13557596300)) (node (lf 1007715) (lf 1103503963892465676) (lf 1007715) (lf 1007715))) (node (node (lf 1663115) (lf 1106022) (lf 7969885233938512265236) (lf 1663115)) (node (lf 3959857203) (lf 128655746220096) (lf 3959857203) (lf 3959857203)) (node (lf 7986536471) (lf 1144037459110920246) (lf 7986536471) (lf 7986536471)) (node (lf 1007725) (lf 1130507970812559392) (lf 1007725) (lf 1007725))) (node (node (lf 116558232961156) (lf 125351036895243) (lf 8191093047033168429088) (lf 116558232961156)) (node (lf 140200686117039) (lf 136347495350312) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862863) (lf 8265096218100487585864) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162395) (lf 134705074077790) (lf 3162395) (lf 3162395))) (node (node (lf 10625612834976808763408) (lf 16643981336) (lf 972868784883367974) (lf 10625612834976808763408)) (node (lf 6912794691) (lf 8265006130714777223212) (lf 6912794691) (lf 6912794691)) (node (lf 108203214782563847118798918) (lf 9372063005305799114848) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162443) (lf 675614716265152520) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483101701) (lf 9059893259) (lf 891789697402585100) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 105564659515436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972615) (lf 1144039658134208564) (lf 14966972615) (lf 14966972615)) (node (lf 2056419) (lf 1130512368053829652) (lf 2056419) (lf 2056419))) (node (node (lf 1695889) (lf 116553870016523) (lf 8191075027137100775446) (lf 1695889)) (node (lf 11437512784544503578662) (lf 136353669906516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287332425) (lf 8043681238323460374586) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310257855) (lf 1130496975964553252) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 18143619768329) (lf 954873081494143048) (lf 891800692518862880) (lf 18143619768329)) (node (lf 106115691421857) (lf 981901273039798312) (lf 106115691421857) (lf 106115691421857)) (node (lf 12986944728738600517712) (lf 9371972920119112007752) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309863) (lf 1130512371275055172) (lf 3309863) (lf 3309863))) (node (node (lf 2886000675) (lf 3624304664) (lf 107764488208452) (lf 2886000675)) (node (lf 48933166964745) (lf 9371900847131911159852) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712016101) (lf 666607519896076296) (lf 16712016101) (lf 16712016101)) (node (lf 3424599) (lf 720650712538939400) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221798021) (lf 116553869885451) (lf 828750302298767380) (lf 13221798021)) (node (lf 103915460059277) (lf 15033172020) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107586627) (lf 1144016568389681206) (lf 6107586627) (lf 6107586627)) (node (lf 8121147495) (lf 138001058545686) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957257) (lf 981879282806915083) (lf 999900282413105174) (lf 5435957257)) (node (lf 11585104749883086422042) (lf 139653278580836) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136354476007624) (lf 1144016568390041658) (lf 136354476007624) (lf 136354476007624)) (node (lf 3416479) (lf 138001058676774) (lf 3416479) (lf 3416479))) (node (node (lf 120409073901723) (lf 1117009265149542484) (lf 101166076264484) (lf 120409073901723)) (node (lf 13624713411) (lf 136347495743528) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 9371954912317672259668) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 1130525566756962392) (lf 3424565) (lf 3424565))) (node (node (lf 55528357437477) (lf 954868679756480536) (lf 1044957171689521246) (lf 55528357437477)) (node (lf 128107668906183) (lf 109955995058228) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407411962027) (lf 1103490769484300296) (lf 131407411962027) (lf 131407411962027)) (node (lf 3424613) (lf 855785093397463048) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79791760605864921497911300) (lf 442379) (lf 8560036929110215540756) (lf 79791760605864921497911300)) (node (lf 1958063) (lf 17046683702) (lf 1958063) (lf 1958063)) (node (lf 102762974726248130400632852) (lf 1008922871206674486) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775456473) (lf 1130507970409906202) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161191059) (lf 123154362794036) (lf 828752501724708890) (lf 14161191059)) (node (lf 12953559213) (lf 3624304680) (lf 12953559213) (lf 12953559213)) (node (lf 1126021967331868826) (lf 9150539929242110165056) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326221) (lf 909820591472197674) (lf 3326221) (lf 3326221))) (node (node (lf 6375596055) (lf 139647037456486) (lf 7969759143044550311974) (lf 6375596055)) (node (lf 15369543875) (lf 900814488306368556) (lf 15369543875) (lf 15369543875)) (node (lf 128108474425541) (lf 9150612001129799385178) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375425) (lf 828743704423596040) (lf 3375425) (lf 3375425))) (node (node (lf 30239724216359) (lf 1053958868151468056) (lf 8191327254005001420868) (lf 30239724216359)) (node (lf 12175328513094792527882) (lf 1008911876090232884) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13503516619794991923246) (lf 1130488178260787212) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3309935) (lf 882780299124572168) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 155653) (lf 3473779) (lf 891787498379329544) (lf 155653)) (node (lf 88859811084653856798556166) (lf 119853613269016) (lf 1044943972181082182) (lf 88859811084653856798556166)) (node (lf 15772278987) (lf 1008916274136809524) (lf 15772278987) (lf 15772278987)) (node (lf 17114718415) (lf 1130494775330652172) (lf 17114718415) (lf 17114718415))) (node (node (lf 900799099506311300) (lf 13422878792) (lf 101165002522644) (lf 900799099506311300)) (node (lf 16040452263) (lf 123157785346106) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 1144030862041055286) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521802424) (lf 1130525562596212762) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1220629) (lf 136348502523956) (lf 882806692369694746) (lf 1220629)) (node (lf 35738356211743) (lf 6845530152) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321749) (lf 8634058116775067467840) (lf 6510321749) (lf 6510321749)) (node (lf 3293455) (lf 1130534359763107882) (lf 3293455) (lf 3293455))) (node (node (lf 14966595743) (lf 426008) (lf 101166210482214) (lf 14966595743)) (node (lf 125908377215173) (lf 94564845535276) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003056068993060733092) (lf 9371999951612480929882) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178821) (lf 666607517010395144) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597575) (lf 3441021) (lf 6272586616372495335436) (lf 1597575)) (node (lf 1400875) (lf 14227767336) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 1053962166686400564) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 1103469879568367636) (lf 679987) (lf 679987))) (node (node (lf 1206988890263601156) (lf 16643981323) (lf 999880487445594132) (lf 1206988890263601156)) (node (lf 102266595197074) (lf 123158724870216) (lf 102266595197074) (lf 102266595197074)) (node (lf 1777753) (lf 128649974825014) (lf 1777753) (lf 1777753)) (node (lf 2056381) (lf 134700912476192) (lf 2056381) (lf 2056381))) (node (node (lf 3691192343) (lf 1026922976333217803) (lf 7969741125347505913888) (lf 3691192343)) (node (lf 1144019871287689390) (lf 1116994970222805032) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1008928926708908190) (lf 9371900862525073948744) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326235) (lf 138004682702958) (lf 3326235) (lf 3326235))) (node (node (lf 123708011454609) (lf 116553870016536) (lf 7453376411968333201450) (lf 123708011454609)) (node (lf 113263121064070) (lf 8043681230626878980140) (lf 113263121064070) (lf 113263121064070)) (node (lf 1908841) (lf 9371999957110039068772) (lf 1908841) (lf 1908841)) (node (lf 3211601) (lf 828747002958528520) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483200005) (lf 1105944) (lf 5903633724897170210836) (lf 2483200005)) (node (lf 1417261) (lf 125355869110316) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 1144042956669141044) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224480056518695862450) (lf 972858891627593748) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433735) (lf 125353386082344) (lf 7969732112650693017622) (lf 1433735)) (node (lf 16644571321) (lf 128657491050586) (lf 16644571321) (lf 16644571321)) (node (lf 66526963769417) (lf 8265123232001670463546) (lf 66526963769417) (lf 66526963769417)) (node (lf 1148555359906676926) (lf 1103489671851704356) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 48929945329673) (lf 1053952273028038728) (lf 1044923081460154400) (lf 48929945329673)) (node (lf 106115557171361) (lf 1144030862041055272) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101313240) (lf 9372062992111659581512) (lf 15101313240) (lf 15101313240)) (node (lf 3162411) (lf 138001997496390) (lf 3162411) (lf 3162411))) (node (node (lf 12013838499) (lf 102258474139672) (lf 972886383511928902) (lf 12013838499)) (node (lf 57730333745221) (lf 9371927868729675431980) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925227) (lf 1130488177992351752) (lf 1925227) (lf 1925227)) (node (lf 3440987) (lf 7305649318299359805448) (lf 3440987) (lf 3440987)))) (node (node (node (lf 581639) (lf 136348502523928) (lf 8560009907512451268628) (lf 581639)) (node (lf 846771849111306380) (lf 17046683700) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569923) (lf 1026926274868150326) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 134700241387542) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715081) (lf 9060139060) (lf 8560172038198548529174) (lf 10805715081)) (node (lf 103916399648923) (lf 139653681234026) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909905947) (lf 8043681241621995257920) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178761) (lf 134701315129382) (lf 3178761) (lf 3178761))) (node (node (lf 981886983751221386) (lf 1144034161180262490) (lf 8191210142822503530532) (lf 981886983751221386)) (node (lf 15235342531) (lf 900814488306352172) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 1053958868151615572) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 5460866824533992112136) (lf 3408183) (lf 3408183))) (node (node (lf 88255274378863047984037892) (lf 981894675969933336) (lf 972881979022901310) (lf 88255274378863047984037892)) (node (lf 128106595131529) (lf 6845546548) (lf 128106595131529) (lf 128106595131529)) (node (lf 1126029114627145898) (lf 1130522262853320712) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3408231) (lf 972878683709308936) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 909801896888844296) (lf 286739)) (node (lf 95668720124038) (lf 123152148201496) (lf 1044946171204337738) (lf 95668720124038)) (node (lf 129207314800843) (lf 1117002666804314164) (lf 129207314800843) (lf 129207314800843)) (node (lf 1144045712696787118) (lf 1130507969470382092) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 106507) (lf 14630838362) (lf 1071957876316946452) (lf 106507)) (node (lf 12953428113) (lf 139650460008506) (lf 12953428113) (lf 12953428113)) (node (lf 1098997070629994644) (lf 1053962166686400566) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1007723) (lf 1130493677161185312) (lf 1007723) (lf 1007723))) (node (node (lf 46732801155093) (lf 105562176487478) (lf 8560172040397571784730) (lf 46732801155093)) (node (lf 69823216672799) (lf 102258474139688) (lf 69823216672799) (lf 69823216672799)) (node (lf 8523620447) (lf 1008911876493148224) (lf 8523620447) (lf 8523620447)) (node (lf 3227925) (lf 108864000188486) (lf 3227925) (lf 3227925))) (node (node (lf 12819095703) (lf 13422362648) (lf 1071957877524906022) (lf 12819095703)) (node (lf 15369543813) (lf 7084387488397454164012) (lf 15369543813) (lf 15369543813)) (node (lf 57731273482279) (lf 9150612004428334268512) (lf 57731273482279) (lf 57731273482279)) (node (lf 3342661) (lf 8781316786604770230280) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 3359103) (lf 6125057699778824273932) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 835624) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 123152148201524) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 1130493676355878932) (lf 2007267) (lf 2007267))) (node (node (lf 774698310208405636) (lf 9060139048) (lf 8560289130689348747284) (lf 774698310208405636)) (node (lf 11363716796102272647188) (lf 136352864600136) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5973385241) (lf 1144042956669141046) (lf 5973385241) (lf 5973385241)) (node (lf 69826975227967) (lf 1130522264463933472) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 86871553228934) (lf 954868683179196480) (lf 972878685319921696) (lf 86871553228934)) (node (lf 1144019321196232862) (lf 1116998268757737512) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1144036915530023070) (lf 9371927884122838220872) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277089) (lf 134702925742142) (lf 3277089) (lf 3277089))) (node (node (lf 1008911880453079184) (lf 139646432772120) (lf 909831590682116158) (lf 1008911880453079184)) (node (lf 48933166964805) (lf 9150485875051465343020) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755017) (lf 138000118751274) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391829) (lf 7969687068957837836296) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074084997) (lf 9060122648) (lf 7231799298206673846292) (lf 11074084997)) (node (lf 11068532857727317475340) (lf 139649520484396) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396644407632502259728) (lf 954865381221548086) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958549) (lf 1103469879702585366) (lf 958549) (lf 958549))) (node (node (lf 1695919) (lf 139647037456424) (lf 8191102048734865047574) (lf 1695919)) (node (lf 16644571321) (lf 15033221216) (lf 16644571321) (lf 16644571321)) (node (lf 136904298930389) (lf 9150566947541339553850) (lf 136904298930389) (lf 136904298930389)) (node (lf 3219847) (lf 134701180911652) (lf 3219847) (lf 3219847))) (node (node (lf 50031738740763) (lf 1008922873824018516) (lf 7305658340891777351716) (lf 50031738740763)) (node (lf 1597507) (lf 1144034160575987752) (lf 1597507) (lf 1597507)) (node (lf 15101264032) (lf 8634058127770183745620) (lf 15101264032) (lf 15101264032)) (node (lf 3375405) (lf 1130525565817438282) (lf 3375405) (lf 3375405))) (node (node (lf 15235080355) (lf 119852807667736) (lf 111063023091786) (lf 15235080355)) (node (lf 48933703852041) (lf 9150593961442522431532) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076801067) (lf 1130494775062216712) (lf 61030076801067) (lf 61030076801067)) (node (lf 3318163) (lf 828753600028393480) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1630343) (lf 327691) (lf 738671708118220820) (lf 1630343)) (node (lf 7449468971) (lf 14227767350) (lf 7449468971) (lf 7449468971)) (node (lf 48933972369429) (lf 981894675969933366) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114800375) (lf 1130531059885998102) (lf 17114800375) (lf 17114800375))) (node (node (lf 1543675923) (lf 105562176487476) (lf 8560181045397803286550) (lf 1543675923)) (node (lf 9224227824150620029098) (lf 864785690750451752) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357961242) (lf 9150485886046581620800) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293449) (lf 1130531060959739942) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 1053965465221333003) (lf 7969885242734605287460) (lf 2214846487)) (node (lf 55530236715075) (lf 1026915279751774252) (lf 55530236715075) (lf 55530236715075)) (node (lf 57731139018789) (lf 9372062998708729348180) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 7305541231908302716936) (lf 3391803) (lf 3391803))) (node (node (lf 125355869642914) (lf 1053952271081603096) (lf 7969885260326791331908) (lf 125355869642914)) (node (lf 1044945627757707400) (lf 900822184887795764) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1639370194860933164) (lf 1044909888595886088) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3359083) (lf 7305766411889671651336) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 999873890375827464) (lf 1106053)) (node (lf 22542605918217) (lf 139646433280024) (lf 1044957166320730192) (lf 22542605918217)) (node (lf 1654980) (lf 1026937269984591924) (lf 1654980) (lf 1654980)) (node (lf 974947) (lf 1130514566540247052) (lf 974947) (lf 974947))) (node (node (lf 1155211) (lf 15033171979) (lf 8560172037099036901396) (lf 1155211)) (node (lf 105564794618000) (lf 123158187999296) (lf 105564794618000) (lf 105564794618000)) (node (lf 6376022087) (lf 123152148201526) (lf 6376022087) (lf 6376022087)) (node (lf 2056427) (lf 134702523744288) (lf 2056427) (lf 2056427))) (node (node (lf 116558232961156) (lf 119855827861558) (lf 828752502127362080) (lf 116558232961156)) (node (lf 96114251522628260181950494) (lf 119852807667752) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025195727) (lf 9371999937318829768768) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277079) (lf 16845832272) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 15301640216) (lf 891803991053746214) (lf 1318945)) (node (lf 4899528771) (lf 7379562415175108132908) (lf 4899528771) (lf 4899528771)) (node (lf 56631493189671) (lf 1144037459110969440) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293511) (lf 828744803935240200) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 3473791) (lf 101164465651724) (lf 1089541)) (node (lf 102816082649251) (lf 11543150636) (lf 102816082649251) (lf 102816082649251)) (node (lf 13893198023) (lf 125351171489844) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 138001058529300) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 109960223064104) (lf 7010483406417541988374) (lf 1187975)) (node (lf 34638307581975) (lf 125358553464916) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901705) (lf 864793389882146874) (lf 8120901705) (lf 8120901705)) (node (lf 14093884496544902398014) (lf 1130534359092019232) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18143619768341) (lf 1116998269764829248) (lf 882793493264105504) (lf 18143619768341)) (node (lf 21475368992) (lf 109958008471592) (lf 21475368992) (lf 21475368992)) (node (lf 53332690018337) (lf 9150593976835685220424) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162407) (lf 1130525565012131902) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 1026915279751708696) (lf 1044939579503476798) (lf 2617548835)) (node (lf 57729796874311) (lf 954857685848326188) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738601) (lf 1130480481410842632) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539285) (lf 828750301493461000) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221601413) (lf 105562176487448) (lf 8191029990041315360788) (lf 13221601413)) (node (lf 11611234445) (lf 13422362676) (lf 11611234445) (lf 11611234445)) (node (lf 745555) (lf 102261426962486) (lf 745555) (lf 745555)) (node (lf 2007253) (lf 1130496975025029142) (lf 2007253) (lf 2007253))) (node (node (lf 2214731789) (lf 94561624227851) (lf 891813891356016662) (lf 2214731789)) (node (lf 11585104751532957909034) (lf 15301656676) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123159866671304) (lf 8634103149472806371386) (lf 123159866671304) (lf 123159866671304)) (node (lf 3293443) (lf 1130534359360454692) (lf 3293443) (lf 3293443))) (node (node (lf 10404369013426501148682) (lf 116557293076564) (lf 828755800930730020) (lf 10404369013426501148682)) (node (lf 5033746499) (lf 125351171489832) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 1008922871609426004) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 138004279394384) (lf 3522861) (lf 3522861))) (node (node (lf 1351717) (lf 864793387331960856) (lf 999917876880851032) (lf 1351717)) (node (lf 119310502125765) (lf 9150638997438796218412) (lf 119310502125765) (lf 119310502125765)) (node (lf 109412288167125515646877738) (lf 1103486371437723656) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3514795) (lf 7969741112153366380552) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926082057) (lf 1105972) (lf 7305658332095684329492) (lf 40134926082057)) (node (lf 1433771) (lf 835638) (lf 1433771) (lf 1433771)) (node (lf 48933972254741) (lf 1117002666804314166) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264583272) (lf 1130494776270176282) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10134659219) (lf 116553870114827) (lf 8191327228716233981974) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 94564845453352) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066907) (lf 8412670166292385923136) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 1130507971483648042) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 1117018060974129252) (lf 8191327236412815376420) (lf 4228112411)) (node (lf 13490495683) (lf 1144008871808237612) (lf 13490495683) (lf 13490495683)) (node (lf 107598678058756990325784612) (lf 9150593986731289870426) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3277119) (lf 5903624711100845686792) (lf 3277119) (lf 3277119))) (node (node (lf 125355869642884) (lf 1008922871206674456) (lf 972885277557784644) (lf 125355869642884)) (node (lf 58829979639883) (lf 1116994970222805044) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324303) (lf 1103464381473275916) (lf 69826438324303) (lf 69826438324303)) (node (lf 3539307) (lf 8560145008904202862600) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 8781623031379431981064) (lf 1597573)) (node (lf 1333122667058085924) (lf 442408) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1605772) (lf 1144030862041055284) (lf 1605772) (lf 1605772)) (node (lf 1007699) (lf 1130525561656688652) (lf 1007699) (lf 1007699))) (node (node (lf 1155085) (lf 835595) (lf 8191246162823429537812) (lf 1155085)) (node (lf 3557187603) (lf 136352327729216) (lf 3557187603) (lf 3557187603)) (node (lf 12618104422856315781190) (lf 125351171489846) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 1007709) (lf 1103489671583268896) (lf 1007709) (lf 1007709))) (node (node (lf 14228299908) (lf 9060532278) (lf 8560027928508030550048) (lf 14228299908)) (node (lf 140200686117023) (lf 139646432886824) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202833862815) (lf 8412670170690432434248) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195163) (lf 122058139721822) (lf 3195163) (lf 3195163))) (node (node (lf 10625756950164884619280) (lf 17046683672) (lf 999890383050244134) (lf 10625756950164884619280)) (node (lf 98531217785703672605851654) (lf 864785693300752428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798886) (lf 1053967664244637796) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195211) (lf 7969669054559328321544) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630585349) (lf 9060024331) (lf 7969885229540465754124) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 109962706092076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714439) (lf 128649974825012) (lf 16040714439) (lf 16040714439)) (node (lf 2056403) (lf 1130514567077117972) (lf 2056403) (lf 2056403))) (node (node (lf 1302667) (lf 119855827861544) (lf 8560009908611962896406) (lf 1302667)) (node (lf 11437512784544503578646) (lf 139652204838996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769429) (lf 900822186901176378) (lf 66526963769429) (lf 66526963769429)) (node (lf 140203773386943) (lf 134702523777060) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 48930482233367) (lf 981894678989979720) (lf 7969885240535582031904) (lf 48930482233367)) (node (lf 12953575609) (lf 1008922871206674472) (lf 12953575609) (lf 12953575609)) (node (lf 12986944728738600517664) (lf 1117002666804559944) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375401) (lf 1130522266879852612) (lf 3375401) (lf 3375401))) (node (node (lf 3422871587) (lf 109955995041816) (lf 972885284000301124) (lf 3422871587)) (node (lf 57729259986953) (lf 8265123224305089069100) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 1130484879457419272) (lf 15638241481) (lf 15638241481)) (node (lf 3490135) (lf 7969714090555602108424) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 119855827861528) (lf 7305631310497920057364) (lf 1105927)) (node (lf 12684992677) (lf 15301640244) (lf 12684992677) (lf 12684992677)) (node (lf 6107586579) (lf 900825483422728246) (lf 6107586579) (lf 6107586579)) (node (lf 991351) (lf 1130507970141470742) (lf 991351) (lf 991351))) (node (node (lf 5436088337) (lf 1008900880973791239) (lf 1044936278686892054) (lf 5436088337)) (node (lf 105016045559987) (lf 15704342630) (lf 105016045559987) (lf 105016045559987)) (node (lf 1117015867454554312) (lf 9150639005135377612858) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3449251) (lf 1130507971215212582) (lf 3449251) (lf 3449251))) (node (node (lf 120409073868947) (lf 1144030862645379156) (lf 972878685588357156) (lf 120409073868947)) (node (lf 14161584323) (lf 1117021358502264872) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 1026937270118940756) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 1130534362850115672) (lf 3473717) (lf 3473717))) (node (node (lf 29139809902597) (lf 981890277923356696) (lf 1071984267011932264) (lf 29139809902597)) (node (lf 119310502125705) (lf 116553870131252) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407411765419) (lf 1130512367248523272) (lf 131407411765419) (lf 131407411765419)) (node (lf 3457381) (lf 882806691161735176) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79791760605869319544422404) (lf 12483354682) (lf 7969759133148945661972) (lf 79791760605869319544422404)) (node (lf 11745452199) (lf 105565599039546) (lf 11745452199) (lf 11745452199)) (node (lf 102762974708232082422267924) (lf 1026937269984591926) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136905775325369) (lf 1130511268944838682) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403111059) (lf 125353386082356) (lf 738675006653104154) (lf 10403111059)) (node (lf 105565801365676) (lf 116553870114856) (lf 105565801365676) (lf 105565801365676)) (node (lf 1126021967331803290) (lf 9371900858127027437632) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162383) (lf 1130514568553513002) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 139646433280011) (lf 855785095410728998) (lf 6375858207)) (node (lf 125908377182403) (lf 954857684640120876) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474425509) (lf 9371972930014716657754) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408193) (lf 7010429355525432049672) (lf 3408193) (lf 3408193))) (node (node (lf 56628003282983) (lf 1117009263874179096) (lf 8560262135479863541828) (lf 56628003282983)) (node (lf 12175328519692063694858) (lf 1026926274868150324) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 13503584176538181550126) (lf 1103469879031496716) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3482023) (lf 7969876220142187741192) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 7969885227341442498568) (lf 286725)) (node (lf 88859811120685952419553286) (lf 1053962166686400536) (lf 8191327255104513048646) (lf 88859811120685952419553286)) (node (lf 14698504387) (lf 1026930672914726964) (lf 14698504387) (lf 14698504387)) (node (lf 17114718383) (lf 1103475376589717516) (lf 17114718383) (lf 17114718383))) (node (node (lf 109960827576454) (lf 13422362635) (lf 972878684514615316) (lf 109960827576454)) (node (lf 16040583343) (lf 125356808634426) (lf 16040583343) (lf 16040583343)) (node (lf 1098997070630109380) (lf 1008926169741606966) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1121530463204868280) (lf 1130531060154433562) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 29138736029715) (lf 139647037456436) (lf 891813891624452122) (lf 29138736029715)) (node (lf 69823350956087) (lf 128649974415400) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826911) (lf 9150566950839874437184) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 134702926594110) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 442392) (lf 972878685722574886) (lf 10671579287)) (node (lf 125907571875973) (lf 1053936877918666796) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099004218327990436) (lf 9372063002007264231514) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195205) (lf 7969660047360073564168) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204363) (lf 3473789) (lf 828747003226963980) (lf 1204363)) (node (lf 58827831877675) (lf 14630469672) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 1117012562409111604) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 1130491477332590612) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731940485) (lf 17046757502) (lf 1044916484390387732) (lf 9731940485)) (node (lf 29140480991253) (lf 125357748158536) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288981) (lf 136347495743542) (lf 6510288981) (lf 6510288981)) (node (lf 2007229) (lf 137999447359520) (lf 2007229) (lf 2007229))) (node (node (lf 3691175955) (lf 102263641915450) (lf 8191102054232423186464) (lf 3691175955)) (node (lf 1144019871287689374) (lf 1144016568389681192) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1144037465621479582) (lf 981894676775387208) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3178785) (lf 1130511271360757822) (lf 3178785) (lf 3178785))) (node (node (lf 105563922088080) (lf 119852807553048) (lf 891806190077001770) (lf 105563922088080)) (node (lf 113263053914246) (lf 8265042159511796252716) (lf 113263053914246) (lf 113263053914246)) (node (lf 66527500755045) (lf 1117021358502264934) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244369) (lf 7231817306008113594376) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630683653) (lf 196619) (lf 6051207677487115059220) (lf 4630683653)) (node (lf 59926403915789) (lf 11543560236) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396644407632502259728) (lf 1144050653250650164) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007157) (lf 1103503964429336596) (lf 2007157) (lf 2007157))) (node (node (lf 1695879) (lf 125351036780555) (lf 828753600967917590) (lf 1695879)) (node (lf 16644571321) (lf 136354072559706) (lf 16644571321) (lf 16644571321)) (node (lf 66526963769369) (lf 8412697184591615311930) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162371) (lf 1103490771363348516) (lf 3162371) (lf 3162371))) (node (node (lf 48930482233353) (lf 1117002667811340360) (lf 8191327234213792120864) (lf 48930482233353)) (node (lf 12953559201) (lf 1008926169741606952) (lf 12953559201) (lf 12953559201)) (node (lf 123709958062240) (lf 8265123246295321624660) (lf 123709958062240) (lf 123709958062240)) (node (lf 3195179) (lf 1130525565549002822) (lf 3195179) (lf 3195179))) (node (node (lf 15235063971) (lf 105557411676184) (lf 999907981276201030) (lf 15235063971)) (node (lf 48933166948361) (lf 8412724198492798189612) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030211084363) (lf 1130491476527284232) (lf 61030211084363) (lf 61030211084363)) (node (lf 3473755) (lf 738665111048454152) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122439) (lf 139647037456408) (lf 6125057704176870785044) (lf 1122439)) (node (lf 1433647) (lf 12482723894) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 105559961894966) (lf 14698569875) (lf 14698569875)) (node (lf 974951) (lf 137998776270870) (lf 974951) (lf 974951))) (node (node (lf 1187977) (lf 3624304651) (lf 891795194960723990) (lf 1187977)) (node (lf 103916399583387) (lf 139654620758136) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909840411) (lf 8265042170506912530496) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 137999850012710) (lf 3211529) (lf 3211529))) (node (node (lf 8043618172539877081226) (lf 1026943869403299936) (lf 882795692287361060) (lf 8043618172539877081226)) (node (lf 14161633475) (lf 954857684640104492) (lf 14161633475) (lf 14161633475)) (node (lf 59930162520133) (lf 1117009263874326612) (lf 59930162520133) (lf 59930162520133)) (node (lf 3424567) (lf 5903588682303826657288) (lf 3424567) (lf 3424567))) (node (node (lf 125905692565667) (lf 1008916274136809496) (lf 1044939574134571070) (lf 125905692565667)) (node (lf 128107668906121) (lf 128649974431796) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742821) (lf 1103503963624030216) (lf 7315742821) (lf 7315742821)) (node (lf 3424615) (lf 999900281473581064) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 7969903241739952013320) (lf 548883)) (node (lf 11208507526) (lf 1053965465221333016) (lf 999917870841004112) (lf 11208507526)) (node (lf 129207314768067) (lf 1144024264971190324) (lf 129207314768067) (lf 129207314768067)) (node (lf 1958121) (lf 1103489670241091596) (lf 1958121) (lf 1958121))) (node (node (lf 221195) (lf 14630469643) (lf 855765298430066708) (lf 221195)) (node (lf 1581229) (lf 109964048269376) (lf 1581229) (lf 1581229)) (node (lf 6376071239) (lf 1117012562409111606) (lf 6376071239) (lf 6376071239)) (node (lf 1007707) (lf 1103473178908606496) (lf 1007707) (lf 1007707))) (node (node (lf 46732801122309) (lf 105557411676171) (lf 891797393983979546) (lf 46732801122309)) (node (lf 96111964126363120197550110) (lf 105557411676200) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510338079) (lf 9150593972437638709312) (lf 6510338079) (lf 6510338079)) (node (lf 3277077) (lf 138001998348358) (lf 3277077) (lf 3277077))) (node (node (lf 14966579351) (lf 14227767320) (lf 7305793449980110340134) (lf 14966579351)) (node (lf 125908377182341) (lf 8043618180232095678508) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 9371972933313251541088) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162439) (lf 5903633718300100444168) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 3383707) (lf 8560027917512914272268) (lf 1597587)) (node (lf 102816082665643) (lf 15704342568) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 1053965465221333044) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 1103473178103300116) (lf 2007251) (lf 2007251))) (node (node (lf 647199) (lf 3624206347) (lf 6051252714582900473878) (lf 647199)) (node (lf 1387172460461588500) (lf 139651399532616) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510288969) (lf 7379562422871689527354) (lf 6510288969) (lf 6510288969)) (node (lf 69826438225983) (lf 1103503965234642976) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 86871553228934) (lf 1008911878707740736) (lf 999900283084193824) (lf 86871553228934)) (node (lf 1581121) (lf 954873077803057192) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 8412724213885960978504) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 138001460625470) (lf 3178789) (lf 3178789))) (node (node (lf 1008911880453079184) (lf 94561490010136) (lf 104465953325118) (lf 1008911880453079184)) (node (lf 57729259987013) (lf 9371846803936382615596) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500754985) (lf 138001460928574) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424597) (lf 8559982879317617229832) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 9060139032) (lf 7305586274501646270484) (lf 13221568645)) (node (lf 1351139264859242508) (lf 442420) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1728595) (lf 981886979388424246) (lf 1728595) (lf 1728595)) (node (lf 958517) (lf 1130491477466808342) (lf 958517) (lf 958517))) (node (node (lf 7600842271574581133446) (lf 139646432772107) (lf 8560036930209727168534) (lf 7600842271574581133446)) (node (lf 1531963) (lf 128657893703776) (lf 1531963) (lf 1531963)) (node (lf 136903762026697) (lf 9371927876426256826426) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227907) (lf 137999715794980) (lf 3227907) (lf 3227907))) (node (node (lf 50031738707987) (lf 1008922874092453972) (lf 747687703466000420) (lf 50031738707987)) (node (lf 4765294659) (lf 1026943867054456872) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 9150566961834990714964) (lf 1859683) (lf 1859683)) (node (lf 3391789) (lf 1130531063375659082) (lf 3391789) (lf 3391789))) (node (node (lf 12013887651) (lf 125351036895256) (lf 118759604551760) (lf 12013887651)) (node (lf 57729796874249) (lf 1026915279886385196) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076604459) (lf 1130496974085505032) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408225) (lf 7231871349203642138632) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 11543085063) (lf 7969732111551181389844) (lf 1122313)) (node (lf 4228243495) (lf 14630469686) (lf 4228243495) (lf 4228243495)) (node (lf 51132995625029) (lf 1008916274136809526) (lf 51132995625029) (lf 51132995625029)) (node (lf 17047683319) (lf 1130534358420930582) (lf 17047683319) (lf 17047683319))) (node (node (lf 1812111379) (lf 109960223064116) (lf 972859988790345750) (lf 1812111379)) (node (lf 9224227824150620029082) (lf 954857684640038952) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357895706) (lf 9371846814931498893376) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326217) (lf 1130534359494672422) (lf 3326217) (lf 3326217))) (node (node (lf 4228128799) (lf 1117015861950873696) (lf 8560181053094384680996) (lf 4228128799)) (node (lf 55531042054213) (lf 94564845518892) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162274341) (lf 8412724223781565628506) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440955) (lf 7969624018563054534664) (lf 3440955) (lf 3440955))) (node (node (lf 1026915284114751620) (lf 1117002666804314136) (lf 8560181070686570725444) (lf 1026915284114751620)) (node (lf 1044953874296258696) (lf 981886979388424244) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1957999) (lf 1130531058946473992) (lf 1957999) (lf 1957999)) (node (lf 3391851) (lf 855758701360300040) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1044909887320621064) (lf 1138821)) (node (lf 57727112241189) (lf 1144042956669141016) (lf 57727112241189) (lf 57727112241189)) (node (lf 13557596300) (lf 116555078336564) (lf 13557596300) (lf 13557596300)) (node (lf 974931) (lf 134699570298892) (lf 974931) (lf 974931))) (node (node (lf 1269899) (lf 15301927012) (lf 7453376399873705295892) (lf 1269899)) (node (lf 1466419) (lf 125357211287616) (lf 1466419) (lf 1466419)) (node (lf 5570617367) (lf 1053965465221333046) (lf 5570617367) (lf 5570617367)) (node (lf 2056411) (lf 138001058627616) (lf 2056411) (lf 2056411))) (node (node (lf 14228299922) (lf 123154362794038) (lf 7305649331493499338784) (lf 14228299922)) (node (lf 106115691405487) (lf 125351036895272) (lf 106115691405487) (lf 106115691405487)) (node (lf 140202833862875) (lf 9372062987713613070400) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293463) (lf 134704671424600) (lf 3293463) (lf 3293463))) (node (node (lf 53330676293657) (lf 835608) (lf 7969885243834116915238) (lf 53330676293657)) (node (lf 5302198343) (lf 7822284272944942678060) (lf 5302198343) (lf 5302198343)) (node (lf 65428391780423) (lf 9150639026026098540640) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342663) (lf 7231799291609604079624) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 3506559) (lf 972878683977744396) (lf 872488965)) (node (lf 129205167055019) (lf 11543167020) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972619) (lf 1053967664244621364) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 1103486372243030036) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 116553870016519) (lf 7305631311597431685142) (lf 1302673)) (node (lf 65425170161703) (lf 14227914836) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973286937) (lf 8633941019886220738618) (lf 5973286937) (lf 5973286937)) (node (lf 140204310388959) (lf 747687706351681572) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 13745439023113) (lf 1144019867529101376) (lf 7969876233336327274528) (lf 13745439023113)) (node (lf 106115691421881) (lf 1117002666804314152) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332689952801) (lf 1026930673049174088) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 1130531062570352702) (lf 3227943) (lf 3227943))) (node (node (lf 2885984291) (lf 94564845453336) (lf 891820490707484740) (lf 2885984291)) (node (lf 44535120453641) (lf 8634031084182186917932) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731139051561) (lf 666607519493423112) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359063) (lf 7231844327605877866504) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074183301) (lf 109960223064088) (lf 8559964871516177481748) (lf 11074183301)) (node (lf 103915460059301) (lf 14227767348) (lf 103915460059301) (lf 103915460059301)) (node (lf 680003) (lf 1053944574500094006) (lf 680003) (lf 680003)) (node (lf 2023543) (lf 134702523662358) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 954857684640038919) (lf 101165136740374) (lf 5435957261)) (node (lf 11585104751532957909018) (lf 128658162139236) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136354476007636) (lf 1053944574500454458) (lf 136354476007636) (lf 136354476007636)) (node (lf 3318163) (lf 1130496976098770982) (lf 3318163) (lf 3318163))) (node (node (lf 10404369013426299748362) (lf 1053958870097805396) (lf 855785095276511268) (lf 10404369013426299748362)) (node (lf 6644392003) (lf 1117018059967332392) (lf 6644392003) (lf 6644392003)) (node (lf 6913024067) (lf 8634085149367948017748) (lf 6913024067) (lf 6913024067)) (node (lf 3375413) (lf 138004682096720) (lf 3375413) (lf 3375413))) (node (node (lf 55528894275619) (lf 981886979388424216) (lf 1044953873154637912) (lf 55528894275619)) (node (lf 128106595147973) (lf 9371999926323713490988) (lf 128106595147973) (lf 128106595147973)) (node (lf 109412288176132714901618730) (lf 1130507969201946632) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3375461) (lf 8191102041038283653128) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79790579942186610048679940) (lf 425995) (lf 747678907372978196) (lf 79790579942186610048679940)) (node (lf 1433767) (lf 15704342582) (lf 1433767) (lf 1433767)) (node (lf 51132995510293) (lf 1144024264971190326) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693419988264583256) (lf 1130496975293464602) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403094675) (lf 119855827861556) (lf 8560289131788860375062) (lf 10403094675)) (node (lf 12953559227) (lf 1116987273641295912) (lf 12953559227) (lf 12953559227)) (node (lf 122610245001371) (lf 954868680964603968) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 1130511270018580522) (lf 3260685) (lf 3260685))) (node (node (lf 6375596059) (lf 1144039658134208523) (lf 8781695104366632828964) (lf 6375596059)) (node (lf 125907571876035) (lf 837764092583657516) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678076771388835266596) (lf 9371954915616207143002) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309887) (lf 6051198663690790535176) (lf 3309887) (lf 3309887))) (node (node (lf 1368103) (lf 1026937269984591896) (lf 999906875724660804) (lf 1368103)) (node (lf 58829979607107) (lf 900825483422728244) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438291535) (lf 1130485979237498892) (lf 69826438291535) (lf 69826438291535)) (node (lf 3178861) (lf 7305793433487435923464) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 8560289124092278980616) (lf 1138823)) (node (lf 10920940888539839889416) (lf 12482723880) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1695823) (lf 1008926169741606964) (lf 1695823) (lf 1695823)) (node (lf 1007667) (lf 1130534357749841932) (lf 1007667) (lf 1007667))) (node (node (lf 9887652990688889487364) (lf 15704580202) (lf 8560181044298291658772) (lf 9887652990688889487364)) (node (lf 3959873587) (lf 139650862661696) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856315781142) (lf 1053967664244621366) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 958557) (lf 1103490771094913056) (lf 958557) (lf 958557))) (node (node (lf 1237015) (lf 136348502523958) (lf 828753601639006240) (lf 1237015)) (node (lf 140200551866543) (lf 954865381221548072) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699612367) (lf 954873079011115080) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244315) (lf 138003608961118) (lf 3244315) (lf 3244315))) (node (node (lf 10625756967207516225552) (lf 94560953106456) (lf 1044926379995037734) (lf 10625756967207516225552)) (node (lf 927851487757353094) (lf 9150449846254446313516) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 108203214755541699262988326) (lf 1117018059967348836) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293515) (lf 8191029983444245594120) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409392645) (lf 9060139019) (lf 8560181039900245147660) (lf 1409392645)) (node (lf 8633913991695816810634) (lf 116559775957036) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040845519) (lf 136347495743540) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 81371712847892) (lf 1859795) (lf 1859795))) (node (node (lf 1433739) (lf 119852807553035) (lf 8781370837496880168982) (lf 1433739)) (node (lf 11437512780695877238806) (lf 123159932829786) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287332377) (lf 8633977048683239768122) (lf 53332287332377) (lf 53332287332377)) (node (lf 1148555360443678942) (lf 101166076616740) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 48929945346057) (lf 1008916276754251848) (lf 8191246169420499304480) (lf 48929945346057)) (node (lf 106115691389089) (lf 116555078336552) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944728738332016672) (lf 1144024264971436104) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3408169) (lf 1130525565414785092) (lf 3408169) (lf 3408169))) (node (node (lf 6644097059) (lf 116553870114840) (lf 999906881764573252) (lf 6644097059)) (node (lf 48933703852101) (lf 8412697176895033917484) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835899593) (lf 1103464381204840456) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539287) (lf 8191075019440519381000) (lf 3539287) (lf 3539287)))) (node (node (node (lf 73735) (lf 123154362794008) (lf 720657309608706068) (lf 73735)) (node (lf 11611185293) (lf 835636) (lf 11611185293) (lf 11611185293)) (node (lf 14698586323) (lf 954868679756480566) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 1130511268676403222) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940489) (lf 1008900880973791243) (lf 7305793441184017317910) (lf 9731940489)) (node (lf 105016045559979) (lf 16643981414) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794139) (lf 9371999934020294885434) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 891803993939427366) (lf 3514795) (lf 3514795))) (node (node (lf 837756402512576650) (lf 1144030862041055243) (lf 999900283352629284) (lf 837756402512576650)) (node (lf 15235326147) (lf 1144050653250650152) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 8634103163766457532500) (lf 15772442819) (lf 15772442819)) (node (lf 3506485) (lf 1130531064717836382) (lf 3506485) (lf 3506485))) (node (node (lf 55528894308389) (lf 1026926274868150296) (lf 891817185193279550) (lf 55528894308389)) (node (lf 128106595147913) (lf 119852807667764) (lf 128106595147913) (lf 128106595147913)) (node (lf 1126030764498763978) (lf 1130514566271811592) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3506533) (lf 891813890416492552) (lf 3506533) (lf 3506533)))) (node (node (node (lf 79791760605869320014209030) (lf 12482723851) (lf 855785094202769428) (lf 79791760605869320014209030)) (node (lf 12819226795) (lf 109963645616186) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726246480931749908) (lf 116555078336566) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136904835801273) (lf 1130512368456482842) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161207443) (lf 125351036878859) (lf 8560027925209495666714) (lf 14161207443)) (node (lf 1564735) (lf 119852807651368) (lf 1564735) (lf 1564735)) (node (lf 1126020317460381850) (lf 8265123235300205346880) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211535) (lf 138000118448170) (lf 3211535) (lf 3211535))) (node (node (lf 10805829787) (lf 1144050653854679160) (lf 882806693175001126) (lf 10805829787)) (node (lf 14295834821) (lf 981879282806997036) (lf 14295834821) (lf 14295834821)) (node (lf 128108474179749) (lf 1053962166686498906) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440961) (lf 7231790284410349322248) (lf 3440961) (lf 3440961))) (node (node (lf 56628540153895) (lf 1144030862041055256) (lf 8560289157077627813956) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 1116998268757737524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114718443) (lf 1130491476795719692) (lf 17114718443) (lf 17114718443)) (node (lf 3359091) (lf 8191237149027105013768) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 548869) (lf 3539315) (lf 8191246156226359771144) (lf 548869)) (node (lf 88859811120685952352403462) (lf 1144034160575987736) (lf 8560262136579375169606) (lf 88859811120685952352403462)) (node (lf 15772246211) (lf 109958008471604) (lf 15772246211) (lf 15772246211)) (node (lf 140203773485263) (lf 1130496974353940492) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 109960827576452) (lf 14228185172) (lf 999900282278887444) (lf 109960827576452)) (node (lf 1433773) (lf 128655343566906) (lf 1433773) (lf 1433773)) (node (lf 1098997070630109332) (lf 1026940568519524406) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056315) (lf 1130534358689366042) (lf 2056315) (lf 2056315))) (node (node (lf 46732801122323) (lf 139646432870411) (lf 101165405175834) (lf 46732801122323)) (node (lf 69823216705591) (lf 136347495333928) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338139) (lf 9371927879724791709760) (lf 6510338139) (lf 6510338139)) (node (lf 3178773) (lf 138001461477438) (lf 3178773) (lf 3178773))) (node (node (lf 12819095707) (lf 12482723864) (lf 999900283486847014) (lf 12819095707)) (node (lf 15369674949) (lf 1116987273641377836) (lf 15369674949) (lf 15369674949)) (node (lf 1099005867796758692) (lf 1026943867188707424) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3227973) (lf 8191020976244990836744) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335435) (lf 3506557) (lf 6051252709085342334988) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 15033172008) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 1144034160575987764) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 1103472078591655956) (lf 2023669) (lf 2023669))) (node (node (lf 11611021453) (lf 17046683659) (lf 1071938082557263892) (lf 11611021453)) (node (lf 1387172460461703204) (lf 13422608456) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 5973385289) (lf 139646433280054) (lf 5973385289) (lf 5973385289)) (node (lf 16779215036) (lf 1103500666699710496) (lf 16779215036) (lf 16779215036))) (node (node (lf 3691241495) (lf 1144016569262653498) (lf 891813892027105312) (lf 3691241495)) (node (lf 9371810785588751483038) (lf 954868679756480552) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9371954918371161129118) (lf 8634058121173113978952) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211553) (lf 1130512370872401982) (lf 3211553) (lf 3211553))) (node (node (lf 123156108132496) (lf 125351036780568) (lf 882809992917844030) (lf 123156108132496)) (node (lf 1646665) (lf 900814490319781932) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 1144050653250650214) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342673) (lf 7305604282303086018568) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9463472261) (lf 9060024344) (lf 6124994653782087483412) (lf 9463472261)) (node (lf 1351104630041640972) (lf 128654404042796) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1513254010252492816) (lf 864793387331960886) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 991349) (lf 1130534358286712852) (lf 991349) (lf 991349))) (node (node (lf 1433759) (lf 9060532264) (lf 7305658333195195957270) (lf 1433759)) (node (lf 2031801) (lf 139652607492186) (lf 2031801) (lf 2031801)) (node (lf 66526426767385) (lf 981886980193992762) (lf 66526426767385) (lf 66526426767385)) (node (lf 3187075) (lf 1130512369127571492) (lf 3187075) (lf 3187075))) (node (node (lf 10330573011789929414664) (lf 1144024265575612488) (lf 8560289137286418513952) (lf 10330573011789929414664)) (node (lf 12953526433) (lf 119853613269032) (lf 12953526433) (lf 12953526433)) (node (lf 15101313184) (lf 8412697198885266473044) (lf 15101313184) (lf 15101313184)) (node (lf 3244331) (lf 1130534361642156102) (lf 3244331) (lf 3244331))) (node (node (lf 11476983971) (lf 109955995058200) (lf 1044943977549987910) (lf 11476983971)) (node (lf 57729259970569) (lf 1008900881376870444) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030211084331) (lf 1130493675550572552) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490139) (lf 7969732104954111623176) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1237127) (lf 327687) (lf 828752501322055700) (lf 1237127)) (node (lf 3154468903) (lf 12885426230) (lf 3154468903) (lf 3154468903)) (node (lf 981901281160872082) (lf 1053947873035026486) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986798647) (lf 1130522263792844822) (lf 7986798647) (lf 7986798647))) (node (node (lf 1319057) (lf 102263641554996) (lf 7969885235038023893014) (lf 1319057)) (node (lf 105015911211163) (lf 94561490010152) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 900825485436059712) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227913) (lf 999890384996515878) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 1026943867054456843) (lf 8560172045895129923620) (lf 1302559)) (node (lf 15235375299) (lf 981879282806980652) (lf 15235375299) (lf 15235375299)) (node (lf 59930162520101) (lf 9150639019429028773972) (lf 59930162520101) (lf 59930162520101)) (node (lf 3522871) (lf 6051162634893771505672) (lf 3522871) (lf 3522871))) (node (node (lf 125905692565637) (lf 1026930672914726936) (lf 8191327250706466537534) (lf 125905692565637)) (node (lf 1044953874296258756) (lf 136347495350324) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315742765) (lf 1130525561388253192) (lf 7315742765) (lf 7315742765)) (node (lf 3457383) (lf 1044936277747367944) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3424633) (lf 8560199052099731406856) (lf 548899)) (node (lf 11678310534) (lf 1117015860944044056) (lf 1044953867785797712) (lf 11678310534)) (node (lf 8634058124478159274122) (lf 981901273039798324) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1949928) (lf 1103490769752735756) (lf 1949928) (lf 1949928))) (node (node (lf 352267) (lf 14630871130) (lf 7305793440084505690132) (lf 352267)) (node (lf 1417361) (lf 116561118134336) (lf 1417361) (lf 1417361)) (node (lf 6376071191) (lf 1144034160575987766) (lf 6376071191) (lf 6376071191)) (node (lf 1007675) (lf 1130494776672829472) (lf 1007675) (lf 1007675))) (node (node (lf 10182981044251920580612) (lf 109960223064118) (lf 8560181047596826542106) (lf 10182981044251920580612)) (node (lf 96114251527134608856825886) (lf 109955995058216) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 8523604059) (lf 9371954901322555981888) (lf 8523604059) (lf 8523604059)) (node (lf 3162391) (lf 138002266783818) (lf 3162391) (lf 3162391))) (node (node (lf 14966841503) (lf 14630469656) (lf 882796791798988838) (lf 14966841503)) (node (lf 8412670170696942895236) (lf 9150422824656682041388) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616103) (lf 1053965465221382240) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211591) (lf 6051207670890045292552) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 3408255) (lf 828753600296828940) (lf 1597603)) (node (lf 102815948431523) (lf 16643981352) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 1117015860944044084) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 1130496974890811412) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723245044590002182) (lf 102258474024971) (lf 6125039690877872898070) (lf 81605370723245044590002182)) (node (lf 34638307680295) (lf 119860995244116) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120967257) (lf 8043645209526441345082) (lf 8120967257) (lf 8120967257)) (node (lf 14093884496544902529118) (lf 1130525562998865952) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10134634630) (lf 1026926277217255488) (lf 1044936279357980704) (lf 10134634630)) (node (lf 21475369022) (lf 1008916274136809512) (lf 21475369022) (lf 21475369022)) (node (lf 53332690051105) (lf 1008916274539659336) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227941) (lf 1130522266477199422) (lf 3227941) (lf 3227941))) (node (node (lf 123158188531856) (lf 94561624227864) (lf 972881985465417790) (lf 123158188531856)) (node (lf 40136939708425) (lf 8265096202707324796972) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273269289) (lf 138002266234954) (lf 57731273269289) (lf 57731273269289)) (node (lf 3473749) (lf 6051252706886319079432) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000375941) (lf 102263641554968) (lf 675621313334919188) (lf 10000375941)) (node (lf 11611234469) (lf 12482723892) (lf 11611234469) (lf 11611234469)) (node (lf 696403) (lf 1008908577555300406) (lf 696403) (lf 696403)) (node (lf 2040053) (lf 1130493676490096662) (lf 2040053) (lf 2040053))) (node (node (lf 1187857) (lf 94567060111404) (lf 7453250300183650320406) (lf 1187857)) (node (lf 34638576115739) (lf 136354475212896) (lf 34638576115739) (lf 34638576115739)) (node (lf 136904298930377) (lf 9150593969139103825978) (lf 136904298930377) (lf 136904298930377)) (node (lf 3252619) (lf 1130525563267301412) (lf 3252619) (lf 3252619))) (node (node (lf 10404224882845061103626) (lf 1026937272333533268) (lf 7969741127546529169444) (lf 10404224882845061103626)) (node (lf 5033730115) (lf 123152148201512) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 9371927890719907987540) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 1130534361910591562) (lf 3440941) (lf 3440941))) (node (node (lf 15235113123) (lf 128649974431768) (lf 122058139484240) (lf 15235113123)) (node (lf 57730333745161) (lf 9150611975841031946284) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288176133265261609034) (lf 134702523547656) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3440993) (lf 7305658325498614562824) (lf 3440993) (lf 3440993)))) (node (node (node (lf 22541666164741) (lf 11543830572) (lf 8560027921910960783380) (lf 22541666164741)) (node (lf 7449468967) (lf 15033172022) (lf 7449468967) (lf 7449468967)) (node (lf 51132995624981) (lf 1026930672914726966) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 1130491477735243802) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 109955995041803) (lf 999881586957221910) (lf 5570207763)) (node (lf 9224227824150619963546) (lf 981879282806915112) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584816600607743361050) (lf 8043735284817523802176) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178765) (lf 134702523826218) (lf 3178765) (lf 3178765))) (node (node (lf 6375612447) (lf 1117015862219309152) (lf 972867685371740196) (lf 6375612447)) (node (lf 11953868501719538221060) (lf 1053936877918650412) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 107598678076773038304280644) (lf 1008926170144309338) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522875) (lf 8559919828922833928200) (lf 3522875) (lf 3522875))) (node (node (lf 125355399856260) (lf 1144024264971190296) (lf 909834882237677636) (lf 125355399856260)) (node (lf 1044953874296242312) (lf 1026922976333217844) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 69826438324327) (lf 1130534357481406472) (lf 69826438324327) (lf 69826438324327)) (node (lf 3441003) (lf 7969849198544423469064) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 8191327221019652587528) (lf 1204357)) (node (lf 57727112241161) (lf 11543085096) (lf 57727112241161) (lf 57727112241161)) (node (lf 1654924) (lf 1053958868151468084) (lf 1654924) (lf 1654924)) (node (lf 974899) (lf 137998105182220) (lf 974899) (lf 974899))) (node (node (lf 1400971) (lf 15301640203) (lf 891794095449096212) (lf 1400971)) (node (lf 3691421747) (lf 12885737536) (lf 3691421747) (lf 3691421747)) (node (lf 6375923735) (lf 1117015860944044086) (lf 6375923735) (lf 6375923735)) (node (lf 2056379) (lf 1103486373048336416) (lf 2056379) (lf 2056379))) (node (node (lf 116558232961156) (lf 125353386082358) (lf 7969732118148251156512) (lf 116558232961156)) (node (lf 140200686117051) (lf 6845546536) (lf 140200686117051) (lf 140200686117051)) (node (lf 123710025195679) (lf 8043735289215570313288) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522841) (lf 138003206307928) (lf 3522841) (lf 3522841))) (node (node (lf 53330676293649) (lf 15704342552) (lf 8560181054193896308774) (lf 53330676293649)) (node (lf 6912811079) (lf 8043645201829859950636) (lf 6912811079) (lf 6912811079)) (node (lf 61029808136231) (lf 9371999954911015813216) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457353) (lf 7305586267904576503816) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 8191210129628363997196) (lf 1409359877)) (node (lf 129205167022243) (lf 102266124582956) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714443) (lf 1117018059967332404) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 1130507970007253012) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 116557292929064) (lf 7969714098252183502870) (lf 1433745)) (node (lf 11437260579116744491030) (lf 128657088397396) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120901657) (lf 9371810782835944980538) (lf 8120901657) (lf 8120901657)) (node (lf 140204310388927) (lf 1130494776941264932) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 48929945346069) (lf 954873081225707592) (lf 8191237162221244547104) (lf 48929945346069)) (node (lf 12953575613) (lf 1144024264971190312) (lf 12953575613) (lf 12953575613)) (node (lf 53332287299617) (lf 9150611991234194735176) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260711) (lf 1130534361105285182) (lf 3260711) (lf 3260711))) (node (node (lf 6644080675) (lf 1116987273641295896) (lf 909834889216999492) (lf 6644080675)) (node (lf 57730333745223) (lf 9150539918246993887276) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500509225) (lf 1103463281693196296) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408215) (lf 7305631303900850290696) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221666949) (lf 116557292929048) (lf 6125039689778361270292) (lf 13221666949)) (node (lf 95119232770189) (lf 14630469684) (lf 95119232770189) (lf 95119232770189)) (node (lf 679955) (lf 1116994970222805046) (lf 679955) (lf 679955)) (node (lf 8523817079) (lf 101165137092630) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731785) (lf 954857684640038923) (lf 972878684648833046) (lf 2214731785)) (node (lf 11585104751532957843482) (lf 136354743648356) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136354006204616) (lf 1116994970223165498) (lf 136354006204616) (lf 136354006204616)) (node (lf 3350935) (lf 134702523793446) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897410068490) (lf 1117009264881107028) (lf 891813892295540772) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 1144039658134208552) (lf 13356277955) (lf 13356277955)) (node (lf 15772459235) (lf 9150593983432754987092) (lf 15772459235) (lf 15772459235)) (node (lf 3391797) (lf 1103503968992739416) (lf 3391797) (lf 3391797))) (node (node (lf 29140078370853) (lf 1144016568389681176) (lf 1071975470918910040) (lf 29140078370853)) (node (lf 110514274869385) (lf 9372062976718496792620) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411962059) (lf 1130511267736879112) (lf 131407411962059) (lf 131407411962059)) (node (lf 3391845) (lf 8560036922513145774088) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760533807327459983364) (lf 1105974) (lf 8191102047635353419796) (lf 79791760533807327459983364)) (node (lf 1564847) (lf 16643981366) (lf 1564847) (lf 1564847)) (node (lf 102762974726248130400632900) (lf 981901273039798326) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693419988130267224) (lf 138001058578458) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12013707411) (lf 119852807651339) (lf 6125057707475405668378) (lf 12013707411)) (node (lf 12685107373) (lf 1144008871808172072) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967331868874) (lf 8634031095177303195712) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293453) (lf 1130512369530224682) (lf 3293453) (lf 3293453))) (node (node (lf 4228112407) (lf 136348502524006) (lf 828755801064947750) (lf 4228112407)) (node (lf 14295802051) (lf 864785690750533676) (lf 14295802051) (lf 14295802051)) (node (lf 107598678076773038304034852) (lf 8634103167064992415834) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3350935) (lf 6124985639985762959368) (lf 3350935) (lf 3350935))) (node (node (lf 56627600613411) (lf 116555078336536) (lf 1044942872669454404) (lf 56627600613411)) (node (lf 12175256455500754599946) (lf 981890277923356724) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 69826438291503) (lf 1103466580496564236) (lf 69826438291503) (lf 69826438291503)) (node (lf 3285391) (lf 7453367386077380771848) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 8781650052977196253192) (lf 1204359)) (node (lf 1333122667058085896) (lf 12885426216) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 5436465227) (lf 1026940568519524404) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 675621316220600340) (lf 811091) (lf 811091))) (node (node (lf 1206973497100812292) (lf 15704342539) (lf 8781541973183208931348) (lf 1206973497100812292)) (node (lf 12550824099) (lf 116561655005256) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557378146326) (lf 1117018059967332406) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 893021) (lf 1130512368859136032) (lf 893021) (lf 893021))) (node (node (lf 1677910035) (lf 139647037456438) (lf 7305658338692754096160) (lf 1677910035)) (node (lf 140200551866527) (lf 981886979388424232) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699612319) (lf 8634031099575349706824) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277083) (lf 138004280049768) (lf 3277083) (lf 3277083))) (node (node (lf 87046201075363972919787536) (lf 3489988632) (lf 8191327237512327004198) (lf 87046201075363972919787536)) (node (lf 927851487757353094) (lf 9371810775139363586092) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 108203214782563847118569510) (lf 1144039658134224996) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3342667) (lf 8559964864919107715080) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483134469) (lf 116557292929035) (lf 972854491232206860) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 119858310889516) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1071978770998051014) (lf 139646433280052) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1859763) (lf 134700107169812) (lf 1859763) (lf 1859763))) (node (node (lf 1695883) (lf 123154362794024) (lf 6125057705276382412822) (lf 1695883)) (node (lf 11437512784544503480342) (lf 125358956118106) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426865737) (lf 9371846811632964010042) (lf 66526426865737) (lf 66526426865737)) (node (lf 1148555360443678910) (lf 138001058660388) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 18143619751945) (lf 1026930675263766600) (lf 8560181050895361425440) (lf 18143619751945)) (node (lf 12953575585) (lf 1053958868151468072) (lf 12953575585) (lf 12953575585)) (node (lf 12986944727638820388896) (lf 9150639012831959007304) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3457321) (lf 1130534361507938372) (lf 3457321) (lf 3457321))) (node (node (lf 11208532131) (lf 125351036878872) (lf 1044942878038360132) (lf 11208532131)) (node (lf 57729796874309) (lf 8634058105779951190060) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016073) (lf 675614719150833672) (lf 16712016073) (lf 16712016073)) (node (lf 3359067) (lf 8560009900915381501960) (lf 3359067) (lf 3359067)))) (node (node (node (lf 188423) (lf 125353386082328) (lf 7969714097152671875092) (lf 188423)) (node (lf 12684992653) (lf 15704342580) (lf 12684992653) (lf 12684992653)) (node (lf 14295916739) (lf 981890277923356726) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 1130512368188047382) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715085) (lf 1026915282100977708) (lf 882787995705966614) (lf 10805715085)) (node (lf 105016045559963) (lf 17046683750) (lf 105016045559963) (lf 105016045559963)) (node (lf 52233044189211) (lf 9372062984415078187066) (lf 52233044189211) (lf 52233044189211)) (node (lf 3547567) (lf 1130512369261789222) (lf 3547567) (lf 3547567))) (node (node (lf 981871590588432522) (lf 1026940568519524363) (lf 1044936279626416164) (lf 981871590588432522)) (node (lf 13624729795) (lf 94561624293420) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 9150611997831264501844) (lf 15772442787) (lf 15772442787)) (node (lf 3522869) (lf 1130534363252768862) (lf 3522869) (lf 3522869))) (node (node (lf 55528894341157) (lf 1144019866924613656) (lf 7969885257028256448574) (lf 55528894341157)) (node (lf 128107668906181) (lf 123151745204276) (lf 128107668906181) (lf 128107668906181)) (node (lf 1126030764498763946) (lf 137997836746760) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3539301) (lf 909828288926007304) (lf 3539301) (lf 3539301)))) (node (node (node (lf 79174032212100) (lf 12886007872) (lf 882806691967041556) (lf 79174032212100)) (node (lf 16040452267) (lf 116560715481146) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400518164) (lf 1053958868151468086) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1121531563521933528) (lf 1130514567479771162) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013756563) (lf 9060532276) (lf 828753601236353050) (lf 12013756563)) (node (lf 35738356244535) (lf 123151745187880) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321755) (lf 8412697187890150195264) (lf 6510321755) (lf 6510321755)) (node (lf 3244303) (lf 1130525563669954602) (lf 3244303) (lf 3244303))) (node (node (lf 10805829783) (lf 327704) (lf 891813892429758502) (lf 10805829783)) (node (lf 15369576645) (lf 1008900880973873196) (lf 15369576645) (lf 15369576645)) (node (lf 1099005867797004484) (lf 1144034160576086106) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3522881) (lf 7305577260705321746440) (lf 3522881) (lf 3522881))) (node (node (lf 56628540203047) (lf 1008926169741606936) (lf 972886377069412422) (lf 56628540203047)) (node (lf 13893198019) (lf 954873077803057204) (lf 13893198019) (lf 13893198019)) (node (lf 16040943823) (lf 1130493675819008012) (lf 16040943823) (lf 16040943823)) (node (lf 3391859) (lf 8560172030501967134728) (lf 3391859) (lf 3391859)))))))
set_option maxRecDepth 524288 in
private def p38784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x169491b5301830a4c029d3c0950d2a1a5c9d353a9812a1a5434b80371c6e4e9e07a8162a74b0a7418382d4a747037c97e53a1905a20ac96b539f8c8e0a6416a8769105a202c339539d9cea173473f45258a4a370a9cdc35300214e66348869703160caa3cac0dd0f294e5e064860aa72b059c748816902d639d49808e52a6934d242fac0610e021cdc05785f5040d4e4e1149391815e4c8c3a2474390321d0a9c7c6950d263bec9418ef6a71b202439a4e2f9ca638bc6e6938b826a04a29c4c18b02614e1e394938590121b9a098c06702614e0e2e68ee0a7031094772537f905a1da29bec35908354dee34a869326f34a0c7a153778d2e1a440c0832aa6eb3b842cb8f408de3206c37853738d2a1a4c7398e7f0b2e4a0c73e52398c4a1a8491c87fca6e31bec3a180af029608aa370c6e10d654dbe32386e125ad4db67a1936b1ea14c3e312930f0fa94d369a68734a6d710e49ae536982d24d9e057809f268f1bec40c86ee8f2b024c02380aa8f27291452e81df15a51b1e01a86d500f2080c371800f0d8e1e341cd4733885610bc7a046d78f2a02bc36b87048dab1ccc39c86c70daa1b8c3c99346a6cb1bfc05746cf815e1bec37f86c70d9e1b8c3c89347a68e01e29b1c8090f214d8603080631dbd4d7e0d88240a6bb1a54348852aa6b7165c1cd535980560902980c09526014d5e9418f44800701d40018128a6ab4c1c73b5353809201fa9a5d34b015d4d464048710a69f1c449a6c8090dfd4d2e3809349a4de04a29a3c00707354d16046808f1ce94d0e2f78b6ca5fb024c97e534190321c3a99fc05f0072035c09c8075267b02bc97fd2ff0dc54cee140933980d2082299bc7f70e3d4cd634b869106760c8a97bc6970d224bda999c17102514cc640d871aa65f1a543498691250610447a38f3f1eaa0ea49948f5f265b10d4295532b90321e32994c42100c605d405786fb0d8e1e84993c50708894c9638d932390361bf2990c1810d2e1a4413b833f064d4c7e392819a8d9703c4365531da5fe1c9298dc0b505254c6634b869103020cf419346cb8df61bf436386cb0e4a1c6c0cd850702a14c5e06e807ea62b014405553138e261fdc39b5311825201d438788190dc51c26393881b0e114c3e41687fc83e71a5c349809703e5498604c9260a61b1b5439c530b905e1fb641087eca6131ce405786d50e054c0634b8695260107ce13e823c83d707ac00c81f2a60f1a5c34a8161812a0582982c3e124894c0e0dc8200a60303ec0b252ff90321bea97ec04f01554bee34a8693085a10a497ccf4725063d3a97bc32306763c8a97ac483022d4bce0df820aa5e3195c35892efa4624852976c06b06ae0e82975c01b005e07a2974c65f0d621b8641586e1103b207435052e781c601fa972c6970d2a02540b24325887214aa191c325018e0c8a971c6970d261a44142860b25c3032419347678ca60df424246df8dbe1d9a36cc2d50ed21dac37086d90eaa202c3b182a70ce6085415c52bfa57e1da296fc1c90396190a96ec1fd21911b7636e8814a5b7194c35352d98cb216ac90a52d78cae4b02956d2ad0ed14b56406875790421d5a36dc80f0db61df419752d38d8e1e8422352d18cca0e5c24d52cf819614a2966d26700614b2e3708778a593198c35952c7832a0cc2962c7790ec320b43b052c38b7e183a960c6890d651d663ac83310db61df295fc82d0ea94af615492698d4249a43ac46758c8e19d295dc12305754ae614b81fd0571200640086248f5b20443d652b78d2219ac35f52b580e612d47cd52b3872e01cc7ee52b18f521efe41687bea55f1efc956c82d10154aae0738292a553193c2df867ea54f1b6c3b282baa54b1ea43dac82d0f694a8e34b82ed05de0a7c11d52a190221d6294fc2910512033294ec02b005a158294dc1cf04fe08ea94cc66909624a5e091849ca52b0e1c20952938812104a948c539251f203c40887ce8aff19442bf528d8cc60c1415c528b8c96129c227847684ab070412a8238a4ab10e492a5289862e0bb2943c06501ca01fa942c0f702214a0e04c843306be103a940d28120220ecc8025281a4e640541db9002a4ff044401581ee85e31a5c17b82f0a4fb1a5c178527b816a02e429152798d2249de17c86a6a4eb02e406481a6a4e70f241d89008a4e301ac1ce526f8fee1c4a936c6490aee49ae35087d924d32044411526783860714321526580d610cc1ce526381321a4c6f39261886a103a92fc66b0a4149760bf81a4a4b7183c13c9259887a033292bd0a920a6124484d52558306148a929c41f08914946071924f80ca01fa040c0e300ca0f84040524d81e6044a0d7c0b3018206aa0d4c1af016a06a2342c4cf0d09492e3278684a493193c3358682a48f1a44349869719b9491603280e50105490e032924187c6020a292cddd09ca379a290c5250192148291fc6a1065e207c410877aa447208c36d8759103e1b644069222a47b13a491dc6a10f7e48e6416881ca46f191c3398571246b20343ebc8210fad48ce31d862d0d4d48c6405922f905a20aa916c6470cb612dc33a522b8202057a914c6470cba19d2913c45f08c200c2912c647244719d430b82a6a4431a3c14e82ff05a508460e3827b0421487e27f868d0a0e114c274521d895e12cc672521b895e12cc63652199a1a12b4675521783fa086a90ac6470ce1) (ReplayFast.packedGroup 6 0x3b349b3826d1c4a4f9c757813900061f2c39c930304024d7c77f400380ba1bac38a80029c4b3b349b3826d263a05f40b380c700ba035c0688dfd274e505c7128e91026a03ac98193130251509e21892faa7cf3b3498e869127ce143c58d534da69a08129f3cecd263a1a545895367a63a061c0be81670176017434a869727523a6406b813900ea1b8c40c870f26cd3b360a48629030e084c10b93e71d9a3b04a1a8f349d9b031c9f3817d0426085ca1d931d029218a40c4816701920174766808f037250943fb94270b9a50fca1e93cd1d9d509e0be94271d6350dc75854418d2a1a4434b8c8f06023132a1fc05d02fa084c10b943b029218a406380c902ce062498e8ecd284a1fdc0dc808f01761a5434985cd287a50cc7a5543d84da4c740be816700ba1a543498431015e1bfc4048735040e165ca1394399d424a0c74f54278e26509a766c6911d1650fc3488ecf1da21834769943d1d994f9e0be8213042e50ec98e832d27ce50e474594411d720a349d7544182fa0624348943fa7fe3bfc780860d1e063bf4a1ec5470d5a14d464c4e8b9d224ffc745543b81ae0364752543984da4c740a4862902fa06240b380c9018e0174a1287f70e261dcc18894271d5e3ac435694378c1a3acaa13c1670176017434a869702724d9a9f3d31d029218a40be8189030e059c06480c70176017434a86971d323b0406b813927fe3bcca1287f70e264d9e9f38128a63b0524314817d0312061c0b3805d26ce0acca138e991e66084c10b81f901ae04e47608f3527fe3bcc0479435065a183479b8f2d086214d4057931d033d50d69ff8ef30192031c05d86950d264f343068f370b9a3ca4a19d37d081d4d9e980942f1bea00d40c48e692852061c72d826d02fa393406b816700ba031ca169366a8632064377809ea85f4c040c48e692852061c72d826d02fa393406b816700ba031ca1680af0df6206437193a71c4200dc09f807504264c54727542d811e022c729942ba82e37d2a14c6950d2610a42168e612506397aa13c17d030e031c05d805d0d2a1a4c34b82b327523a6406b813900ea1b8c40c86fb284e099c77993fda7fa0902a13c18702fa3a6406b81891e66059c02e86950d26125c79392831e52024421480aea84b099c0dc808f0d221a4c3808737015e081c2f8860b25f63d7a6b4c6910d2e35a2991c011015e4c8c364542381e6507a3bac775061a0c4416886ad1d0a183474347758d221a4c3ba87cb0e0602bc21892fb284309e4305541da83a3a1a9ffc1c127fd04be033812ea83f019c0c6812ca83b0b44781541980ce03cca0c478790121e1aa0dc067283305fc096541584ca505c76a826b2829505e04986930d2e094c11e54158c1a3bb2a09d347015d50460288257281f07040f4540d9036502e37e80aea64b02bc992814ea8130d1c165540784f2183aa02c0972791500e9e58332a803038414953ff8d261a5c04b824f047d4ff60158162a51f4e1c0cc4eaba51e3aaa9fdc13927c94fe633782c6a7eb017406893f4a7ef19bc16553f5813a01dc9f9d3850de54fc60788128a7df13fc229850709d54fb62838d8c98cf01a463353eb811e089a9f4c73f102528563238a14a7931a4c34b93c8a7cf03a40b1476b90421daa9f2c05d01ae05ac0cc812926a21ca29f1c7f70e914f86032804925cd4f7e3c8839aa7bb0a340f453db8cfa0b2a9ecc7a70eee1be29ebc35707394f5602a8110a7a71f2c37b53d181b23a029e7ce71279b038412e8292a62b024c070825d26294f2e407877ca793071c13d8240a78f297c36cc99702162ada314c6910d2618a436c93c7060e2b8a9e3c69314e94f162968520a7871f2c36953c19cd21ab4736420984ea08229dfc67327731a844068821103d4d563ad873f8ff61cfa97fc0af25fe01da979c07f002e058a947d28f1c9a05146e0528f827a04ec6e24eab9cce3aac09c8de29e5f19f41634dad816a03049a94cab80ce03cc09746dd8dba1ec2633c27525e51da6947853a8c5318a436cc6930d2e2a1a314c629277e1b643b486930676319a3b4c6291cee061c9aa46299e0e1a4c36c8be51b5a4eec34986d90d2232ac9dc86290c721a1c14c82d50ed220b43aa880b054e0aa40e981dd193a16042d18a15195219f44e781371e5d285632b86728f8320843e046d98db2198c14e93b90d0e0b543b6876f10221e043b28837057207f434392c90d2a1a4c2878d7c8db30a749dc86870d221a4c50a8da90c8e197436c8c42942b0a7434986911886193434893b90d0e1a5c16a8769105a1d5450a8f071cee35a60c382770655285631486390d221a4c31d8c43142a0a9c15481d303ba040c0858da31ad2160433e8486a77f1a1c9df829d25960b529dfc6970d220cb41918e79012a4eec34a8693139e4efc799818902ca005c07a8e37026604d474c92511ba94efe34a869319161a442878caa901f204440753bd8e0602ba9ddce792602396a9dcc693145920d63dd87d310691eae41087aaa76f193409982a8a767193414c82a8a48f09047794d13865a1a4c34b8d132766491a9dac0610d261a5c981820126be39d2689c6910d264ed417f83071a254ed6348869319560c0463352cb865e4b2c3b453b3860a3152359c6610a161aca9d8c299054d4ebe04a86930d2e08fc11e802b018e4b92911d2230d414eb60be9306a757)) (q (ReplayFast.packedGroup 6 0x505410187390f961c0c05793d701a23ca470584e5282e340c2e68ef2a82b1a5434985971e4e4a0c79484e516514e9e06385f126ee4e9a0f9c28d03e54f9e3058eb2a74f4cd474a4cb78be21c540638cb727a64e9c73c93771cdd4f4e0c1818f1d314e9e0468cb7065a1b2c2f880c70d221a5c92393a70426085c191939382ce02d4063805d1dd63b0479a829327fe4f34306943504863bcc7058f3704ce03442189392a74f031c2f88cb7248e0cb436580c901761a543498697274e4f4c775808d02ce032406380c100ba1a5434886931e5a036421180af0df61bf437f881910362024371879b0e6a080c3058f370b2e3c9c9418f2909ca0fdc1a5800727cb0e7c1d38078a7af1a543499283092e3c9a3ffc8210ffe18929e9c2671de60904a0b802f081e105a9d3c6910d2e0c8a923cf3326ee3aba65bc32d0d9617c438a82b32882344c65b8d07248e4e045855391811a09b406380bb00ba1a4c34b82d11dfe090411e94170362090c70d820101a200d404e93d30e712c2e348869716360c045855381811a09b40b380b5018e017410982171d9e3d7414993ff279a18341218eff1c363d7c7a881b905a203442129391044d491e159826d030602349238e9f1d4a059c02e86950d2203641da8421015e1bec40c85210f4214b42255247830602340b3805d0d2a1a4434992831d4214841f9852d1d4a036405786fb0dfe206440487a10e221cd422293f100e63892683ce83030639ba65bc2b328821a44657830114f132be34886970a1e3162365c5f10e2a031c34a86931ce63a3c9bb81831db63ba4365870f09ca4e9c770470f8d2a1a4434b944105fe0c1466646cb8be23a3c0c18ee9018e4ddc76d87151ce6032405d86950d261a5c3658ed5048208f4017840f1dc2139414686e78d2a1a4434b8c5f1a0e0c1c65746cb8be23a3c0c18ee9018e4ddc76d87151ce61a54348869705a21b2c65b850f195d1b2e2f88e8f068e3b622f8c70f0be21b2c99a8ed88d97063c09c80d702ce4cd478e86cb1d7e1c4c37388090e52067c29a8f128d971c5473b808d0272035c0b3805d27fe3bc43658267015e108c214842d26f63c3a389c05d042600e403a45f18e1e04e438a87130be2491c73c45f182ce1c4c9c0870f0272035c1368003042e17c492393d69d73381c98a8eb8a7af1c5434980c701761a5c11e934502ce01743148e851cea06e43068e811d0e10942e680af26e61bfc9c682068be34e04389828d0be14e0638987150e1e04e4739924781e24f9275bc2d106191c4e0c9811d0e2a064475b8edb248e380c38a8e730272035c0b380c70e260b44a0b8ed4a48f1c54739808d0e1e04e406b8167018e02ec349869703321c4c39582d10fee3b5437a87379da208f2389c0f1011a1cdc0a7470f8d221a5c196870f06461c4c75bc2b31d6e3bac92380350072382c98a8ec0a48f1c5473c80f1011a064c08e81910272035c06480c10176017434a86910d2601dc37188190d8a00441a5840f0a423ca42a5834f06a63c9479383d307393c06394819a9dd7031c05d86930d2e06c40dc92469d6f3cb41d380c901820ed41e08f2727ae3c9239bc6950d221c6c40d8727278a066a389c32d0d2e1a44387832302723b6c17f830513ad1c3e196813901ae1c540b380b5018e01742f88e73011a4fc4387871310321fdc37786e30e021cdc0578f011d6e00e403a82191dd60a4ca0a8243262302747014f018e2a39cc046832d01ae02d406393150526380c768c2430e9300d404e47378192031c348869327024f9a2f8c13901ae1c540b380c901761a5434993110be218a439b8e7127fe39d41338003042e3a143068e8728664e7239bc13901ae1c540b380c9018e1a443498213000609bc3058e868be3017409c816727e21c4c3fb870f10321b8c377931101ae032406386910d261d242f8800300ea09bc01c860b279d17c606b80b5018e017410982170526090c39b85f104de4f3c3068f0127fe3b4239bc08d018e02ec349869703620014120809d1c0d17c6380808d02ce02bc39b80c9018e1a4434982070c164f3c2f885f515c54f3e78193ff1da51d2602e813902ce4fc438987f70e921cdc380808d01ae032405a80c70d221a4c0dc8267015e081c149860b048608a411394250be20b440c78f36a62304e406b8167016a031c02e9311011a4fc438987f70e021cdc3a493cf0426085ca0b8293279a090c75c8ed10372099c3068229015e081c2f88ed2a79f04e406b81670192031c34886930006099c137941728614c4609c80d70e2a059c06393110006099ca0b8e74a6231c540638213279d1c5606380bb0d2a1a4c34b81890e2a50bc9888ee8a863182c781542f818e030405d86950d2e058ca16c02b04154ff62e68f4aa6234c449fe8ed4a6231c540a486290192031c348869326223b842e693e78c163bb2988c71526221a5434993a7a506125c76f536784e23c0a9afc3af07354c7629a844aa6234c0438a8e51280a394c0a48629019202ec34a86930d2e4c0c73685cd1cc2103c0168162a60703240638ecd8d221a4c305471582fa06240c3930102ce031c02e87151c9a396c73480d704da50a4a16942f015e37d437d80352861389606380bb0d261a5c981820126be3a42001c05d00061f2c39c8201001600149884715a63a05f40c48167018e02ec02e86930d2e) (q (ReplayFast.packedGroup 6 0x62c0c8871502ce031c05d805d0d261a5c2f88eed1d0e3acc79b8f5f25f6023405786fb10321b8c3968c471e06090411e81b10382090c769821300721c4c186807903c605142d38f231eb63cbc7b04c478e2a3a1c046816700ba4bec05786fd10361c6c06480bb0d2a1a4c168815309ca3d3c941840f1e8e0d6479f83af26523d522f8c1130002062c0c887150d2a1a4c2f88ee91e663a0c6238eff05a232bc215842f196f4d5c7a54caf988e3bfc0dc87151d0602340b380c90176017434a8693015e1bf437f881b10121d143c8822b0b9a3d2c941840f1e8a0d2c1ac859726be3cf2623c7151d0602340b380c9018e030405d805d0d2a1a4c34b8241005e06c40e0840f1d9e3d2c109803908560c3405785970df63d1440c87748be310c4089871502ce032405d805d0d2a1a4c2f886291ce6311c9a28e75273a02bc2e69283081e1bfc9b98e7d06960d644048e7b0f224d7a623c71502ce032406380c10176017434986970482505c9ff802f036237e4738808b006a084c057830d0df6165c40c8e7d0eeb1b8c9f245f18862044c0b3805d011a02bc37f88090f2217c43ba86fb10321bbc000818b018e02ec3498697195e1ab462384e51df608f4a0b82430e92384a657c08d018e02ec34986971de608f4a0b82430e92382a623c6950d222b1a486c6ad09ca2b1a3c6c7491bfd1e0e34a86911de63bec35684e51afd1dd606480c70176017434a86930d2e0fc4207802f06960d641208ef51daa17d49c745f1822617c22fac59726bd17c605d80c90d2a1a4c000818b02fe10c40b3805d011a02bc37e881b0f361c043fb87730be2103c1a592830dfe20243c885f51d1e3a9474f83b526b517d60c8800102fe151c3498695031610c40b3805d011a02bc37e881b0f361c043fb87730be24a0c37d88190f421a4434b85f50d5a0b4466c8cd10a6a4dec365c5971dc917d67968f270a6a0ed422245f1811a10c40b382b51e5213942e3c5cd07f50ad634a86870d221a4c34b86ad05a233341898cdd09ca138c26f85cb0b8e3b846d782af856a0abc91c45118b9a3322089c00102fe50ea000c19100021c540b380c70176017434986971c923944734808d0a2250a40898e53048200bc0e08e4f04264c0c736826f0be20c34068942a8be303240608597074a397a188c6910c150c3698482028227000406480c70d221a4c18680011ca2099c0c88e6928521c54724808d02ce031c02e86950d221a4c0898e6109ca17346c186ad1cb64ddc72680d7015e1bf440d879b07f5044e28887151c92023406480bb00ba1a543499283081e397c016801b06960d642cb8e5d00760ebc1cd878d0f1e206440d87830d920dbc008846901da044c710419180021c5434886930d2e063c0c68e5b1c9239440c88213042e393c73593ff1ca60b443068e6d062207f462c85ef18a90c46000818d1ca2064438a8e49031e396c1098e4f27fe394c16886910d2e0fcc1888cd887e71a4c34b8cd4862306340008e510322085c735860d1cda1c54724818f1cb6084c72793ff1ca6023413681831c9a035c0b380c90176017434a86930b9a17cc73080af2506103c37f8e651cbe0d2c40483b527bd0646000818d1ca2063c72d81831c9a032406386910d260644689870f061a144438a8e49011a09b406b816700ba0c4439c87cb0e0602bc1f98425085e4dec730431184da1a4434b820105fe0c1459241918002063472885110e2a3924046818f1cb609b40c18e4d01ae059c06480c700ba1a5434886930622080c3058e6d0b2e397c9418e61085602bc37d86fd1032206c37787450322394c16885cd0455144606380bb0d261a5c0d881b90482394a188c18d0002060c72680d70e2a39240468e51031e396c136816700ba1ce43e58703015e1cd440487710e8e1bdc06480c70d221a4c0c88e5303720b44187822b0be60c363058e6c83231c540c68e49011a060c72680d7018e02ec3498697047a505c12187491be900060b380c700ba17c43658cb7248e09b415985f500020c340688191030638946fe8735282e202474887711d6d064615982fd023a1c540c88775056609b406380bb00ba1a4c34b8caf05a20c4410081b10366090475c431182ce1a5439a88090ee20c44285850f0dce0684642430d856617d4000808d04da0bf408e871502ce017418681910eea3afc0d982010e721cd43e588090e061dc4057851106210c360b382b304da17d4000808d00ba060c71287390e6a1f2c40487030dd61dc4057830d05a23a2c48680391d4a01e41e68eb0921b1a54349842b085e50e23bac2fd0e2a1a5c0c88f1d068e4e44623400184da1c540b380c70176341c9da87390e6a1f2c40487030dd61dc418886ad1d0e1c540b3805d0c1a3a0474280d908460f34057800100f117d6159826d0e2a059c064805d0426085c2fa8e6f1a0e39dc738834727fe4f4448687751ce917d610982b304da059c06480c70d221a4c34b808d270250ec74581b905a2316418687730fee17d49f3538184260acc0c18ebf27020d1c78e4ebf995e0b4475f834714cd3afe77893ff1d7d32be34a8697195e3132923c6cb0be21c5406393d3248e4e9c74c8e79011a4f5c10982171e0e0d1c9c953d7a74e17c474c86cb018e4f4c9238cb71e0e0d1c9eb93031e6d4f5e38a8e79011a3bac0b380c700ba1a54349826f0862) (ReplayFast.packedGroup 6 0x1c9400084e31e4e067499085351d3d4bde00086910d2e1c0e97b8eda89c71c0c3e587f904d6138a997c0010d221a5c79bc32b1e59067634886971e4e0c9c990832d033a3a7a6ffc01d0d261a54113928309be05d404686910d2e0b44134932f0d5a33646ff80d91e6d37fe356942700ba02bc37d870110321fdc3d087731bfe0c4a9b3c359264f038420d4dff8d5a1a4434b86930d2a4a0c66c94271bfe165c9938ee49bff1a4434b8dff1dbd4cbe99780d91ea94cbe7768269284e017405786fb0e0220643fb87a10ee61a4c34a92831e8e509c9948f551b5f0ed46d753298d221a5c66c83131bff07f45924daf8a12111226fc0010d221a5c26f8daf280a3bcc140832a9b5f37fc1398dff003a137c769822700021a4434b89271b5e064413792f7864e0cec76c4daf8d2a1a4c04c86970482070411e82432506509c0ba808d00ba02bc37d88190dde36ba79bcee50b2e3d0a769d2f71e6d37fe00e8f031daa09bc6ff4e1d8d2e0caa26fc4df04e6137c1328dff9dea4d9c77e44df803a249c26f94051dea501477e83b5284e02340ba805d1cba3ce2493c0d101b23bf4a0b8e1689bf007417e81910d261a5411392830132509c0ba808d00ba1a5c05786fb10321bbc26f8927047a090412181c11b5f505c3a48e171c0638446ff83b50b2e084c36749278d5a0074a13808d02ea0bf40c8805d015e1c0c3e587f91dea3b54271c5970bf5137e04c808d00021a4c34b8f03047a090412181c11da64cbc01c80a11c390ad605787030f961fe42fd4227803a1394a138175011a01747a480d9044e099405787010fee1dcc1398efb056a09dc79442b584ea139415a8f4e844f13947a480d9003a3d3c26f84e3284e05d4046800100ba1a4434b93290eea3bec13580af0dfa1c0440d87f70e8a1dcc1138069055e3d3c348869705a21ab449380cd01ce172e7a486910d2e151c750853519a1089e00086910d2e089c157d3911e51089e77081b904d636bc0ba808d0d0e0b44356822704560c4c2f385cb055d1dd602e86930d2e025c9e482411dc2008401781b1038209bc76480af042600e437d830d10321dd49ba532989ca3d2406c801d1e9e509c0ba808d000201743488697018a10fc1c893291df609ac05787010fee1dcc9bb8f2f27230c9c19d8f0ea6ef13947a7820f056b05d413582b4a653031405f801d09ca3d3ca138175011a000402e86910d261a5c9e482411dc200ac0d881c104de3b2405782130dfe202439a820102560cac79f82b31e51007600e84371d9b09e4766401d84f2007476652d3883e01741a992d2a6130174969c3b50735007600e8f4b1ea24b4c799869700021a44193801d25f70cec78e52d3803a10ec7a283b5017e107c06c808d00ba05cc7678eff04d23ce605792d30df53b3e02e86930d2e4f241208ee9038209b49848ece803b09e400e4e4da5f602ba0a6c175011a017406c842326ce02bc79c86fb07824b4a00ec6910d26182c00e84e5087610dc7a09391092e3cfa00ec6910d264d7c0a6826909ca05d400e808d00ba1a443498f4901b2108c05786fd10361d1430580bf018a4ca20a6c4e502ea023434a8693029a393404c84370046103a9afc4370c154d6e21180d9264f0ed4993532981724d6c9948226a6b706c40dc820b1dc14ca612184170156014c2094e4d89ca05d4046814d27024d6c9c7414d9e92108c9ab9376803b052c0a6801d1c9a0a149c98f329c9b0004348869727260cac7994311a826027200ec01d011a0c4413282851e5a4ca479743118d260c4400e84e500021a4434b8f29050a0caa00ec4e50d2a1a4c34b82d126be008400e8023018603141208e4ca7270234349869705a23bfc04b93c904fe4e041208ee91e9606c40e0826d1d9e00e47a8805d0d221a4c06c841f015e1bf4305881b08761b249cd8f44862310dc18853919e520a149cc535f89ca0b449af8ef504fe4ddc9c0c697012e1a4c13f8241005e1a5421b840ea6ef1a443498f410876182a9afc2d102964d6e9ad842d09ca023400086950d264d5c04c8437081e0d6420d935f01be4d9c066827f1df94d5e02e86930d2e3bec7a48097279209fc06c9356a6b710b4272808d00021a54349869726b6026421b840f005e0d6420d935f26ce3bf413f8240a6cf0234994c0d9076a4ca29afc26501c203329adc05d0d261a5c7508efb1e92035c04b93c904fe4d5e12083b51dc207041368ec9261302bc109803925f71bfc9c28078a5f33d7c24b8e6ca48f4cd47784f5b87ee4e3a7a9c6ad27f91c1638280ae9e7f39a42728e60873b0e9c1ce4df587ea37d279ec6950d264be2797c6950d263c9c799928309ca3ca277ad38f09ca3bfa75fd3450d2a1a4434b8ebf199a055c07893c09d7f0b4475cce531d6f125c77f4eb18906136a000c001018e03041074e91865a0a4a745c4971cc13a16314939d1d0d0ff62e683fc9cdf0bfc0cc490d8d2a1a444864e5d84d24d9a726c40f1df538969e98f3303023aba710d3c50895384e9c287a49beb17341fc43f584d20b44006800f02ae0fd411546cf80ba1b3a683d2831e951cce3998f47084e3d3a657cf33031a396a623c6fb015d000606480c70d221a4c30580008e5b18347a947158c1a3a122f8c2d11985044e3068f34800300040c581130323064413782711db50646776826d1e6d044e089800102fe)))) (q (q (ReplayFast.packedGroup 6 0x10dc7948353061a4b4c2c88112861b1e3c40d879b07ed083e7058b251de505361da8421011a01740b9814d032202bc37e881b0e360c34062801d0002083a186c08d02e6017405786fd10361c6c06580bf003a052434986971d7e4be476793ff0482125c72781b1061a3942381c00d02a1053621b81730842023402e814d015e09a41368ed50ce32c9420b414d886e0314210801d00021bf437f881b10121c6c3c8814d2612183410785958b2a164477484971ca116567ae84971cd5083e0968173011a03a40a8414d82e60074046800d06a6055c1689356803b05346d7801d0d2a1a44000820f0a55138e34a8693055f0264207420f80021a440658697029a007421c84e300021a440658697029a3cdc0a6801d086a083c79493351e1d083e38182af029a007421e8ed3041e09ac1da841d01960314282808d00ba1a4434986970b9a337465e8cd50b1a165430785bb0b7e334c1058cdb0c9206c496b93711056206441687a11016112c25786708e071074046814d003a10f4769820f04d601740a580af0df620643d086ca855f053400e820f086a032c00086910d2e1e34157801d087a053476980cb00021a4434986970b9a33542cb87028f1b053400e843d1da6083c1358435083a032c046800100ba1a4434b814b015e1bfc404879125ee165c96982ae841f05341079405248e3bca107c14d003a10f47698435083a032c05f808d000201743c68dff041e2c947798ed5264209bc49393950dad083e0a68e0b041e4c840b48dfc9bff026c20b478d8d221a4c34b8efb1e5208f41468326841f053400e843d1da610747038e0304de1e320a6c01d0002053406c820f1bfd3a961598e178b9a31526ffc50526d932ee21c8f42841f00740a680d701a2036470b80931e760b44067800100da1a5434886970722083c29392fb1d9a37fc7aa8ea51dca10442a085971e1a0fa465d52fb80d209d4066420f803a10d41074dff9d9a3d247aa85cd1bfd3cee70b8b251df9083e0a680d901a2007406280cb0ee63d2470b8b251dfa0b442e6820f1bfd37d638d87450f3637d26ffc6930d2e37fc7724f0d87720ebc79d414d8d2a00743488001265a0532710c3c10889053600e80010d2a1a440a6841d0a5505360a6826902e60074046800100ba1a5434880af0dfa206c38d87450f36388497d8df51e194bee710801d00021a543488f258a563a7e21c843d1e8d388600e80010d2a1a442958e210196089a710ce2107220534134808d02e6017405786ff10121e4437e881b0f361d1438d82d11bea4dd47a49309001a053a6fac173011a37d2710c14d04d202340b9805d015e1bec40c87a1003a1b2c00086950d2214ac3b9c43d1ea91b2e34a86911c41053600e814d0d2a1a44000932c829b0074000814d0ee61b2c1388173003a0234000805d0d2a1a4405786fb10321e8479294051d3e501434a869125f54c46000935ca5f73bf4710c3b51c413c96365827102e600743c68ed09e1b0c947a0478d812e023402e80af003a0004349869704e64ffc592823d0482090c0d8878d26d61bec40c86ef011a1d24708478d811a017405786fb10321bbc3c6803926220c3602e859704260c323c6c6fb10321bbc046878c9da309c4046817300ba02bc37f88090f22000434a86911df63b544938e9f864a3bda493c59725a63bf2365c01d029a00043658773a6d61cca365cf03012e4f2417e819102e6023402e80af04031bfc40487351e06025c9e48eed05fa0644000805d0d261a5c9e78273042606cc1208201004200ac159812b825639b2001c2b3000517d613f860a829b1a543488001087a14aa00ec01d029a17d436589270ee63cca493ce9f011a05cc349869525063b447af8f45085e09ac02e80af0df620643d084471ea11b2e00e814d1ebe1a4c34a85f525063d14217808d1dfe249c3658f3302e63c32493c14d1dfe09cc4934ed18d261a549418ed11e893c36349869525063d1404c82731d9e3b461da8f508beb05342fa8e9f81b23d4270dcee91ebe1a4c34b8f451bff165c66a4b2584e6505a2fac14d1e9617d4799814d0ee70004348869704ee4bec19346cb80021a4434b827d065517d600e814d1ebe10ac046805d02e609c405786fd10361c6c3a2879b0bea50146fa8efe8beb00740a68f5f085602340b9805d04e202bc37e881b0e8a3ba42fa8eff0b9a0b440dc822a8beb053400e8f5f085602340b9805d04e202bc04b86fb10321bbc0a6808d0d261a5c1399417047a3b4470d414d84ca053226fc05d062702bc37d88190f420ed4223426584ea089e034820e833b02bc37d88190f424d6a0a6c4df044e00740ce814d04ca036413b8f2c84cb007411384df033a053404c86950d26032c207835906960994a138175011a017405786ff10121e4413b801d1da601747978edb0bea3c920a6c0990d2a1a4c065840f06b20994941942702ea023402e86910d2e0b440a680af01b24dec7aa86ad0d9633620a6c26502ea1a4434b87010fee1dcc6ff86ad062633640a68b2503fa3b926ffc7010fee1dcc776850f265106766ff819d1b5f035c06c8f2d26423a920cec01d284e02340ba84df1bfe3b4c135805d015e1bec40c87a10d261a541139283265e36bc046817504d60174057819d25ed36be34986952506000434886971b5e138e793832706763c320cec6fb1032) (q (ReplayFast.packedGroup 6 0x742ca84df0ee9165600e843d0dae10ec20e80c5017e32dc13c800100ba1a5434b87371cfa023c134930102ca02bc72f80e901ea1bfc71c8809026a1c44094892705663b7a26fc01d087a10dc4158595018a02fc13c80010d2a1a5c26f8715a85a059226fc595280a007421e86d7083a32dc73a826909bd165600e843d086e20ac00e843d0dae107405f827900021a5434986970e2a4c040b2802b048216541348dfd84da3b522caccb7022618342ca4715803a10f436b841d196e39cc13681130b221c526bed3071cf1341e049841699771b5c79c4cb7803a000406c93071d01249e00e80010d2a1a5c73e890d82ca00ac104482b9cfe3d2c9808e8a8f374cac371471b803a000434a86930d2e39e477980950e351dd674085110e8b4c0424b8e648e6f007400086950d261a5c73e871b1ded1cb600e80010d2a1a4c34b8e7f1df61c6e9ac81648daf05dc0bd8e6926023a0a26fc09109bd0c3677d93ff1d91044e02e80910dae4b4a00ec01d0226035c186470f9db63b4c34a86931e4e165c6be40718f021dfc199401d82260364068801d0d2a1a5c7968f3b05a22c7c089801d0d2a1a5c03889d48dcf1c3c3734703a7063bb237dc2d105663132365c6ad0b2e35fa2e3ccbb0b8e3bf43658f2d07fa1b3e34a86910d2e0b443568ccc8d973d542e3c43b1e85144621e8f5087fb1a5434986971e8a3bfc7af928305a214447a543fb8126026420b43f58d2a1a4434b8ccd0a16330a1cec17302ea3cca189c3470359044e1328112861b000434882770d2e0c9c19d93211d2908069a680ae8227044c095c0010d2209dc70e411382263cb400e80010d2a1a44095841d0a56107434a86930402509c7af842f0856341c7054201883a3b32095c12b02264c4400e86950d221a4c34b80bf019610d43b98cbb1dca3d242cb8d7d198e35fc2e683011da234040a9c28d047904ae0898ee502e6023402e811302563b340c880af003a1a5434886930d2e054c1c8928304020c341688cc91ea63332186c6930d2a4a0c1c88173011a3d44486938f04e61dd2100c173011a017405786fd10361e6c3a2871b003a08041868f3c82a7007400086950d221a5c70581530b2e25846638d7f05a21ab47038efe82a71bf440d871b02e60074046820105a2054a095c17302260074046805d0d2a1a443498697017e032c0958191015e1bec40c86ef1ea23d543568ccd05a23bf439b8f3a861b0fd41fb412b82e6044c046805d086e10ec7a48ee51e860d4c13680af0dfe20243c8812b07360eec396412b8b221cb2089c11302561074988412b82563b6c08980010d2a1a44295801d011a10e421e84351e4e3b4c794859706a60c34969415790361e6a095c12b083a1084212841f1d9a3cf2095c11300021a54348812b0a55053604b8273019904ae0b98113011a017421c843d032202bc37d88190f4204ac3658ede825702340b9805d015e1bf440d879b0df6206437784350872032c05f801d0d261a5c09583b51d3e3d041fd83f70b9a001c415412b811a05cc02e80af0dfa206c3cd87450e361bec40c86e3087a10e421a80c5003a04ac7a0831307ed04ae046817300ba02bc37e881b0e36007400086950d2e05341688157198e03a4078859702550536046817300ba02bc37f88090f220804768859727fe1b3c96982131d91044e00e808d00ba1a5434981130b8e0ff40a68f331db63c9c0ba806b25063ca43818191015e1bec37e881910361b8c3cd83f706960e746fe4703800209e430689271e6a3bcc1e682671c050ff634a86930846107c65b414d8b8e044c00e80011d9a0644705808d02e6017405786930d2a4a0c37e881b0f36007404686910d2e1c0c72882d1199a05341fe8e10829b00040a68e4f1e45394603586fd10361e6c00e808d0002381c7ad47038dfa206c38d8173003a02343814e4f81ce36ba705c6950d221a5c7a28f470d5a33344b182d11dee381e13989269c07017479c49278d261a5c04b823d0f1b0a3c06645c782260074046805d0d2a1a4c05f80cb083a249c7998f2702ea4a0c21d8f2903223b4c05786fb0dfa206440d86ef0f360fdc003878d0b8e3bca3c6c6930d2e2c9411e878d1c1537f6349869525060174003807904263b0465ed315082d249e20e8113003a023402e86950d221a4c34b8173124e064405786fd10361e6c65e92831bfa380c70382d107fa3334708c6ad1e95381e1fb8671271d380e089805d003a249c20e808d02e606440578cbd1c060e9c062834b074137f637e881b0e8a1c6c0b9808d1e7a08041fa8dfc9c071bec40c87a1083a111a6fec6fd10361e6c20e801d011a0fdc79e4daf868e069265ec01d0d2a1a4434b8f451dbe3d1c3568ccd05a23bdc9ff8ec704262d2a493c173083a032c05f808d0d261a5c21b843b1e823b7c13680af0df61bf440c881b0dde1c6c3a2879b07ee001c1fa882b9dee2c9411e8e110f1b090c050431382e6023402e800707ea01e477b821327fe3b1a089c01d011a017434a869108420ed40898ecd03220c4c7998edb1da605d43c6431382263b340c88421011a01740b983128f1f3b545928e028be31ab46bf414d8a8e007434a86971ebe3acc10085350be1044e1da8421003a023402e86950d2205347998edb02ea044c76981910f1b165c0578d7f0df620643d0850b0895044e210801d011a) (ReplayFast.packedGroup 6 0x434a86911b9637bc6ed85250d96379a00ec67100390676010801900fd052e0008dcb1bbe371c6d9826d007e0354188401d8d261a5c00e819d1d0a05cc1ce8f291db63bcc769936b0b9a3c9c3878597029633520cec19d1cf2028436b419d81420e7200ed34500021a54348813107ea3a14288819d003a37547948ed30b9a3c1c1fe843f0a560e4434a86931e5e2b0a21fc439087d0ff60728dae803b1a54348869705a200747708e611e9e0acc62c86ad064a3d2a00ec2d107221a5434986970b8e0ff42e48cc9003a17341598eec8b930e442e386950d2214ac2e443fd872210e421f85c907fa1b9c36783471e4517262728f3f05663ba22e3c2d10d2a1a443498697189a315427285cd1e4a3d7a0cec51107ea1a4c2e383f50a223a14098869705a206747708e611e9e4dd41598c52833b14441fa8e85026206749a285950b924d722f8ca65060a29ea2e4c2d10b921bec2f886930d2e0fcc77685cd1a263b641a38cb48df70b442e4873326c217c41f98eed0d573b943888e8e87e70acc72f8e6d003a165c1f945f181720314349869718aa314c2e68eed1e8e164420b84131ec2011c92045c980021a4c34b8dcb1b823a946f7459585a2172c39684e50e063d7a288c3f51d0a04c434a86911de63bec76a8e531e060acc2708391064a1a543488eff1dea1ab464744e19e0636ac34a86870d221a4c34b8ef70b2a314c6448ca719460b3e16784e709c21aac2e485c524710fd6098800104f20fd46e1806501ca144421d85f08a2339240508e7d092e3a0a1fac1310e1a0fd4035843b26d609e437d80e50e290fd60ce934501421bec1fa8f271e66125c72d43f581423b3416883f50e5a3cfc288871a8e5b1a5434b86e7189a0d1c4ea81231cb1144679f84e51e8a12447ac84170826011c04043f5a6c2151c1fa8f3f0a221c6e7a084971e950fd634a8697189a0fd477482b31cd1144620e84e51e7e3abc28880f101b64c9237dc0010d2a1a5c6e58dc11baa149437d470d84f200046e6806501ca1c3421d87159a0e0332386ce5301423adc77b45c78b8e3ca22e5c2d10d221a4c34b85cb0b9a33743568e1a8b973d7c27285470e1a3d522e3cedb1e4e3b4c2cb85cd15b510fe21f83910b8e3ca47a58f4f05a21ab42e545c78a8e10740ce85c71e663ba47af8eaf1ea20184388c0db281a37d22e3c6950d2613942e3870d1d323b4c29a85cd1ae11c3634a869705a21b3c66185351d651c0e2e68e1a8d8f04b400b92e68be30fec06644df9e92036c750440f8002371406d8dde86973c0c77b85950f05021e0268086833b067413482671db506766fe8ef28257139478e41138fee1c32050c43d1d9900060958000803b1c0c7364001803a18a4000805d0d2a1a4c34b84df014239e49dd8ed3012a05949d4802d01ea38dc09a8113011e09ac2e68f292506103c793841d086a32dc7968f33076a05e497f411381421c6c1398ef28143137c00086950d2602840899405260e067404c840f26ce4bea089c0a1003a000434a86930d2e044c1a580992506103c73e802d02c90d2e08984df01420004983801d000239f40ce806b1c0d044e05080010d2a1a4429584df0322028400e800100ba1a5434886930dae044c1f88099081e00b41a5835925ca39ec7438e8326e60ebc21786ad073625ec3c888090dfe32dc05741138002044c98385f08227137c00e86d70322000498380d907221ccc00e8e871ce639fc2cb8112833b007474240a18142067406285f10d2a1a5c05f8001121917c600e8e80833b007405086c70dae032c05f84df00021a54349869703220674740930102ca00ac07480f504824de465b85f08d8f032c05f801d0c52000434a86930d2e1dcc21a8e811e9205942e6802b04823bf20cec0a1003a3a043a28f508143032c06280bf09be007400086950d2e067438886d70d8e501472e871501411b1e00e819d0e221b5c26f81910d8d1c4606580bf003a18a40008e9f26d610d439b85cd1e811b1e06c841d019602fc000805d0d2a1a4c34b80a12602059401580e901ea09042f883f125064e3c76f8e5f1c72023c1598135269517c620e801d0c5201742f8808f015e1bfc40487110d8e17347708e610eea38ea363c05d1cda391c3ba8eec8be3107406580bf00ba01b43968ed51ca6024415980af269e38ba050c0d9083a032c05f801d0c52017434a86930d2e39f47439283273a39fc9ff8b25047a02447388df9048602bc01c93470141067606580c5017e137c00086950d2e06740b2802b04161a5c0658693017e1a5400081650056090407a80e92602007431486c7086a17c40bb8e6d1cc21c0e2e68e528be3397406c841d003a18a402e85f10b2a023c05786ff10121c44381805d0b2e39b4723877585664e2a2f8c0d9083a032c05f805d0d22044c7a78ee10e5a398471d81b9011e17c2363d3010d2e032c34980bf0d2a00040b2802b048239741da80d9083a007402e86d71d72023c79c45f1856604d49a48ca68b2b3c0c2cb8ed4833b0ed406c841d003a18a402e8e8704e20674a029345273a10d465d419d803a3a1c13883b501b2107431486950d2239cc2cb8595273a10d4741819d0be1165600e805d27fe2c947388df904261b1a0cec01d1d0e39cc2cb827101b2107402e86910dae3a0c356897b0339137e00e80011afa1a4c34882790c16))) (q (ReplayFast.packedGroup 6 0x137e34884de8fe3019c9a947e5902220023ecc8110fc91ee640887b88ecb20443b247d390221f623d0c8210f411d36410874c8d9b2024366472f90121cba385c8090e151e6640c8c468d8b2064362478190321e623bfc7810efd1dbe3c0876e8ebf1e043af47538f021d4a3a0c7810e811c5e3c087168fa31f4c3e847c78fa61f1a3ddc7d30f751ec63e987b08fd71fec3f847e78ff61f9a3cbc7fb0f2d1f6e3fd87da8da720b436947e1905a1faa3d3c82d0fc11dde3bb87a68f171ddc3c547cb8f961fe2398c7cb0e611cae3fb872a8d93206c364478590361e12350c8290d411fd641386a08f43207c350479f904a1a823c8c8230d41189640386248f1f2014312478390061892369c7fd0c4917ae3fa85ea80231b4c00846d18da20042366c6cd00211b2636480108d8b1b1400846c781ae0174363477581e2017c99946ab82d21aaa3b9c64d27611d4634693ee8d671a243594745812e4a6a39cc0552509095604b82548b0319442c045df8d26177a106c0690419090604b82408473025c11c423b812e08ea11ec097047908fe04b823e8d871a4436146bf8d221afa176c69705d91af634886bc8d831a44360467f8c9e19fa243c653090d13e634a84f88bc71a4c2f144fb8d2a13ea27ec69509f913de34a84f6810b019404240ab812602aa096c0670259161e32885868b0719442c145858ca21612245c6530915121632984848913194c24445e18d2617822eec6930bb9020e03280828d03193c34046838c9e1a0a179c69705e50bbe34b82ee85d71a5c1754737812a48aa0afc09502bd057604a815c82c702540b143a180d60e821d1c06b074504ae1f8812a8daf05cc36b473586be4992399c04b248902060268080842301a4108472d800237ba38fc0011bcd1c6e0008de28e3300046ef471580023772388c0011bb51c3e0008dd68e1b00046e547038002371a380c0011b891bfe0008dc08dfb00046dd46fb800236ca373c0011b851b3e0008dd48d9700046f646c7a51e01d2355c08d01da053a338c55d006118a63fd87508be705fc09845cb80ce05fc36345c9830606922e3c17300c20acc9f845958f421122292c04f022114460c18541034d0e9603583a489c349d429444df8bfa1b0a0f9d3e30e3d04ae00e8d69003a1a4434b832303e6137c314801d04ee4cd434a86931586007434886970656063c09544df803a4cd473b801d09be4cd4348869706461a54778828d1502089451f44df803a09dc34886970656063c99a812a84171ddc3cf42098dde059640c8718815f00449e1873880ff03ac0998128803b00740578069041200ac97281490c52059400c80b500fd05960579405003a00046ee8dcd02ca17346f7416584ea01a404a86950d221a4c34b860b041603240158164815f00749d680ae87fb00046e840af803a02bc00083fd1ba910fe29b8444815f00741fe80ae881f077491b43fd81ca019404a86950d2e4bca057c1490c524c0404a80011b9637746e28dc100c209b4048816d056602bc6f7842b0b9a37349d793ff164a090c6e38db301a600fc18840af8122018400086930d2e09e46ef840f083e02bc37f88090e6a0ff410381b1037209046e643fd84f2000434886930c16183421d8ded0b22376a1fac1830a850fce0bf80cc873f02d405c852a803b099400e439d80ca012c041434b81be0692186c0c7272d083e38080ae82a7011c03293168297012c928401d8d261a5c00e80bb018e059c0a58e791cfe39cc048806104da4c0c7428e8727fe2c9411e842b1ce237e4121803f06220354740414b803a052c0a980011baa0324060841306ae0f5c1cf419d80964a1a0a5c153003a031c05d80010d261a5c107819102963774770830d1cc20acc1a58efb04820fd40ce8f4c86973b840308f4f011a059c34886930d2e0b440dc8c5918aa1ab42f985ef1e96081c0c187390f96137c9de42cf81a64da20a5c697003a031c34980bb059e090411e8243164a4ffc1078153011a059c0a542cf861a083c3498697059e0b441a586971dda39b41598a64859f1a5434386910d261a5c7818dab1daa394c1598a6d14ca29d41678a7882970ff40a5434b8b9a2a1a186c01d031a05fc10781530696032405a80c106190d2e2a380010d2a1a446f785251bce377c6e286ad0a6a35d2186c07f00360e92107d3030039067634986971df60c3411e8215051a2c2c5864153811a00740b380c926c23b34399819102a63ca476d8ed31e4e3bac1a9819d1cb603c41a585cd1de6083c9ff8ec1007e0044364881b0dfa02bc24b80d31c490d2e76d80c91d9a3b4c79385970d262b6a0cecedb01923b347698f270b2e1a5408e8caf09ca2b020a9c01d01923b3406380bb0d221a4c34b819d1dc23d3c9ba834b1cc20acc6298ca705a20c0477d815318c90d2e7a4869102fe063475085471e9614d43568d92833b00740648ecd03221ccc9b0808d02ce06741a58183082e026c592839d087e0fcc355878e87e70acc1f982d11ca510fe349869709c20b4470b439d80021a5c6f78eed1cda3d1ca0e82b318a616441cb8f6118920f8c209434b833a00740648ecd0b2a19c41a5419d803a032476680c701761a4c34b817f031a0e742e5819d06970d2c77f43fd8c1e0fd6072802100320f74041419d833a09020a5c0011bde10ac6e5806102950676072819c873b) (q (ReplayFast.packedGroup 6 0x4ca604c80950a2a13ea992c4bd263f114423c53098132025498452bb8cd24aea98ec44f095611e298bc47926270aa4988c75f0f654c2622e84fca60f005401381e89cbf397c13153038f3e1f6c2b7530184c64bfe00a802703dd3afe75f85d0a5f7026404b8deca3f31a3c8fc52f78cba4bda953d2a710614be697982baa5cf1d7c97352f7857619d4979c6df102d4bc601a807727e61d22770cee10f213cd679a8476a5d3191c90a880d0fae1e8430c8570a5cf205c33952e58c26187c24d52d38d12179c2f792e8a3f3179c112881d26fe0b4a89bc1cd039e190a362c06103661b126d6c3571b5944d689a85310a6e44da89ad1f90a6a44d2964c18705ce0572962c65f0d614b06073818101994aa6073818301994a6e8dd83c123994a2684183c120fd4a1e21d83a2a50b09cc1279281838208e293fd127235249ce0c08277067e0c82936c5a724d949969d0880aa4c748d433952598aa215d2923cf5f019a025493e42bf85821a0a15bc2b70c2e0afa870c3cb07824382921c055022d49060b880f1029d48ae13b8320a43b09dc14952199c26111a7b0c7d10fe933760228cdc9ebf025c13e80cc9ebb1b243724f5b8afa07ba7acc42f0b1a0e6a7aac18501f604b27a9c18705ce09f419047cf8a0614e43e687cf0f56203c23f8479075a185490a4f51a5421df27a7c307245248c49604f4d83fa45ea7a5c54f0ae13d2622784a508f11e9e3d387d49e8f1eb44184f458b66485208dc0f502b9045608d801702293d0e31e857e9e8311743b34f3f88ba121212ac27f04a93cf63e987ee9e770aac79cc6210ae93cde33f86330b013cd63d887f49e671424797c4ff0a753cb622e84869e5317947474f258f561f5c2b7861f08ed3c8e22e848885af0c0416b4f1d8d261a9a787c5bb0afd3c3622e8f07870e1222781c4c30ce93bfe3cf87eb0ba51d2e3f0874a9dfb0e1c2c24efb8eda4a849d94ef784620bc277ac5570bb93bce20484f69de30e0c2bf4eed8ab600c2775c5ed0c1d3ba628484ec9dcb205433a4ee18f5a11e276fc5e70ba53b6e32b86749dab203433a4ed38ab615640184ed188ba13da3c6c2870f193b3e17b86a69cef140473b4ecd8c0a0332764d3cb06613b1e3a9824a9d830b7c3534ebf8fd61e7a75cc2fd06613ade11885de9d67155c2c04eafa7724852752c23105d53a8618b8e9f8bfa1afa74cc29905b13a5626692a89d1f02440478e789d17203c3f74e85a77219d2741c7511d031f0c73dc80f0ce939e62a885d29cef11442774e71802e07a2736c35707a649c2735d37d055d39a602a81ee8f370e6c3cd80789ccb00f402f80d3013a01fc730d3410ddd397e32881ee9cbb00ec1d7839b0f3601da72dc18501f60572279c4f30e6d39660728e53809a490a728c64324ce00c42ac81f09c9f05dc15981289c9303d40be815c820305740b0810109ed391e6ef80aa8ce3157c3384e3b805a0e9271cc0e7034938de26782ca9c5f0d8c1b086429c4b0d143534e21802e04b270ec6030d79386e13b80e7067e0a4a70bc45109d138461ed80829c17038497e4e0780560442701c3410d4d08ae01a83c1045537f61e580770dda1ddc2254df9a58a0cba6fac017249d37be2ab857e9bdb17f42f04de789fe1e426f1c27905250fce03383f285a3031c0d2422b905201da0b9c18f0641002e168826902ca1d0c0b9800b045505ce1688173029d377e12f86a69bab063c6ea4ddd8bfe03326edc19b013e1bc43934dd788720e926eac28524b1374621c83a29b9b155c2f14dcb8e161bca6e3c3571b8b10e49384dc38de6027a6e0c82900e936ee14c82d29b670a9c3ab877b065d36be29b819a9b5b0f549384daba626081a6bec2610d4d35a633e84d69a27193c3534d078f324c7a66ec473021d3226644832099ab044c3684cc386ae0e9265dc02103d132de9c28078996b10ec657c35724e1328e3698754991f012c9274c89850a1af262cc05101be09840554c558d760a141944c47a4d615d2592c57d071d2c363dd878e96170d5c1c7435b86ba0d6c3214a7b884a111a4bdc7610ea9249e024924e921b1fd43e88538905b03cc6d6812c905703cc09648298dca1bc404f4827874e1362188c08b0621080603082008dc31a2437048258cba4e7a36ac0630da9208e0b5933e90430364710481f88464c7240dc68926dd206604593f49023168c940480980aa49fa403d21d243101fe0b5807e8e93022c3a448058d1e4e92401c05503d1200634492f08ffb1a2496447fb879649ca3fcc69725111fde34a92628d0b193c342407980ba01e203ac05d00e901ee02e807a80ef017403b407d80ba01f22eac68b0ba9174e34585d28ba31a2c2e845cf8d16173a276c68d09d913a634684e88ae719242b945758c9215d20a7c08d029d028e04580a28453023c1144151811a05421cdc06307350276045809c87f302441fc420780c2081a101c0610405081603082048253017c09443f781220fda04fc08b013d0aae32682aa8553193415442ad8c9a0ab223dc64b08f511fe325847e88fb192c23e44798c9611e2153c64d054d08ae047822a8ce7191c33946af8d121aba169c68f05a513be34684ee89d71a3427542d98d1e0b6216bc68f05ad0b5634782d48cef191c33b44778c9611da358c6890d61055604681548aef19242bb456f8c9215ba2b8c6490ae1) (ReplayFast.packedGroup 6 0xceca35c60d256d518606080b300d601a40098021035a51ac1da9465232a5184423546b874e01ac0329005286a030405981ad00ca3eec0359005072e50eaa34d43d2329519e0358065202e0ed4902546580d6019c1da90e7027244eaa31c44f08ed51862dc821303de45aaa2ec06b00ca51744594db3852e36ca72ec5b9071d24be1a68e5c91d723ac0ee892ea8bf01ac032945928bb16fc1f6542f8b7a50baa2dc8e303fa23faa2bd34d054d514e03580652036165c802520d818a030429441ed83da0b04a29514b80ce0194891d0c31f8e04e488b50ef80d2019c0328fd3219204e489141eda1de5134a2981ed00d2019c032867f241a452c7e990c90b72453c09c83472245453e425884700d2004c01081ef10be07748a7514b80d601a40338013004251642de81ef28ae211c425885f03ba42fc248914aa8af004c01081ef00d2019c2588915117e23e44b2812303ba42fa906d45724195166a2c84b1096a24f2a2cc85d095a2152a26c0c501825132906c1ed00ca4044a2981ed00ce43b41a39141027250f2900c1111e5943be0f6920d00ce48048775457a87a12c4a2ac91512d207f445f543d908e50f4426520180d612449004f9d80d6019c03290171f3a1244803545383da513c033806b23a6471424890d8a89f0314060944ea897031406080672896514409e944f21b1514606280c123a6513e341944d8cd614a2a25c0c501820194341866b0a523f92189cfe302763e4a0f6c0c5018207b42948312a88743d4a218f7900ce0194a24c1331f25510e03390f500ca3eca87ad0f5027204fc82450f5a0b204d4858506380d6416c831905721e950ee498819512d1466e00f8013022d451e34a86a6a15704d486a431390860c4c8cd867d003e004ca2390ab02223ef2855c06900ce451c85590caa28f01ac8a3519b9086019ca23919b21b204e4896519b80ca3f928a3c1392876451c89e90f5877622ca7dec06700ca3e74a258fbca15701ac03390f521d20eec10b88b28627210c0f680c5018202cc26685292886466c8558313289142ae06080c50a52007c009811700ce01948558f9d289704cc7c350ab80ce42ac09f9052a893019c0328fbd215642e29bdc8bf032a22c28cdc843018207b406285292886466c9bd5447818202cc0d3537b81820314294806726f6246aa22c8a9282f140ca0b50aba0ee04d400f80132866045c10b90aaa0ef01a40338065003e004c7ea90cb026a045c83b519b80d601a490992010b22466aa21c67d239d510603591c4a87f0c143fe9439865e1dfc41b53dd8eae0aa28a6c93d10aa06544945121827204fc82741ed83da19f4035806728724484459914d286643941dd90f0a29b019c03294331f3144860f6867d2242004c01093dd229950f60fe8860a24321a4890887f108606544485121818202cc0d69120a87307b433e84a3099a50e2a1dc06900ca44947de8217228d237e4258773109d233e83488429187230c46781d703ba237a82bc06900ca418c82b82171ee550e6035806528720faa495c85712960654495512180d201947dc9121042e450aa1cc369287222fc45b88ab286619a4281844f254b12749528476a8734534a1bc01300424f74160514d80d20194a1b9439229a085c7e2543980d2019410a82191fa150de0348065202a4674109917083db19ac34085bf0cd61a042dc81eca85701ac033806521a63f7409c912683db0304059806b238207b40d6942b286b21841cb885483db01947f080692306019c86a8013004250cc1099159051a07b2a19c8472863048c455542f921e50b60fe8940a857019c03290d51fc204e4894542983a607742c3893ea84f01ac0328fdd0426455aa12c013004207baa0ec665161a4b42a0bc44f282a4a9494c541582163d2272fc6a51cbd504e1f28084a81b1b5410141d18c7a19040e853ff85ee0bb29fec4af159132de22280dd996e1e92023c04701b94c160269304a7eb10ec938479d819202e40d645f987f217e43e5879ca7e3037c05553ef8032044206ec0dd01054f9e1c680550b094f960ca93e39d9219da9efc1a30a8d4f5e3cf93d38fd6173a9e8c7eb0f894f3e7358416a7931f843aa53c587e2173a9e1ca5b1326042c559506990e6042c44348c3a0d2230c0eb88faa0d3077c0ec88a8a08b41a4836849120894f0640687d70add4eee34b82f50d4d4ed632c9214a763012492253af899a1d9a79dc36d1e7611ec30f86230aea4d341544f3b8f5e1ecc3ed875f1e754eb631082aaa7530db49d3c5510add4c5e30a8617262d4e960c08f5ea743195c90a4f2586da3c9212ac5571b9a09542ee539f881210629cec4ff0a1213a21c2c7d50fc2173a1bac375070a00c29cdc5e903b209329ccc30506614e5e7e5917d075e45fa9cac7df0e82086a9c9c1fd23114e4601a8310a71f1ea43da849ca6df026404b936ea71707642bb53838a9e192491c537b824643629bcc5bf0d014dde15186429ec33d8429d53758b7e134a9b9c5050bda1b0a3c7c78f26e31ec423b536f8c66178a9b6c5230d854dae2f686b0a6d317b417e86bea6cf0aa49aec75f102e19d29adc5ed0d7d4d660498015012e009c0f78262a6af16cc91b5353899212129a7c571269b1f6c3ad5349852e0aa29a3d2a10ee54d160ef9236a67f0d0c35353358ca21a9a999c80d0eae1dca997c5510ae1))))) (q (q (q (ReplayFast.packedGroup 6 0x42cc4bb83c1079a0f2c10283a7001e0314060806b00ce1364a3390e72132148c09a8f2d10c6215c33b85030dba4a2a859c0c10166069c0818977079a0f2c10283a7001e1364a3288630cb619dc406880b0eae1ed442582a90c46126a857c06b00ce42d409a905aa0c7195c3575057881217727d8c25f052525de256806b040a01940f6900490830cf40d64205801e081403283b3076a0ec4413901887331aec30742b586024b5a102c3a7001e3ec42688fb1076a0ecc1d884410886003ca33920d00ca01a47e980671f361aa41cc90570d76514c4a9884112ee0ad433b816b102a1f4410250578c1a1afa7d8c3b1018a03040f694670a463e4479642b580d201947e9805b2036514c13782b49f23007c0098110873301a40328fd300ce3e6c35a86b928a60e647f74e5d901a372e3ab82a6922f07743b9479b83be17a42bb41ed874e003c26c40a1813e372c087400f818202cc03281ed122e0284007867d0f360e9c72e81ad1f220ed41d48fdb090607eca1a4f918cfa01ac034917f2856211c2dc9425284d39761d3806b00ca008c0098e5d1f223f7272ec3a700ca008c00983b5075239727bdc11f1fb924ae3eb87b68f37003c2df8855001e16fc06080a1016606b448b800f0cfa019c8a6890f0dab048c85841f780d601947c483b31efd003e06080a10166210c0d689171ef607dc0078139026a1b54266892911da418c24188b328520ab43ab877b06651b56007884303ee04d409c80c1014202cc0d68917094601ac032801f0026134c1f583690daa1e6c08b9057116d1e6e227847b0f561f3410246d5803e004c08b9057117d0816281853a801f07dc7bd80c1014202cc42181ad122e128c0f6806b00ca0814007914d027e13341f5892b06d219a4227938f08f5003e06c80c5018201ac0348067217242ec85a90af0a52085c21085910daa00148598202800b003c002879a840b07b40fb80d91ef6030405080b3108606b448b80c500d601a40338fb1217242ec85a90af0a52085c21085910daa0814859c26f04da42f435d90b29f6301a4033801f0026453409f84cd022e4154823821726f507de7bd80c1014202cc42181ad122e019c032801f00263ec47c6914d099a045c0fb4fb19ef6030405080b3108606b448b90bf00ca3efc0358fb700d23ec42c8801f0026250446384cd12a6045c47f810b20ad42fe7bd80a11086245c035806900ca007c009914d0266133408b8f891eee3dfc2c8943a9ef702844218f7b03d941e6035806700ca3e7c1d98f969ef7030405981ad00d642fc83c88c726f60e5c7bd90eea0f3030405981ad00e643bc0ca907912d143be03580651f7e0ecc7db507980d6019483c50bf80d60194458893100e641e62d7839720113dee1e6913e909b19ac34040a1922e128c035806500de3dec33e885d108e212c42682970142215426683eb10ae0da4227850308ee1ecc3af884b06fe217c0ee82a681433dec48b867d03da193c85f860f068202843534f7b80de245c035801300423dec266885521de16e4423943510be212c0f781dd22ad3dee0378f7b0d025134430944100d2453c8c350778bd24e2a7bdcf7b00de07b42df806b0046004c42a8f91876a0f042dc838f23693dee037806900ca50f47e54e5d9cba3f6a455c06b11560ed41e0908e915701ac0328f7f07523df20fdc06700ca510a090c4ff0dc101be48b806f0cfa07b409081fb11560ed41e0806b00ce434c8da813509064202455c9170242133444141fb922e0484266806f115607ec48748ab922e01bc33e806b00ca07ec48d83971fb907ee09189170cfa019c0328f92824301bc9ba8916823f0ed41e091b480df245c0358065003e004c7c884cd07d60da483b8117023e01bc090806900ce07ec823813f068e42ba0fdc139026a0d1c82b412180d2019400f8013022e41a47bb406f922e3e44266806b00ca07b41f5836920ee047c090806f003e004c08b806b00ca07ec8348f7f067616447bd83998566246a0fdc01f0026045c033806503ef41a47b8406f80ce01940378f9e8243007c009811700ce085c0379055068e04fc85d411f917e22aca2288b680df007c009811700d6019408f806f213a04d4804411f80d2019483c81351fad01be2109433003e004c08b806500b6516c0918121023e20f4488891b021607ec0fb83991f1203640379322a0ef245c25186810caa5134a2090772296453e2c891d8a297246c4a989690a06113c09192a49f2307b47c890ef22960ecc1da839700ce01947cf80691fae246c159833b1fe5452e035806900ca452c7e79009229e0854a1b8fc2a29f0194035806728623e5a8a5c06b00ce0f34039943321d542fe0358065217e48241e69006a1df07b40328681289a510485fc3b5076640727c8c90f00ce01940918069116643bc86290cd1f220864a1b90bea1df50b4459491780d6019c032945f28c2245c1f6867f10aa243ca26812321e5245ea3090ef10aa16e448b50efa8be16f448b943d229d245ea27942f122e517c0098021289607bc8a5834721dd452e10983472295513ea30945ca85f517c1609450922f5184a2f80c10166019480b944f289a19fc48b81ad1f7616fc8a6491780ce01947cd943300d201947e980671f36004c010942f03de3f1c19d8fef0566238c0ee8916a8c3517c0f69467289e5134906867f28c2) (ReplayFast.packedGroup 6 0x24b66e187270006019c03590d3026a03ac59291c101b224b48e28179084620f406080b3067e06aa41ec06700d6434c034917f00b646a413682b3107a4d2a496cdc300d62c9403390d31f0e47042d184a300d245fc282800f12ee25b449682b3122924b6035819323520cfc9f1892c9f0f1c9c0358f871b87370c5924e9d9d3a0f041e392029d3b47a41e691ec9977096c65d4dc3868e427a592c727000601ac9069127164a01ac74e80650e2241ca592c06b006e40a40688dc300d640a40688067216a03ac034911f020642bc01b83a7270a1c2c03a8713021e085c88a8469227e2c9489883c1227148262969208a41b1c9c001813f10853b9632d849b0f763b9265dc0131975482629a8976a29f02cc009825701551b2604781b90d914536069809ea2970d0c84fc0c1212b02cc0d2508f821e1c2c38e505b8182007c16f815c8e4f0194035800300ce3e5c7ee872702663edc032806b1bb21c447dac0c101661ca67da86a68e4f01940358fdd018202cc39387291f6b0d0c0d2472780ca01ac8018fb50a5a3f740018fb701b61c9c394c06500d6376438886a68e4f019403580671f2e05ac07580691f9e030c060819b0e521c9c9a893311c9e3fac19a8321059a0b7c3558fa6814300f406980a09f6b3ed4001504f8afe412e31e84889f6b019403580671f2e0e9ca2c900509b2003c8018fb5288e3eda7dac1330a6a2172455c06b00ca3ed47dc83a91f6d20063e78fff07524052001c00310023e444554f9580ce01947ca83a91f311f3e1d987ce915701944558f828007412c1e0800300d63e4484b504b800620040358f91211d209e40986768007000c40083af092e019c7c8904a9003209c00f801325ea000c400905b092e019c8275073818602cc7018ddf0525416e40083b500ca000c03384971ee1408640b86769003000c0358801212e40842968535288e416a810c06b00ca3dfc1e6909d20e6019c82681790846036402d90211b6941ce034806b20e609bc306909ea04301ac04580912042104484a48019002209a36ec6dd0ced44863af82aca1bb3de484083b5210542fe85f8fdd078a46d285fc3b907563f6a853c65b0ce9426e33992d50551423638d8de10d4d41d606280c30046138c98c801c904f3e44035882720ea42641e59096a0eb0ee41da90a0904f01ac03288271efd39060358e411f0f3e1c1dc8f8b876a47327c3d1c31f030f2c8e04f6380d601947ae88111ec60ec480a4f77a7e61c4a7aec3b91eb93d8e0358065102240627aec3b50776483a758c5e903be0ab42bbd34d0aed39a69328a149c8301ac0328fdd1fc60ec47f04e3d8cd619fa6dcc0230026194c328838e9b6b1e642ca4715818a019401184e3025704ac38a49738a024c7a001cf910005231e9ae93b2907744c41da91329003120c8cd445783ba23e222ac80d0eae4d220fbc1f707960f3490341f7a3fe0f3c901400388aa07dc03580651efe000c463445583ee01ac0328f7f212e0f341e583c101b222ac1d3806500d63dfc033904d213642642a0905b02724274840867d00d241cc43184d71072016c1c3885f0cb64854406880b0fae1ed4972849b0ae6115422b803903663d7438941f783ee0ed41dd90a503ee000c40083af076a20ec84848c790ba01cc45f483b907642cc835483b80d241d410988be900307dc1dc83bb076a000c03390a32106428433e854120ba035c8908e3d1c8201a483a908300ce413c02d883910c60e5c24a8499072a485440588f51b6a09bc13690a7211a200446341f780ca3e1c00183a703ee003ca2c84d91f0907de03280691eee019c7b88f7900b620ec7b984911f0a3e0c45581f708420ecc1d480db0cfa0e5c24a849912e636e46da808b01223d8c2088f809b7301940348f7704de18347c54db582d6083c9de872b261a39a24b9c0651f0a3de433e8db900d23ddc6da81b3037a23d47ba87d5101615f42b9921512e539a60b5820702460b24196819e91eb06f40dd86d291934854369880a90771504413cf8507623e0a411c6dd2429000e032852d0006003c2568f91104e3e123e7c3ad1ff114f62a885e50ae10b3e3538341059507b604682ce800707b441d85a3104625dc0108eb1077223243e78677101a205440b87570fa21dfc29e853909fe000c0e98e69055a23d479f88f0800701a485f80028d8f153c2b7400381ae01a403390ed233245bc09c816b00721b1c197826d0005232675883b9075e20ec4118977001e01a401091f3119239a62be8e689193232485fd16f04264662758c4ad12ee452a430c3af23ed20ee4118977074e01ac41d90bf079e0f1c4308eb1288e44ea758c00f00d63ac4a23913090c30f1c1d3800f00d6019c8a68eb121ba04e4430514d879e452e03591fe90c3218c2d58860a17f0e9c256806b001e1364903483b874e003c1d783bb077220ec26c91fa918f1aec432483b8772003c1d388231d620eec4bb920e904725dc411883b0776429245bc757055920ee411800f00d601a4839909d042e231c2d588c8904725dc035909712ee0ebc1dc9091116e0e1c411942520d5208e034907500ce413c2d1800f042620ec46486770c1a205485387d1085e09bc411853c916f0ee41d383af212201a483a800f164a41ac10988b6a17b470485dc3af23712c960118013164922de46487cf116d42ce2be942492ef)) (q (ReplayFast.packedGroup 6 0x428c299905c920312ec25e89c091f723ec2f289008bf3036465b442b885617e2839c4c527c93d3e3318f4e904b1a3c41242cf8b4a0b3a1cac0d30729406e07180849f5716b49c94e3b887638ea7aec63f1eb93d2628194148f9f0eec3e74ee98a024c92743c5e5275139fe06a809e9cfb09dc9604e7589fe3ba2115c0d50455207e06d881e903300d440c4de1883e3782293c1890a4d20f60c4883c915703844554e73807a453262ac5e524b125ae18287fc92cf063c62a47f98a063d2203fc05f00fd1d2606887488fef0bd43fc400180021fda3a2c08d0d261a540488e7f250639f40478e75280a39cc9c0901b1d0d058e34a869702c600b4349816101920abc0c3801c89e7062427945d98bb21d1246ed0730116023c46e89671f5625aa747c08b011e227c4388e8f112d41d61ac8488a0e723740ef8966800b165c002505b89f2190493e5033811a023c74c5029887a09fc066501b8b2e226a806c4391cd93fa631b82ea9f6b077c1254fb18992150a763c80f0ce53a3e74781df1d8e1fca7d5c24b0e963a3a7cac10b26393e1e3e985709ed33a0490f4f658b5207642f48f4a9ec700ac00b81ee9ebb0bb417982f70e893d6e0708fb0800b0014a064811876a3a720fbc1f710211fee0fb90150ff640620fbcf5d03ed391e22e84f88237062408d4e4181aa10941884dff8cae4bbc3574de1869e0fda195c32b06520bd493e434b82fe0d2a293c43509ea149a6e1c55d080e1772683cd071b8628cc0ee8a429b87075c0ec8a5a9a0f285c51481df14312c96319862b0c7218f44bbd2df041922ae129883b80a602aa0b8c08d01e205c49914801895612c425b8d568e5f49dc0d2472781ca504a380c085248a02e400d9270859f19642a793c10ce507e625484af129501be14b92388007019c393800300de07e41dc83b521d907e603380651f360ec47cc419f8de61cbc0f1406f80ce000c03281f91f320e9c03786ff0e4e067c6dc8b2520f107e6393800300ce01bc1da83bb21e219f4001872700ce0e9c0cf8db900ca1bfc167806e833f019c7ca83af076a437a001c72700d607e40cf8003075e0ed44008d071076150438091f4900307e439383a71b851c0624b87268007067c0fc800300de1c9c4bb813310021c041d384d70ca63ed4455480180ca20026e1cdc309b1200633e88009bb714042288476833f067c03780031a0e25dc1d38db9026a1c04353806522963ee2380c06520ea1c026e1c497001d341e001813312ef1c9c1d394348d8b1abc9188674833f0e9c00189770266482406d816b0e4e0ecc1da8db900de030c0328395033e1b2c7b78411201e1b147018043279a3f22362c72706a601941da83b300d23f5c001813302d6036c90483951ede1b2c41c842101d601bc0618e03279a3f243628594872b00f46ed419f800625dc09981f900de19f443183a7241220e406d816b0e4e0ecc1da8db9094603ac02d83930932485440988170e7e1dfc6838dc30086378436283950e4a09b4197819e9bc31c54034806520e63da26e1c0651ece1c0c8394d0783a60884423497792ee1c9c1d3806f1a0e36e483a8fb49a0f01941da8f65074e36e46834d69a52a135a683c0650e0241ca4bbcdff03f21c9c03783b5074e36e4062802309c625dca2390ef164b19f4167497783f21c9c03789770996008c06284e3074e36e41674977874e35a41d38db9076a008c062809b082e138c06080b30e5243ba1cac0db02d610841ca934b033e0acc197483d89ea057a364c1e90b090e5639283950f3107e600181f9026a210a102c00f10c507e60fc84910e4d07e610281f900ca3eec80892090a9621720fcc20500de1c9c00180651ec640441d484211ff61b2441e8977164a05dc0fc8fee964b03ac032805b2696022c0488f6d082240324bbc0651bc21c6c06a90731ed907e603281711f56416c0fc483d80ca01bc1a380691fa6030c06082b31fde0c840378347018602cc14982f703f11b2603480651fa609bc306901a840b000c037806502663eec6f0871b267e01940018133213e3eea0fcc065211901be001806503f201bc1028135026e3f8a102c06f0e4e019c0328f930772435a037c00303f20194393806700de3e4c1da90aa80df000c08181f903f61c9c1d380c10166019409a84971fca15040d6806f09b107e603286c900ce3e4c393849703f21b2403287271fc20ecc7208fe50a82081448a800f12da01947f280671f2601a47e582b31fb239a44b886bb1fd2165c4b441f98d9201947f087270842000c0338f9300b63ecc41c816b01b6482441e935100fe341c03280691f9607e4423483d80ca019c7c9816b1e011b2636480d10e4e0ed403283fd0166004c7888e4720651b2639383bb076a01ac03486c9217a460c8e8871321664562364c6e5107a1b240018727076a1bc401b8411013e40ca364c0030e4e0ed403390d501d601a48c186e50dc600dc02d91cb01220d4c36286c922b246848a78416907b1c9c1d783b523711c9e03587271b8620f408f91c0907b1c9c0358dc3107a471c1e691c0925b4eec0ae483d8006019c0358dc321a61c9c09a806922fe004c01091c101b220f437187131eb6455a41ecdc30e4e000c033806b21a604d40758b251f0e470406c892d0a8247140bc8423107a0bf4784819300ca1c440b2927f059a1a9c82d92412209) (q (ReplayFast.packedGroup 6 0x250e0018942a6c30df49b0537b8c8e1934481536182221222877c103055142f614b82aa864f042c154402380460c9a73cd4030ce936e62f28e789b6f0b2c75d46d78cc60c1435843ff805a006c08b4327818a0aba0c8c367055d028e05183ff03220c9a2eac68b0aa619643ff931c8323193411183f1032236dc85e8ab303221b5c6db83f10446193485e8abf08a22b64542829915a61a2c2a9865f0ba936de55b81910dae2b0c1118db715aa2b845718a871b72169456d4db9851a2a641808a15255a36ea6dbc4510d1a19346db85a30b7e28b45548ad515c62a1c56d81dd06da0a642a7865f261e15ca6dbc6cf0c1d1b5e36786c304fa090401782af01920a3419046cf886e09fc9bd432787fe028c6db819184e643bc2dd8db90ca2071c941824304820064015802f039e070408c82af0b0a02e406484370822020c128828d0d4e0c9c37e87190e5a4d840c886cf0df61b5c01e8e40a1df43bc12080cb055e0d9c1ac857e9b731a446dc50ef839e07042c04db784460fc4877864b1b6d4dee120802f055d3a0632b84bb1d023bfa731ce6310614dd62d193a0830b061407d815ea6bb12ec74250b38cea20343ab87ab21654cfe3118478a64b397433b417b8d1205ea98fc4a30a854c764068672a63336a46c0868925dd3b1e76387eea5372b8425d8675101a1f0494d52f5903a1efc28784e8a5df48ec77f52e5a7a23bfa96bc67d1f654a269448f78a5ab1fbc95ad2a105594ac63aa82a6a537487c561527f82464ad2920c10b13350ffe05183ff24fd453e45b880c9dff11449ce4de588a24e7432b914e8ff711dc24d83a90a710ffe21b83ff019202e4062828d05ee1a5c96087fb034a151a3fdc25308361a5c17b8d13051a088c1f892d51bca490499a8efe83ef07dc3fd4eff8c9a0da494d90bd15662b2415092b127fe0bf456c8ad70cae12ec77f832ea56305242528abf08a24ac473b529b952a2a6c54e8a1f0bca154432b840ea4831a5c17b93350d2e0bdc6898ab7159a2a64150924127fe0bf4197877915c648bc3595241829246865718ae10cae46826f2c69705ee344c11193351bca0bf452c8a6314ae298452d929b143137966f282a127fe052452c890114c6295c5308a5b1432490473b52b1a56211da96ac253083608bc04c803107160e0434b82f71a264b262e0860ea583452c70e498982162622920c65724814abe34b831f229944d617b86970a8e1a9c9d29134a54b114455f529b8a1216cc734527f81460abc129937c881f16cc207525986664f2c33951a195c22b5451685b3234149069578f44a41b4a6c7f15209803607ba8d0cac315c239dc8a7d2af0ce54536360914b8c4e1a9a6dbcdb714bd44d631793fe9d333a6495f87728bab393c2ea5131a4ca19d288fc5b90b0117562a985ef0ba9174e3f287ef0ba536de85e8a5a8147028c27c862d0d2a36da882c4cf0a8542861bf85849e631d7c1544f2b901a15443ff4eff9cf61df2756c4af1d59115622a92289dc71ecc3af93489d933b249144ead8d6648c49144ea787163a5e0f38584985b16ec1bf83ea814730b40514e63901e2852616ce63080230b2746d2a10551398e1468547051e396e0ac81a49c9f1f943f74dc98c8e192c60c4dbd8b4619ca616cdbd0a8e05f40ae801f02992fc60be80cc964308b4073854682f71e844068a148147028c1298695185a36e404c84011b7a441434a83f104462fc420d83691b920c440e38dbd0292088c12182510d4e493c0bd86d9278617942a885d30fde1fcc3e9876f18aa077415282d91641392e2d58d869c5b042c4c8417b9be238b4030817a9c8b16446ff4e3f8d121e8440693a09c6b000c4764e239d164ed2707c003110511fe23f9311055937ce00189369bcb304c60b8dd98c9242f26e9c8cf2141028e6168dbd1b92028a13dc1951305071e0e3827b0481372600c80170482031c0ae4dbd816e02d4120802b02b9028e34a80a31b7319446dbc2510d4d209633586c0862303d408c40a38802094c20d8c2d080a1a541288099220a0524353864f0c4e1b0418880a3051a288c53f8ab315762ae45478a6b0b660c0441240a3871e0e9c8828e5b048609cc12080210056071c066811902fa36dc6dc803d0216041c40c80a30de64d446e48ea707a60f846ec8de5092e36f26e4cee31e56393c73143118132441435386270d82090c13991051cb60904010802b038e033408c816702fa36e46db803d0622298c5278a4d060e3cac29a8f3086233a8c7568e971c963a3406a842300be09b41884c2d84a6100434a809904860bdc0ad82e70d4e30b4147822c9b73391471f85351c4536de70a8e190a6a37ea616c013023201ac034806700ca016c20d8db9074e30b40bd906900d2019c032881910ee374c6e482b31b7905ee7228e3f1c6a38b46db842301aa05ec1369390985b383c70c84971be52fc66148bf11dfe30b2116c22d02b20332753cea70a6214dc756510584fa4b240c3801f019943be6098c1717e23bfe3248efea17b1a2c77fc5e51dfd428682f90a10a6a42a2859c4790c460aa277fc5511dfd42be32b8e84a1574ee433b49c1894627042988537226a11cc83049c1938247d42999132a147195c846c65d17d12fc6347868b17e13d5e9148be89d4f3a9c29a8f56a0f30b0c78a505d897212ec6054cb78d121a2c62149c188e6) (ReplayFast.packedGroup 6 0x291c281868903be17a459086a106d21d4c44ac41b0136093230ac475045a18541f888951ba63ce428181df1c5a0ab4a27875aa6eb15442f285a30ae22b2c89ac7d50fc2191279cc1df0bca1a2c325945a9c53042c4c54dd38c96292c520850327ae17bc52248958bca1a2c3258a6114b2140c9eb879f0bda1f6c9618a531d0e16d450c46158c962b2452185030bce296c68381eb278638a223ac22d26ea22546e9854309462b8c5238ad50d12195c0ef85e90c2a19d440687d70eae0ab415384751e71374e6e98ad4a12b077c72ed0952451374e5668ae3148e140c25d86890bd2185244ad375080208b404c8dd31cba150c2a384a3112a15442f2809907e244d40ef874b0faa1f842e785ed28b2183a89ac86f27a628e244ac547152a22549e94e5da6ea08b489a84a907e2517c2818ad1148229bc32b81df052e397433a545f8bca1a2c325879f0f221f6c4079317148a51760ef874aa8b71e7ca27c7db0e95374e9ba822d07e2513c2a185470946064ca2985e50aa2374ca2cc5510bca168c33b9435901a1f5ca1a545395b2514632b8e78a89f44d425485e50d1618542818ad11482195c0ef8675101a1f5c3ab8c5508ea0ab289ac68b0c962b2456c8a430a0644d29bad37514bd50d66838570a6eb08b41f88a5b1466513c2a184a326ea50d43a54dd38c1e17b46e9474b8aa2179462a857106d2168c20d860f013617b42e7874b04994dd62a885e50faa1f6c3f088130b9e17b4307937514c5513e3258a6314b2140c9eb85ef14b9512e2818a58a86b076450c4e29855a1d7c35081151c5150be9898f94a7a7068494f456b8bca1e44950880f0f5a0ab415486230c2e11f42b58672a6bb064c19953438c9e4eea98fc4bf245145369a18b72a26b195c2f3935ca24319ac35e505b8d1619349eb87910bda4a8435e866b1902253c5db4f2b8cce19242d293be870b17b41c24ec9a7a61d6a763c2f5285d3ab63458c33186e154c3cf866b0fd61af42f685ce9cb719649ff4dd3a86a173a6decdbd0c1d2c8632587910fa615d42a78ada92a7192c56f8ad10cb24d724a7c1df11f70a5c1534891a2421a82443c79f0fd6191243fc5b90c1d1b2617a8d1286cf00bc00d83668d3b032c05c82928c8b154c2f785ce86cf0d9c1ac86c8845b1a5c1f882f701461a7c689822d285e45349578ecf05fa189c32886bd0bda191434e894f12aa255c48889530aa219742d28ec70b9d1a76281887f1122228443b931f0a8e064c764422d8802028c17b8099045a416c0ac828d0d3a221c3c6469d8a06026447d88910f1908b6200869705ee344c04c828f1e561a7455d8ab9110e08b46e982fd1d5a29aa34ecf2b01320a3c2008b21051a1a72590c69705ee344c4ab8b211aad1a7679580a305ee0a3c34d869d1cb644d2a22c003121d44d6117822308021014a19809907e235644a58c111aaa195c018822d09f2113431e8c791d4e0a5c6a885511c9e36e2795c099014610042819135051a3caa89ac2f7051e1a5c6898acf11422c8659091349e57028c281809905ee101414784010d361a747958e5b8a8e48cc72d84f89e5708bca198a5911222b345688031045a195c27c844d0c7a29bc75384a9052e2b24795867485574d3415553b597c22f8c98bc5a5276942ce98b90b2a887168c30746158c961a843fa87a11d0a1d7c3d8880d0c2a195c33b922508ee15ac56c543d8bde4f5aa1dc3670ac150de17e832ea86b01c43f9543388ca056c27c543183ba3d2aa17c697062e4532a13c6370fed4ffe2d28672a783193474251a1894a362a7f4c50b1ec1374e27c864127fd35161f3804d07d9028e18880a28c8b026421b878c835f3fa436040a3814606bc14682f70c8a151c7678d450c5e0bc49e081a49a8b05f40c082ee903717b49eb46458c8a0bdc051881b030e351240dc2f710360baa322c2f7014619146a2d27d103718bc76746458d2e0bdc68980a3035e0a340a4815f005a0a8415782eb25820bf46e98a55156e19146a28d511aae35642f2850f1035191632686452342179455951a19576142c40d46459a9a35ac6af85090cc219126e9c3f10c9646843458dd3247e0cbc2f2877b157e1f0473b4dd38d16192c54a85e50fea1f1c73b8a908c8b179437041af835e0c463288ece835f028c17b905b02b210040d7888701321e320d7c0990146100417b905b02b20a3447d86450d2e344ca1380130622227444884a5035e01ac0328013004219346e984d103de098c20883eb0b46225443481dd285b1a2c2a885e5285749ac2b85095852e397247dc547212a1e32322ca550132028c20082f720b6056432288f90f19191634b82f71a2637243228cb7284e241447d890328531294857542781460bdc04c840120b650960ac878c8c8b0bdc200809907e24abc76786270d7a17b43c68645113a22549ebc68b0aa217949eb5415a06621f29e0c0b52781503640687c1243d50169d982a9052e31429f9c5b70b562d4a9f2c6531d9f1a5c76753e38cc2143c3705075813200c40889074a7a34f44696cd2d098e28229e8c4c3098a279a9e5c0c90651095e12b841aa783057c05c802d055d4ef600b801b2773057c06482ae9cf7195c73d53a985f2344a9d2c489272703d408853918c8e192461b538f86fa4d8407a8488a7171a543298ecea703000c4a34945800625129bec0031251)))) (q (q (ReplayFast.packedGroup 6 0x4d7c5b5868b0c963074a148c248bf70fc45318bc315ca11449ae868b0c960b3456c85e527ae37642b58791103a09ac083880f0f7e13a473b843102ea053c39087cb1cb617ea5e1d35d0d16192c6ba8d851af62f0c25d85e503be488a9efc5010a062af29abc22d27be028c2808abc968b4d5c5a253df8a06028a9afc5010a0630729aec5010a0635d2859c10b21654c96017823a9d171efc77f4df38b7e492a5edc2f501322f6c9dd854701960324317833f25460bac0af802b0475358e25d8c9092ab0abc4aa8e6a99ef1a2c3258d8b179e35e463fc5e725dd2ed634e8bb4982f077ca16456b8d16192c2b54bdb855e006c73593df01552ed61578e6b12aa151a59fd40726bd2bde21b860e92ab006c9f8461586ce11b634e82ae870b077457b42b18a161aba116c099045a1014a1983851d8e4ed42f682b108da2f6c30a8c17176a255467b8d6318fe347c14b8b3f1d16359a59fc5ab09664c940eb8b3e982f305c51e8df315693a2e2dc88251dda0bf40e98db29c9f135c2a14df38bce37cc04c83f10aa6199c2e787ef25421f6447d81d303ae3bb42d18599072e2cb23f9c3970b5612cc3f94c1787e22dec63e8c690bce154c33283970b9e1fbc3ec85990b5e2c425edc38508da0ac41168bdb176a35746b18c7f03be23eca2f875a97b719349da85ed0d2e0fc43458bdb104a344c16f84f9089a305c14b8e8b0bce1d2c6ad85531c9d3a2e3458bb1176617942a88e4f8cce393a60bc3f116f61d2c63d4bdb87e2225644a8ab30e97179c2a881df0b9e3cf43a5489597622edc5d985e50aa2396c74585ce88df32045bd8c7b18fa16942f3855103be196491b446d85620e149da85ed286608b404c83f116ca305c60a8bdb0bce154c33385cf0fde1f4c3ec846d182618545ff83970b3216bc57d446d982a3d9457d42b1870a50cc202822d013211b430a82b114be22745238adb14ea2aa43348297094e11bc57085b9104a3bb417e81d311f61d543b082b903fa28b2237c2970b564c940eb8a2c8563192c9da85ed1d8e0fc434582b108de28e454b946d14cd11be34586970ca21a9c9da85ed28661004202809907e222542f3846f0b72209471e82fd05be128c27c844d0c7a16042bf81d306d232ec73e85471e6a36cc98fc50314dd11be2f393ff052e4c7c56e85530cce11ba98fc2970bce1a2c32e846f0aa62a9c253931f2782205c281877f15964d742a3446f8d16192c23753ff94ee29cc5348659097e16ac2a983970fe71fcc33a48958d16192c4378a45146a28ec2a98667072e0a5c22788950da629243aa85b911f6074c77642b18d16192c9da85ed07e228cc52e8a4d14a6179c2a98667089e0e5c25385cf0fde1ee43ec87e5093e0ac42d048958cce4c7c2d587f390261f9c2cc446d870a08b42368a5f148e2b5456d8a750bd2077c2a788fb0eb61f6c314857506d22252236d3b50bda3b1c1f894670d16192ca3785e50aa2173c3f787d30fe628e454b8a6703be199c14b93d718aa11b43f247f38bca15442e787f30efe1fbc3e9880f0c964f5c281945d14824ffc2a3882503263ae29ffca45149228d433393fea8df1a2c3258a4315a629c4a36c5e70aa6199c14b846f8b9e1fbc3f592a10fca1e7c23782a8a8cf0fc452d8a3314ba2dac2a885cf0fde1f4c7b28a18a8cb153c9d5c6592755393e72785cea8c30a5c33386d29d933b249a453b58d2e1b0c35e86350c4e3b0427c4b0598762f945b78c3503d62c1413281d90b5207f48a84ead96d64f5c7564b6b8bca179c5b551359cfa1b0a61ec5e70d16192c3d08791101a1f4c89a8c37187a3d945835135a4524ed26f1cc370b4e30f223ac65917c50e16a19822d013211d41c286510c2a4eec54f8abb147a2adc54785e71bc62ae489a8ab10a86151c251819328a1378e2008de2a26b0fc432b84c30cea20343f6864515690e1623a822d07e2295455d8a3d156e2acc2f381df070a15442d18571226a2ad2776c5870b020e2c776545f8fb63d9459f543d976250f45d943858aa21d2c1c2860ea7a74d341564b218b662cea4a9c6890cae4f0223ac22d08ea0264a1986150ca24eec59084750802254c6f1d42110fd1fee3e887bb0f6219843fd49539bc608b423a8099286618541f8895327a61a7c2818aa3159e2b3425f86570cea20343f6864515954f4ea2f93d3097e12ec551545f8d12192c1f88ae11492179c3cf87eb0c8a2b729e9c6570cea20543e8880b0f6a20343d5868927824f4c2f38acd0ff62aa29e9c6570cea20543e8880b0f6a20343d58a4114761fee227850b0ff5254e5258ad115ca2b8c281868b0bce254a6f1c22d08ea0264a1986150ca24eec65b8a631bc62c862a1854701ce2c826f1c22d1466297c2f3864b07e22964281879f0fd6516230ac6970c292c8626b8de310fd1b2677187f88c2b0dfc2dd841b0afe1e5431f8c2d00d619441bf85bb083615fc2c3863d0c660144728447588021014116869708ea18542a1854728be2c846e98f3903be4f4c57086c915314f4e2f4809907e215443a587d50fbe1f843a985cf0bda183c126809b08360f7c1c7801327a62a743228a96a8bf0cb42a3945b81ce0b44149407180e21f7aa2cc64514b93cd63258f34a89f19145694f398d2e29243648a389ba71a5c53086c914a12c8654a934315ad1856116861515aa192c52f8acd15c6) (q (ReplayFast.packedGroup 6 0x28e23580a3156d08b6182923e814708b405188871786028c9a18b05110e028c235822d176a2cfc32683f1062a17b444a882505fa193434593d719e62ec42f3923e912b4f5c6b08cf31ab631ec5d8830525a50c5634e8c4325862aec32683f1176a2cfca1e85e70629221e59480a2862b0c544438d5b167a16d468e48878c9a1a2c44343158c9a1a2c18a88870c9a356c60b8bb288df17bc322930b25890c563268d61182e2ee2051c0a318fe028c345846b045a0fc444a864d051a2f6c18a8d4d1abe355c2f28d82862b08b44e0846f086e0abc016860b05ea031c18a827f02be0bba237c22d051a2f6c235860f0b462cfc326868b08de1974339880d0fae25542f387a092ab2ec457685e51da9225605189c108d608b41f88c0f1836304c2f2828d17b630442848721182911be3268c7b182e2dea051c46b045a2c14051846f19f233dc2358c5d19ea154c32e8cf30bca169461e9345172911be051822d19ee2c14051846b045a30f423788950a8e255421b8e1d0d86195417e8b211b66357c0ef8bb6912b0fc444a8d4d1abe355c2f284ff20b5225623783f10cba2c842f68894967f35645574b218d86310c17e84370c1e168c36dc6db0ce5028e1168b3f0145206e2578d52814711ac1f880a31642363c67d8cf90a86128c40d8cf49b1f11ac55c80a30a8e150c0c984a328a211ac55d4b2188d62aca051c46b160a08b459080a29b13173c985906296431794326868b07e22c846a68d571b0713fc5e44b21955e0fc45908d5989fe2ac264ac3051b652c862f2864d0d161e444078c951ab22c8450a4d77a886285264ac64d17931fd43e3921e96df179493193a6814708b42358b050d16351c6b08d5f1aa213fc5b785e701462ec25b7c657095e4f0259fc3110c292c162358a549037179432285a51c451c86322930b0e4111ae116846b138233dc40d846b13822cfc33588250d7a0bf461e8b05153229d46838db2960b18345824b3f903611ac4e0822d187a2cfc2a3819312aa10dc70e860f0caa168c54c925915c12cfe116846b103630f459f8b6f0c962b545e48da5195236045e9854f0cce1a3422885e900dd2f26116846b103630f432d8bc915a9308e2f487a097930fc45e44be58c6e0bca5e4cb3f25362b0c6c78bc91aee32525b7cc23186a2dbc6208c3b17ca35de34685e91e55206e235881b138308b461e89c0903708b440d846b187a2ed2682cd05274d35d61b68e871a0b4dc43ee481b88d608b440d8c7f19ef30f430a4c7f8ca24eea40dc46b045a0fc461e881b0cd61af42f68cf727be192c63f4cf78cd61af42f693df0cde192c1f88eac9037206c116846b187a270434e864b07e2310c2f693df18ff4f5ca374c43855e0d6401180990d860c7418f9327019930f611680230d2e026417b92c1255e1e3240dc22d08d64d7c051881b13830bd418b86c3035e10dc3029325055d206e1168c4326be192c1f88c7f103608b41578359003600b4235935f0146008c04c8119226a28cc52c89c1187931fe116935f01461a72621c3f1185230dc60f8c33097619647b44bbfa81a48525a2d26b274d11ae1168c43168a11ac1168b3f177e028c5e14bbf845a11ac1f88bbf15c61a2459f864b159a2b0c5238ad51dfe17a491d4b45968a08b4621cbbf18fd2f560858478977f08b42358ac30a02028a5a2c46b045a0fc49ab8b4506ce0abc21b860f159a2b0c5718ae10b4637925a2cb3f07e22f545df8c4317a636846ca85e91689310e22886890c963a046c48bc90bd24bd25dfc689167e192c5df8d771b0235c42f4942897ab368c59f864b1b06310c5ea8da91b2e1a342f481df0976488a5a2c64b1d024c6259fc5010a0635c2235c46b045a2d145e18b3f18ff2f6c5da4bc386ce0abc21b887e967f0fc45e185e518fe33dc6828b3f0c1d34162a885e50c96168c68393750ae2140c3ea8e8b1ae933de325935d19ee168c77593d698ff29645318a5725ca51625e1c68b0c962b2456c8abf1486140c63f4b4588d62ca63278ece8e9717bc3a5446b845a11ac3288311168911ae116846b16522f0c2a3854312aa128c21b860f1a0a3d142808ac50b46064c9d088170efe0ccc5ed8a909e8b168c3258f451492305c56b4f458b46064c32593a1102e1dfc1998bdb1472305c54a4d75947e305c55f4d05977a168c3258cf795b2305c5254bc3965211ac1168543094633dc5308a6316d61a2c32590ae965311ac11683f1178635d42a385430326128c59485ed01461a7c2808abf158a154432b85cf0fde203c7a28a249653128c116828d0c1e168c051869f0a022ca46bc8d05169215440ee83330ae21f4c3be4b29a742203440b87d70efe0ccc67f8b291dab15440ee85709aeb08b40518cf78a02295a5e1c22d01462ef62808ac688d708b4235865126ae2d169dd86148f97179c3fa47218bde197c35745fb852e1ffc76a456b83b248da235d357045a0fc42fd872108d61404345864b0ad633dc2f2881d0f7e3bfc567456b88a21404345864b0cae3a043e585e50aa215ac3c88953247211cc3e98bbc8f972f142f384a912a511ae235869f0a0635cc5dd8d6d0cae077c2a88b4488d72b14345864b0cae1f2c2f285510ad61e444a9846b0fa61f942398bbd854a31523e5cbbd1ada179c25d89528e434d7c3908b6b0d16192c3e592ef185d1f2e7408a588e43) (ReplayFast.packedGroup 6 0x774578472195a21c845da8b990e96342a5dac30508de2b2a30ac3f10c2a2b22582c30508dd236e22e8b052749220e2368a728e43324c4418c6c8c2b2b4c56c846d8a161c820f0c45d0b720e1c2c3846b274901be05181e100de2ec45da422da5424eb2037c0a30ca63b3c037822d185e07843458b710bce028c5d88c2509fe0fc430a9391179108b6051806f03c208b49f28bb111b6117c23648db8f7e19342f2868b0f221f4c46d836918aa2dae0ef81dd15e9236e2448e0b0835201e07080aa845b028c9f2822c8f7f2b3c27f8ac4845b028c5d8864d00de078434583f10c2a35e46c58bcf09fe179c5e4406f80de191c0f0868b0146194c1f88bb1176a08b4767861517b62dac3d0881d101a1efc67d93d70bda1af432a8dbc845b028c3298ecf03c208b401782af086e02e400c80a3176201bc5da86470d160fc430a8bdb01562dac3c8841b1a5e1f4c1b485511aa508b605193e504590cae93e82ed04fa08ea116c0a3176201bc0f08bb50c8e008c345809907e218545b58bdb1a5e4f5c6ec85ed044608b4320845f11b6489c15793bd01960324195422d81462ec45da864717b61e444078d5909461d9c4038a63045a486a6acc6471eae510c71f4d53a88615ba697c64717b620743df8cfb983e487c6144bdb94b213fc52b406f814601bc5d8c6532775103e3238e8480df07840518653176a01bc2f28551081e3b3c5d88cfb09fe28fc5ed8ac099f729045658bdb83be4eaa207c06f03c2103a3a3c5b109861d1c2b84bc383be2bba207c0a327ca028c5da840f0d1617943238791101e4a841f893d70bda158c5ed8d77095e2b42207c5510bca2f0c32b840f19f613fc5124cfb881e289a5e1cad109fe2b1a037c0a303c22ed4323868b0ca63b3c30a8c0f157e2b245698a7109fe154c32c806f0f223a1422692a1101e128c3b38bc2976b194c5da4c43957e13fc5644c3d8c8e3aba5dacecf17692ec632383f127ae17b434e8c4291b7190422f846127720bca44ac3c907860edc8f448878c7e0baa3b4c7690ce90786051865327760782441c6610aa217bc32283970b4e1fbc3ec85988e8f48d490a452f82064d220f0c74714c2028c22e84f9164210043a381e1013214bc4a294248a5f14bc326868b07e2292456e85e70aa620743f086450b9e2254572452f88ba13e420080990a5e2284a12452f953611741c3848902060fc44418add0aa61a7c29793b50bda3b2453b452f95ba1a7c5728c3d0e421dec297833291070e1c22e848911b61a7c08183f11796220c96a8d910aa6173c44a88869107075c5a8474783c2028c22e84f901320fc43a384011762220c1c3845d0912040c24284a30d3e13e432988dd138230f4406867519e7195c1b54c3d8eae1fb41568c3d0c8a29140eb8a2a987b292c0eb8a30910711744419424976311741c38485094613e4590869f07e2294c52e92d90aa620343f6864519f6298a44ac5ed27691d1e0f0868b0e8e028c22e83870912040c24284a30c8e22549e087910c2e3a3244ac0a3070e117424284a309f22c843238791101e294c96c8a5c8e8f179c051845d09f22c840f083870912040c24284a30ca61d1c44a88dd1382291451d8a4b0aa619642f787f293831a5c76086c091bb18cc32a8efd0cea074c8a748db8a8e21b69d1841a8e8f179c51980a308ba13e4590840102b2026471a878c86d7196456f41e18146117444a81e114c22b5c52481df06d6117427c8159182e117427c8b2109b10dae2428f2d06d2040c67941e1912a028c22e84f907e22ec434f8c3d1642078454a8a39151a15440ef85b10ae21f543ed87e11026173c2f693b5142a2a720f0c895176230f434f80a31d1e117427c815916420b341f888dd03c2203446d836b0d9b130c262898a86d7396c33b85b1154d07862a8845d0fae1d5c3f689c11b72173c0ea81df03c209ac4368a3b27d616c43a393a706d20dac24486cd02060a6c15448dd88ba13e45908aa511ba2b242a385430326128ca2993b50cb62b4c2f685530fe5237622e84f916422a9426188dd25b22b4a46ec69f101a341c3f6875707e20a9c31085cf0bda4ed4a278ad891b723742a18895176230f4051845d07e20b3427c81590d3e2c8446e848506d23cb40818cf303be236c2598ba491bb128c60b88db91ba236c0ef89c1101a19dc98b85b11a5d270622e89c091b7154422e88db174a16c433b880d0fae1d5c3f685710ade36e42e781d503c20da41b5826b09124fac081874705520a6c3664b4d83ae2d32679d3d318a927063eb875718aa27041564c3d8d3e028c22e84f91642296c52985510b6233ec5318d53187a130c6794d5388ba13e45908a5314b6154467d8a630b62128c6794cfba76a29742f68cf78cb21fca679ca5b0aa21a7ca1a93a0987b028c22e84f91642150c22e848506d215441f88c030b624e9c3ea87db0fc2204c2e785ed276a30c425993a0982f38e42a34bb1912a2ec40518c0f08ba13e459086470d161e44950880f0fa62f0c5ed84a3090a0da46838c5497872a945e184a30986150c5644c0f8bca179c5214bdb9cb61e4c9124bc3a782489432c8792976322545b58a5b14ba1a2c7958a4c96430df49c78b0589122bb6027841a93830da4081848892ab4d3c15648838026000c9c78882912b4e2c05148879b3219146c8446b88ba016418ac0550911))) (q (ReplayFast.packedGroup 6 0x3f8a66bccdb0bde335a4b8c9710a0e258a67cc4530a1e4b42675c5051cc533966d48c8099c333846758cf909723432670cce1097e12ec67249d785fe275a9a2c50b0a1e27fa775c4a51dd5281e2838a06a67f015c08b40f781ee03e4321532f831214a2992c8bf0b5a25a298cc933116216b44985313a6662852946c1fd251936465a881fd1b214c2e3398a1506d536ce17f8db29cc7398c83152f58d6e190a4f8c4a913e125560ef8954a5cb10e41f649f9895227e24f8c4b713e127ee4fd84ab25c939ae7358416936312a425b89b093f312dc4fc52ef895212cc68f447d86da2d12152c2a508f927ee4fd84b51a414b9625389ec936f2edc25589b68aef15dc1534d4587da351492742e383be0b8a96cd3e107d14b5605b80b506514b4e20f8db4a58b15442e752978a1e4a5a960c305065d4a5e2299296a57b0b0434052b580e63f1a931c66124c61aba877d0ef049939ae21a8e6aa55f055c3d1446f88a611ba951c4cf0a9548063249200a5370c7430286bea523146436141c5838a15c2936c37d082515ae32e856aa4d70ddc2445263906a12722b5c5510bca15aa898c6572261209e41385709cf71acc73d8830a403077c14b92008dab065436a4e83895e3a0a2b5c5b30ad549663a6877aa47717a42f28bd2a4734f6422248278fb6209a2fdc65d0bf548d604d939a88df19a4091846f09d548965a688faa4470aa43f9849ca43701cc11052018cd2328c47d51e989a638f28b1c2c110990c9e14b8326870b077c1c24bc383ba2f0a8a7c2970cd21f921c2c38516e544d62a787fea25b133433f5119897a042c3c88c2b0f5a4cfa88ac5510ba1236e0ef88db049542ce0ee90b2968b1a2c5a250ef8ea61f7a4cfc1d9133d42ce47d934d265d42be0ef90aba8ae4cba83ac553179941760fe859aa0b74adc21e882488df11bc24e4f69886a148a75cc5051d7220923f0c4530a0e1f843a84f57833a0faa7a2c64928593ce608593129e57013c08b4eff8afe01640f445d98d2e1762775c4ad09622782774c4a7095627923e5c68b0f953a0e32d8e8284ff032c13f936c9dab03f40974ec988de487a760c3f106d2104a757c4d324953ab6229850725313a36015802f08cd3a2e085942e9d0f02e42944e858f4220bc3574bb5862e2ed2411c65b10464a2a72dc10b1dd13946301860e9c4707045e44dff898242ca6f2c5050d81376631b86be9ba74a4433a4dbd821627b26dcc6030a4536a664b84b918e51b7636e847a99e30a5c32e82b899c333846784da39b46302c61784b91831368e6d1905d09862ffa6d1cc03097e3042670c4c319c131e663c84bf18d9365e00188549b0730d41754d579aae1294366880113f5355e6ab84a91b05363e28594169aaf355c2598d189b07129c6994d77886a10dc89044758cba11d26acc50b0a0e309a6a9c647215534be17682ef012e30d267dc095012e0bba61dc4b70966279261ac29f054200c25dac2ef05da025c31b8bb49857193495e4c17a84e2e62604c31706912fe6346868b1b012f26139823a976b0c5c95182ef04fe1afa2ecc2eb0bb2190a5ccc3170d81250e226862312852c8631a84810cfd2c16a1c86b095b7075c15349c18a1e418a4a9c50b095e37fa4a1d0ef0911237693381e891b74ad43a7488383ae23ea3f9c7570f6d1f863e187b925311d1e24d846f8f721f0a171ca1505bf48dc40686211b95071630b94568147453c33b40238146071401141e1896e28320e2c0a31762028c0e2845d09f2056460b41c580de297c0e280a308ba13e434b8d1305be2094171806f1762194c76781e12866026444e8acd15c62b545238a9903be1d1c23781a9132e040c28581950912446489683890cf639423a3d3af15521cd456d81eb095a0e5c8b5446f95322b340d489970a160654830911908d604420e2c0a308ba13e40ac806f0ca602642008b21128607149da89c11d9e17b43028655019a11bc3a38c351882302461d854f0fe51d1e22e84f916424c9c1b487471b422f4c69f8da51952077c2f485a711f61f569a68f4a8e8f2b6c56a87d5148d11be1c38489090a040c2518a5f11ba2b820e2c06f0146117427c8b2112861004a1980990e8e2b34237942514be0da457181c5095e12b469f47d58bd20b3a0e2c689038a1f546d08bd31a7e36942f481df24d91f564a9874b95aa17a4523446f814650cc22e846e8e8f11741c3846f8912149420d41c58d3e2b6c56a8a4715c22aa42a7865f03be1d1a037c0a300de07142658542838b028c0e2802288db114c27440238046194c23682af005e00b400d836520e9071603780a30ca6117427c81c50cd62702236d3bb1d9e1a720e2c0a300de117427c86531d9e078460780a3038a01bc22e84f903c210041f8846f06d218542d1846d274e1f543f0945914c511b661c8c2908da30ca237c0a300de11745d881c509f2078432986970d4e0b7c767866f07e24e94235874b14c6374c237830511051d2e6188bf917be2c146154721860a1aca0e2c0a300de117427c88db07121004a1981c50c2a19e49004615a842183a0e2c0a300de11749d787350d2e2ec427c86530d4e0b8c0f0861505be3b3c33783f10c8650ec0e2872103522e64441846f060a2a5c3a58f3888df11bc3c9850b22c52e664cd8a4b153a2ab456f819503be0e5c88a472188ba4ebc3904af183be) (q (ReplayFast.packedGroup 6 0x19c8cf82b321e501ee0fc8627018a0304249807b0a4624b431b87f70caa19d440687ed0c4e18d427e83f1081249e443d8899113a3b7c437407b83f20b3c15b849300f6127c0b886350182007c0ae84f882e302cc009850d05f202ac43b80030caa19d440a87d1048a14ec29c80db10161ed419682971cba4d9c021817102da222c229849d25320acc0cc424589fe222a0b8c2970caa19d440587610576397400188150fa220343ab832d00ca14fc9db868d09fe14e420780db02e21adc81b8ff1048a20620b8c0030d1a1ed43b087c10ed61d5c323805b052e0ae415d859b124a114c90f875127661dcc6dd849b11ea0d4c213804304ce05c22cdc1fd0b3604e40b5928f00f9166e0358065200e165c80f453f9226258414b859b0571143631387150d4d0666034806503323f52249c4af059d01ee15b82cf03f2124c03d449f8c4e4eea249c4af0caa18d433a880d0eae21dc009801f0246000c42a934926c2233a187c5070246216a0ffc29905a901ee167807b0a16229203dc505059e141c03d932512c101ee167850d03f212bc35482b70c8e0cb432a806700ca124c33a880b102a1d843da87d1093e0e5c43b8297057a4bdc2c981fd03fe17ec347869b1b7e4d9c18780370ee24e1403d8079027e036429f4493859e141c2828493264a01ac0338069218e244c2cdc1fd11750ade167913d219607e428284af0caa19d4409880b0fce1d842cf912511c623fc32a82bd056e188417e86c30bda22a42cd459f8caa23fc4718505092e43a4257867510161d8440987e70b3e0bf418b88e7288f0a7415c459f8d8617b42cf88a98b5a22a289ec8e300d601a40339125227a431c091884aa883113c24d513d859e07e489288e3095e195433a880b0ec244f43118495057944f632a81f9059e12bc471867510161ed494c884aa24b238c47f90e983fa22a2865c2cf018a0304035806700ca14a4482850b219643a4803884b288204e41a3913ca1970b3c482850b03f212bca2682cf120a142c0348067018a030429490cb00ca3f544258139288e4492a26c8ff1c8b165c722494b80ce0acc86c41f9859e07e4481800f0cd6142c48241f99296513448e81f912ae019c00f801310c6045c26a8123021641429c3c0d7033306649c38076a89b003c335944d12e24c963138635264925c6167850b12e15156001896ca193142c43248cba5ba232a4a5c2cf00d601a403380031142003c335893d12da1334285905512f2232c0fe894b21914c9649684f8a0ab01ac034850b092e123c4bc88cb03fa46524b6c50b128d25a61c18f0e92cb142c4be492d8182007c496493d8a16247a3b4c50309761da248ac06b00d245fc47cc497230d22fe09a81331f7d217634782990da5115e1ef8488859f22fc48a82cf12da000c49e800f00d601a4033885d024623e474a945508ae252e24690c691f30b3c4b68003127a245442e81230b7e01a40338065003e004c4a588f9022e042c82a9047042e3dc222bc2cf12da01a40339455218a19ec86442cf92d219649928003127a0b3c2dd89650ce6204c39f891508ae485a98ec29d05fe0ae2167c9690cb24c94167931ca8c717f477a42cf800624f4167947d12c90b3e001893d12d219bca3182cf06fa07e2a31c003127a01ac03283eaa19b048c86642cf8f56000c49e8369059e1a7ca31837d129551f6035806518593a9617b8ea4a097412c2c241f983f2255c252896ca58b179496251158bca44529efc69126692cfe9ef8b3e8d9f176c36753a78bca4e9a666c68919994e463269390a697017c9a5547b878200ec03b547980964b32611c64918453ce67ca82991e7151de33586bd050a2092a3ac4d71e2951ce0248082a8e3146c2a3546f8346514a766c6031d9951b630286c2a8cf100427b545f8d221a9aa2ec5191c39516613c92a8a8a70c6c18c80cca8a314542a34c0985ea3022a27d0851fc604d486b5265a4ca4e823fec5090ff95126049841981321062a21c5ef23ad50f604a809909f935ae39a841286f715641bd857e9a87350c2538d6a99cf339c2f78ce8a6634c8400e4ce5a6621b924e1c301138531b66368ce4a877156c0f285808483098c1438240921b142c4865439844a092287ad0f51f6651247bc53c9844a4e2c9e485d0a86b0e1c20d54338596471aa17cddb172d3336346868f199950b61bd845f09111ab63569154a853088c6dd54278d264cd2a12c095012e49f2a10c18f05d92dd6182830116e9503605880bd05254ffe05980c305253b7e2a982251dbd4fae29484faa7af09cc9e9c2790bbd4ef61398238a773013492253578aae16049ab931b80b215fa82fc0c726353bfe1b382ae9cff010473f41c1838208fa0e1c63f03863bfa738c02b1ce138fe3238e3e9f0b4ee482f8f85027241429dcd3b51f3604fc85b53b5826604d47dd4d7388a63212620cc4116e1138e271801c98f3143c2858d7298db31e42618c6c8eb31d641534dc98c9a37229d6c5571dea178c0e0935ea757114c2278d4c98db31a463684bb18e54be632b92f91db54e961808c48987700dc03b46cd8d9a30ea9c7c1d7048d086e0eb821aa717075c3b953759686376c5a54c4197e60894620537187660f347ee535f8bc6180411c535d974a12ec5d053578aae178ca0785808bab191c2ea4da9a5c60072362c6570d8934368c2915b0426) (ReplayFast.packedGroup 6 0x36f46054b458bca2d12585c6510ca62c2a505c4bb0982282a60bcab902162982508c94b0c1d0c3e022830e940f4d145038a10952f089416c49b783ba4c4a4d8c66720b925f62fe860e92f3462486d82b32365086e9aa821a92e3060c0be8c1692db0ba427985d886cb0d9427882ae823713f408d84f6838b077c0e249659f8a0ee48b4496383ba07124b0c0e3034d256e1c38484929710f4a2c493d860e19742d6892f25e6285249ac189284124be0fe944680bf017402f80631f2d0b8e32b85e905c524b63299146924b142483144e389c60d6400e42d3860e0a74169491f84620bbc175863f01fe20f42f1491d81ea03e427c491ba35216448bd442f9a2232cc1838c64800b10bc002470582da036c38249138cce07f498e4905a4420bfc9654903a8a61b0247fcb55160e077c57a48e783ae076461b48e391c62f840eb8b8091c707740ec8b5e91bf012c46e46f78e621bda465c03900ed0c4e18981450272435a03dc8cb028a01ea465cfc702763e3a463c0f7022122ee89b8238915342941da909c914b05ac09c9386914313740af489d866e1a9a373c1630dcd226601a807685ab0a7416a488b8312057243dc18d02611e6e047808d20450aae155879a8f171e2c37c4877959626540ca8a9690e72ab45518509154121be06d8dae90cb29bc51381fd159503f64bb822701fa031c0964863844e031c0984433826204bc05a801701050d7e219835f074914e654e8ad1032a266a21fc3b1087d10c621884250a71217e02f80610579216e20484fc90af145427c48538506089a16fc10b27b9071616f861303890b7e16f8672909f141c79745fb8c9a17ea425c41f088d212602c81f0908f12bc73d48418c924ba43098611285520e64d889b690671f9c4194771899e19fa3b2ce3d09461e847b0877b1d711b562cb858f238d168671281a48b3f0174726459b806e03b406b815119ca01da286c0ed02d2054211ec23d0472073c2ee449386721a9a187c34d07560ade239836e840b39cc730807e83f3155c2ef41978b42127c15e41258bfa177a03dc1392185016e0b8807b059e01ac033887700b6049400792490a0a1b040cb82b7032e003c167806b00d2124c29a81f90246125ca3441f980ce43b20cbc0c101662102092c2cf032e049443b8123108506b68c282b3235d065e25781ac824b016c03382c721ad016e43b817100b621cc092812300f6003c28286c105fa0b3c283866900060a5c15d87630eca1d5c3b587ab0efa3d240cb89371276117427c814903fe24845cc92c71251065e266906926910496167800310aa133442b884b119e1b22062d3110ff1016e25188770cd24dec26a84d90a1a212c4318297214e20343ab805b058a214c47d8125059e4d9c08190a710161ed440687c10eae0314060806900ca250c244845d0a46216c3468507243e1ffc0cb91bd09363f948c384270b2624ba092c38310be0774423405b89461434431884b09b213549bd88770cd205c42cf805b0b3607e202dc877024a049c0b882cf214e20543e8880b0f6a1d8440687c10ed61d5c4258297107219a403d80c50182016c291830f10b61b045cc868d09fe114c90f82fd109e237c29c853b0ffe126c213835519e236ec10281b701b6099c02193228b37128c2cd41f99096194c0fc93bb109d167e0b884a30a1a218c853880b0f6a20343ab887710960a5c26a84d90cd201ec97b82fd0d82141424e89430b37194c1c1885f212a49e4424450d8a1a21ca29fc2fd1bc914364508877052e05c426a812309b2128c03d82cf245a4bdc406880b05fa1d5c3da86c10a0a4a641be8942892701ac03390b7092e44ea102c65b118d07e6251866f118e13540818f2282e305c4102849303f1127e24a86d289274fe410241f989460b3c853880b245e03140608529092607e4452449389460b3c06280c10a52229403580690a1647148c38e45123507e6034850b03f21aca102c2cf040a240c482850b001d08167c8820502e20b3c035806900ce19342498669052e048c001849f001e142c4b684cd12b6113c0858f491c3e413482387a90da6164c4bc449f840a124c09180c5018214a4167806712ca0b1c86c44939f22081406280c10a520b3c059849312ca069c0338fbd093e418409c9052893f04d409f90b889270b3c49e800e8573198495386b2840b0b3c43190c9001d05c67c880c5018214a4167806b00d2019c15c8689040a191c32b84931db6202c917850b0d663e74902919f21e6495c0b8826d092a39140758177026a04a447a8daa8927124c102c2cf0572127c28584b10409127e15c8f91018a030429482cf00d6019c285800f1f3a43cc92b813510c50ae67c88905059e019c032886509623e140c982b912fa429c40688150f561f447a4895b1e5a25c4797896285730b3c00782b912790ade247848d0a6642d20fcc94b230d01ee24f866b001e01ec16784b1219106b6258886280f701ec0fc8245056e003c48e82cf018202cc0338863035a0b1436a42b7856e127e0fc88a0856f01ec0fc82b704890ae6285897900d2019c82a88ca856f0b3c285866b123e03040598067035a43240ca8123216219ec85b4245859e24cc007866b0a1624d20cbc8170efe065c19941f980f602cc06081ad108619bc162801f002604440fd407b80f607e4337866c83330fc42ee417180d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec47a5869f08f1059600a897d2526148203fcba11eca2cb200ac60f0bfe501c007897d002a01fc0c480cd01c20594293841682cb01fc0c480150c1e17fc4be85db0a5501fe9dc800f0c1e17fca03801525520da4251800b0bda14144be81650996176c295818d02ce27a44f089ef13c6199403f41678d26128c4be81671a4634ac69e84511bb619943d487b5093a048c63a41678946059c0dd868121ea195408186af105e1eac227847a8377128c0b3864f1c0602bc357882f106e1eac3bf8ddb19c6113c1999263026611ea0b3cd1708a6498c0918c6882cb25f412c8520815f197c3318c7080ff1abc7a38dda801711049dc800f0c1e17fca038dd10016081422080152552059403f83bb07663ee405784831f0604cc1cb8994815f183c6e8800b12fa059c0c7816500fe0eec1d98fed280e081422081891f5220d47e8859105660e4c24c849501e202341b484a300c617b42828ca718fa09b4357882f0eae1eac5f181bb08f60434057820682cf501c30785ff1ba2002c1028441002a003c066897d10a905960b38dd1001605941dd83b31f3105960b38dd1001605941da8f9e82cf183c6e8800b040a110400a85ff280e003c4be818d10aa033203fc00f0c1e37440058205088200540b283b512fa01fc7f98dd505224b5203fcdd1001605941da940700fe0acc1138fd680ff183c6e8800b040a003c2ff9407088200549548165076a3efc0b580db1bd637a4210806312fa089c7eb826d02ce3eb40c48729019a1e340708f6f0b8e022c02b93651f124d4403f416784da018c0469365072e125424c938d0402081c0d988f50e7608820b2c00f0c1e17fca038dd10016081422080152552193c80a914301ae474445f925b1baa059c0c6818923ca43c488881390dde1dd493786e902ca410438393cd22e21c4c113919c82cb03c409c80d7006a059404e82431d224fea377c2b304ca46720b2c0f10de61bbc37a935102ca1cac3ba8e6f029d22fe3078dd10016081400785ff280e110400a92a92286035c4be80b5051e038439482272082171c8ce803500b2015c8b890a5042604fc6e04855873e176c29444419ba2002c02f87cf076e47dc1d79014876f0ed41d48ffe840b07dc0728083009a08141db83ad076647ca102c20523ee0eac907420587520ec48fd400b8016003c30785ff280e017c0fb90091d3a00544be84410f1a4a7c3948015019a038481e92a9227e40242828227232e171c00b805900ae507c8b6909d21d6084c45f89a1135650fc1024729899614a22e3c02926ae10241cf4029871e0d6420b4015802a00a46e69023071d1106005920300be4024a03818d031e060c0c490eb221e089c8cb80d902ce478489f813901e2023413682b30b8e4d2c9a884411e011c1e3498e028017017c0054481877e47fa02fc0e50109002e007860f0bfe501c1fd92a912fa1a4c32781f70016400c7db83bf01b63fd424085210a5a132c1cf852b106a37540b3818d03123f3c7f5805f1f2e3e9c13682b3011a1c1c7b58fdd1c06417c1218e65022a3dfa383c41125a64002240c4810bb7003c28b925b01c2102420b448192fa183c2ff932f04b3102427e8b2109a5002e349864f0d4e003c30785ff280e0fec95483cd22723a744be85c30e5209642348483090214a42909097031a063c0c4813f006e43948ee84fd221a03ac2ed91a5021e002c3834259801e183c2ff940707f64aa489c8835232621544909169126e0e3c1ae8359082e178c12c8928926f035c02b8053212e40e409f8f771ce524a61c78359100e105a490c05904b623b61c7802f109121564be8eb304b64d5c20485208e53003c30785ff280e0fec95483cd22723a742658729232620d66338eb326720064017838e8e53132c1e68e9d0946183c2f6850512fa085c394813f0272425c872805724991ca64d489a31356197c22786af106a4b42007c0030d26344c4be89470e52003c3498855099624ea42ac94110aa153c49f8cbb1d65215649b897d128e1ca4033806510aa466c47690f5121e0d1449448ed8d261ca44be8947089e192c33086890c1e17b43278e030d5e20bc3ff93ff11da0a6417b89209277193c9258e03121e24a6a1f89288e53003c49d86810a0a030405986930c9e1ca42a3493b8a0a25f431a8ef30006251c287893a801f25f40079455059d253625484af1299417691492ad24414156264854aa0a70e1ca24504d8132024c1bf8414817f02fc05d8099012a4faa825c3cd078e4242823c269269540de2d183bb1d39408e05f80bb2612132c291501f8132025c2f1500789060e3a7f8c097012a0bd41774fd586fe16ec20d93150b0d3f1612881249f7b1cd420b42a3805e00b41514f9d89b23cfa7c8c38720953cc62f290b28c2f4e9c5b787df0c2e3cc253fca830a0629fa445c4fd111613da7c7c2f704a609dc93e818701993cbe55c8503159d3b7e34f89638b66258a75cc50315653a5e018815b1a5d373604b80991b990e361c68e969cf7156c0f28efc964b084459285de9cc30ed476241bb836606ec1534e4d8842111a614cd5f03ba2d025b4cad903ba28c25a6c65d25ce23ea57fcaff185207645b44af195e22d345e246218c420a9a722c6510ca6354459d81dd182137962f481c49b7f4c3c2b74dbd8de239ca6ddc54f260536be06c947a9b5718ac9e94cf19a42) (ReplayFast.packedGroup 6 0xace8a49155056643020b5c16b033534f60858a8e8ac3282c2b0929d27dd18962a786650c4915de14c85769a731174204811b091111f62f2847c8b43039c2d04d2b86fe161a585c43516150ffe02b83ff071d348e717927085a302dc1684d1d8afe0164a074d178b763aca644cc890d81338e17f830719d91c260a0886f0e12337245fc26d042622fa65dc7910c3215ba658c0f502fa057a650ce2f074131c629c81a9225531ae2f1841104c531a663c8d98965b077459682ac98c319ac2e04c29881237b25f1c4bb1879157e2af8730974343bc2b84b9f9da6160a5c8c23105ee098a5c5c64d247d2dd618b905a8c0318046ee4b378c3248da596d34d0ae52c2e1ac82ae941700b400d811093d3042c52c481b9416206a4f1d0d5210604d47f049df8a1635ba4ebc1891ed1274ea2789d32092050c7c949d3827a04dc7bc45c785ea0572189c3130b8d27461be848a8e171c2c08741f3a4d2220a0a8c1f302a1271e183829d024612dc97c49c5844a0b4a4e1c1d31df90b7e14b82df101a48b24d5c18f0a5126a611885e2934300c42af82370e6310242f14723822a43d22e6c0f502bd080610085cd060a0c1c4e943f780923842003c42301aa13940a88723266e082c37a83f7000e027a375c3a70e69037601d83c101b901e610981b3007201e40f187310dd52606026924e927f155c2c2493b89ba0e7a49cc4f9055d24a635e86330bb9248620f8444922b035c0a280768b3f0f3406c84230b3d23d61b08488917f03642cf485580ca03940664835811e09a49b2407981b201e21b2c43506c920661eb80868eeb0cbc7a88ada850f1a2c143473b898e130c4f944c5931a264425d8998898313042628d508e532d0c1808b1c885f10bc66c82ff194d1bbe21783050602314a2ffc5ff16ee2e2c1838b9e8bff2dd45c482ff1721173610089d713bd080610089d08b8f44ac7d9813d2161166e9148ca08b2b31841838cb08a4f04f40a181452085081e17b82068883260451e810b14650a1e346868f1991037606c80dd109500a614680290a4e0a1c327828d05863a4c22085950e751106146864f05860a1c74985cb1caa0194248848f1e123c640c184408b2b020424cc1530835110621c8834850f0a1c014828d087e149a143c193051a0a1c32782cb033a3c542a585ff1d7510fe0a983f3a60a106a143c029051a149a12ec421087d06fe1378e4081d703ac9a540298c9e0a341658028815b023c8234029815a094c04980290dde193c3298287051a06fc79587291dde506c72a825d0bfe135478a425d87e614b409a80391e22036412e8f150a861c4c954842100d63c221f9c52d026a00e420e8f1101b21c4c78a825d80ba14b42a08f190846165478c8179011e1e6424b826904ce09ac48a8f091e0a3c8421d8e7c837f02b401486ef0ca60a347958e930e5204fc3ba40ad8882036405686a5005200e4327828d04860b2c0df809d0de64e1403c82130b8e3b5a056c64f051a097432783a70ca60a341e582cb28e900a64948939005224a414681bf088224a449c865125fe02b4377828f050e0a34121841b01b2193c32992f10e921be4165933f0e521ddc09a84471caa10741f94441851a193c12ec2cb1e2106fe32782cb1c1106c642585cd0f46055c1fc40ad850e0a3405680d701a23a249e68dfa815b23d405683a7036209747618ecb088239820d8c3a700523b2c1da84170e6a3b12014c3a70052106a056c6ef050e0a3412180ad1d963a8c9e688bf25e23852056c8f50dde0a341218929124202b474d8e0d117e2062056c64f051a105c42a865100b207bc0df81b10042194c12784990dde0a3412188bf24864bc47028e011be2099c01b80770dc61bb43a187770452207c223893b0b8638640568df724c213742cd493b903e111c70c841d031220d249cc28d124124de20f921891eb23d4494c28d04ba24863278db691eb0da420d48bf8ca604fc921872890ab0b2c74948358ca21a94147878d029a024c98046ef8dde194c08a46ef8dde193c14682cb0ca23d8c75d87290eeb194432993c3130607744bf46ef8dde0a3432782cb0e520a3c09a813f1caa4974749473b8c9e41e2394c64f059638c22e4c54b0b92150a389c0d91bf91bbe00b828f051a1bba2ffc64f0ca61c4c2ff84a5095e30622ffc7130c9e17fc72247138ca2193c3898e450952362c0ee8b508e2719443278653094a12bc614470788760e92377d24f0a4d17fe2548c2e8bb74f6422345c78422319c13145278c9e0b2c6e74499805e006c72f444180a62c2a014c6510ca60164014425984b2457c8c482131fcd096612c8217042a3f0212cd14904323f2a103c2f1030e0baa102c995156a042c52e4201938627120e1d24114c506ee0e181ea80ff01fc4bf41678bd20db4a17416586020c1462740af8a06288a03fca27032a287a00ac3052749003e229849a8017003c30785ff280e002c33f936f255218d44be854b24be14a40c4885a8017002c30785ff0bda003c25180151bde05942658167015e141435788310d1201fc4f489e113ce271c325844f0a9e453c4dd407f8a0a1abc41887b9105e1f5c0dd89391a3a346c63492971a2e145c3c6807e83771eac2279263024606ec7ca8bd8837714049498c6a82cf37bc4be8d231a7a34e422789ef166e30340ee85a902160ab43ad875d0fb6)) (q (ReplayFast.packedGroup 6 0xc4c251865b26ce0a5c48742cf8186251400181ef0326365c48784b7280648a2122c483267d07ee033806521ea365a0b8c8b122ad030e0f780c3018205c40fd8329048a0b3c1829380859f000c03489411e9a22ca122c171288907ee02d81711b2e492406080b30996466c0d281fa82e316fc0b880c30182213419481ef109a01ac0348003121e251c18288bb123625020b8c685109a05c20f7c931059e01ac034890b03de09148ab91491163165c8b04245a6fa09142dd88eb116107be009802126fa07bc122c2450cde4c64167890b00d601a483c490b9266242a464c44f119124ce12282cf00d222c43068faa917701a40338978848b4df449982cf0b7e1a141228680859f2d6445d82ce96b314b402d48bb85964df403285bf099e3e5a174c64305d222ea430c86116b236742da8d3a96b316bc2d48d3690c32cd45aa85a716b10ede1db901510c2480a408c3f1243d0ede40883b720112f7e14e829917bd436e43d90d9a7122092827c387209d432e2de912c84cf153c2da826688ff1a7c23f50b78b7a19fc2c1c6330b053bc63198ef092f725ec15e492f85fe24bc97987cc9e7b0a643ab87730ffe074c2a6858095ff4e9c79e92c495e32bc457f4d59957a143c5684bf1812a2fc260ecd59216e3072864c3d725d912061d68480a18f47ec90383a9241d027604e8448a1732b942878ac4a0530bdc17541ef8b7607ba04ed3d901393dde264848a9003489c24444c590021312672c45319dd337e34a86430f2f1194231803082ef1afc29540ad82ee02b21fac3f50a9515ce96c854a87a3490c99f858484cf1f6c3cb87e70ae60f44109859c84531a243478cde837306e4133822880eb143467280748bf3025c81440398072084c2fc400581a200122f8c5f11eee2a2a85bc50f186136362878d8ca16b16fc4be50b3a6664852858c31705ea0baa857d22924621b5a855c0231da1425684a8a2f0b4a28aa84ac5a90b662b725d2c4bf09762e921c2c38521232c240ec81dd16e541e68ed86d5231141a635f894b0d81418e19191ac80eb00dc06b813f00e927b63668d33096227b2830c417208f038441d5041846207e241dc4171076104a3ead23b179e179c6d0477983ba245c2d487d48eb32b743bc8ad70eb22ae42278a6105ee2a2414c868f0c9a4104312477994c20be454d87591572113c17b8a890532193456e866504b609443bc854d0aa616045708f9d8c1a07e23bcc68f0da61de4823832e8eb31d647ce8ad6a07b11840884f9d945e298417b8a89122e1d6c3ed81dd04be106c56e83690a9e16a42b947598d4a1a8c1c387591afa106a3acca2f070e1d6417c8efd15ba18f49a98d6b13320b2c02f92b31555270e4ad863d1df91d663ac8fd50eb22b7456782f7151229845558f9d158a114c28389c28eb340f417c8a9b14c20bdc544829915ae28bc0ee8759208f0bfc53b5043895a114c283941ca0831d7c48b8a2e9f3b0e1c7ce503d85f240e654d8acf032a26624e1c2990d1e1934256941d25a215342a787b715ae1d5c4e18772a04717f435e50078eae14ea800c68d0d1e2fb26fcc2ff1bf2244a5a2c64916893fce0c481609faf197484d4fd1897e19da65fc015197d1f3632c85ad0ce514ee3e6877b032a14ec963453f954e16b4510453b8a7e14ea7dac55313613e9e0c08c889ee304ec7b84f99957612fc55641c383862aea7cbc06b07da4df22f8c5f11eef3ddc7cb8a9c836b06d40d991789f2f0c1c5334c17982e26627bdc0d301390b5617f82d49eef0c0417f8a789edf0a640ee8f109ed32a3c2818a929ea3097c20d4f4781520442134c26d04d245da793c98b1b0b2a340ca8aa28937114c287849a98f30c1c359419b98f236120b4c16903351fee25387fa84bb036c12e42b18cc20ac21dbc3b3076d247e17b891e9e43179ca1c49b78b6626da13fc0c704fd32863158ca09133034444c479b81161e6a78ccf270d2a007434992829e2b0194a3c478f8c961e3a788c5e5215534162f28d049e13198494b4f058bce42ba780c64d229d3bbe2f48fb491b717a446d427f863209fa775c137276927ee4f089fa976b0bd45da406f8b8601ba774c5b127e523d61ab88f49d97191c3268c2493af13d44eb4ec580aa4b320cdc0d303353b0e088811500ae3cfa751c4290a6a378495788209d3b13d49304e9b9ef64702650c6330c7e18e46504e9386fe104a748c281044d2a664cb81951531397e17f8e5e9d134ebc31a8e949cdf4ce4633855b0b0139860918e609ccb147470e421f8b5a07f410f43ef87de330c1f644e183061382730c307053a0ae23fdc5030ff501c60388f649cbf0a7495d417b8c8e05ea72ac54f136139163b087a89c83153c2d3859891db16bc0fe919680b301644764053871e014c20b49298a3e24a270cc0cd0a3a181c4944d1b8c92192c68d4d1986fe3c3a4f0c4b3096e12a44f049f39dd63ba468c84b513e50ffe24183fe9c2b015c8034e119ce2490a706c1fd02460af2704c4830229381626581149c03447486281391f9537f63258ee09bf719746fbc647277d1e2e347829d0ffd0a963d5864d054a1ffa020c04106de1e2c04f4deb8c9a1e7c35087db0ebe37aa6f8c5e903be1f5c3ab8deb8c4215c26f4c7310c7a216a6eed3331db5373e281864d223137062618eda9b6f12bc8534d6f86021aca6a8c6710bc5) (q (ReplayFast.packedGroup 6 0x12dc4f340c18cd20302151c2a31a450a261748625062e3fc4144882516ea19ac74f828d176a062449448b18a3620fa42bc0ab08290a2631282e9051225c41638c08851318941748289062e3fc41638c0924ea24a241fc291107d0a2631282e9058e0c5c7f88c0905220a240d08a992522033241fc92915324a42400c317121e2e622ecc4f302be0a842ec463f8a2a3b1a174ca9f05d227cc31f864f0c4a0ba43358d1b0d222a944008ecf10ae20fc4584857921607ec35087531476215c1b4841b246a2882400c8011262242c0fd87910fa6294c51081dd154e16a47a548018cd617f41788e9f22420c7c34e85228007000c40045f9800617e25f8c00317e11e5e001879699d3000c7624cdf800641a2508c003142130d60018d50973f000c5cf460180061802614c0031f1d2ea60018ed29207000c4814b598006360a599c00328a52cbe001946e9533000c766494b8006252a4e9c003186926860018d2e92f3000c776437580060dd20a6c0030299255e00192a8928f000c7af49458006491a4a0c0031cf91e36001878c9267000c6ea492980064a7a488c00324b5033600180cc8063000c01848eb8006489a31fc2e90c4a2a9431f850311d634ca31fcd571556196c48885e90bca2aa451d82f18bfa3adc118863f0c6637b417889d70d7924460fd93c114a5243e6dc86be85d32a941748a530c9e18940fd844f1d9e28ec553854f240229a2174c98b05d22aac6ff8a5285d30ba444346d38b523cc2312ca9f154a29f431286d31a36243c488890b125224c62f28aa8925328840fd87912542245c5294911800619ac732851526521b0473e8546921f102c31246d3953e189420582e9121629f468d81fb1aae2a943698d3f089e17946788ee08da7242c0fd8aa90aa217943c8881d101e4c5c369440b800617f497d8409081609f4494878c8da707ec227865b0da60a64603427d8bfa10246149057047a18cc13e8e9e8817000c06580b90192102a42bc5e903f6113c79a435d8bfa1454434835d09be18d40928f5310ad242e2818aa291e3040427d48eb98063b7c59748cf83ba153c14b94612561189654f8d1b14fa2a84552845103f6294c5108299122e189455348c380060fec28d878c917f245c312c75f0c4922ee9a68f649167150c2a58e6b01be4fc441d801b24c122c62f485e51751221e2808aa08b6717f496445658f1615946ed45a58b661694599469ba3fa47c4272910a85c3194434d863505c11a6e00184090aae178c11b885b07da4a4c172838b06f23a5a343c3770c3b0e2445843ed8006216c0ad8ef308120b9c6a885e11baa0d66052841683f707ec3448aac84df08c444389a883f71a2c0fd8a5f04de1a2c0fd8d1f0d36187474589ea83f707ec1ac866b0c9e0fb4343883f8bfa20fa170c0031b9a155c35382e125250d6634583591551175e2d6921685c31cc41c5823705c2337a1acc35904de355c1ac826f09a207ec2fe8db107da1a1c2eb8633107f20fc74f45d78bfa415c1f6435987da0d641aec5150c7a18cc27b85d710d10d661f681fb0a2a17f4361812510d20b74198c62728bd0ba628a8e4e84df0fb422e826f09120e24174868b15510ba634381fb07da194c22e930904de12247968ecf11620d641ae8ed109fa145426c866b06620ba46f648b18006216c0ad89a0859f155c092426f87da22ec458866b020622cc2518483059e013c9cf826e859f0fb445d88b11166128c0fd866b02061174088815b10b609be167869b0d16187467489eb1a6209bc52f48b387da11740fd88bb11620b3c459840909fa056c76148b383521a2c4f58d31116612c475448b1899622c245dc3ed08ba0b3c45d8735117e145442b8f55058a3c2c78d84971cad22fe1f684d9117627b4167868b03523aa420488b291770fb422e81fb1da213f428a815b09b23b0a338c0030ce122ce54c8d30916314542a148698a2a1af241fc4090bc20b74353440b881638621f6c68d15410cc618e86090d7d0b3e00182cf07da146428d833087db1a341f6868b1a4e0b3c0fd883f0c6e18cc35a87f71087275c2ee483f8d1a0fb43458d271d4207ea38ac5a312f90fb600182cf0a3e1474198c1fb062e3fc494f42cf9d8e07ea0aec4091de613ec232815c84df401c15441fb8d1e29f20f4c68d247901ae00180931e5600c49138377090901a61d7918e800b09bc0024065869a0dba02dc44f1bf900862cb91d6800721a40018e0e803f45cc80b8213233d004e7d98fe50a6a3f82001c05b00060a34001871500d2019400f8013004207a408881fb00d609642648341119e4cd44618e270d4d07ee009801f022200840f480030e2a16ec46181fb119e389c701906683f7000c38a81ef8ca6389482a41178d1a37da061c65328bd03060918297244500e621180388007000c06093db213e152c02d40c180b6000c7078e3700d502ce14b8e8a80d701ac03283ec80cf0a5c7eb400390860304059806700ca007c009800308d2045c0d290f48007000c1d381ef00d601a40338065003e004c06181fb11e2045c41f89d321ea128c0c989e3245a203440b87570efe0cc448893491cba048c181810921a63e4c8628421117d07ee0fd80028187000c061895703f707ec264805a83f70304059806700ca069418941ad835a435a001ce35059e030c4a28d9703f6040c001806700ca) (ReplayFast.packedGroup 6 0x3d425bac827043e14fc33782c903522ebc8958f17225d209e10f853f092b29345388495143514f610f8a66892b15442f281dd104d087e29e853f1e3e12544c1853f0cba485450c88130e7e087a430d2610045087e5298073043e297224ac861092a301432e9215101a1d5c405866f059223ec9a481d302062dd44418f9108812dd63ab897f0d1634f45158ef10aa63d7c7a182fb08a628c45ba8a2490c33ebc24ac4950ca2197490a880b0ec23b3c43044958cba4854405876110261f9c40687570d160a5c9a48fd71f1e08142a981fd1ebe0af424a859c9faf1d5c7c7897f1a7b0c9c51149d983a63e424c4c9891a7a27627d9c3970b393e3e3ab88fb1f1e4d227d7c65d242a20343ab8a1f14a2220c51c4c05835219bc1648faf03a63ecc5a68c049f673ebc0e9865d242a20343ab88fb14a13ebe0d4866f05923ebc08a84db210a44ac102807f03fa09948c24c0584f630127d7c66f1f5713644e14f1f9faa14f203cc5bb1e3e194403c825b0d4d3e9e2dd8d2a9e2f16ec26c4079848616ec03c943b041901e62b183a70b7647542c3915f23124c147f3807923a13bc696d8fa71f563c5a29ec65d0a7e485440687570a7a3bc49e1934914b53bc652d865d242a20343ab88fb1a0e197490a865310161d847678ef09f574c141fe453d8a7e197490a880d0fae14f4683866f059214fc32e9215101a1f5c9d383690836054c1fe825f005300a43534fa7a5b618ec1fe848926a64ec27cbc5e717c511ee1b6847a9c5338a452945d5889e17527c9d35308260d947d84f8f83a6040c7c84baf975e299a778c993152a397c542486194a2260c72f8a4e90bb193442e45a58b4a2182497c659125d126e330849a966f184459b4eed8b763bb2137c2f704dd3afe2de8ef09d0f1564743496d88be49aa173c2e712d93a3e3458ebe9977192465d41b1883e06c25d0c5e917412f8e2818be29853024c6144e6f8e963a3a13ac2751cdd2cde34c8b36800f05d40034f5f8c9a51825acccfb16b13d4e54a8993032a2b225d7ca6f032a261213dc27b14b12e969ae8ba509862eba4a2ca6b0a0229b218ec31f063a25127a6cfa70d813d1e32d8df69e8717bc8574f27825e32ac2308486869304c49c4817f06913c6e55a850315953c2e1be876713a211847a3841a9ddb0e0c2c34db186fa106a463c50b118d062e0c6818b0d81363632e8659193514fe29f85a31b623632770c78d049e081a377c02309f510be377842e9b6334ac1bf8e5691631aec45849df8a1e277a64ecc93097631f2260c4c11b61303e98f8a6a970b068428b4b81981e2e042f28b84981f179c2f48c9c8e97303c3a54ed3803602aa571c6890d162b8a762c68b0bce1e42057cec5015e2cea725c37d24da3d0472545d3853a174a29fc53f0b5616dc5154ecd82363cb22ecc1890bb11f3e81b87cf1fea0efc8014b1ba6e23f841dd91c096132c6c72e8b089d8f306c72e8c829d8b140c5134ec39cba2d8a75cc50315a127d626384bf13e93aa61c385869d4324c42a44e978e0e375c35e4e8786f215fa73ec0a7082d3996a258a549caf4c5420d4e4f870e15fa725d28307cd0dd6017802d00360dd269dc4a91a7538de49885469c6b155c68c4e279c4a151a28bc5170a8d38661dd83b31f0536a6328860f1b5210dc30a8eb304b63c726d4c28d082e36a46ef437587f6168c1ba8ba90afd383e6a28dfd8e0e183a616cc2d00a20d7c20a4dd5870e3d0c4ad49798b0e0de44bc4dcb8c1e372c8304dd386024f8a2d8c5b11c95372e2f693c49b73365c41d4db1941212ec4fa4d8d981228a42d68ad2981319bc84a4b319b0e1fe46ad49c78d1e271a463cd8d1ad915862b088c68b4b3ba42d28ee918122cc211ec23d0bc1046e22e811a9b3b2f0c57e4d97816a3a1a6c1c37d07cd35463478a8a9a7712bc59d4d37a55634d612f93ce99c7435409c8fe099a703847354cbf87f6168c63a4cada556152a63ac5431422152a637c65709fe14246e949bd895212dc4de4c5b895212dc4fe42b58a1e0ad2624c4b7095227d2554c501157d271e3458cd292173ae456448bf92162a7a2b4c8bf138e2aa2090c509052e197432387fd024239a441785691b95271e53e89c713152c3e17c8f1c8acb11442b24aa985122ab24dbc63b25b522fe1448c7518de22fc62442b982460ae2090c509024122fe5ec89b7161d221e4438a9e802b005462d801519c632b200accbf05fe005463a440f862e3a7c5cc880103120a345da42898512103c55288bf1552213245fc40f117e1a44699c3411a252aa62d18aa88513103c45f82890cd634c674f86531a5f1a4444e423fa26e08fa554ca2114d2294c7988aa8917f22fc207866b051207ac15f84cb154a28ec0d482c1144207647939112917f22fc9f28288917f2a9445f8a7d08162a9c5298a21155216a47b74d238bfa230c89048bf8c9207ec53e8aa714a62a84510829908a622fa68fc5fd1d3e137c31b863310860bb22e9c2250ba5346e3488cf185f24b6a461c5191185103e207898a981316b469a4b7586ba1454855440f881e2aac5ba8aa4980b1364895440f83f62aac552865b096e103c2f285b315512dd65298edf1441247648e8ec293cf1b0c0c08320926302e406481a480f701ec4989117027a42b24b8c1d703b23012498c07b1f5d243e14c8f048c4b0fec59942e99a6e)))) (q (q (ReplayFast.packedGroup 6 0x42ee1ef85429aa319746fb817b1aa1347e17a83171a3d328e2a98ca29da7068476950af82f629e2635d0a31bed300e2578c028e931a3c540409d81aa027237bc2f7046231aa0f1c1e30dee1d22217c015072e10ba601c4b3180532b60eb8b4c964f4f5c6564895912a12fc0fd47298e522c9a856c4bf1bb53e769de8f9c876f0edc1f58288a13f054c20a5095a4f61af2834c04d24a2152a82ac73527ea1782124c24924b20cba660cccf094a3302304c6090c0e033254bc29d152d3a3e11291f926d23a3a586c669161940fe25d8564993b354c64e8df6a07707647e34351896e0d4281bd1a11abd407e0fe90cc961b2c347564f0d88a644d2652c6690cca3292001cf0d000535562548d549b2b36542528d66a0334f842a54f6d894a32020e5c20d0422072c0924d3b9a762d442528b408ba7179c2e948ed872e23b25c6c68d0d1e2e3212ac40904a93696520921f147d2756346868f13a935961188f6c9a434b941f747a7872e1e9a62acd65072e3482623c649188d15d62ba8c550a9e3692141d33926760a0a80bc68f0d16336a808c1810d81064620d804f0156104c05c8190a01f0264058883a9faf3f5c80f4c358062103461a42e98cde12cc1745007873e17227fdc6131f8d35ee2a68d7a9fdf3ae455d4bbd977a2aea7ebc63d28790a7e14f84129fa70b547e99220993b196432e8c9c8b2b28f42808a3e85ff0da469c416585fe05942ca4fd3844605246f44dbb9536065456748a991523e225cac6491b75059e0b38b949edb49f40c385cc9d0b031c11d818695db015c57643f38f2a0fca194c2eb0652061e175818724f9353e39a8cb50bb90f3e1e78f6c9a1f4a1c3074a079da2281a668c4b52385326606593ca8f4f153c2cc87a70ae127ae6fd89ea85ff334468782ff193131a63448e8493bf277c63448958d121a346a74481890222547e991f7076247b2240d0c7090247cc1d991ea9fa70ef41d592029ac7358c55c453d8a7a2a3a7e7d1e31fde0ed48ef4fc78c9250aa6bdd35f0bb93316346868f199525be346868f198925669f68d7a929b25344ac84a512dd35fe20385e293bf277c2838d7e98d3277c6c9419b98d2141c0cd41f7996a07da7dfc57d0b813d0e32e8be29e3f179c61e43cf9e8640fa1e4c4e5201d0f0e7e38f1f079e0f0c1e48ff89f3f3efc7cf499583fa26527e6c73527ea3bd27e3cf1f1f8e0f141de90149f8f3ffc1e591f69f3743b48708f9a9e3f3c7c7e383bf078240627e3d011078e483a7dfd0f10782438a7a1c3cb076a40ea778cef11e853ece39a92871de93ca6108885303f13c2e7948fca93db3c2c4f64faf890a414c4754f0b8d9a3c2a7c9d185027a4312672d0bf19c93e3e7e783ab1f993e2e7c5858f0b2247227c5d17f0b1a462a7c0c01b07413d460fc85c09e87470c7c58fe29e5345fc1da91829e3f47ec8f983cd1ff53c5e7e3916f076a45aa769c1a315313a6e8ab83b522b11f3e3e78fd29a7f4bbc6b384a71a7d1f3e8c883af232901a603483c1076a4632034c06923250ede3e783b699bb337474d83cd077e3f6a74dcfe7078246fa58dcb1b1da5047e74d811f21763f82785c4ad096a283a778cef11fc20ec47ee4ef187723e02769cfe723a20ed48e34ec19ba24a1c8904ce599ca46ea6ffc1231621358e2808ac4823f047c1d48fda88fb192423e4d3da392462c2c891da99cb3f8c1d791c299bb47447f083c723711cf639e822099ab3efc96b8fba8007000c7c84cbb9186151a001d053070e50b420d8051000639ec05580b9055e4a522b9c54308260fd4996432589163ec42b983f50649304652b850114a93016512850114452ebe3eb87ed274e3b049624b7595522aca566cde514692ade9d1854a85070a0c35f49eb9ac631ea4eccab70a062b324dec883145926ee339880d101e1f5c65d45658f5615920f3cf91070e39ec0f380029347011c7e549918bce354a436c5530bde26c241cc86d0a95209e2a98fb28db3114c7af43038cba19cc40687572692040c4ec8b4c857712a42578c10824f0c0c09382ba8a7b140454844958fce16721f4ced308290a7e1af83e8845f113c67241d585ee0a7c117927d040e1732077ccd3122101e607781d500f227e425984af13d62834238c37d1f2503be07781d5130903be32e853f0ce620343ab849501de1a2c03c866f1072179c6fd853d08e24d244de453d892a01e429f80ef0cde20e40ea89bd0cba19cc40687571106268a24ac07903aa14fc32e8673101a1d5c25184b313162744081934913050d46257899081df01e429f81d506a226f432e8673101a1d5c3378b4d2692074c07793c31f4e27ea077c65d0ce620343ab9349169a202c3b0829710be03ba1a8c4a306a23c2c25989ba86a3197429f8673101a1f5c25182972136040c2458369274e0e1c251866f09663c2c17441d5896e01e2077c0430ce620343f6868b0c8e15447948b6f03aa1ffc077835119aa33720f2c1e50b0901e603c8a7500f214fc32e9215101a1d5c52f88fb269228b40e981dd02061b647c88ad4843f077447d4079843e261429f853d043e01e450d8a35149a19dc40b877f10261cfc19981d7044204fc0514079843e14fc4138495149a087c03c869f1bfe29aa03cc53f043e1a2c33782c91aa6303c03c8a1b14d201cc26b854b20363f8a413c66f0592209c5ba8ef1070e) (q (ReplayFast.packedGroup 6 0x2d342b6856705490b8e0e28a9114da087c9608b4a858b20340e28079017e08e40bbc2f704623b3c6d5862f0651059e67a8c5d0a9e3d7a08bc231065102fe1fd84090c56097c20b405380a602fc08b81670cb619ca0b3ca33038a01e40908a3f0d1a20343e0880b038a01e40908b7f147e28d45228da50a9e3d7c2738e82822f071403c8053017e04842f48de517b611d4877811682434bec2fe840b20ae18f431983ed1d3d02fe02981c500f219bc2b180bf0b660df426488391eed02fe02981c500f217f4592865b06ba370c97d86930cde02fc161869d20be0e9409083f3022a110488585a10262420484590710e46165c4da4121a0be1a7409040bf86ba02fa090c54b0a862c9c4a0863302ed02fe2f48673219637944068c2321de1a3457e40538ad60b140e2816700a619cc406807905c602fc0e28120817f01e405f845d1de633ac282855d1cd217fc30e929285c71a243eb85e905c6308c5ed80bf08ba15bc949885b19d60e240ad8670858b07140b3805300f21a1c162929306d2292c2f490ed1d721842343c1c502ce014c343883f024328d451c8a41147e28cc1828120907f443c03c46878d1217a4171888a82cf195c32e883f2145014e029912d00a6059c2b5ca4b1bca298a0b3c1c500f20fec82182fb02ce285440588170f6a1dfc2b58a15102e1dfc0e282e3149a4b04528456b8d0e15ac5bc468789661a1c9608b9719f22e6a343cb7d19f22e0a0b3c45d0d0e4a4a029c1c500f2014c8878167058b2ef4339880d14963794611868d184d059e33781c500f2443c3448a15219620346118167058a04548694167942a205c3bf880d0eae071434485630cde01e488790cb184605ec16181eb02ce152c0c9833315d62ddc10f8b6082cf0f7c08a844120fe15b4833405382ce071403c856303f619cc40688170efe014c4438c2316f22eb42b5d2c11725014e204929300a615742318ceb1559059e0e28079221e19cc8658895101a05ec344856b0f56308c30785ed1cc614142a185470946064c73c8166912b2ef4339880d1192225425f8c231771232652585e91bca3c9460d456b8ac611be33785c0838b14fc0e2436b86fa3ec426493531eee152c1b293a308290716878846f0ca615ac93c836b0ad611bc329927921e2071446485510d162dbc1b48673101a1d5c32489430ffe0a5c53c48c98ad611bc3299279166d15ae2378bb1121e15aa458ca4f044a28ca237c28d08de0714545856b838a2934519856b1431222e7328c6a88df222c3fb846f038a43c453c85510cba17942b18b69246d1fde17a831719f61a5c3538627173222c435f446fa1e207144458475149a15442f2868b14c6295418b863f1822295c25488c9242a0a5440690b10fee260c3f68223029217449b9846e91170a344454a8b8bca1a2c566865d052e3c145208be31479222e445890f838a243c14b8f311e0a285a487ca35121e2992445c1c50d16154423a8a4f149a295414e88c890833b7c60247498d1a1d222b2c64915162aec53c8565158d18ae20491470c5a18ac27b84fd20ae062473e8600838b0a340e2456f88ba102469c888b06d200ac6bd856e847340043248a4f149a295c52e829d1e1907160e2884117122e145d8866f0ac62dcc2058d310bfa18d431985df04fe08e400c802b26c24b225bfcbc716fe38fc5dd4b73a1e22dca5c4c3fb067e07145d883fb21e22e242a1854b07ea068c41d843512512e2625190b2908307145d88a5f10822cdc2058d310bfa40045ed86350c6619542ef827f047200640159361180648544068c2314652cde8788a6290830fec878833f14c5071687881c5166e21045c290f11a3e2dce6f28a4a9083297c7328d1f1862306c25d8677101a21045b986991845210661884bb108107168788b37038920fe6f28b88838b158c41f8b8d0e9607145234b8d907e2b346a88b3f0cba19246f28673171a28dc51e8a3f1482203481f8dfa9aa344d42058abb14f23ae46a8483f9466293c5268a5514b217a43478f42867f44340d0833f107d42ce5258a63151633cc0ef90b2a21b151ca38851912512cde4d4910d2196158c6838b36a26b158c3a585e90816292a897c2f924664d4a896c37d06492e166f28a4693532e141fd8291107610044944199924a06649ce426f881226a4137863d07d9446688c8a6ea24b28fc27f8a40a23313fc53650f1851a43c2887c40920c143c6886856321e2341c171946514b933ae82b8ef30bda33aa865d0cb182144362b185e921e1442e22082c7022a38c2878ca35146642466838b4c864b132419249bb805a057a41bc8370dad184ea1b8ea48c23191c4dd86130c224c0a71fc54f0db1210671f90911081432e6f2859485c337341704e558b5239527d7c3871f5d410e3298f1c9aff15746bf4ebf9d7e432a6dfc6491b7d0b9e17282e680d7013c03542e18d260b82614c68d208506c61a781b0919f193446749eb81c230a248ec91d1e59247e4f58d52835f08c448f81ae822f045c57e50ef966e37dc0ec868d16cd232632384a91191078625781e09ff724d42944b37966e3fec6fb50ed9bca306a192cf3f064943a604a809909f5208e25f8822833317b40cc49ef896e12cc4f750e5889e2172871c1150d164f1c72150e181964b82869c4412111433607b83d0a18f075c98950bf87be152a16cc29d05b1) (ReplayFast.packedGroup 6 0x3cbc9dd8a7f167e1a5473293a90a7a04847f78c0f0bda1a1c4ec89c50eda4a8444180ae84c7054459f8695266a0be429e8e650ca24eec53f81211fde02bc29f90c682a304847f78c0f167e3da41318f2f00f2155c0a882e114fd098e0908fef181e3da41828e65052e0a6c05787750a7a0bdc1318a7e85372cfc34a8d1284c7303c6fc8f1a824302bc59f869504c6242c99a8f1b1cca3f5445f8c0f03fa16bc09082f7043614f2090c26312163c6c59f8695266a3f5445f85af181e07f4732812113b2154c3338a7f072e16743f187e90eae1b7c44189130a7a0be47b442639cca014c7978f1b167e1a54689869f04c614f417b8a7f0ef202ba131cc0f052e3c6c59f812113b23c142d480ae84af2b6c156829b0efe1d041978333044204fc0b680a10a060e520e3ce29153d06fe7358e37279d04ae2018416800318e40008e870afe0dfc9dc86950d2604ac57b82ae8003098c000857d04ad000634b869304c6071c34a8639048616141bc8e590dce1c0c386806104a61bec095803f0d9e000438c872d02ea06fa131c6390d462b2c1318585082239640954acb8afa395a520c15b18690926180824888ff042c23f8f3a87874f0c0298c1683ef07dc1e148479f9e29044234713806e1c4a549c4b525a110ce09184330cfa2a74549888b0be632ac802913b027e426254ec3a70e024bb41d0802d025e3e6a219c3a708661c0497683a1005a04bc7cf4433952617cc6558433227e427409f9008952743ac33e90e69517133c69091048c5719243154a678032381a527ca4f14ce3ee41d88fba94cf0ed41dc9140949f44e47db83cb227529061e583b923b928e626e852086730ce42a348ff947223fa4e9cb6b13a528e64e988e716d62dc24e9cb5511ce2f3a4bdcefd1c9e074c2d193128def155c37b893e8a770a5c0fe897b1105086e10d8882897b140c08584bd0a761d5c3d589d2943f179c9e449eb8cd616e495e49d38552188c5ea49659e2e25941e583b11f85270625a92b4935b3f648bd82172365267e4e982f283770bec0dd82f2933b2cac591830116b9266e2dd87331cb216124cacfdf1fca13947d149599bfa0faa4a1c53f0cae37da142c4af177d081e39a92ed0825045e17b86970ca209bc2ab904104623a9c6bf8b5913a60a1477b8207022e1cdc97a490f83b22c62151c2a324e122463268890921b13244e849018a7e19ca190c0b7016a0c820ccc80d10161f04917819891eb3e646a148f1883e2082464c3a91c99231e7469266912b231c4ac488b825e04c400b80b5249d221e0c081831049149e7c28527110e3bac0a08f8c910f149c7b88f7290a738bc74b4849895612c459d48479fd60ec47f6483f932a261241ccdd11d420e8a41bce9110a64ada308c61107411ffe1d091c288af115c243442da2fe10b48c341e58ab607921c6c63d071a23aa3d3c69527511e3e204935686c337441af83a106c213da3a4c5bb0ca20dfc7d38d191d0e39c431e86390c662ea478a8c2c8e6317bc2f38c688d0f155c82b431599424bb42bf41f183e2212418a462b8c961934609461d96ba16a46d341ef8d2607ba116c5e9045914f629e8a408c2736745e181d916cd15762ae899d03ba26b2308ca0b11e91826505896c8bff144c20088f08be302e4201883a8b6713244e88aed07d916860ef85a70f4d15b62f4856c88fb140423e456f8d1224322b6c1df1f8d15ae22786650f1d12e625c844f0a164b422b4cc2f120230620e8c1d10909159e17b8d64814b029420d45659de6415c398885b1b2e06242fc422d8d1208b22aec1df133d08b60ef822c8a7b140c51e4475880608f2116c6490459102e023841a87e70da457f43ed8ece40f44e8431d81ce2fc2171c4af1aa908b63c8822d1f8d0b1628e9466854b18c48a542399b86177c11b8030838b00bc90441af88123b320bbc5e92075014e604805282cf077c89241519fa6415c3b785ed106d02a617b8231172202a40538d7f0126274c5ac8187063a182420185e0824f0bdc1188b911afe024c05489d316b232644f54053838a01e4029816725f6049c17b8231035e37b418f84030f19049e0e2807902ce048402982430b8605dc32d8239058a19cc406875705c60a9414b9349169a19cc4058761101a1dac3248749024e13fc6fb856708a61ffa093ca8124420b5498e8127037203b40a842a5838a01e4090865b0ce6202c5328a6d14e6114c15242e3838a196c339880d0eae299c10f8a1e858b196c339880b058a1d2455e8e3f15950b166278c931ae60a962a7885c8473071403c81670242196c3398239101905de65d88c324e6137a0b3c05302ce05dc0e280790ca60bdc78e4177838a05dc1528ad1153a07142f8907313350a960e282a5142a205c3bf81c502ca0cbc54942b59722184c05489d2854b17c4423417782ce44b402981c500f233cc0bb80bf0ce60a940e2807919e619cc405922f017e05dc666866f0ac615a415a92c90bda270416284b308a617ec2a78ade858b329c2a78cf6856b33cc33988170efe07145368a9125822b1a152c80d19e608e20b3ccf3038a01e402980bf02ee33342b18673101a205c3ab877f058a0b8c0b382a5169a4b045b442a58ce6202c9178945215e0a9462582b519050a9640684a90f56376c2b28a650ada37720b3c673101620340e286490a7a08bc3d0816714ce))) (q (ReplayFast.packedGroup 6 0x112c20e8cc281e7001c0c68183218a05ac88e406580ca45f42969183000e03cc7e580d1066503ce1ed8d6a81a336bc70988f080cb45f48c2803520e211cc003898c806b01941308035218a50642a54035a30605147e580d101e645fc01a917d0a62109471d918a81a300d48be8261230a02dc06883a7078a0a6a068c17f21fe03440b48fcb009204420b4d11d006a45f4130918500ca14b4003803b0dd21cac0b48525205d034601a917d04c202dc76b8ed90336461c0c1918327c23f2c0688531205e109497e918b1afa17e479581d100d5066e130848f230905fe01a826102fe32c479f811482ff05fc130854900c905fe01a826109e6121408a403b8076245201ac03522fe03ce130819a806b015c05b803501e63f2a01ad18302fe40bc01a80d1800e09848c283cb11321bb43bb86e90e560344032852d088a108c20f9187230220f404c90ff02d2098c88e417f84c24614003918302fe3f2c06c83cb07ba1e949c288cb262a45220bfc057016e03ce1eb8082806b0d5c130918500ca14b407990c5006a40bc8c1807d02fd0f768c18261230a019429680d9079614f203ec007074e0f5c1ea8fcb01b214f43d2938507ba01f201ac3570cc60f5c1ea8fcb231200d48c1466381e64314130817f230909860328261022a13242418d6a84c302dc03289271f9614b40038ed922fe198c8c18f0b08420364298917d088a1e949c283f71132232c817914925fa15f41308d130b81198e03284c9022914c6032852d000e14c22edc8191f9514f6208853c806b00d400383cd0b3d15a61eb8dc685770aec2b4459f91320344414453d92424602298cdaf0dda1ddc41041a78306069a1fbcfcb000e4e1444c807d205e0f7698a825880cb019408a429ba8e63f2a005c5b910fe002c4268179887a1852032c007230601948c2829b07ee05e44f2417f891e05fa0bcc3dd22fe05e41ab918300ca461414d84198a6205fe6e2918682f310647e5918300ca461414d83dd22fe45f479f8179000e36bc376877711e205fa20cc29b016e51ca1fbc0b7077a0f2c8be8fcb00ae020a1eec0650337066c8c2429b80ca46148c1829b06fa45f479f83dd033645fa1eec00707ba3f2c6d786ed0eee05e447883328697060c4b0429b80ca360c129c35f24d9066e2468491230e508c86241798a6e14c488e9255230d01968c18469016e120c8be8065124e3f2a032c179000e00ec6d786e50f0a01941b7917f069e0cca0bfc735230105e605b83a9078245fc1fb8fca828b02dc49340e98336014c44a4007800e460a012c115022203e42424007816e051488e8025000e0692012c02522fe051488e817f218a060c47c400781d2001c0a2911d016e3b5c76c81a102f23f2c12993a327e241c400b8135025a4312129ced91dae02dc0a2911d01d2068439741798e5e1e52074c00702a6051488e80b7034e05fc86281a9000e3f2c09a9071051a4e8a012c00702a63f2c0128d6b000e051488e80e920e24e8c0278fcb004a02dc0bc817f0696493489781a682f3001c0a2911d01d241c49d18fcb004a45f401d80b71dae3b648628f930a220f648c3918902f21cbc0be818121fe45ec046931504a60964134859e81d33f2c012917d078203640a2911d026a4314a0d8f55005a43fc6eb835f0e0e461c8c0918b09ca37849578a7a804b001c0a2911d016e3b5c76c802520e2050c8c283d325d900969d1872f02fe38247c94007804a001c862841922fa3f2c7c981351c1241c2012c41922fa02dc4c0400781d2001c7858145223a50648388025205d03a60a2911d02fe04b400b829a804b05fc096802504c600f42164007828a4474a0c9071205e3d5487f817f025a03a420c917d000e0f4c1eb853d2309001e6e38735230e001c8c0453d82863f2a233c421085b03542ed809e883302dc20c83a7078202147e54419a05e0da420c8145223a098c06a84470f461bc473f4263884a108c8c5894b230d051605b81451f96098c8628133124e41c214dc0b7249d098e0a28fcb016e0a6c838814104c64612201c0b704c737d4982917d283e461c16983a707b6460c21680db0a6a098c1a6c153205d0b4e05b8084853705147e580b70fe105160c9806d027e380483880f30536461c0a2812d1eaa032487f8cc306be45f48c084e51d46460a0a2c06d032605148c2813f20e2380407980d722fe0454234848322fa4e5c1a68111009e01048174263a47239fa05bc0e501c20b4c05c80b70162098c4ab911c84c740bc7e5803504c61bcc067809e8537447414d8fca872b212c8c0433386be4602169d18701c20ccc817426380da064c16980b504c50cce0728fcb01ce44741699183016a207c3d28263a70a098a169d18301720e9c1699185077a0ec48be8caf22fd0b4e16980b9066639b48be4333a3060f040728fca85a70394785429b9c0204fca11907084c72264700813f105641c20b9c66b224205cc35f4257a5d639c4233424d83ae1a7c40688170e9a1d5c12b824c82a34e547b241219e424d1c3a740af967e1a5460781211216014c797864f1a26054429e82f91d9e3da47328a7f015e07746d941519cca02bc090890b181e087c3ad87db1eca3c6a090cc0f02423fbc3318b3f0d2a19440a882631e5e4ea429e93bb14fe0c1c14d86b1105e1dac1698805138a088c0a48de913b10a6e0a8865104c6) (q (ReplayFast.packedGroup 6 0x4b416590f500f226620e7cdb11c16115a0e6c1b105ea00a482f81b105ea1a940b784090336008c1b2817f005210142008273012e1a5411d8019005644dc0e686b50be9073608c80cd12ae2154070841b071e0f7c961812d00f2149c4cc41b182de10240cd86950052344c35381b1176a0b0c6838eba83631a5496d816f081200a40cd86a70c5e0cac1198023080205fc20281b1135218bc1958019039a201c20d41cd871e4aac85f41b18c5e3fea0cdc4f5004505fe014816f08122f240e781cd00460d940bf86950c1e1aec35a82ed0d4a190a0bfc16f0812100430a416f882e411c014c2f70d2a00a20b5c4c5210905a66558ed5091103ae330850b089e1294344864b1fd2016c2b787f518d21b840b680db0f76109413880eb0939055e1df8f7c829b11440cc41298a7e2dba089c4c915da2742087d40f03f103ce027939281af097c70540d583fa001a069c19d1e1e3d5c1b1895881a30e5c55540b78d3a417c0a640a185c6365203ec26522a101de2da8f3080cb18cc95e40638582001a02ec64d03e501167aa887b1daa13e2020c3d525d900f64d989bf03ae269a01dcadd040a206c84240378daa34f201ac91b2365001e00381691f9600241d3803520e200dc8c180d900ee1bb43bb8145072900268c18145230200248be834f006a41c40b48fcb006e001c1e08daf01a21b8c372852d0f02055c6f08507230d00269768009223a17cc006d17f0012447405b90c5092e12448c3851123090026006902f007a002402e89a2801300248c1853501b605148c0842902de02446da800d205e01048be803d008a00ec65a918b04d622ac8bb403b807a0034817917f0076011c785403ba70a460c06d803520e2001c01d8c3b1f95011600491830a6a036c0a291810f4a494a020c03d001a40bc00491830a6a05148c0800701a2268a01ec009230614d406d8145230210a401a9071000e0e9c01e917f008245f4022834f01a211147e587a507b61e1c15b9184808300f48bf800d205e00248c1853500f900f6004804122fa00f42469184808305148c08009230614d400380d100763f2a01ec3a7001a40bc00491830a6a036c1f083df07ee1e9429e403b8012123424b816b230900260a291810012107c8c1400980ca461c050803b231600f48bd816d00ca46148c381452302024401a9071016e00247e5803701ae245402086e904d21cac2fc80f30a6e460a004c03520e2461c01d918b016e00f48bd817f0012035413485f9031243fc076818d218a05b4032918523061c24248917d0ad245fa004c065230a461c01a90710012018c8bf856922fa11cc06940d5807a45ec032918502da05148c080910f321c94003886f230500ee01d80d480830174020403b80ca461c01d80a18252460a01dc03d22f609c40b68065230a05148c08091006a41c401d8fcb00ba00dc06b8041a67a245201dc03b22fa00f48bd827100ca46148c3856922fe018c8c181452302024406d85370e0a1ddc29e403b807a45ec138816d00ca46140a29181012200d4838800708e600ec7e5804100120284817819b01a705148c0834f006a41c4022800706de1e24089810e808305148c0809100ca461401e917b02da09c401d8fcb006a41c4020819b205e034c6de940a83370e9c023404180ca461401e917b008205fe06d9182808305148c0809102da09c41a7803520e211cc02293650f0e0dba01dc05d078a035c99e803a807b01948c2803520e2001c8c18537007a1c4c7e5403d801a40bc03291852306036c8c3803520e204a40bf917f007a45f4020830e807b01948c29183016e461c006902f012624cc8c5812901b605fc8bf814523020d4c01e918907c60b4a01ecf5926c600f20bfc0b7012624cc8c5818f028a460421c894722ee06c48be835707ae49c2094d185074e0ef41d8917d1b8e45fa032d18700ca04a40bf800d1e16011c817417fa30e460c032917f000e00d4838817f1f9600dc06b80770dda1ddc0a29181084e111a0bfc17f025202dc04341578f0a055c6f0837109ba158c1448520825304a40bfc145082504a61d38145230201948bf8353084e018c01a9071000e02dc1f083df23063f2c8c480db006e01dc1fd83f70dc61c74995934107363e2c499917b02da20d48bb85f90312063487f90c501da1aac4528905025101960a29181000e40348be918301b601941d383db1f9624dc6d74065887249c401a896d00ca134a0b5c403218905168c1814506be45fa0a2c007028a45f40b48fcb1b5e1bb43bb80d9028a23248be4169801a0d320a2c41101ab0034817408181da423c35540418f0e00f63d2825c801b460c06a803520e200f40038081230a05148be83bd08e639fc02086f3001a1c2a0a2c081230a460c06a803520e200f40a2835702d2460420f809f085a1be41d38777083211220b4c1450dd602dc2ed803520e200f4003859e828b02048c29183006a41c401e917f0762119a040c1452306035401a9071007a026c0b4917f07b61cd48c0841f013e1be43bb844902d60204806911d0a6a461a0b5c3db0e6a10520b4d183006a41c401e842102d245f41d4842c82d3051405b83e1010d051601a9071007a001c7e5859f2306001c7e5822b22fa0e9c9768f0a82231ccc2c04065816e019440c806525da460c7e580d9006a41c401b852d000e0e9c03b86ed0eee) (ReplayFast.packedGroup 6 0x1a0f9c65124f1074685283c12125073e0ee8df10e7906962dc837f01a506861b68266804751440d08515004619ac44380091911008e0d0835d0a2a073c0c081d110d218d427b8023064206920e8c1cf2652180c4a041cf83420d7403c85150d8218d431384f70046517c3ac82fa839b262452841a1a65214540e6945103422cbc0d1946d01990736064863f0bfd06c62668ac5099a13240d881cd1b762b3c3df84a30d1a141c7b041cd9762133426487bf036233143d087910f6e2b740e78ae102f2329456281cd08a6333c5ef93831b15073e2668cc5036213242a98ac5039a114c6178f01192d07367568a7682ff05fc5c341bb9d923ab20d8c4cd133206c40298992836316ec776838301a5066e004886082f3155c4b44025890a009431e93e682df37544e183870af6122c9f3802482b716fc160868482b34e7c22e8f2301e6216a0aac41b02a60a7a0a2c079062e1834361412b954e42b45604099838e0e5c1024037a6361602005c5190a3624a2000c0370016151c2a580011976514404c85b90b7635a4077c36724c102de63e8b3d182a220c5d940ad8b2a30146088cad1289026601b800128a251c42a383fb001603ba000c0370a8e002c00085b902f221fa000c0370a8e002c3288099015a451c3538639000216145859060815b00dc04c812b016e03847d392fd1f2202b2095c25f016f02647d3841b070e00dc0564099806e151c1fd800b01324c5420b8e6b086a145c004812b12520bea04cc0370a8e002c3289147262a39aa01bc651016e02642be841b18b21a9c0008036826b089412440d98aa6287a04cc0990c1e501c2a080b70ca204ac9558e27262a036420d412b84b603b60009334813302dc3288543142202649988e250d4e096ca0640d9a642007421b84e2816f02dc88f86390b723cdc31985410ca2389c95e40cf80120bea05ec5590b0902dea0480b701ce02f430785bb12620b440d2945b17e2060c06c80cf0b92391c26b40d98ca202f4073860f0b7602141fe86a6819f002c69a40bd8c1a160405b863304f2002c32892ab1c723b3c0c18f4d061902de05b80e713020d141fe9334816f0d142c28639266902ae356915c8017194478e855700163f1405e400b80161a4c3288e250aae4f5c955400b8aae194478e800b04be4c540708585071602aa005c55727ae19446e68693025602dc0669471017a0a4c701800a817b194478e85571b52094430685de8017151c2ab841b070e34642a5800b09ad02de20b84090a8e152c20d83870aae34641cf85fd10fe135a056c4d70a95025e94281f8812b032405a80c703062fc449c40518cbe1cc2026cf8b20f100a656e839716690026014800903d60b84026802320c101360048cbd009a1a54004802903d64cd432893bb05c24bac2008e9d00a216e403c8c67012e0b0c56e80ad03fa0512028ce2303760e644d5404d805200240f582e125d641840268e9d00450136014800903d60b8437785150a26185401bc57d083601444034009809a0b840268651277600dc0ad8079012a25e42dc8add05863e9c04b80ad03fa099400440ad80f229da04bc079145d00de0268651277601e47d386950dde025c1618add006e02f431e86330ab202dc4bb8dc5000e02b451740bd8ca24eec03c86ef012e2b741618fa70b0216141bc838b1b8a183451780ad001208441138e91017a267a056c21302e100de02686ef006e025e32893bb223e02dc43f40378dde013432893bb00f23e9c1618add015a0d8404b804d0ca24eec16180371336160201bcfa71f7a19449dd807915ba1a5431e8633016e25dc00380370af2106a056c04d0ca24eec03c80ad15b902de4b38f5c815b00a402687951f4e0d8404bc0d11fb9013634a809702b205bc20280231d3a01340118365016e25dc31b8e9105e5027e4718af915d2077c58a404d8052341c0264075870a2d5c5e881d7187101360d8819b012e05640b78023080a3a7405b93bb0052403c16684dd083602b44b3899f00660e0402b804d0c1a284448880cf01b203b403a906b20ca027c7ba40eda1f643dc7d0809f879a085c510407581da055499b86f5013e40ac8138f67042e01d206cd06f223643f4816850d041239ca056c1b10836025c0ac816f0d2a008c2028e9d016e4eec03c819b0d4e0d942008029201e183c72c85a3015a145406c80e701e21ae416d86431b5a04d40e683df1c2a4a7409690f51306265c4c989851e6225fa0e6d24902620c4c8ad8a0f222614dc8ac413585864b0c33e8965051103c66ec82f281b3033490e8be5253502b604b815902de008c2028e9d016e4eec01480ad25aa4872056c1b10836066c04b815902de008c2028e9d016e4eec014900f05e6267c15080570c1e106c72c812d05820acc87c915922aa454c8b090c11f82419c07880d9084a04d405641b1833600a40d880e11c4202aa0d8c029012e05643ca816f0336008c2028e9d016e4eec80780e1243a382c48882f30b460a540d282c1056643d44e789cd1e2226e20cdc09702b205bc01184051d3a02dc9dd802920bd00f62ae803c82b310247eb8de90abe1784520815906b218020bfc90f193d02de352862f24f9025e0d882f50d4a05bc204819b00460d940bf8029080a100404b8695039a073c1398bc912ae02dc82f9401005644dc20d80e518c214a42a58e150996))))) (q (q (q (ReplayFast.packedGroup 6 0x1740b3817115f228840ea898282e3492c2df85b9037e01744c1828d02e207ac13280d517b2238c4e041d582460e5c25a8a9d21ce32ac84c41bf83aa07840ee924b0b7206fc0b386830c6a1214146811503d6419a0f0d24b0b7e06fc0b38a2112fe12d484293b12419075692585b90b7e2a940df81670d0618d42428171022a4a220dfd24b0b7206fc2df8aa525da017414681eb072e334401e9156837f01742a7836902ce492c2d18b2d249616fc72c8a2125da3bc2055d1ff2422165c8cc40758f9e3e3c1e283b92319017692585b90d0618d40df81d503c229740b3924b249202ac12181eb00ba329c6cf8075052e17a475e8c2a80bb4924344805d1926361c14b85e918550176344824303d6168c3198635045a326c5a9850b03ae01748ae85e724be15946cd41e1890a02ba055c0ab051a2bca055c0ab051a2e0a055c1bf01560a345e340ab94ba099c0ee9249055612c45098a5d04ce07740b388b7105e42f43ae87b10ff207540df86830d660ac417e828d03d62ecc0f080aa8557456c7b1816727aa4212133ca5d03aa06fc0b38683249649246c38d9f0a16099c8e9925f1e7e3b8c59842679b0e12b42df8aa483c33cfc92f41d5837e29740b3924b0b460da414685bf0b7207840f581d5179a2e9c57981dd04cd075692585b906d229740b385a303aa2974146924b0b7207ac2d18167037e0da40f085bf03ae3ac45528267895a456a0eacb1703aa2d4a0f0cc931b0e2f1c0eac29703be0aaa0dfc6830c62193c712854a82e3492c2df805e82cf05c40b3820482e31a0c081817082cf1a0c0818635090e06fc0b38265000e07f451141bf82ce06fc50c89830956048c06a886321ad06fe0b3810b12fe06860fe820882cf293408186830c6a121c0b341718c6a121a0b3ca6b249616e42df81670d121a0c32a864d0c9e286c5398a7114d2113c2a78397094e06843c18299277629920b3d24914f105564a08cde82530be41688931063a04a498489571c8d04a617c825f037e06a207cc1d31f4d034e14484c31a5901ae035815501f24ff436683830946270c2dd80d281f301ac094816680d701ac25980f903c204a6238815480d70d442f2868b02aa04a403584a30a7e05ec5a28df706d21954242845f02e20c944f74171a8ba0abc2094155825201ac29f89f113f21a340aa8c490bca3d1a0aac66f00021312094c4a302e204a4251866f098a27ec0118c5b03aa31241bf815483ab1a2c03582f28253128c094417193f204a62598f4101f312dc4c5406b81f205c40358841182101ae0b8856301f201ac25184b70cb612cc4cb812906d211c4144857282e303e403584a3096605c40128471154905c60008b7481f3128c33780f902e234fc79f805309660e1c552417181f2128c0b881d50cae04a41b48f3f13c107560358023094614fc33788f51e5a3cfc08183690c2e4234094417180d603e40b3c00105d103e62518f41095201ac011869f01f200046b08b4312c6298a07cc053095203e403581670002356a0b3c06b0d3e128c2f785530a8631242828e9307e2362207cc06b00023572035c4af015e128c29f81710cb612cc52c8aa30ece0df44e880f9020619cc84d880d05321d5c54182ad03a6106c4e1806b188607540b34171894619bc4f68f41015d039e2838ac681c741343a440df8fc206ec27382668073037c01c85470d6a183c01c85470a32037c35a94710262152c33582c70c6642fc1ec83e507f6099465d841b21ea24a400381eb28024f5c01e807902e22b7201cc0df0cd60b1c313890d074e14b434880e70d4e0994071800706de42ec20d8c5907863de484190670072421a1b7c3fb0a3614644948e3881cf037c31380230d221a9c728897d280e0d1469b40dfa8ba0fec073836500460d8c1b8836f0a8e037c9e7437192fa0f7c993436f86ca0fec1b1802319a50d9628d901128e1039e2a5854307ea14641fd80e706c72a6406682770d7d038e0a980e31302106a1b0c5a9203d05ce30692b704ee05ca1aec36d08fd0d663508c470ebe18821abcbb1070e37bc03c43538a9e15b21a7c5e90b4100961c3802500050d3632e880f12010cce2a7821f03ba16a49a7432b8c120e1c0cd841286430a3403c430f851a0b2a0a8c5a903b20542186c56303ba07ac8b641358bce04d2179c5e512850bb6511810b1431052e2de92a31a56052c54542e38b720b862ab8e4e85a7069416942db9c062c6a15bc5b9056d0b4e2dc84d3056f3aa4827828d054339c49ea429f9d7e2882142c65b05090a6e72c909e84fb0dd40e24279801209f20d2c5bd034909ce2808e1683cf414c0f3426b8bb23fca134c68f1e79099e3468b0c84c71a2c2e9425b9ec6057a04bc0971d6504ae1468a5904b60b0409541658aa615aa095d43b041a001c095825d2496213434086370c66447c2bf81d304c609a41338165049e40a2134c32319320bdca128ee084cf00d46498d93192a342a131c3d3062904ae03c85571d66074c1308a830ee61d549bf812b12fa178c0b29428825701e475981d31bde098454187730ebe205c3ae87b10aae0da468c83870812353c558897d19e60c8c0b2812b123619ca130cdcd022d096e14685b90586096a12ecd91192d096e1328865000d09267488006846727a455841a5834a34aa115ce9b1f810896251866f1f4e270c6d1420984ca) (ReplayFast.packedGroup 6 0x6f60ae816f82461f3444d415d910220340b781bd0ed6057400481e0837b06f44064203923223ec47e41bd8f821dac0de815d03c323f4819892283ab3bbc43a41bd8246014c17a8697011a02444af8e7725b625420b7cc7f02dd06be1b3819a82df21f4406876b02dd059e046809102cd069e3b5808d011e05c447282d911d105c63b5941482cf23cc73b88f682bb014c091c15d0116023c4388123111221d443581d7048e1d3c95081710559048e43a812302ba21c445180890116023c0008167112e221444d85e91dde077c2d3854f1f0e1d3a091c1a7111a048c0ae80cf1259069e449864d02ba21c4451808d0122022c04784ff034e229c73a87c50f8e18a43e58eef113e0b8c44b41a7914602443358e95113622140bbc507243e114c3328397095a1d1a0b7d03310e90576451815d165221f20aec87502ba05bc4448171821621120b7c87502ba040c819876d2542079c44b891710d5059e26785bf18e9058e0eb88b88247048c451816302ce4ea4438416382c61d120b3c0110996222443a88450116023c08588db0216057443e8c7f112d048e449812311460234446816702de05c442c87510f921dbc8198bb110a105c604881bb10f105be008808d130623cc26688ef08a6141c3a887c30f722a4c44d416790ea02440468e770f861eb472d884482bb3bec81941238246228c9a181670f4e102441d80b51b7205720b3c69502ce4ea4737887482cf0b4c00841239126228c43a816710f221ac4228669024614ec44d416790e20be44968879111221140b3887d064e4afc81941678cd62e642829416829712bc9d0850b10161ed44a9926504e2126c1428cf9072610aa089c3131de2262a082cb5913760bba073c27b14a1037e60b905880f7153c2d4817680ef014c2604075807a4f0c22081d905d901767188e330d4d012633482971c1900969039195042e401200ecd590a16039a008c0250022054c834841a8023004402e801d130600940b381e0802301740128167051a01d400e89830022406408a8ab7138601dc1a18db1009201ea03bc28d004a01d480c81151386059c00e89830022193c78e836b00921c0c353404991c649fc4b88b62804b0094024887b003a260c52c84b1051a00441a58077016a323c4c0924f010a006485b8a4d041a297413392dc80ef0124012815310f600744c18a5909620a3432780770d2238f43358e590536275c21a8523149a4e7c278812314be2ed411f88b121a101de6cb8529130210d4209402580ba012443d801d13062964258871b01be00744c18049051a009493d807703d621ec0d3811280ef05bc08a402580ee4d0c08a81af004901de14681eb009221ec00e898303aa044a024c049008a1a5400e8a59123a0454689805d130612c419a8343104a04142858a628093017400e8983051a01dc655811514ce200c4e18049068e044e683807a809301249d84077803a260c52c84b100ee222c0ea81050a0e295a082d0a921e604cc8a2407780ba00744c18a5909620a3400881e1271204bc0988825005639c40638c1d2672007a00ec64f00ee04143d39279275201742a1854b07ea14ac19e84350039041602e807702ce004432780750296044c88292a30686068c78e836b1a0e04141af8dd700360dcc42b4105822a351482285a30209044e0b8807700ba059c327854b0686406c08986a682e301dc39a85430a9610e46e281a3195e0fa20b3c5f310f615120a5c00100ed01d60f58e71029604bc103873300ea044e38d86ff09221c4203ac05d27aa04bc089857d02961ccc1038c6700224cd41a18527131605c403a411380ba193c33f86311c0501de03b85bf25860a446a28e0f0876006c92783ee80ef01dc4f9805d00be1c6c6994105a78606fc79893c680ef044c53380771f5e01544e14077822632ac7448167002220240ea80771d564ea403d81d711c649fc51d40778226202474480110c9e262c0de81dd007a273417c8b0f00ee04120eac34700b906f602e81670e0634ca089cbb10916121c59085a30c764ea41c3836900ba3b542268f2d1d12059c00881130686149c4c389d5007a1dcc3ad87db037a264c4679077136906f64e69077135d044e4db848680ef12d42568a0900ee2832008c97f0562004425884b514420fb40898a2682131a3436c4105a5b618ec38d93af27610046158897f1436048c00881031956299c08288032186341c75f8a2b03aa2882082c97f1436048c0088cab1cce33c4158401180ba28643268a1b052e25fc09182b11e5a28941688109020a00445138f270916399c83480df8a4e0d0c6894011824619a443588671d5a037c0dd87bd06aa1b7c95d82bd04da06f4008930d0406153c2c9858b145210cc14f42d192fe286c0918f2720a10ac64bf811505da0ac44248a1b1432289c5118123282e363c828850521b228c2158ca190562288c08a897f05da286c4bf8123016641440228c04856325fc17681150c9e12ac6ff8b1115f64d243348297167a1d543b082bd25760bf41588b43060e4eec58e42b1962225fc6ff8023104a2ce422987b50cd2141443d84a11c3e164c7af42678246047404f9123222e249c099826685572a6495b426783d64144836822d8246027a024c11500920fb20f0c3470a4d06fe4c28a6b021629320b8c527107d059e9dc93b10915017692585bf037e)) (q (ReplayFast.packedGroup 6 0x1241d38ec08443048c354804918422d9c2d385e91e961f7c3a08afd044201cc4c1422f8cca0d3a05dc5e903be4d3c47d40b182461aa402483a70cd6158c0f5861303de02c405d80b501920c6c48192b71ba20e9c306916d040745c402f83b51f9102c6348864f0162080c44e905a816302e40588928840718941fd82aa824719ac4478123040617f474f818f2241080e3488a5715822b0c2f28d1305ee2a043bc8a2483df16d42d38b4682471e346bb8691082e193c6ef40cd8cd6517465d88c31a46048c1fd888728ee03320d3d0050cfa402206cc4cb00210126563820301b20a2402490b51af2069c11881ef216a2b746128d1f191a33149d5822e83df4bec85a833f0461069e06c8289216a35e40d381ef0461069e85a81a70463072c11841a7a16a30945a481dd15ba0a3468f8bc11176069a024cac70406036414480490b7e30946c08d7915ba2d242f280fb0fbe1d7c11c8653184a2d240ee877319963b3c5e0894f19190126563820301b20a240248ecb1b0235e42f282390362392a11ccd811a9a358c56e85e5184a2d2407d87dd0f623e544cc422f919e2d22024c66b1d2a1dc4057822f081e436c14388370472012460f898317ba2bf41b08c20809301246a38d4918ee1b4c59c4049889e01245018a011396233c4d240499e723e5472280488473297c6a58a051e723322117c66b0ee23a5411c822f0bca33fc60f8d6d140212f46a3422f8cd63a543b8822f047308fc52f422f8d1608e45fb8cfd1a02276c677822f0aa63d243d48f5f18bd08e631580af0472296455889ff0166321211cc765032a263a06cc0d904722a82123c5e705323a3a11fcd711a06352c25e8a04847316ec132916304632b745a482c301aa323206cc0d9051a038a0c9c19314ad03663288d29180219ac43f8d25144217b42fe828d1a4e2e8c06c8cb9062e0bd45da826b1731080e5508fd503cf014c55f41e1807211c408a41d58bfa025a0d3c773150101266268b1f0092331a0c9c0af037e2abc059898e830f270c0b8c00109b105ae26a816a82df171c19841678c9a23ec3ad875f0fb61a847a5868b1b41058e28e851f1251031606282ac82c347642c891c482bb3f248b883b522d904a65cc880105ea24d2082c16102be005c082412792fe0b1c59280d48247029c9e741178fd6372a07dc5a9286103d6165808e81bf008c26240918252151a047c115035240e406f40218042470a046c02324c2006c4034089811a22b4044882f101a1dec091815d2452128c047896b0a0a4e640c985330a920234460408f811a048c044880d0cba19cc2d1823f12fa2332046c089101a05ba045c0011505022604481d30116069c11f815d065a02a40934089811a022c3ab823f02ba0cb40918089022e014c101408d8ed61d5c0ae808d01ea0b5481988e48117022c3e0808d0122023c0b180fb03aa09b473b827902ce061a0b1c08f02e2235c0b188f282e321c4048808d0f8239dc0b8808f02cd05c60e9808f011605c40ea8187847e048c29f8d17030e3f444a44187942a048a0b8c12312ba14fc50a40fb8eae234447d88d281eb03d4474408f834e022c0918053112e226c32c86730b460d5a045c875011605c43b5823f01f6074c04781e1070e24fa047c08b01f61dac819808e81f71dac819875701eb23ec484408f83ba22ba045c18702e203d4045838703d5022e0b8875701ea074c1568103054e188c0c3874d0116023c79180fb048e236207dc7c10e9a0234048808b011e13bc34f824b10e103d60b8823f030e03d41c4893f0e9a022c04788971dde21c207ac171047e03d42038377082503d60b8818701f60a5c11881e71c16022411f8237006203d40ae832d024619bc046808b059240920f3c297047e022411c827b04b61e6c07a86711dfa079a13dc23f01120234048808f2202178c07a867084b708fc208893f03cf079c0914239852e08c60918f9103cf014c48c40fb82e2202c9178757047e022415481031f2203ec31e846111d608e411b85ed047e0574091805312321b5c092897481f705c43ab82a90206122407d88ab047e023404581e7204a0b9482140fb82e21d5c154810309120df440580fb011e022c81881e782ba0cb49fb812281f708fc091864701120234048808f08223be488085e30a9a19c444d905501f619648d1849f219d061e0ae8171102e1dfc3ab823f011208c46bf82b5047e0bdc044826f03ce08c40e982a7052a3bdc0c3825a83cf1bdc0e982ad0206079a0b8c88902e21f0404680911cee223411f808904de069a13cc1d30e9a022c047824684db1d34045808f048e235a0eac26d0e9a022c04781d510e105c6438874d0116023c0b888f3271e22e20b8c7c1011a024473b817102cf1f043ab823f04f2059c45e888310f105c63b5827b120e40cc0b8427b811a1dac0ae808f05ae05c6048808d0f8239dc0b88009111905c60b888e884db1f043b5823f02ba0234048808f12a239dc4af8279001225d416b8922847f048c0ae832d00f106f619f8d1e82bb06f40918053123219740ae8900837b06f4000823f0246023445e8e831181099e0bc806a847f099c0ae823f000206f40918a21115a230432e8f02847f048c029826702ba2a9448c865d047e16dc46242679102048c046808f00123f5402988c511fa248c74c81d7051a238211fc6730245) (q (ReplayFast.packedGroup 6 0x44e06f86be821b1dcc72e8c5081bf0a4459940a38146408c05186351de5028e051927921d218b431382c50d820a2c59940a38146037c2f686c30d7a0a4431a82c50c49028e00480530042271c29f802309f21d2c05140df8012014c010802302921d2c29f806b1b1a485440687ed0ed6271c05184f714e22b5454283f1152e41d42e740a388ba02bc48f404580d6196c90a880d0eae028c0228a870bce28da051ca5f0bce28ca022c299008a2b6c2f38a2c808b291c51e85d51489008601080230cde13540108115008a074c01186510cde1a4493c86a701be4eec12a81c121c6043483d80a31162297a051c53f0145043629f80af088226449e340458d22194435380450c6a0cdc36083fb02c5011601080230cde04341bf84db0716194402282c5195e1a4435382c7068a4914089410d8ca2008433780df00461614319810d1a5e1b0443d93f90b0a18cc2ad81150cde0a0c0d681bf02d5043601184d4804307cc01040ed821a1152055c6950ca202aa06ec5ad0b6e2e9a067c5d727d21f32055c0cf0d4d01960d280ab056e0192055c06502ca0042032c5b9015601942bf40ab8b7200041bf8387032d029e84b8f7f079a4272052c66521c9011e00f943b041a011a04ec24f065102560c4891081170e34076401f813a025452e828d0116007a04ac28d003e027404a85b903a6168c32c8673101a319c1618007014a1d5c5328773149902965a681fd1431025614685b9003e319c04a409d851a098400f8c670b72011e14682c300f2011a01dcbe703fa2c1a00fc28d0b72007c37b80790076079410680958586011e003803f846a28ba01dc001070e02bc00f8e5906d216e414686f70b7605c4161807904ca355c68680a4803f16ec00f85b9024e00046ab84d9008e061c146860d0ab600ac1e882cb18e205ac01d9443278d007e06e841b0b72037409385bb0002355c26c820d051a011c2d1856304860da42bc837907164bb40c382410c1a266c12883fb082e007c20087970f1a025411f8a21079e2594527803f036a067c7bd401f9aae02bc1579261083a1e7487080a7003e28844ce88230e51007e00f887313be30741e78965149e02ac0ed85350139061e2dd85b9284e18341288f50824f16ec2dc818681db13644ad40dd84be03b2053d1e7108e21ca049c0dd1fb1011e0538093008d029e14785bb0486158c2dc828d058605c44e180011aae099481a80a71ca6106a053d15b000e06cc01f8fe31a1a078a023c5b902e2270c2dd80011aae0a3416180a7008e049c06380c9044e0e8c6868ef11441049e1618fe303562a6489580f5022a05ac01d813f00f2049c0df41718b7616e40b8423f8596343211acadd03fa29da108cb5d09862c22095c1771589022e0e9808b18ca314c3b987550ebe48bc40b8001192635bc6db812b194d022e0e9808b19661dcc3aa875f245e205c0008d0b18f236dc688812b93d62b72045c1d311f61d54917876126fe022c72f9221044604ac2ab82cf0bbe17b436b8ade8257000403c8add025635bc4f58a128117074c47d8755245e022c56e80010b7204ac390916319b1022e47d875f102e36dc04540cd804603320d7c68d1bcd065e1608eae82cb000426940ef8e6645aa071d163058500a62518e3d058634ec0148006804b015c000802501c647a2012c0e30049029656e8b1916822d6c58382970d160592014cadd04ba07f47b6402580ae372401480a504ea000418a8a211aae134401280ef058e4752077c1fb0a7e2b746058bab18e616442c4858d03ae03ba014c05700020e9c18a91e91aae13441d382c723aa470c29f80290a7e16bc56e411983fa03be332829711f61d6c3aa87e70ec2065a052c0a50afe18cc34886510b0e15fc31e88de814b038c9dc4087873a021c2c24057804200143488055870e4b6c20981af05f500861c3800100ae3cfc7ea80210b721362010c65100ae3c8c22e8e4f0b0e18cc02a802080af001402b86031dfe4a5202bc69100ae1b0c19b92da80af0014077841280431a4446e40058002155c16780050042347c02b8585281e4a04235827e80af0e1c0024021800a0e1c00282cf0aae1614a07846b047e08d40528292800b155c002826d0b09001608c85fd10fe518c167835f04b600841088057281e155c0008d171d660b0c2088d571336001c7f190351a1a475c8e18ef1000904660008d1f03aa3e7400c802b02320082136ce110043096c2fe82cf0aae00040108d1f04da1614940868704fd09b600085fd10fe096ca3180211a3e07542dd8d570aae266c167821106be1a443288fbf1c06475c8e180071a1a165c515425b8bfa21fc00084d10b7625f2010c0010bfa21fc16182cf0422001ca31835f04b62b7402685bb1aae008212dc5fd10fe0b3c2ab800104b6355c85085bb1a39096e16780010422518c1af85fd0cde0b0c00391c323ae165c01d424b818e032c18c860526d908fe00082cf27be4a0413f82fa84731ccc9dc85848463194486640eb83ba2f62044c08901d508860448704841f022436842038112083a0f7d0f51331048e7678a3a817700042e040b18ac6048c0f5861301622d1c09180b115de1aa402481ef0442153c05d8b1281631aa40588123281a417c34e804903de0884335823104060d8c072822a840719ac101867d06c603944b24203874e080c18642318d52) (ReplayFast.packedGroup 6 0x1bc014866b0c66189ca2f804315ba000461b812504a22dc401d8151160d010e02186550102203425486748103002c313802900de517c0228043004618cc3b587c1010217f409285dd07e2014c1118bfb17c2307c910827317de141416e84de808b00a4000802900de011400585c30086008c32a808d048602940298aa912de2a542548053214e4f044058a71150a17ac3b0905d0e8606e498e408d8052008c0228053011a1a3455f408d808a014c5388043008a12a4014806f0c6619540118053011a115408392a50bf639740db90a7101a03b414b880b0ec2217c3e08aa90f262afc2aa820f266e049a046c00b18c60b7c4ee404580520004022406f80de0204014866b011a0fec96486b51da6151a046c08103c200a2037c66b013e189c037875928bd01be33580290086008c04f93ab0102028456e810d17f219543ea806f051202341b685a71b7e0a5c53a847d1919023664f8d79052e1404745899880df00a4335809f0046020402180a10d520e9c024850100de327c059899880df19ac0148023013e4eac04080a115ba04345fc806f14ea48045e9406f808600a401186a9074e0124280866b013e4eac0408add021a01bc1b480a280df00a4209841b0d22189c35382fb011a01ba050c09f0141028e2f288b30946341423b85a3022e1eba050cadd058600ec104409f801601e2040c0010051010e01480010052008c335804315ba4eac60c8c811abe027c5a0404380a62aca014c65500520284005807900a602b45588a8f0cea203440588150eae1f043b087b50fa2028c08c8c7b1ab64d2447d8043020a351c2838ead109e1d4408484531dca02042c9931c8147028400580ad00a601e40518c12824f17f409285dd04460fc482e84ef09d205d40a740ad8142014c0058079005202bc32a8633015a114408c8675101a205c3e0877f0bfa17741f884e90a0a137c17e921f065e342208cc0a10016028c03c40ad801601e408c80a3800a028c0564119801601e40828abe814b18cc31b80a4821b153c2a98da0820b18cc31a90570d6a3bca050c0af0cd6372405081050cd62b7401d8265061e001a082c66b16e22b7401d8b070caa18cc08287d30fb23d9461b8005004a346452f85a3104e302a082c66b16e229643e181051d8a297a082c66b0c6617f482b85dd10223092052cea50d6e3ada050c04501420294069c5fd000a410405640a58cd62b746408b4103fa19540238d67176e00942a988830b4616ec3ad8c5509290286022866b15ba00a46e486550c6a02840568047202e00942d185bb014a0a5c0698b5115ea2d6c5108b23089e154c1318c29283a0fc45a4850509ed034e14b9017089e034c5c78cdb1946220a069c44f03fa034c5d58bd3072e154c3c587e30b39034e227938b0eaa21742a98ae0814b2c640528c56815b001400f81d4814b32a40238553170e02943aa938a814319ac53b80a10089028e33582f1008d02863358add005237247ea800927562b3c14b8ac515561a34283941d0256154c1f8946315c101163358ad7008a02843358a2e814319ac56e809f2756186c2d481dd0a9e3724319844f1e6204646b385ed20ad027e4678699066501163358a76805319ac6ab8029001601ac02984c10b7607541308004805319ac69d80291eda2b7415d86330c6a027c05081250396088c06a82c3008a347c81b8cc103ba1a3c74c88cf0292216c9d5409f8cd6355c2e1809f0b76011c012409f8d1619ac69d8add057602bc81b81dd0b5217946f540298cd6355c04f8d8b0b760994012828d0051027e558866b089e325c56e82bb0ac6028c04f848f0922233c0fe81dd04ca3ad476e8ee7038a375a051c5630cd6325c56e8d57074e253415d80af0caa1aa404f88cf0a7607742d4868d0d321a3c5e58167009209bc541409f8cd62d42022c28d0009002e146800a8043297c2f38ae70a7e297c52e8fb516bd002e069806b00420414143800b0a7e027c05180ad008a354a051cefd1f220e1c0c8409f81a6002c738809f27aa000a04fc1050016027c3288021014615ec012410581a6002c04f865100420bd418b8b99176a09ac35f40d3800a002a051ce710d22231c12b9376813f002c000800b000a008412586370016027c17a8bb52162009411d802b02de24d40a2409f8a7e002c02b80af00420a1c0228c9c80ef1b0421e86be801701dc0054039807216cc08a407780ee4bec19f400b80a601dc04f80210d52002c1d380490a7e17f4125828d047a0fc41428ac880ef0084069853f013e1aa400583a70092014c6c680771a3649b408283f1050a2bc203bc0530cde01dc1e19215101a1d5c3d594050145041629f806b242a20343ab810d14b5034e0f0800a814725cc609409f851a0c5c17a800b0042027c5da80a3020a057c2e6802b047600e413f40a380420a3404f806b176a14fc354800b074e0124346817d0312151c0298c430145027e18b8ff10379002e146809f0fee027c1fd800b07f6027c0698ed324e61b0a069c547013f0084144805308de027c5f08c330496089c5808d0f11d9027e02980d31b1a0a240938675101a1d5c4078ee9212200840298647190e06bc5c08d1f013e0432093c0531b1a29642d88bc51922485440687572449028e0298d8d0e9630f2010c0a30042147428f8127201e058a093c2f926b20a94089828b1531)))) (q (q (ReplayFast.packedGroup 6 0x42058015058e1364672400380de028c03c800325fa50d203cc29100f1031602e806f06f6028c75493071ce20b84062863d0c7218cc6748002818b393c03740a380de19bc023801f05c101be029806f00cf019c538406f802a028c037805313ea002c062880d0eae02ee9e1934914e101be00a84b300de014c0058ad880df02ec0298edb00de202c3da801d1e12264a067c5091e9e13fc28487fd124a31bc799830b061210c422182210406082c99b86ab1cea13ac2e2845907f102ee02980a3001602ec9e880c5101a1d5c06793b308aa002462840cf88ba040c243866f01761362062cedb0b3502ee0298009150a002c05d8a71060e2b6205dc0090176203402980150966028c0678149018902ee00a84b3001633cc29680bb2429033e3b581ff1509031622e800b09f214fc282926515b102ee33780150b6e16ac5a780010b4902ce00a80b30b5616bc51740b38b463acc0e9801515ba16dc58b8e5d160502c608f8014809319f4365401d931e0124062801c8093014c0588015003a2b14024815a816302c456283a7003a012456085ab016618441cb80bb286502ce0588ac50b56007432d84c714ae02cc557909b0c461b741b680c580022afa058c0c5016212d4024801d074e20e456083972386295c2d38a2500e6077407781a68163007426584a314ae289455780cf0189007652b801d00ca03740588abe81bb03745638abd14da263c14b8305057103760248a90803b2af456281e701ba034c563855714ae03ac0bc8efd002a074c2618dc1101a202c3ab87b5054e188c560801d25a103ae06e80d3158e155c68c80151b8220543fd8aae81bb012403c40c180ba3b3a059c10b155d01260248ac503ce0124562800b158e195c34480b3051a00047ea8015018214fc06e853f223232145be8c8b09863c7a060c00b051a3f5456380490aae03045d8897b0a7e0c0c62640c18182168c53680dd969a28fc0eb8a248183041c53640b380ba01246128bdd00162b1c57e8c21127a4eec5f6404994ae263c06080110092005425180b300ca321c58980cf83ba0d72059c0650165030600880c109962aba059c10b089e0c9c059875d15521ec423d40c181822b1c05880c580ca2afa060cabd00220124269898f14da39845d88a8080930a3400884cd099e295c1d38049094628945578193019e03142278c85018227fa062c193155e1b2406281d716f9033e354801c80f701bc033c053152a014c52d807900f625f403d804500f219bc38a806702061704056c05d28be25f46d884570c7a4f5c7ad407b80a62b64182865d0db6168c30785ed060a19745824071956238b452c4063877a005202ec64f058e1944352864f0ca604541e1805c802b2a9c03d828d002a033c0318a5e802b00540328aa501ba28842d487e3015a01c47a2886d01d5037600a8065154a1924067806300e207ec3d085e514bd033e51080ad00c60054534829701ba1d8c3f1928d19ce395406740dd94d200543ab821f019d02b600a80cf01ba303432680631a8201c40fd85e50f3e1f6c07d8a2080c701ec14680ad00c62a32056c07b015a0a3454640ad944202b4529801500ca2a94196807b01ba07740828543017e401a082c32d131606a46c2911709622a8a056c01500ca2a942d48a5303ba0054056832d131606a46c2911b0cfa444a056c015099604540e380ac80c728841968a6903fa319c031407b94420414552810916c601c40fd807a8213288400a806500e207ec55285a906a628ea082c0650029037600a8065051101c6529807114fa00540328aa50532288434f80fb03ba515a038c071002a193c091407194a600540328aa514423d943ef875f271629f400a8065154a3d943ef875f03b20ab42d49343151a073c038813f1315033e0328aa4802b2aac00a80531549005600080148117414c73d808a802b00540678aa501ba2aac29f8a690cba19cc4068757015e294c297800281bb037455580150a7e07ec534865d1bee19cc40687571476179c52f8883144103760678aa5008e005600a8aa5019f014c55540978176183a00acaab01a629a40678097065a0d343be8a3b01da00541974097819e025c5fa828d16c5025e5558557020a3bf40e980cf01a629a432e834d169a20c42d180dd051a03b4676801526d6025a06ec0dd144104160678a69021204140e98eb3003e28ea082c001155604141468bf519c23972084c0cf01a629a4555834d155a20c436b8a3b0bda03b400f8096819f042455580d3019e29a432e80010aae168c5108673101a1d5c4418a5917fe3034603814d127a30040048bea82132aac06980cf048629a40008557020e368c52c8bff181a1e3c914814d1801041e2ab858103a600046ab8e5c819f155c77e81d314d2393c2d18b4d1442033c6034105974a3b0a076c28d04c2011a053c8a91c32029a073c67d250e4372056d0670cfa41ba022c09f01a6002c02980450cde0b0c5388ad3152a28a449781fd0b5a086c06a8a8514863a4410681c91d4901160058045008629642fe8e9f0c1e1af417e85a30a0a297432c8673102e1dfc1978a8f01ce1da2052c66f054e2d343af8c6d2041028e0298a5a8143181c23a408d897e1cea022c0430cde027c1fd80450be202062fe860f06ca0d8c0aa854b06e202ea037c05314e10116021809f0bfa230c35e4043808a) (q (ReplayFast.packedGroup 6 0xc62240f980062a6a07bc003151103ce0018b2281df000c57240ed80062dc206dc00315e9033e0018a60817b000c58340bb80062caa056c00314ed027e0018b4080f7000c55c406b80062b82029c3790179011622e801c800701ac0568003051a01ea001c0530006296c04f806b000601142ab80d300024c2c40687ab017624fc68b8efd044a0da400a80af01da03bc06d80cf215a11dc00e844d0ac903be9458c1a81db01ac05d8d17127e155c6a780011dfa19bc26880150472259206dc00300d602ec68b800114b2155c00a8efd013e034c985880b0f6a2db425c8b648177000c0008a591faa0054035809f01a6170c05d8009003a052c53140bb813e000c03580d300024c2c405922f14b2298c03593ad081200742ab89250bda07e49eb9280813f000c02280530b5a03b46194003808a03b40f58003013e075c029866f022a4f0c1639066813f03b40298a428007002c001406b81da01aa045c00b011501ae04f853f00a60c8405d8ad90e9605ec03580ef00a6036a077ca1510161ed40298a43008a007424d800b072200540f58a5b1a0e017c115824d0e06018454a40db80122a1452d8d07262502ee29f806b00a6363490a880d0eae02ec52d404581b6027c02240db81de034c022c045146102b671a8002808b03bc0568311008902b602280ad01e603dc06d84c3002a002c51140db81ee03cc28484ff01de01141668edb18de44c4362880d102a109413887c10fa23ccc06d816d01f20fc427484ed08b6053c99b8867040503e694a8a2281ef03cc28480ef0cae1a2425d8e810d8a0fc42f68ef50a7e28b47cb8a16808b014c5148003008a286450e853f0cee20343ab80f90ee5011607984c3002a099c07984bb14322c7429f804501e612ec5a184c3002a03e498940f381de000451340ef80a628a2076cfd5000503ae791801c81d313dc00e40e7802a4fd424040dd8cfa458c06bc69100c103362678010818b193440e40ad80120072053d1bd236e1394881405980ca029c062867d00b2133c00a84cb019a10fc6e881eb022a08ac03a90dc814f019406284cb022a01642678015019a07ac21f80ad201a029c9e180b300ea16d40ae40ad83d6045405693c3016601d42da91711f920f048b34059818a448433584cf002a132c06680d7260a037402c83ff01d24af4160928701ce01d411540e98a8e0fec769912081bb19ac360869101ba0ce499a40dd8cd6448430692bc81af031489084cf002a035c33e9287023e406c2a340d78cd61b04426833b2579031606292b7019a008c2fe88b2818b033470d854a816f3e942728ff681670bb44bf40ad815a412c0ab8f82815b07447c440ab8046007202ec05d10a502a602e82a2814b01748a340a380ba389a046c05d04d501e602e82e680df017407e406980ba124a033c05d01ed018602e8e02809f017493b404b80ba4b7a023c05d06b500de02e86a6801b0174321400b9d123f540068053006e002c03340378b6600340298d8d008e310c9fe801d06fa03a433a8037101900364cc837d02d216cc023801d24da0fc412982c704ca003412e81bb14ed00de3e0841307e211b2019c5b30c1200cc023837d006e122431a8641025202b201bc047006e02a439c8566808f011c1be8158808f36c4023837d1e4616ec02e804f0096035ca2f404b80ba1a543368560808f11741be8f231b62054c1f5835f01e613f201bce0b1b6100ce0cd926c8043337400a400380de19bc00a80010006011404680af006614fc023867710261f9c01b8a5f196e354c2f38020806f14fc046867710261f9c4068757015e14fc0228ae31aa600dc53a89bd148d00de2f38a17149629144368a34804319bc0238a5f229a0082019c01500de0004001808d008a19bc2ab8033051a007c076857f05860c8c0598d4f236610bc8e3403380de00dc051893f25d63f343378003008a074c00a8001011a168c32d921510261cfc40687571e52012c019821100c230fc5f481fd00d20872030c8fb14f100ce037800301464a4c00e80150002023401b85a30cb648542ab814d0065012e52c88fb14dd00ce03c806f006e028c49f92eb1f9a19bc0019293003a0054000808d0b46196c90a88150fa2202c91788130fce20343e087570aae02bc55880b7124a10c463781991e6617dc2f683a90782187c7a88ef50b3a503ca0883f100c200cc0258f6b03da39d203cc06f006e028c0019293003a0054000808d0b46196c90a880b245e20343e087ab00f2376c2f68ab110223bd2051c01500de0004001808d006e01142d1865b242a20543e8880b245e20343e087ab0eae203c3238369014600746ed8ab1035e031405580cf014a306c47d8c82814b01bc0018015000202342ab80370b46196c90a88150fa20da4051880d0f5600746ed8ab10c8e203c0d787c1101648bc06280ab019e066431180a514a902ae0228b7b16ca23540558bb8819f075c52a40c5803a376c0229375116a2bec58880ab819e1152051c06f006e155c306905680f3011400e8ddb1562249403c93751772075c60d403780ba01bc6f785570d26000c00a8001011a353c01b85ed0146044416d40a3808a33cc75981d31bde0da400080ab0cea0074406880b0f5648bc03c40378aae00dc0878eb280f301146ed8ab1124a3b1a001c06f0006031405185571dfa4bac7e6857d0cde) (ReplayFast.packedGroup 6 0x2c00a85a70a9e1a7c2878453019e077c0bd857112562a4a014c0c102d6008c012800b029e03dc06180ef000200dc14692c901f24b8c06883011e31008e0a2802502fe00a4035802303b204a40ab814f014900a60ab8409017e4182011c02302ae0094052800901ee053c0948135135203e2011c02502ae008c0774025804a05240578387252601ac22e8f070206003434f800901ee046c0b583f10c8a1fbc95093b3019d00960a48009000602bc0a4869f01ee0514067800b002a16d40ee8f6f0aee006617f806a801b03bc002c00500120064012866b001a010c01780390c1a425490e4025801a010c748803a801b00bc00c85a30072003426f86c1104a00f4014400d801a010c00c80250cd619f415f402580860b0a006c00d003a00140178039004a034c2fe8e9f039603c495b86350c6600a411b816b0bba07c41f884350a46063401f8033002900fe001854f272200fc02382b302ee042201fc17714b1009601780190b4600e401280290cd600f602b803e804b003400280190d221afc7ae8025016a062c0c18059007a012c2dd8231010e05f201ec019005e00f202cc019005e015c025803d8b7e3b0401e9248809700bc00c85a3007200fe0358149007d011e001817903be0a5c6148110804b01dc012400d808600bc01c86910312012c0238059001a019402b808e80b3012c02381890b9a13cc0c28043003200e4014866b24f606ac0be8e590911012e01c85fd1d3e18cc421404780960624348800d0d6a011a025c04300ca0b0a023c043256e0b0a021c039000a347c0178bb5062e0bd4348800925b6010c0468b98807f012c001402f81820012013d1270cfa44ea012c0390a45006600280c112fa00e400c80290cd6015c9c88155004a009c0ba84d8804f00e400c802912fa42ac35a860e804b0094307860300d100961fd94070c1e180c42a802505ea417a012c0190d6e17b4012897d007200a402b866b02aa000c03586371d0a0bac0178223222a1fbc3e9802706d2059c0ac402787ce039a012c0390032432402c4019a5363944013940d20be215400c8641007e009c01280e300f1009e4be8317176a2e641488ff101290066348805d253625f400c8bc921620a4c0729401004a1a441db80470336105a00cc0272536089c012801917323874360831f10aa0b0403cc1eb0d0209640a2401987321afc03e802f00320bac03c89a080fb4a6c4be802f03360bd4a00841680d30fbc0fb801480b318d42428028801b057c39b80ff0019012e0b38f44807b0054032867d282600f408f4005800a19ac02c8681009605cc00240598582012e002866b0022012c06e86808097001402590db07f6016406f946a807b07ac00a83ff1cb243d401e822a80b3004433e866b1d2a3b0400a80650d2202e482d9413051a047c0f583ff045600f403490f48097001402585bf002200e4269404b800a19ac06b8680801b4a74006403f8d22012c141400584ca0014146803b858600fc003400582d600e401d80050bfa07ac0b380590c6600a42ee800b0e6a16942e0916d22a2165c8ba4059a5f617f48118e9f031e09dc91580a1022500ee0b5806b02b6154c02c803b0246049407681630cce0a742f38007058601f40218dc9023202442f685d10fde113c3f2407d81da02f40b5803b0016015c2d2814d03d6170403e405982d601ac2a980810016015c2d2800302de05549a78058810319340b58553007202bc021808101e6091c06d408180860204094409186761afa040c16b0aa6075c2f38081024203f2040c16b0cce220c199875b0eaa000c3f38761004a4ae42d182fd26b626c202cc0590ee603ca02ccf310ee603f201cc039002a008c00e805901c2114c040818709461a440358001000605b40c081190122106c20b93cf1cd60ddc0cd80cb0c06151c05189e68123000402c80e1007200540b68081000601ac04880ed0aa2026c0b38ba0830314046ba40e1812201640008003030203840b585a901b5038602c83fb0002000c040806b0aa2008c0c8860f0bda180c0b58baf279e19943f180e10b322a641cb851b06ca00547d880428323024402c8181010201ac0008003007200540c88369274e1f7c3a0817b02ce486c06d419180720fec000841b01c23184a2e836506c500e6000803883030fec04080230302010ca2e8365279e03841b141818102016403580010006002c00a8181052e3c142d3816a83030164056408d811a1afa048c0810d2200dc65d88c30302024402186c0810306442fe80010016183c63092fb00b202020c8d2fb00b2010c040d45d0101061e2a188c3116506060608181051a48aa04fc00b013d05fe000800380062b5a01fc003007d00ee001803a81eb000c07a417d800607ba047c003011d05ee001899882f3000c0bf4175800606c2068c00301a105c600190b882df000c4e9416d8006378a0b5c00315b9059e00188fe82cb000c4ce4163800631020aec0030c39056e001901682b3000c2ba41578006358a0aac0030fa9054e001822882a3000c60b414f80061d620a6c00311cd052e0018cd68293000c3df4145800628ba095c003159d04a60018a48824f000c5fe412580062fca091c00317cd04660018c18822f000c5ae411180062f2a087c003173904360018bd68213000c64b410780063452082c0031b3103f60018c5681f7))) (q (ReplayFast.packedGroup 6 0x4ee433e802f1a65008614680010032004426693b925da019405f40198002004400c8727000200840758019002219f426680d9000a28e4058873507460e84064802d1142029a010c0010022133400c8a0b074219f4058401980020044266805f0002004426680190cf6008200cc00100221334340803106860bd40b480330032032439a843900520404011403180020044266803125b500ce01880a900330064019803523ed00ce019804b00ae400a00cc01900fa01640488ff4803300647ff8015201100d6901808d202900ce7fc90df226604e44bf82170432463c633916480631b2c38780590e3100be05586ca8047008c01780310066012c06d8fa8806747bc2729108806301f402c80b6805f00bc03e80591ff900be809804b23e9008e065869b0102037200cc081011247b2005c0791fba01e400591c6801b4bb400691a6801f000400385bf006a003c1af83d307b646ac8d380932359003e8d981f5042a26b40ce9154801b02048d6400b80fa4702004c5bf0001000e032800180060004004800301160062004c0030046003400c800b024e193408780050002003c083816b0012143c51c803f00a200bc035400d801a003e0018019070e0384012802300a9003600680030032003c00586a90252179c0358001147202840b580d1005f000c00c802300163ecc16591c4801f00bc004800300320e1c005868d000a000419580a102d624fc33281d3019e224406281030f6a122c251800e805f00340018009005e049433084530a1e193463481e90bda0fc477a814a805f374c32680ce800700bc00280ef0d1204a4067800303be17a40048019001616946f5402f8032002c002800300460304017805d02ca000c00c800b00ba001408b85a30032002c001805d0cc2008c30785ed160a02ea017c0c101ee053c0678003005e1a4c0358f6f028900be96d801880470a3401182a1005d008e011800100323bb47d5402f8032008c0178f90801f00fc007402f8032008c000802f0afa16ec26c848a805f008c8278018805301140744023800605ac00c8469004616a404f85a480470064146800b02ce07ac2e0816b1a1e00fc8b6401f818e4b3a00cc11502a20064057801f09aa1314721805b00f500660008019051a008c0f58167009e045471580608047051405681a102d5006607a807b0032007c01180970012113c79a84a30002000c65f8094804700040018dc9000a007c014875f00461a3c00486a0805300a49d9810b02f500a60008003000a008e07786890012006400f80a501ee077c017401981f201ec011812b019e00246e48005003e03bc34487a1105e373c07787210031008e011800906d2372400f8001000600a407680bd012e106c350809b0ea64e6a014c00102ce000c0048151000a007c44886890c32037c4aa810c804700140608153019e002400f80f701de0c045c5401f803e000c2f48129003e000c2f2806b0d26053c01b401f800200c4019802900d6179c0678129003e01ec002844f025603dc07780f90cc235bc011882e806700a403585e7051a04a2018c02900d6179c017c0c1025100a60008e3509a2355c002802f006200cc1d08029007a03440b540298aae00ec2f182371b9a1a4c01b82e501c20e2c014403d814228e4902403180f60014017800102d6199471a8d57019e00fc095812901de03dc0a2850b27161fcca20402f8002007c71a83151aae13440b5814500d203449034029805e00f40148030817f07ac68380d2814f02fc05380811329028e66a8fb9011e3eda03cc0a300f202447f040a381463f9a070c03b0825037e002868902b90376888921309ca482a06dd00b09ca404a029c0431fb900ce9758052805f00bc019803c817f02fc8e540d7874a330c016801b173d01d6844807520fe4bb48408091210501d602c9082809f035c06d80dd009e035c000807503d6037c02f834122b23f04103808922ad037e01b80dd81ae036c00080250d22035c024901b010a24ec2a3404982a202cc9e1801107fa017402440db819a054206bc0d9051a000400580db034620ec39a80d681b70364081896d001600042a38dc501af035c00580d9051a000402f816703d61c0c03040d7851a017c0b381eb01a7455c7e0808922b1032e80e83c91f59030e86a8133225102fe8e784e5220d02ae38880910e3102963248358814702248e840a18a1e141c08240978d121a3405580fa803b00ec00e4095972a05aa00ac3a9002902461d98014811f0ec400a408d875e0052044c3b50029021e1dc801481030f0400a407d879a005203cc3bb002901de1e2801480e701cc00a40698b5e005202ec5b5002901661df801480af0eb400a404b878e0052023c3ab0029010e1e58014807f0e5c00a401d89f6007201ec4fd003900ee204801c8067103400e402f88c60072014c4650039009634a801c8047193413440198a060222004c02500720024011800b002a00a40b580250d3e199401780030066006408680970bda08bc07d4019801605ac01e85050076002c00a85a70d5e20bc3eb8baf00321b1a01ec45d001600542d385471da2391c77983f11c9201ac24485ef07e500ce0128023001600540b5802f00061994077817101a200cc01dc5ed012d00ce72088330d5d00be00080248013009400080250072000c014816b01de0024094801d0046) (q (ReplayFast.packedGroup 5 0x440e64001804e0002028c0a30001013e0088876809720dc000404980223262023c0111ea50116008807e807f004429c403da496000201bc4cf000100c633c8000805f1334000402989960002012c0110581008600881a8802f00040109159002e01944c1897f03ba264a010c00100220084002806526f216fc0f58637004a0bdca03809c804b004400b820120c5008601091cd005200948e0402980521c047f040298042473403b92ed2371009604380471fc24ee48dc4021802200848418025005224c41d18099238100a601480250042420c04c85471ba24702014c4d3004b000400884cb0352000400880252382132c894803f10ed008608a8021004b000439a84cb002e37447608a07239d008678991c1004a00849d880b08043091401083fe804b4ec403c4021800219e42bc8066802f005c0128fe0802f00a48948017239a04ec0a090d5105a420a00bc001002e00a426680210186045484140218002004400b84cd004200a4894882d210608cc0ca81cc802f00a400b4021800200a401084cf002f4ec492280852106005c05a812d018500a6000801127c2172c80d908321aa04dc8e684cf03510096008806d005244a40d480250be6278a014c06d027e338c6559082804b00047028021a39a00848418cab21aa04ec09e8fe127c244a2010c141028604dc8948fe10b96435200ccdf30001004601080190022081405981a1037d004600c8115002225fc0128265000e00a41fd828d211228ac2c8858f2102422c383843b005a09f4097906701ae08b48244029800216fc012c0110032045401a80751ef200ec840803f1455004601880010032045401b9081002200cc01480cd000a047424b90871b2e138439183e507c2323c1468025005d00c60008011003204540198029019a09940038031089e128c05784790f661c5c8248147069204bc10982f91ce2419a01bc0010022006408a803300520f6c1ec8f792112085c104403384ca20fc00340318002006408a803313ee00dc0668031006a00fc7bc90810077010483f8081210500de00c8005006627f408a8ab10a16421c00f801913ee272411380d48067000400c8115000a00a40668ab10066421c2858aba8067000400c811500520334002801f044e00ca014c029006b4ee4042924520fe420c05c801b002a49c48404033803229ac06a8ab480630064027811500e900be6839066805301cc7bc40258002160c34040239ef20224840402180c2000400c80110d22009401084cf14720454011871f0dfa143c0e140238002004401083e10931008602f800100320454032801900921bf200cc0010022133400c92ed0042) (ReplayFast.packedGroup 4 0x1280150002000c2f98cab005e00dc0028205009e4162002c005002a000401b80031eaa21ec9c48131025e00b401580c72672003c06483a50012013400381610c16002c2f98cab005e004401f90588017143c00e400180060034001801511160ff400b887b001600c403780070be600042a3804510ca20fc0398012801b0e841d1802d019204b2001c015000600bc02f8015000600bc0068a0b09060e84058400d801a008487a803312fd000e001801b001a006200dc00d0042045400f801b20b2013c02385a90012422200dc01f040a06fc03881fd000e012c11381c30022142c00d401f822a0084059804520b100662698014801b007c00a80370072006438083a3009200347ec4019802a00a400c81bf040a007c01b8099235209240fe80b2803300540148115006e00d400a8029022a007c83e8039006e01241d18018803f00540148115006e00e40088075006a3de401d8039002a00a40088115006e00d400cc023002d00460e181bf060a004200ac019002a005c01e8063011e009c07293b901063e048da401b803e0a048d84015807a006400b802701ca4ee404191bb003600543ff40278086009c02080532385010e028806300863f6a028d1bb01023f8a013c08f01123f8a000c5a300a2010c04480008023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38784 : (runProg 6 (evenMask 217) (s38784,get4 s38784 0) p38784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h43 h64 h76 h78 h84 h88 h90 h91 h102 h104 h107 h110 h115 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s38784 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,Z6863,(R u1 Z4 1)⟩,⟨Z938,(R Z4877 u76 76),(R Z7824 u104 104),Z938⟩,⟨(R u102 Z1899 102),(R Z5355 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u120 Z2855 120),Z6050,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4071 u14 14) u78 78),(R Z7130 u28 28),(R Z189 u76 76)⟩,⟨(R u71 Z1172 71),(R (R Z4971 u14 14) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,(R Z5471 u91 91),Z2164,Z2164⟩,⟨(R Z3119 u128 128),(R Z6276 u104 104),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4298 u90 90),Z7337,(R u65 Z431 65)⟩,⟨Z1557,(R (R Z5082 u84 84) u90 90),Z1557,Z1557⟩,⟨(R u62 Z2354 62),(R Z5627 u115 115),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,Z6488,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4734 u14 14) u76 76) u78 78),(R Z7591 u28 28),(R u71 Z739 71)⟩,⟨(R u102 Z1751 102),(R Z5216 u91 91),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2608 u118 118),Z5833,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3620,Z6742,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,Z6894,(R u65 Z26 65)⟩,⟨(R (R Z996 u24 24) u28 28),(R (R (R Z4909 u14 14) u78 78) u84 84),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u7 Z1984 7),(R (R Z5392 u90 90) u115 115),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),Z6104,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4114 u14 14) u78 78),(R Z7163 u104 104),(R Z270 u38 38)⟩,⟨(R u121 Z1280 121),(R (R Z4994 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2215 43),(R Z5498 u91 91),(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6328,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u43 Z500 43),Z4374,(R Z7418 u104 104),(R u43 Z500 43)⟩,⟨(R Z1600 u91 91),(R Z5108 u84 84),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2448 u107 107),Z5670,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3447,(R Z6566 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z794,(R (R Z4755 u76 76) u84 84),(R (R Z7647 u28 28) u104 104),Z794⟩,⟨(R (R Z1815 u107 107) u115 115),Z5248,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨Z2639,Z5858,Z2639,Z2639⟩,⟨Z3689,Z6765,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3955 u115 115),(R Z7029 u104 104),(R u1 Z42 1)⟩,⟨Z1075,(R (R Z4930 u14 14) u78 78),Z1075,Z1075⟩,⟨Z2035,(R Z5413 u90 90),Z2035,Z2035⟩,⟨(R u121 Z2963 121),(R Z6151 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4163 u84 84),(R Z7205 u28 28),(R u71 Z327 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5031 u14 14) u78 78) u115 115),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2258,Z5549,Z2258,Z2258⟩,⟨(R Z3260 u128 128),Z6368,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z559,(R Z4494 u115 115),(R Z7479 u104 104),Z559⟩,⟨(R u88 Z1643 88),(R Z5155 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2487,Z5704,Z2487,Z2487⟩,⟨Z3515,Z6632,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4797 u76 76) u90 90),(R (R Z7749 u28 28) u104 104),(R u65 Z843 65)⟩,⟨Z1831,Z5290,Z1831,Z1831⟩,⟨(R (R Z2716 u84 84) u115 115),Z5964,(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,⟨Z3735,(R Z6796 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4030 u76 76) u115 115),Z7079,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R (R (R Z4950 u14 14) u78 78) u90 90),Z1119,Z1119⟩,⟨(R u121 Z2119 121),(R Z5436 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6212,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4231,Z7268,(R u88 (R u71 Z363 71) 88)⟩,⟨Z1478,(R (R Z5052 u14 14) u78 78),Z1478,Z1478⟩,⟨Z2304,Z5588,Z2304,Z2304⟩,⟨Z3341,Z6428,Z3341,Z3341⟩⟩,⟨⟨(R Z649 u78 78),(R Z4630 u115 115),(R Z7530 u28 28),(R Z649 u78 78)⟩,⟨(R u65 Z1700 65),(R Z5195 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2556 u115 115),Z5778,(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3572,Z6712,Z3572,Z3572⟩⟩,⟨⟨Z884,(R Z4839 u76 76),Z7780,Z884⟩,⟨Z1859,(R (R Z5321 u90 90) u91 91),Z1859,Z1859⟩,⟨(R Z2769 u118 118),Z6014,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3784,(R (R Z6843 u28 28) u104 104),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3854,Z6867,(R u1 Z9 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4883 u76 76),Z7830,(R (R Z964 u84 84) u91 91)⟩,⟨(R u102 Z1905 102),(R Z5359 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2866,(R Z6062 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z194,(R (R Z4083 u14 14) u78 78),(R Z7135 u28 28),Z194⟩,⟨(R u120 (R u88 Z1217 88) 120),(R (R Z4977 u14 14) u78 78),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨(R Z2187 u110 110),(R (R Z5483 u91 91) u115 115),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6294,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z454,(R Z4315 u91 91),(R Z7372 u104 104),Z454⟩,⟨Z1571,(R (R Z5087 u84 84) u90 90),Z1571,Z1571⟩,⟨Z2404,Z5632,Z2404,Z2404⟩,⟨Z3413,(R Z6542 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4738 u14 14) u76 76) u78 78),(R Z7595 u28 28),(R u71 Z746 71)⟩,⟨(R u102 Z1756 102),(R Z5221 u91 91),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2616,Z5839,Z2616,Z2616⟩,⟨Z3637,Z6746,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,Z6939,(R u65 Z30 65)⟩,⟨Z1046,(R (R (R Z4915 u14 14) u78 78) u84 84),Z1046,Z1046⟩,⟨(R u7 Z1992 7),(R Z5397 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2950 121),Z6115,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4126 u84 84) u90 90),Z7167,(R u102 Z292 102)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4998 u14 14) u78 78),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u43 Z2245 43),(R Z5504 u91 91),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3211,Z6335,Z3211,Z3211⟩⟩,⟨⟨Z514,Z4422,(R (R Z7448 u28 28) u104 104),Z514⟩,⟨(R Z1604 u91 91),(R Z5119 u84 84),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2452 u107 107),Z5685,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3471,Z6580,Z3471,Z3471⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R (R Z4763 u76 76) u84 84) u115 115),(R Z7734 u28 28),(R (R Z807 u76 76) u78 78)⟩,⟨Z1819,Z5254,Z1819,Z1819⟩,⟨Z2670,Z5871,Z2670,Z2670⟩,⟨Z3707,(R Z6774 u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3982 u76 76),(R Z7043 u28 28),(R u65 Z63 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z4935 u14 14) u78 78),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5419 u91 91),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6172,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4182 u84 84),Z7223,(R u71 Z331 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5036 u14 14) u78 78),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2279,Z5562,Z2279,Z2279⟩,⟨Z3319,Z6380,Z3319,Z3319⟩⟩,⟨⟨Z599,Z4511,(R Z7491 u28 28),Z599⟩,⟨(R Z1655 u128 128),(R Z5170 u84 84),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z5763 u115 115),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3522,(R Z6656 u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4803 u76 76) u91 91),(R Z7753 u28 28),(R u65 Z851 65)⟩,⟨Z1835,Z5294,Z1835,Z1835⟩,⟨Z2731,Z5978,Z2731,Z2731⟩,⟨Z3741,Z6804,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4050 u14 14) u78 78) u84 84),Z7088,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z4954 u14 14) u78 78) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,(R Z5444 u91 91),Z2136,Z2136⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6224,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z387,(R Z4259 u90 90),Z7275,Z387⟩,⟨Z1490,(R (R Z5058 u84 84) u91 91),Z1490,Z1490⟩,⟨Z2316,Z5594,Z2316,Z2316⟩,⟨Z3355,Z6440,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),(R Z4654 u115 115),(R Z7547 u104 104),(R u7 Z707 7)⟩,⟨Z1712,(R Z5201 u90 90),Z1712,Z1712⟩,⟨Z2573,Z5785,Z2573,Z2573⟩,⟨Z3589,Z6718,Z3589,Z3589⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4844 u76 76) u115 115),(R Z7798 u104 104),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1866 u104 104),(R (R Z5326 u90 90) u91 91),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u62 Z2790 62),Z6021,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3792,(R Z6847 u28 28),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R Z6874 u104 104),(R u1 Z18 1)⟩,⟨(R (R Z969 u91 91) u115 115),(R Z4888 u76 76),(R Z7845 u104 104),(R (R Z969 u91 91) u115 115)⟩,⟨(R u102 Z1957 102),(R Z5375 u90 90),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2938 57),Z6076,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4094 u14 14) u78 78),(R Z7147 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R (R Z4983 u14 14) u78 78),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨(R u43 Z2198 43),(R Z5488 u91 91),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6304,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4330 u91 91),(R Z7390 u104 104),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1578,(R (R Z5092 u84 84) u91 91),Z1578,Z1578⟩,⟨(R u43 Z2418 43),(R Z5646 u115 115),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3425,(R (R Z6550 u28 28) u104 104),Z3425,Z3425⟩⟩,⟨⟨Z754,(R (R (R Z4744 u14 14) u76 76) u78 78),Z7608,Z754⟩,⟨Z1765,Z5234,Z1765,Z1765⟩,⟨Z2623,(R Z5845 u115 115),Z2623,Z2623⟩,⟨Z3645,Z6751,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R Z6972 u28 28),(R u65 Z34 65)⟩,⟨Z1058,(R (R (R Z4920 u14 14) u78 78) u84 84),Z1058,Z1058⟩,⟨(R u7 Z1997 7),(R Z5402 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),(R Z6130 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4138 u84 84),(R Z7192 u28 28),(R u71 Z318 71)⟩,⟨Z1355,(R (R Z5014 u14 14) u78 78),Z1355,Z1355⟩,⟨(R u43 Z2249 43),Z5514,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3233 u64 64),Z6344,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4450 u115 115),Z7461,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5132 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2459,Z5689,Z2459,Z2459⟩,⟨Z3495,Z6590,Z3495,Z3495⟩⟩,⟨⟨Z811,(R Z4774 u76 76),(R Z7738 u28 28),Z811⟩,⟨Z1823,Z5271,Z1823,Z1823⟩,⟨Z2680,Z5939,Z2680,Z2680⟩,⟨Z3713,Z6780,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3995 u76 76),Z7049,(R u65 Z67 65)⟩,⟨(R u88 Z1104 88),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨(R u57 Z2089 57),(R Z5425 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6184,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4191 u90 90),Z7234,(R u7 Z335 7)⟩,⟨Z1461,(R (R Z5041 u14 14) u78 78),Z1461,Z1461⟩,⟨(R Z2289 u107 107),Z5571,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3323,Z6396,Z3323,Z3323⟩⟩,⟨⟨(R Z621 u14 14),Z4567,Z7499,(R Z621 u14 14)⟩,⟨(R u1 Z1668 1),(R Z5176 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2512 57),Z5768,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,(R Z6680 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z859,(R (R Z4812 u76 76) u91 91),(R (R Z7761 u28 28) u104 104),Z859⟩,⟨Z1842,Z5302,Z1842,Z1842⟩,⟨Z2741,(R Z5992 u28 28),Z2741,Z2741⟩,⟨Z3762,(R Z6813 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4055 u14 14) u78 78),(R Z7097 u28 28),Z158⟩,⟨(R u7 Z1149 7),(R (R (R Z4960 u14 14) u78 78) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2149,(R (R Z5449 u91 91) u115 115),Z2149,Z2149⟩,⟨(R Z3092 u64 64),Z6240,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4274 u90 90),(R Z7285 u104 104),(R u1 Z398 1)⟩,⟨Z1498,(R Z5066 u84 84),Z1498,Z1498⟩,⟨Z2332,Z5610,Z2332,Z2332⟩,⟨Z3373,(R Z6456 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),Z4670,(R Z7559 u104 104),(R u7 Z716 7)⟩,⟨(R Z1735 u38 38),(R Z5206 u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2582,Z5819,Z2582,Z2582⟩,⟨Z3609,Z6731,Z3609,Z3609⟩⟩,⟨⟨(R Z915 u90 90),(R Z4860 u76 76),Z7806,(R Z915 u90 90)⟩,⟨Z1871,(R Z5336 u90 90),Z1871,Z1871⟩,⟨Z2837,Z6030,Z2837,Z2837⟩,⟨Z3806,Z6853,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,Z6879,(R u65 Z22 65)⟩,⟨Z986,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),Z986,Z986⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5380 u90 90),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u57 Z2942 57),Z6090,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4102 u14 14) u78 78) u115 115),Z7154,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1242 57),(R (R Z4987 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2209 43),(R Z5493 u91 91),(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R u62 Z3181 62),Z6316,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4347 u91 91),Z7408,(R (R Z491 u78 78) u90 90)⟩,⟨Z1588,(R (R Z5100 u84 84) u91 91),Z1588,Z1588⟩,⟨Z2435,Z5665,Z2435,Z2435⟩,⟨Z3441,(R Z6558 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z779 u14 14),(R (R (R Z4749 u14 14) u76 76) u78 78),(R Z7623 u104 104),(R Z779 u14 14)⟩,⟨(R u43 Z1779 43),Z5240,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2634,Z5852,Z2634,Z2634⟩,⟨Z3661,(R Z6759 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3895 u76 76),(R Z7017 u104 104),(R u1 Z38 1)⟩,⟨Z1070,(R (R Z4924 u14 14) u78 78),Z1070,Z1070⟩,⟨(R u71 Z2021 71),(R Z5407 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2958 121),Z6144,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4151 u84 84),Z7199,(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),(R (R Z5019 u14 14) u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2253,Z5524,Z2253,Z2253⟩,⟨Z3256,Z6356,Z3256,Z3256⟩⟩,⟨⟨Z551,Z4476,(R Z7469 u104 104),Z551⟩,⟨Z1635,(R Z5149 u84 84),Z1635,Z1635⟩,⟨(R Z2475 u64 64),Z5697,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3505,Z6604,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4784 u76 76) u90 90) u91 91),(R (R Z7743 u28 28) u104 104),(R u1 Z823 1)⟩,⟨Z1827,Z5276,Z1827,Z1827⟩,⟨(R u120 Z2703 120),Z5959,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3719,(R Z6788 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4011 u76 76),(R Z7072 u28 28),(R u65 Z71 65)⟩,⟨Z1110,(R (R (R Z4945 u14 14) u78 78) u90 90),Z1110,Z1110⟩,⟨(R u57 Z2100 57),(R Z5430 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3020 57),(R Z6196 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4223,(R Z7254 u28 28),(R u7 Z341 7)⟩,⟨(R Z1472 u30 30),(R (R Z5046 u14 14) u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5580 u115 115),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3331,(R Z6412 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z641,Z4584,(R (R Z7526 u28 28) u104 104),Z641⟩,⟨(R u65 Z1692 65),(R (R Z5185 u84 84) u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z5773,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,Z6692,Z3566,Z3566⟩⟩,⟨⟨Z877,(R Z4828 u76 76),(R Z7766 u28 28),Z877⟩,⟨Z1852,(R (R Z5315 u90 90) u91 91),Z1852,Z1852⟩,⟨Z2758,Z6002,Z2758,Z2758⟩,⟨Z3778,(R Z6839 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4063 u14 14) u78 78) u91 91),Z7105,Z164⟩,⟨(R u88 (R u71 Z1165 71) 88),(R (R (R Z4965 u14 14) u78 78) u91 91),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2159,(R Z5466 u91 91),Z2159,Z2159⟩,⟨Z3105,Z6260,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z422 65),(R Z4286 u90 90),(R Z7310 u28 28),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2344 u110 110),Z5615,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3380,Z6471,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z723 7),(R Z4706 u115 115),Z7574,(R u7 Z723 7)⟩,⟨(R u102 Z1744 102),(R Z5210 u91 91),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2589,Z5826,Z2589,Z2589⟩,⟨Z3614,(R Z6738 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z922,(R Z4864 u76 76),Z7812,Z922⟩,⟨(R Z1894 u38 38),(R Z5345 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2848 u56 56),Z6040,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3824,(R Z6858 u104 104),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3839,(R Z6864 u104 104),(R u1 Z5 1)⟩,⟨Z940,(R (R Z4878 u76 76) u115 115),(R Z7825 u104 104),Z940⟩,⟨(R u102 Z1900 102),(R Z5356 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u120 Z2859 120),Z6052,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4074 u14 14) u78 78),(R (R Z7132 u28 28) u104 104),(R Z190 u84 84)⟩,⟨(R u71 Z1174 71),(R (R Z4972 u14 14) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,(R Z5472 u91 91),Z2177,Z2177⟩,⟨(R Z3120 u128 128),Z6284,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z440,(R Z4306 u90 90),(R Z7354 u28 28),Z440⟩,⟨Z1559,(R (R (R Z5083 u84 84) u90 90) u115 115),Z1559,Z1559⟩,⟨(R u62 Z2360 62),Z5628,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3388,Z6492,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z4735 u14 14) u76 76) u78 78) u90 90),(R (R Z7592 u28 28) u104 104),(R u71 Z740 71)⟩,⟨Z1752,(R (R Z5217 u91 91) u115 115),Z1752,Z1752⟩,⟨Z2610,Z5834,Z2610,Z2610⟩,⟨Z3632,(R Z6743 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,Z6920,(R u65 Z27 65)⟩,⟨Z1023,(R (R (R Z4911 u14 14) u78 78) u84 84),Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R Z5393 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z6110,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R (R Z4115 u14 14) u78 78),(R Z7164 u104 104),(R (R Z272 u14 14) u38 38)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4995 u14 14) u78 78),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2242,(R (R Z5499 u91 91) u115 115),Z2242,Z2242⟩,⟨(R u126 Z3199 126),(R Z6330 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u43 Z503 43),Z4399,Z7419,(R u43 Z503 43)⟩,⟨(R Z1601 u91 91),(R Z5113 u84 84),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2449 u107 107),Z5671,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3449,(R Z6568 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z804,(R (R Z4758 u76 76) u84 84),Z7667,Z804⟩,⟨(R (R Z1816 u107 107) u115 115),Z5250,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨Z2666,Z5859,Z2666,Z2666⟩,⟨Z3690,(R Z6769 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z3974 u14 14) u76 76) u78 78),Z7038,(R u1 Z43 1)⟩,⟨Z1076,(R (R Z4931 u14 14) u78 78),Z1076,Z1076⟩,⟨Z2048,(R Z5414 u90 90),Z2048,Z2048⟩,⟨(R u121 Z2964 121),Z6155,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4166 u84 84),Z7211,(R u71 Z328 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5032 u14 14) u78 78),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2259,Z5559,Z2259,Z2259⟩,⟨(R Z3261 u128 128),Z6370,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z561,Z4498,(R Z7481 u104 104),Z561⟩,⟨Z1644,(R Z5156 u84 84),Z1644,Z1644⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z5707,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3517,(R Z6636 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4799 u76 76) u91 91),(R Z7750 u28 28),(R u65 Z845 65)⟩,⟨Z1832,Z5291,Z1832,Z1832⟩,⟨Z2719,Z5968,Z2719,Z2719⟩,⟨Z3737,Z6799,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4042 u76 76),Z7080,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1127 u118 118),(R (R (R Z4951 u14 14) u78 78) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2126 121),(R Z5437 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3031 57),(R Z6214 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4254 u90 90) u91 91),Z7270,(R u71 Z365 71)⟩,⟨Z1479,(R (R Z5053 u14 14) u78 78),Z1479,Z1479⟩,⟨Z2308,Z5590,Z2308,Z2308⟩,⟨Z3351,(R Z6430 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z650 u78 78),Z4646,Z7536,(R Z650 u78 78)⟩,⟨(R u65 Z1701 65),(R Z5196 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,(R Z5779 u115 115),Z2560,Z2560⟩,⟨Z3574,Z6713,Z3574,Z3574⟩⟩,⟨⟨Z887,(R Z4841 u76 76),(R Z7787 u104 104),Z887⟩,⟨Z1860,(R (R (R Z5322 u90 90) u91 91) u115 115),Z1860,Z1860⟩,⟨(R Z2770 u118 118),Z6016,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3786,(R Z6844 u28 28),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R Z6869 u104 104),(R u1 Z15 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R (R Z4884 u76 76) u115 115),(R Z7835 u104 104),(R (R Z966 u84 84) u115 115)⟩,⟨Z1911,(R Z5361 u90 90),Z1911,Z1911⟩,⟨(R Z2877 u115 115),Z6068,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4090 u14 14) u78 78),(R Z7136 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u88 Z1222 88),(R (R Z4978 u14 14) u78 78),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R Z2188 u110 110),(R Z5484 u91 91),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6296,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z456,(R Z4318 u91 91),Z7375,Z456⟩,⟨Z1572,(R (R Z5088 u84 84) u91 91),Z1572,Z1572⟩,⟨(R u43 Z2407 43),(R Z5633 u115 115),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3415,(R Z6543 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4739 u14 14) u76 76) u78 78),(R Z7596 u28 28),(R u71 Z748 71)⟩,⟨(R u102 Z1757 102),Z5222,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2617,Z5841,Z2617,Z2617⟩,⟨Z3641,Z6747,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,Z6946,(R u65 Z31 65)⟩,⟨Z1049,(R (R (R (R Z4916 u14 14) u78 78) u84 84) u115 115),Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R (R Z5398 u90 90) u115 115),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),Z6116,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4130 u84 84) u91 91),Z7170,(R Z294 u78 78)⟩,⟨(R Z1312 u28 28),(R (R Z5000 u14 14) u78 78),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u43 Z2246 43),(R Z5505 u91 91),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3229,Z6336,Z3229,Z3229⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4430,(R Z7449 u28 28),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1605 u91 91),(R Z5125 u84 84),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2453 u107 107),Z5686,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3472,(R Z6582 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4767 u76 76) u84 84),(R Z7735 u28 28),(R Z808 u78 78)⟩,⟨Z1820,Z5256,Z1820,Z1820⟩,⟨Z2674,Z5906,Z2674,Z2674⟩,⟨Z3708,Z6775,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3986 u76 76) u90 90),Z7045,(R u65 Z64 65)⟩,⟨(R Z1101 u30 30),(R (R Z4936 u14 14) u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2055 u56 56),(R Z5421 u91 91),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6174,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4186 u84 84),Z7224,(R u71 Z332 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5037 u14 14) u78 78) u115 115),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2280,Z5564,Z2280,Z2280⟩,⟨Z3320,(R Z6382 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z615,Z4562,Z7494,Z615⟩,⟨Z1659,(R Z5171 u84 84),Z1659,Z1659⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z5764,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3527,Z6664,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4805 u76 76) u91 91),(R (R Z7754 u28 28) u104 104),(R u65 Z853 65)⟩,⟨Z1836,Z5296,Z1836,Z1836⟩,⟨Z2732,Z5980,Z2732,Z2732⟩,⟨Z3756,(R Z6808 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4051 u14 14) u78 78) u84 84),(R Z7090 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z4956 u14 14) u78 78) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2140,(R Z5446 u91 91),Z2140,Z2140⟩,⟨(R u121 Z3045 121),Z6228,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4262 u90 90),Z7276,(R u1 Z389 1)⟩,⟨Z1495,(R Z5060 u84 84),Z1495,Z1495⟩,⟨Z2318,Z5596,Z2318,Z2318⟩,⟨Z3357,Z6444,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z710 7),Z4659,Z7548,(R u7 Z710 7)⟩,⟨Z1715,(R Z5202 u90 90),Z1715,Z1715⟩,⟨Z2576,Z5788,Z2576,Z2576⟩,⟨Z3591,Z6724,Z3591,Z3591⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4845 u76 76),Z7799,(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1867 u104 104),(R Z5328 u90 90),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6023,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3801,Z6849,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R Z6875 u104 104),(R u65 Z19 65)⟩,⟨Z973,(R (R Z4897 u76 76) u115 115),(R Z7846 u104 104),Z973⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R Z5376 u90 90),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2939 57),Z6080,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4095 u14 14) u78 78),Z7150,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z4984 u14 14) u78 78),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u43 Z2200 43),(R (R Z5489 u91 91) u115 115),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6310 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4338 u91 91),(R Z7401 u28 28),(R (R Z488 u76 76) u78 78)⟩,⟨Z1579,(R (R Z5094 u84 84) u91 91),Z1579,Z1579⟩,⟨Z2429,Z5649,Z2429,Z2429⟩,⟨Z3427,(R (R Z6552 u28 28) u104 104),Z3427,Z3427⟩⟩,⟨⟨Z758,(R (R (R Z4745 u14 14) u76 76) u78 78),(R Z7613 u104 104),Z758⟩,⟨(R u43 Z1767 43),Z5235,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z2629,(R Z5846 u115 115),Z2629,Z2629⟩,⟨Z3649,(R Z6754 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,Z3884,(R (R Z6996 u28 28) u104 104),Z35⟩,⟨Z1060,(R (R (R Z4921 u14 14) u78 78) u90 90),Z1060,Z1060⟩,⟨(R u71 Z2016 71),(R (R Z5403 u90 90) u115 115),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),(R Z6132 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4142 u84 84),Z7193,(R u71 Z319 71)⟩,⟨Z1358,(R (R Z5015 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u43 Z2250 43),(R Z5516 u115 115),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3234 u64 64),Z6348,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z547,Z4462,(R Z7463 u104 104),Z547⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5133 u84 84) u115 115),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2461,Z5691,Z2461,Z2461⟩,⟨Z3498,Z6592,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),(R Z4778 u76 76),(R Z7739 u28 28),(R u1 Z814 1)⟩,⟨Z1824,(R Z5272 u115 115),Z1824,Z1824⟩,⟨Z2681,Z5956,Z2681,Z2681⟩,⟨Z3715,(R Z6783 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3998 u76 76),Z7050,(R u65 Z68 65)⟩,⟨(R u88 Z1105 88),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z5426 u91 91) u115 115),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6188,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4195 u91 91),(R Z7250 u28 28),(R u7 Z336 7)⟩,⟨(R Z1469 u30 30),(R (R (R Z5042 u14 14) u78 78) u115 115),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5573,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3325,Z6400,Z3325,Z3325⟩⟩,⟨⟨(R Z623 u14 14),(R Z4570 u115 115),(R Z7502 u28 28),(R Z623 u14 14)⟩,⟨(R u1 Z1672 1),(R (R Z5178 u84 84) u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),(R Z5769 u115 115),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,(R Z6684 u104 104),Z3534,Z3534⟩⟩,⟨⟨Z864,(R Z4813 u76 76),(R Z7763 u28 28),Z864⟩,⟨Z1846,Z5308,Z1846,Z1846⟩,⟨Z2744,Z5994,Z2744,Z2744⟩,⟨Z3763,Z6814,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z4058 u14 14) u78 78) u90 90),Z7100,Z161⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R (R (R Z4961 u14 14) u78 78) u91 91) u115 115),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2151,(R Z5452 u91 91),Z2151,Z2151⟩,⟨(R (R Z3093 u28 28) u64 64),Z6244,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4275 u90 90),Z7287,(R u65 Z415 65)⟩,⟨Z1499,(R (R Z5068 u84 84) u115 115),Z1499,Z1499⟩,⟨Z2334,Z5611,Z2334,Z2334⟩,⟨Z3375,Z6460,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),Z4686,Z7561,(R u7 Z719 7)⟩,⟨(R u102 Z1739 102),(R Z5207 u90 90),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2584,Z5821,Z2584,Z2584⟩,⟨Z3610,Z6733,Z3610,Z3610⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4861 u76 76),(R Z7808 u104 104),(R (R Z916 u84 84) u90 90)⟩,⟨Z1885,(R Z5338 u90 90),Z1885,Z1885⟩,⟨Z2839,Z6034,Z2839,Z2839⟩,⟨Z3809,Z6854,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,Z6880,(R u65 Z23 65)⟩,⟨(R (R Z992 u24 24) u28 28),(R (R (R (R Z4906 u14 14) u78 78) u84 84) u91 91),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z5381 u90 90),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2943 57),Z6092,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z247,(R (R (R Z4103 u14 14) u78 78) u115 115),Z7155,Z247⟩,⟨(R u57 Z1245 57),(R (R Z4989 u14 14) u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u43 Z2210 43),(R (R Z5494 u91 91) u115 115),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u62 Z3182 62),Z6318,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z4350 u91 91) u115 115),Z7409,(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1589,(R (R Z5101 u84 84) u91 91),Z1589,Z1589⟩,⟨Z2437,Z5666,Z2437,Z2437⟩,⟨Z3443,(R Z6559 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4750 u14 14) u76 76) u78 78),(R Z7624 u104 104),(R Z780 u14 14)⟩,⟨Z1788,(R Z5242 u115 115),Z1788,Z1788⟩,⟨Z2635,(R Z5853 u115 115),Z2635,Z2635⟩,⟨Z3663,Z6760,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3903 u84 84),Z7018,(R u1 Z39 1)⟩,⟨Z1072,(R (R Z4925 u14 14) u78 78),Z1072,Z1072⟩,⟨(R u71 Z2022 71),(R (R Z5408 u90 90) u115 115),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2959 121),Z6148,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4158 u84 84),Z7200,(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),(R (R Z5020 u14 14) u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2254,(R Z5527 u115 115),Z2254,Z2254⟩,⟨Z3257,(R Z6362 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z553,Z4482,Z7470,Z553⟩,⟨(R u88 Z1637 88),(R Z5150 u84 84),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R Z2477 u64 64),(R Z5700 u115 115),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3508,Z6616,Z3508,Z3508⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4787 u76 76) u90 90),(R Z7744 u28 28),(R u1 Z825 1)⟩,⟨Z1828,Z5285,Z1828,Z1828⟩,⟨(R u120 Z2704 120),Z5960,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3722,Z6789,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,(R Z4018 u76 76),Z7075,Z88⟩,⟨(R u88 Z1113 88),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨(R u57 Z2102 57),(R Z5431 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6200,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4225,(R Z7255 u28 28),(R u7 Z343 7)⟩,⟨Z1474,(R (R (R Z5047 u14 14) u78 78) u115 115),Z1474,Z1474⟩,⟨(R Z2294 u76 76),Z5582,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3333,Z6416,Z3333,Z3333⟩⟩,⟨⟨Z644,Z4586,(R Z7527 u28 28),Z644⟩,⟨(R u65 Z1694 65),(R Z5188 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),(R Z5774 u115 115),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,Z6700,Z3568,Z3568⟩⟩,⟨⟨Z878,(R Z4830 u76 76),(R Z7768 u28 28),Z878⟩,⟨Z1853,(R (R Z5317 u90 90) u91 91),Z1853,Z1853⟩,⟨Z2761,Z6004,Z2761,Z2761⟩,⟨Z3780,(R Z6840 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4066 u14 14) u78 78),Z7114,Z165⟩,⟨(R u71 Z1167 71),(R (R Z4966 u14 14) u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2160,(R Z5467 u91 91),Z2160,Z2160⟩,⟨Z3107,Z6264,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z424 65),(R Z4290 u90 90),(R Z7315 u104 104),(R u65 Z424 65)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5078 u84 84) u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R Z2345 u110 110),Z5616,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3382,Z6472,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),(R Z4707 u115 115),(R Z7588 u28 28),(R u7 Z725 7)⟩,⟨Z1746,(R Z5212 u91 91),Z1746,Z1746⟩,⟨Z2590,Z5827,Z2590,Z2590⟩,⟨Z3615,Z6739,Z3615,Z3615⟩⟩,⟨⟨Z924,(R Z4866 u76 76),Z7813,Z924⟩,⟨(R Z1895 u38 38),(R Z5346 u90 90),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R Z2850 u56 56),Z6042,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3830,Z6859,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,Z6865,(R u1 Z6 1)⟩,⟨Z942,(R Z4879 u76 76),Z7827,Z942⟩,⟨(R u102 Z1902 102),(R Z5357 u90 90),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u120 Z2860 120),Z6054,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4075 u14 14) u78 78),(R Z7133 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),(R (R Z4973 u14 14) u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2183 u110 110),(R Z5481 u91 91),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3123 u128 128),Z6288,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z443,(R Z4310 u90 90),(R Z7355 u28 28),Z443⟩,⟨Z1560,(R (R Z5084 u84 84) u90 90),Z1560,Z1560⟩,⟨Z2401,Z5630,Z2401,Z2401⟩,⟨Z3390,(R Z6534 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z4736 u14 14) u76 76) u78 78) u91 91),(R Z7593 u28 28),(R u71 Z742 71)⟩,⟨Z1754,(R Z5218 u91 91),Z1754,Z1754⟩,⟨(R Z2611 u118 118),Z5837,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3633,Z6744,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,(R Z6922 u28 28),(R u65 Z28 65)⟩,⟨Z1032,(R (R (R Z4913 u14 14) u78 78) u84 84),Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R Z5395 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2948 57),Z6112,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4118 u14 14) u78 78),(R Z7165 u104 104),(R u102 Z286 102)⟩,⟨Z1296,(R (R Z4996 u14 14) u78 78),Z1296,Z1296⟩,⟨(R u43 Z2243 43),(R (R Z5501 u91 91) u115 115),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3206 126),(R Z6332 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u43 Z509 43),(R Z4402 u115 115),Z7420,(R u43 Z509 43)⟩,⟨(R Z1602 u91 91),(R Z5114 u84 84),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2450 u107 107),(R Z5682 u115 115),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3469,Z6572,Z3469,Z3469⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z4760 u76 76) u84 84),(R Z7668 u104 104),(R (R Z805 u76 76) u78 78)⟩,⟨(R (R Z1817 u107 107) u115 115),Z5251,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2668,(R Z5864 u115 115),Z2668,Z2668⟩,⟨Z3691,Z6771,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z3975 u14 14) u76 76) u78 78),Z7039,(R u1 Z44 1)⟩,⟨Z1095,(R (R (R Z4932 u14 14) u78 78) u115 115),Z1095,Z1095⟩,⟨(R Z2052 u38 38),(R Z5417 u90 90),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2965,Z6158,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z329 71),(R Z4167 u84 84),(R Z7217 u28 28),(R u71 Z329 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5034 u14 14) u78 78),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2261,Z5560,Z2261,Z2261⟩,⟨Z3317,Z6374,Z3317,Z3317⟩⟩,⟨⟨Z564,Z4506,Z7483,Z564⟩,⟨(R u88 Z1646 88),(R Z5165 u84 84),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5761,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3519,Z6644,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4800 u76 76) u91 91),(R Z7751 u28 28),(R u65 Z847 65)⟩,⟨Z1833,Z5292,Z1833,Z1833⟩,⟨Z2722,Z5972,Z2722,Z2722⟩,⟨Z3738,(R Z6801 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4046 u76 76),Z7082,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,(R (R (R Z4952 u14 14) u78 78) u91 91),Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R (R Z5438 u91 91) u115 115),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z6216 u104 104),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R Z4255 u90 90) u91 91),(R Z7273 u104 104),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1481,(R (R Z5056 u14 14) u78 78),Z1481,Z1481⟩,⟨Z2310,Z5591,Z2310,Z2310⟩,⟨Z3352,(R Z6432 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z651,Z4650,(R Z7541 u104 104),Z651⟩,⟨(R u65 Z1703 65),(R Z5198 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2566,(R Z5781 u115 115),Z2566,Z2566⟩,⟨Z3575,Z6716,Z3575,Z3575⟩⟩,⟨⟨Z897,(R Z4842 u76 76),(R Z7789 u104 104),Z897⟩,⟨Z1864,(R (R Z5323 u90 90) u91 91),Z1864,Z1864⟩,⟨(R u62 Z2777 62),Z6018,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3787,(R Z6845 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,Z6870,(R u1 Z16 1)⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R Z4885 u76 76),(R Z7843 u104 104),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨Z1914,(R Z5362 u90 90),Z1914,Z1914⟩,⟨(R u120 (R u88 Z2911 88) 120),Z6070,(R u120 (R u88 Z2911 88) 120),(R u120 (R u88 Z2911 88) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4091 u14 14) u78 78),(R Z7140 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R (R Z4979 u14 14) u78 78),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨(R u43 Z2194 43),(R Z5486 u91 91),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6298,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z460,(R Z4319 u91 91),(R Z7378 u104 104),Z460⟩,⟨Z1574,(R (R Z5089 u84 84) u91 91),Z1574,Z1574⟩,⟨(R u43 Z2408 43),Z5636,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3417,(R Z6544 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4741 u14 14) u76 76) u78 78),Z7605,(R u71 Z749 71)⟩,⟨Z1758,Z5227,Z1758,Z1758⟩,⟨Z2619,Z5842,Z2619,Z2619⟩,⟨Z3642,Z6749,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,Z6957,(R u65 Z32 65)⟩,⟨Z1051,(R (R (R Z4917 u14 14) u78 78) u84 84),Z1051,Z1051⟩,⟨(R u7 Z1995 7),(R Z5399 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),Z6118,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4131 u84 84) u91 91),Z7188,(R u7 Z315 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5001 u14 14) u78 78),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u43 Z2247 43),Z5509,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3231,Z6338,Z3231,Z3231⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4442,(R Z7450 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨Z1606,(R Z5128 u84 84),Z1606,Z1606⟩,⟨Z2454,Z5687,Z2454,Z2454⟩,⟨Z3488,(R Z6584 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4768 u76 76) u90 90),(R (R Z7736 u28 28) u104 104),(R Z809 u76 76)⟩,⟨Z1821,Z5257,Z1821,Z1821⟩,⟨Z2675,Z5918,Z2675,Z2675⟩,⟨Z3710,Z6777,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3990 u76 76) u91 91),Z7046,(R u65 Z65 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R (R (R Z4937 u14 14) u78 78) u90 90) u91 91),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2083,(R Z5423 u91 91),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6176,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4187 u84 84),Z7225,(R u71 Z333 71)⟩,⟨Z1447,(R (R Z5038 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2282,Z5565,Z2282,Z2282⟩,⟨Z3321,(R Z6384 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z618,Z4564,(R Z7496 u104 104),Z618⟩,⟨(R u1 Z1663 1),(R Z5172 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z5766,Z2507,Z2507⟩,⟨Z3528,Z6668,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4807 u76 76) u91 91),(R (R Z7759 u28 28) u104 104),(R u65 Z854 65)⟩,⟨Z1837,(R Z5298 u115 115),Z1837,Z1837⟩,⟨Z2735,Z5984,Z2735,Z2735⟩,⟨Z3759,Z6810,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4053 u14 14) u78 78),Z7091,Z141⟩,⟨(R u7 Z1146 7),(R (R (R Z4958 u14 14) u78 78) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2141,(R Z5447 u91 91),Z2141,Z2141⟩,⟨(R (R (R Z3069 u91 91) u107 107) u115 115),Z6232,(R (R (R Z3069 u91 91) u107 107) u115 115),(R (R (R Z3069 u91 91) u107 107) u115 115)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4266 u90 90),(R Z7283 u104 104),(R u1 Z392 1)⟩,⟨Z1496,(R Z5063 u84 84),Z1496,Z1496⟩,⟨Z2319,Z5597,Z2319,Z2319⟩,⟨Z3359,Z6448,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z713 7),Z4666,Z7550,(R u7 Z713 7)⟩,⟨Z1726,(R (R Z5203 u90 90) u115 115),Z1726,Z1726⟩,⟨Z2579,Z5817,Z2579,Z2579⟩,⟨Z3593,Z6727,Z3593,Z3593⟩⟩,⟨⟨(R Z913 u84 84),(R Z4847 u76 76),Z7801,(R Z913 u84 84)⟩,⟨(R Z1869 u104 104),(R Z5332 u90 90),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2825,Z6024,Z2825,Z2825⟩,⟨Z3803,(R Z6851 u104 104),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R Z6876 u104 104),(R u65 Z20 65)⟩,⟨Z974,(R Z4900 u76 76),Z974,Z974⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R Z5377 u90 90) u115 115),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u57 Z2940 57),(R Z6082 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4098 u14 14) u78 78),Z7152,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R (R Z4985 u14 14) u78 78),Z1235,Z1235⟩,⟨(R u43 Z2204 43),(R Z5490 u91 91),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6312 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4342 u91 91),Z7404,(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1581,(R (R Z5096 u84 84) u91 91),Z1581,Z1581⟩,⟨Z2430,Z5652,Z2430,Z2430⟩,⟨Z3428,(R Z6554 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z777,(R (R (R (R Z4746 u14 14) u76 76) u78 78) u115 115),Z7614,Z777⟩,⟨(R u43 Z1770 43),Z5237,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2630,Z5848,Z2630,Z2630⟩,⟨Z3651,Z6756,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R Z6997 u28 28),(R u1 Z36 1)⟩,⟨Z1064,(R (R (R Z4922 u14 14) u78 78) u91 91),Z1064,Z1064⟩,⟨(R u71 Z2018 71),(R Z5404 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z6134,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4149 u84 84),Z7195,(R u71 Z320 71)⟩,⟨Z1359,(R (R (R Z5016 u14 14) u78 78) u115 115),Z1359,Z1359⟩,⟨(R u43 Z2251 43),Z5517,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3254,Z6351,Z3254,Z3254⟩⟩,⟨⟨Z548,Z4466,Z7464,Z548⟩,⟨Z1633,(R Z5136 u84 84),Z1633,Z1633⟩,⟨Z2463,(R Z5693 u115 115),Z2463,Z2463⟩,⟨Z3501,Z6596,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4779 u76 76) u115 115),(R Z7741 u28 28),(R u1 Z817 1)⟩,⟨Z1825,Z5273,Z1825,Z1825⟩,⟨Z2682,Z5957,Z2682,Z2682⟩,⟨Z3716,Z6785,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4002 u76 76),Z7051,(R u65 Z69 65)⟩,⟨Z1107,(R (R (R Z4942 u14 14) u78 78) u90 90),Z1107,Z1107⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z5427 u91 91),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3018,(R Z6194 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),Z4213,(R (R Z7252 u28 28) u104 104),(R u7 Z338 7)⟩,⟨(R Z1470 u30 30),(R (R Z5043 u14 14) u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5577 u115 115),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3326,Z6404,Z3326,Z3326⟩⟩,⟨⟨(R Z624 u14 14),Z4574,(R Z7522 u28 28),(R Z624 u14 14)⟩,⟨(R u1 Z1678 1),(R Z5181 u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2521 57),Z5770,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3563,(R Z6688 u104 104),Z3563,Z3563⟩⟩,⟨⟨Z873,(R Z4818 u76 76),(R Z7764 u28 28),Z873⟩,⟨Z1847,Z5309,Z1847,Z1847⟩,⟨Z2745,Z5996,Z2745,Z2745⟩,⟨Z3775,Z6815,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z4059 u14 14) u78 78) u90 90),(R Z7102 u104 104),Z162⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R (R Z4962 u14 14) u78 78) u91 91),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2154,(R Z5453 u91 91),Z2154,Z2154⟩,⟨(R (R Z3094 u28 28) u64 64),Z6248,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4282 u90 90),Z7290,(R u65 Z418 65)⟩,⟨(R u126 Z1530 126),(R Z5071 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2336,(R Z5612 u115 115),Z2336,Z2336⟩,⟨Z3376,Z6464,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z720 7),Z4691,Z7566,(R u7 Z720 7)⟩,⟨Z1741,(R Z5208 u91 91),Z1741,Z1741⟩,⟨Z2585,Z5822,Z2585,Z2585⟩,⟨Z3611,Z6734,Z3611,Z3611⟩⟩,⟨⟨Z917,(R Z4862 u76 76),(R Z7809 u104 104),Z917⟩,⟨Z1888,(R Z5340 u90 90),Z1888,Z1888⟩,⟨Z2842,Z6036,Z2842,Z2842⟩,⟨Z3810,Z6856,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,Z6881,(R u65 Z24 65)⟩,⟨(R Z994 u28 28),(R (R (R Z4907 u14 14) u78 78) u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1977,(R Z5390 u90 90),Z1977,Z1977⟩,⟨(R u57 Z2944 57),Z6100,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4106 u14 14) u78 78),Z7156,(R Z268 u14 14)⟩,⟨(R u57 Z1248 57),(R (R Z4990 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2212 43),(R Z5495 u91 91),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u62 Z3189 62),Z6322,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z493,(R Z4362 u91 91),(R Z7413 u28 28),Z493⟩,⟨Z1594,(R Z5105 u84 84),Z1594,Z1594⟩,⟨Z2441,(R Z5667 u115 115),Z2441,Z2441⟩,⟨Z3445,(R Z6560 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4751 u76 76) u84 84),(R Z7625 u104 104),(R Z782 u14 14)⟩,⟨(R Z1813 u107 107),Z5245,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2637,(R Z5855 u115 115),Z2637,Z2637⟩,⟨Z3668,Z6761,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3915 u91 91),Z7020,(R u1 Z40 1)⟩,⟨Z1073,(R (R Z4927 u14 14) u78 78),Z1073,Z1073⟩,⟨(R u71 Z2023 71),(R (R Z5410 u90 90) u115 115),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),(R Z6149 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4159 u84 84),Z7201,(R u71 Z325 71)⟩,⟨(R Z1365 u28 28),(R (R Z5029 u14 14) u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2255,Z5528,Z2255,Z2255⟩,⟨(R Z3258 u128 128),(R Z6363 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z555,Z4486,Z7471,Z555⟩,⟨Z1638,(R (R Z5152 u84 84) u115 115),Z1638,Z1638⟩,⟨(R Z2479 u64 64),(R Z5701 u115 115),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3509,Z6620,Z3509,Z3509⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4789 u76 76) u90 90),(R Z7745 u28 28),(R u1 Z827 1)⟩,⟨Z1829,Z5286,Z1829,Z1829⟩,⟨Z2706,Z5962,Z2706,Z2706⟩,⟨Z3724,Z6790,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4022 u76 76),(R Z7077 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u88 Z1114 88),(R (R (R (R Z4947 u14 14) u78 78) u90 90) u115 115),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u121 Z2115 121),(R Z5433 u91 91),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),Z6204,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4227,Z7265,(R u71 Z361 71)⟩,⟨Z1475,(R (R (R Z5049 u14 14) u78 78) u115 115),Z1475,Z1475⟩,⟨Z2295,Z5583,Z2295,Z2295⟩,⟨Z3337,Z6423,Z3337,Z3337⟩⟩,⟨⟨(R Z646 u78 78),Z4587,(R Z7528 u28 28),(R Z646 u78 78)⟩,⟨(R u65 Z1695 65),(R Z5192 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),Z5775,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3569,Z6704,Z3569,Z3569⟩⟩,⟨⟨Z879,(R Z4832 u76 76),(R Z7777 u104 104),Z879⟩,⟨Z1854,(R (R Z5319 u90 90) u91 91),Z1854,Z1854⟩,⟨(R Z2766 u118 118),Z6008,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3782,(R Z6841 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4067 u14 14) u78 78),(R Z7128 u28 28),Z166⟩,⟨(R u71 Z1169 71),(R (R Z4967 u14 14) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2161,(R (R Z5468 u91 91) u115 115),Z2161,Z2161⟩,⟨Z3117,Z6268,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z428 65),(R Z4291 u90 90),Z7318,(R u65 Z428 65)⟩,⟨Z1553,(R (R Z5080 u84 84) u90 90),Z1553,Z1553⟩,⟨(R Z2346 u110 110),Z5625,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3384,(R Z6476 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z733 71),Z4730,(R Z7589 u28 28),(R u71 Z733 71)⟩,⟨(R u102 Z1749 102),(R Z5214 u91 91),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2602,(R Z5828 u115 115),Z2602,Z2602⟩,⟨Z3616,Z6740,Z3616,Z3616⟩⟩,⟨⟨Z926,(R Z4867 u76 76),Z7815,Z926⟩,⟨Z1897,(R Z5350 u90 90),Z1897,Z1897⟩,⟨(R u120 Z2853 120),Z6044,(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨Z3833,Z6860,Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3841,Z6866,(R u1 Z7 1)⟩,⟨Z943,(R Z4882 u76 76),Z7828,Z943⟩,⟨(R u102 Z1903 102),(R (R Z5358 u90 90) u115 115),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2865,Z6056,Z2865,Z2865⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4082 u14 14) u78 78),(R Z7134 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨(R u120 (R u88 Z1212 88) 120),(R (R Z4975 u14 14) u78 78),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨(R Z2185 u110 110),(R Z5482 u91 91),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3124,Z6292,Z3124,Z3124⟩⟩,⟨⟨Z450,(R Z4311 u90 90),(R (R Z7357 u28 28) u104 104),Z450⟩,⟨Z1566,(R (R Z5086 u84 84) u90 90),Z1566,Z1566⟩,⟨(R u43 Z2402 43),Z5631,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3412,(R Z6536 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4737 u14 14) u76 76) u78 78),(R Z7594 u28 28),(R u71 Z745 71)⟩,⟨(R u102 Z1755 102),(R Z5220 u91 91),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2612 u118 118),(R Z5838 u115 115),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3635,Z6745,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,Z6932,(R u65 Z29 65)⟩,⟨Z1044,(R (R (R Z4914 u14 14) u78 78) u84 84),Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R Z5396 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),Z6114,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4119 u14 14) u78 78),(R Z7166 u104 104),(R u102 Z289 102)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z4997 u14 14) u78 78) u115 115),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u43 Z2244 43),(R (R Z5502 u91 91) u115 115),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),Z6334,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u43 Z512 43),Z4420,(R Z7446 u28 28),(R u43 Z512 43)⟩,⟨Z1603,(R Z5117 u84 84),Z1603,Z1603⟩,⟨Z2451,Z5683,Z2451,Z2451⟩,⟨Z3470,Z6576,Z3470,Z3470⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z4762 u76 76) u84 84),(R Z7733 u28 28),(R (R Z806 u76 76) u78 78)⟩,⟨Z1818,(R Z5253 u115 115),Z1818,Z1818⟩,⟨Z2669,(R Z5868 u115 115),Z2669,Z2669⟩,⟨Z3696,Z6772,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3978 u76 76) u84 84),Z7040,(R u65 Z62 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z4933 u14 14) u78 78),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5418 u91 91),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6168,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4170 u84 84) u115 115),Z7220,(R u71 Z330 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5035 u14 14) u78 78),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2262,(R Z5561 u115 115),Z2262,Z2262⟩,⟨Z3318,Z6376,Z3318,Z3318⟩⟩,⟨⟨(R Z570 u28 28),Z4510,Z7486,(R Z570 u28 28)⟩,⟨(R u88 Z1649 88),(R (R Z5167 u84 84) u115 115),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z5762,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3521,Z6652,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4801 u76 76) u91 91),(R Z7752 u28 28),(R u65 Z849 65)⟩,⟨Z1834,(R Z5293 u115 115),Z1834,Z1834⟩,⟨Z2723,Z5976,Z2723,Z2723⟩,⟨Z3739,Z6802,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4049 u14 14) u78 78) u84 84),(R Z7085 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z4953 u14 14) u78 78) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2131 u107 107),(R Z5439 u91 91),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3033 57),Z6220,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4258 u90 90),Z7274,(R u88 (R u71 Z368 71) 88)⟩,⟨Z1487,(R (R Z5057 u84 84) u90 90),Z1487,Z1487⟩,⟨Z2313,(R Z5593 u115 115),Z2313,Z2313⟩,⟨Z3353,Z6439,Z3353,Z3353⟩⟩,⟨⟨Z705,Z4651,Z7544,Z705⟩,⟨(R u65 Z1704 65),(R Z5200 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2567,Z5784,Z2567,Z2567⟩,⟨Z3579,Z6717,Z3579,Z3579⟩⟩,⟨⟨Z909,(R Z4843 u76 76),Z7791,Z909⟩,⟨(R Z1865 u104 104),(R (R Z5325 u90 90) u91 91),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u62 Z2781 62),Z6020,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3789,(R Z6846 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,Z6872,(R u1 Z17 1)⟩,⟨(R (R (R Z968 u84 84) u91 91) u115 115),(R Z4887 u76 76),(R Z7844 u104 104),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨Z1923,(R Z5374 u90 90),Z1923,Z1923⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6074,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4092 u14 14) u78 78),Z7145,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R (R Z4981 u14 14) u78 78),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨(R u43 Z2196 43),(R Z5487 u91 91),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6300,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4322 u91 91),Z7381,(R Z462 u14 14)⟩,⟨Z1577,(R (R Z5090 u84 84) u91 91),Z1577,Z1577⟩,⟨(R u43 Z2413 43),Z5637,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3422,(R Z6548 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4743 u14 14) u76 76) u78 78),(R Z7607 u104 104),(R u71 Z751 71)⟩,⟨Z1762,Z5233,Z1762,Z1762⟩,⟨Z2620,(R Z5843 u115 115),Z2620,Z2620⟩,⟨Z3644,Z6750,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R Z6961 u28 28),(R u65 Z33 65)⟩,⟨Z1054,(R (R (R Z4919 u14 14) u78 78) u84 84),Z1054,Z1054⟩,⟨(R u7 Z1996 7),(R Z5401 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),Z6124,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4135 u84 84),Z7189,(R u7 Z317 7)⟩,⟨Z1352,(R (R Z5013 u14 14) u78 78),Z1352,Z1352⟩,⟨(R u43 Z2248 43),Z5513,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3232 u64 64),Z6340,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4446,(R Z7451 u28 28),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5131 u84 84),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2458,(R Z5688 u115 115),Z2458,Z2458⟩,⟨Z3491,Z6588,Z3491,Z3491⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z4769 u76 76) u91 91),(R Z7737 u28 28),(R (R Z810 u76 76) u78 78)⟩,⟨Z1822,Z5270,Z1822,Z1822⟩,⟨Z2676,Z5930,Z2676,Z2676⟩,⟨Z3712,Z6779,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3994 u76 76),(R Z7048 u104 104),(R u65 Z66 65)⟩,⟨(R u88 Z1103 88),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z5424 u91 91),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6180,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z334,(R Z4190 u90 90),Z7232,Z334⟩,⟨Z1459,(R (R Z5040 u14 14) u78 78),Z1459,Z1459⟩,⟨Z2285,Z5570,Z2285,Z2285⟩,⟨Z3322,Z6392,Z3322,Z3322⟩⟩,⟨⟨(R Z620 u14 14),Z4566,Z7497,(R Z620 u14 14)⟩,⟨(R u1 Z1666 1),(R (R Z5173 u84 84) u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z5767,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,Z6672,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4809 u76 76) u91 91),(R (R Z7760 u28 28) u104 104),(R u65 Z856 65)⟩,⟨Z1838,Z5301,Z1838,Z1838⟩,⟨Z2740,(R Z5990 u28 28),Z2740,Z2740⟩,⟨Z3760,Z6811,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z155,(R (R Z4054 u14 14) u78 78),Z7093,Z155⟩,⟨(R u7 Z1148 7),(R (R (R Z4959 u14 14) u78 78) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2143,(R Z5448 u91 91),Z2143,Z2143⟩,⟨Z3071,Z6236,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z396 1),(R Z4267 u90 90),(R Z7284 u104 104),(R u1 Z396 1)⟩,⟨Z1497,(R Z5065 u84 84),Z1497,Z1497⟩,⟨Z2320,Z5609,Z2320,Z2320⟩,⟨Z3372,(R Z6454 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z714 7),Z4668,(R Z7557 u104 104),(R u7 Z714 7)⟩,⟨(R Z1734 u38 38),(R Z5204 u90 90),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2581,(R Z5818 u115 115),Z2581,Z2581⟩,⟨Z3596,Z6729,Z3596,Z3596⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4848 u76 76),(R Z7803 u104 104),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1870 u104 104),(R Z5334 u90 90),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2836,Z6028,Z2836,Z2836⟩,⟨Z3805,Z6852,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,Z6878,(R u65 Z21 65)⟩,⟨Z980,(R (R (R Z4904 u14 14) u78 78) u84 84),Z980,Z980⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R Z5378 u90 90),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2941 57),(R Z6084 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4099 u14 14) u78 78),(R Z7153 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z4986 u14 14) u78 78) u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u43 Z2207 43),(R Z5492 u91 91),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6314,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4346 u91 91),Z7407,(R (R Z490 u76 76) u90 90)⟩,⟨Z1583,(R (R (R Z5097 u84 84) u91 91) u115 115),Z1583,Z1583⟩,⟨Z2431,Z5664,Z2431,Z2431⟩,⟨Z3439,(R Z6556 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z778,(R (R (R Z4747 u14 14) u76 76) u78 78),Z7616,Z778⟩,⟨(R u43 Z1773 43),Z5239,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2632,Z5849,Z2632,Z2632⟩,⟨Z3656,Z6757,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,Z7006,(R u1 Z37 1)⟩,⟨Z1067,(R (R Z4923 u14 14) u78 78),Z1067,Z1067⟩,⟨(R u71 Z2019 71),(R Z5406 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z6136,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4150 u84 84),Z7198,(R u71 Z321 71)⟩,⟨(R Z1362 u28 28),(R (R Z5017 u14 14) u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u43 Z2252 43),Z5520,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3255,Z6352,Z3255,Z3255⟩⟩,⟨⟨Z550,Z4474,Z7465,Z550⟩,⟨(R u88 Z1634 88),(R Z5137 u84 84),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2472,Z5696,Z2472,Z2472⟩,⟨Z3503,Z6600,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z821 1),(R Z4782 u76 76),(R Z7742 u28 28),(R u1 Z821 1)⟩,⟨Z1826,Z5275,Z1826,Z1826⟩,⟨Z2686,Z5958,Z2686,Z2686⟩,⟨Z3718,Z6786,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4010 u76 76),Z7069,(R u65 Z70 65)⟩,⟨Z1108,(R (R (R Z4944 u14 14) u78 78) u90 90),Z1108,Z1108⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z5429 u91 91),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u57 Z3019 57),(R Z6195 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4215,(R Z7253 u28 28),(R u7 Z339 7)⟩,⟨(R Z1471 u30 30),(R (R Z5045 u14 14) u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5579 u115 115),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3328,(R Z6410 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z625,Z4582,(R Z7524 u28 28),Z625⟩,⟨(R u65 Z1689 65),(R Z5182 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2538 121),Z5772,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3564,Z6690,Z3564,Z3564⟩⟩,⟨⟨Z875,(R Z4825 u76 76),(R Z7765 u28 28),Z875⟩,⟨Z1848,Z5312,Z1848,Z1848⟩,⟨Z2757,Z6000,Z2757,Z2757⟩,⟨Z3776,Z6816,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4062 u14 14) u78 78) u91 91),Z7104,Z163⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R (R Z4964 u14 14) u78 78) u91 91),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2157,(R Z5465 u91 91),Z2157,Z2157⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6256 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4283 u90 90),Z7307,(R u65 Z421 65)⟩,⟨(R u126 Z1535 126),(R Z5072 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2342 u110 110),Z5613,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3378,Z6468,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z722 7),(R Z4702 u115 115),(R Z7568 u28 28),(R u7 Z722 7)⟩,⟨(R u102 Z1743 102),(R Z5209 u91 91),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2586,Z5824,Z2586,Z2586⟩,⟨Z3613,Z6735,Z3613,Z3613⟩⟩,⟨⟨Z921,(R (R Z4863 u76 76) u115 115),(R Z7810 u104 104),Z921⟩,⟨(R Z1893 u38 38),(R Z5344 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2843,Z6038,Z2843,Z2843⟩,⟨Z3823,Z6857,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,Z6882,(R u65 Z25 65)⟩,⟨(R (R Z995 u24 24) u28 28),(R (R (R Z4908 u14 14) u78 78) u84 84),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u7 Z1981 7),(R Z5391 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),Z6103,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4107 u14 14) u78 78),Z7157,(R (R Z269 u14 14) u38 38)⟩,⟨(R u121 Z1279 121),(R (R Z4992 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2213 43),(R Z5497 u91 91),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u62 Z3191 62),Z6324,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u43 Z497 43),(R Z4366 u91 91),Z7416,(R u43 Z497 43)⟩,⟨Z1595,(R Z5107 u84 84),Z1595,Z1595⟩,⟨Z2443,Z5668,Z2443,Z2443⟩,⟨Z3446,(R Z6564 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z783,(R (R (R Z4752 u76 76) u84 84) u90 90),Z7627,Z783⟩,⟨(R Z1814 u115 115),Z5246,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨Z2638,(R Z5856 u115 115),Z2638,Z2638⟩,⟨Z3670,Z6762,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3935,(R Z7027 u104 104),(R u1 Z41 1)⟩,⟨Z1074,(R (R Z4929 u14 14) u78 78),Z1074,Z1074⟩,⟨(R Z2024 u104 104),(R (R Z5411 u90 90) u115 115),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2962 121),(R Z6150 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4162 u84 84),Z7202,(R u71 Z326 71)⟩,⟨(R Z1366 u28 28),(R (R Z5030 u14 14) u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2256,Z5531,Z2256,Z2256⟩,⟨(R Z3259 u128 128),(R Z6364 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z557,Z4490,Z7472,Z557⟩,⟨(R u88 Z1640 88),(R Z5153 u84 84),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R Z2480 u64 64),Z5703,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3512,Z6628,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4793 u76 76) u90 90),(R Z7746 u28 28),(R u65 Z840 65)⟩,⟨Z1830,Z5288,Z1830,Z1830⟩,⟨(R u120 Z2709 120),Z5963,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3733,Z6791,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4026 u76 76),Z7078,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u88 Z1116 88),(R (R (R Z4948 u14 14) u78 78) u90 90),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R u121 Z2117 121),(R Z5435 u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),Z6208,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4230,(R Z7267 u104 104),(R u71 Z362 71)⟩,⟨Z1476,(R (R (R Z5050 u14 14) u78 78) u115 115),Z1476,Z1476⟩,⟨Z2299,Z5586,Z2299,Z2299⟩,⟨Z3339,Z6424,Z3339,Z3339⟩⟩,⟨⟨(R Z647 u78 78),Z4627,(R Z7529 u28 28),(R Z647 u78 78)⟩,⟨(R u65 Z1698 65),(R (R Z5193 u90 90) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),Z5777,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3570,Z6708,Z3570,Z3570⟩⟩,⟨⟨Z882,(R Z4837 u76 76),Z7778,Z882⟩,⟨Z1858,(R (R Z5320 u90 90) u91 91),Z1858,Z1858⟩,⟨(R Z2767 u118 118),(R Z6012 u104 104),(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3783,(R Z6842 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4070 u14 14) u78 78),(R Z7129 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1171 71),(R (R Z4969 u14 14) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2162,(R Z5469 u91 91),Z2162,Z2162⟩,⟨(R Z3118 u128 128),Z6272,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4294 u90 90) u115 115),(R Z7322 u28 28),(R u65 Z430 65)⟩,⟨Z1554,(R (R Z5081 u84 84) u90 90),Z1554,Z1554⟩,⟨(R u62 Z2351 62),Z5626,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3385,Z6484,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84),(R Z7590 u28 28),(R u71 Z736 71)⟩,⟨(R u102 Z1750 102),(R Z5215 u91 91),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2607 u118 118),(R Z5831 u115 115),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3619,Z6741,Z3619,Z3619⟩⟩,⟨⟨Z935,(R Z4876 u76 76),(R Z7823 u104 104),Z935⟩,⟨(R u102 Z1898 102),(R Z5353 u90 90),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u120 Z2854 120),Z6048,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3835,Z6861,Z3835,Z3835⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38784 ok38784)
