import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s38604 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359063) (lf 693631313126834188) (lf 155653)) (node (lf 10805829783) (lf 1035945571099918422) (lf 10805829783) (lf 10805829783)) (node (lf 483375) (lf 8486529189186280128556) (lf 483375) (lf 483375)) (node (lf 13208400238163494748198) (lf 1130496974085505032) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 352267) (lf 136348502523915) (lf 882786896731209748) (lf 352267)) (node (lf 125906229436579) (lf 8264916047727113371672) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852041) (lf 1080963973643714614) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192074449) (lf 1130496975696117792) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1812127763) (lf 864785695515344940) (lf 6494019610548032061466) (lf 1812127763)) (node (lf 97318390292645) (lf 9150611964845915668504) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573321) (lf 1026938369496236090) (lf 123709085573321) (lf 123709085573321)) (node (lf 140754267504828) (lf 1130525566220091472) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 10330573011789929414664) (lf 109960223064122) (lf 1071950177185087530) (lf 10330573011789929414664)) (node (lf 12148170915) (lf 85769021243420) (lf 12148170915) (lf 12148170915)) (node (lf 6510338127) (lf 9150548940839411433544) (lf 6510338127) (lf 6510338127)) (node (lf 3227941) (lf 738665110377365512) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3375461) (lf 882782498684698636) (lf 1597575)) (node (lf 87045020344130017658339344) (lf 136348770959450) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033730115) (lf 864790088797077556) (lf 5033730115) (lf 5033730115)) (node (lf 15638257865) (lf 1130496974353940492) (lf 15638257865) (lf 15638257865))) (node (node (lf 11610988677) (lf 900803493189845003) (lf 693636811892932630) (lf 11610988677)) (node (lf 10847144907794593103878) (lf 7896026202248525037592) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175256455500754599946) (lf 900819988146356278) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974947) (lf 1130517866685792292) (lf 974947) (lf 974947))) (node (node (lf 29139004497941) (lf 1116987273641295883) (lf 792721500045443104) (lf 29139004497941)) (node (lf 3288719403) (lf 810733700873879580) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 125351439925306) (lf 1728659) (lf 1728659)) (node (lf 3293443) (lf 7231754255613330292744) (lf 3293443) (lf 3293443))) (node (node (lf 50031738724379) (lf 7114014727) (lf 107758045675588) (lf 50031738724379)) (node (lf 3691405351) (lf 810742496966901804) (lf 3691405351) (lf 3691405351)) (node (lf 53332690018385) (lf 1026938369496268886) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178801) (lf 8781415865796572561416) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3408241) (lf 8191029990041315360788) (lf 2483200005)) (node (lf 8264866511433774596240) (lf 1117018060974129252) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1646789) (lf 7896107282434980642868) (lf 1646789) (lf 1646789)) (node (lf 13355938164155175485482) (lf 1130514567077117972) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1302663) (lf 1080947480969019403) (lf 6494019608349008805910) (lf 1302663)) (node (lf 15637815463) (lf 1116976278525132824) (lf 15637815463) (lf 15637815463)) (node (lf 114362766885004) (lf 8486511180285328752694) (lf 114362766885004) (lf 114362766885004)) (node (lf 1126035161941164210) (lf 138000118366250) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 30238247673875) (lf 1026919680415924276) (lf 792723699068698660) (lf 30238247673875)) (node (lf 1071953480082866342) (lf 900805692213379100) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 103367511432038939215151126) (lf 9150485886046581620800) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244301) (lf 1044916486537379848) (lf 3244301) (lf 3244301))) (node (node (lf 1946378261) (lf 105559156588555) (lf 127558247759942) (lf 1946378261)) (node (lf 16711688375) (lf 94564040261676) (lf 16711688375) (lf 16711688375)) (node (lf 6913040483) (lf 1035951066443415642) (lf 6913040483) (lf 6913040483)) (node (lf 3506491) (lf 999873890375745544) (lf 3506491) (lf 3506491)))) (node (node (node (lf 319495) (lf 3219847) (lf 6494001592850987663380) (lf 319495)) (node (lf 11476983971) (lf 702645108646051864) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 8412724202890844700724) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076833839) (lf 1130534358420930582) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5436088337) (lf 85771235835932) (lf 8191291199919214952470) (lf 5436088337)) (node (lf 90068884478223274941366282) (lf 8265105198911463276568) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 1008911876090232890) (lf 14966989007) (lf 14966989007)) (node (lf 16577650871) (lf 1130517868833275972) (lf 16577650871) (lf 16577650871))) (node (node (lf 7895918115861830975622) (lf 100064886997046) (lf 936839987327451174) (lf 7895918115861830975622)) (node (lf 16174686381) (lf 8855301932278463594524) (lf 16174686381) (lf 16174686381)) (node (lf 53332287234073) (lf 1008911876761583680) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277079) (lf 693629114103578632) (lf 3277079) (lf 3277079))) (node (node (lf 846764701413228692) (lf 963880280480464968) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953559197) (lf 900814490588217388) (lf 12953559197) (lf 12953559197)) (node (lf 195719848296484) (lf 9150666047623862812768) (lf 195719848296484) (lf 195719848296484)) (node (lf 3211591) (lf 6272559594774731063308) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 720652910891106316) (lf 286739)) (node (lf 14966579351) (lf 1117010364392734806) (lf 14966579351) (lf 14966579351)) (node (lf 4362477601) (lf 8855473077860397006892) (lf 4362477601) (lf 4362477601)) (node (lf 1071984270166999206) (lf 1130514566271811592) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1400971) (lf 774702701744422923) (lf 81369766608916) (lf 1400971)) (node (lf 12148056197) (lf 6715425574329711493144) (lf 12148056197) (lf 12148056197)) (node (lf 128107132035269) (lf 864791190053584950) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507191877809) (lf 1130514567882424352) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5570256915) (lf 963864884028997643) (lf 882790194058133530) (lf 5570256915)) (node (lf 95119232770189) (lf 774704901707366428) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206673) (lf 123151745499194) (lf 15101206673) (lf 15101206673)) (node (lf 17249018097) (lf 16846225496) (lf 17249018097) (lf 17249018097))) (node (node (lf 84122774184073) (lf 117657073008698) (lf 909823886718713904) (lf 84122774184073)) (node (lf 1482805) (lf 8486511165991677591580) (lf 1482805) (lf 1482805)) (node (lf 6376054863) (lf 1117002666804461640) (lf 6376054863) (lf 6376054863)) (node (lf 3260711) (lf 1044925282630533128) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335443) (lf 3539301) (lf 909804096448970764) (lf 1335443)) (node (lf 106113677910173) (lf 123154362876000) (lf 106113677910173) (lf 106113677910173)) (node (lf 6644359235) (lf 1026919677798334516) (lf 6644359235) (lf 6644359235)) (node (lf 16712016101) (lf 1130517865075179532) (lf 16712016101) (lf 16712016101))) (node (node (lf 385041) (lf 83571944144920) (lf 720658408449245206) (lf 385041)) (node (lf 12282290339) (lf 8486322012608304431128) (lf 12282290339) (lf 12282290339)) (node (lf 113263322349706) (lf 8265105215404137693238) (lf 113263322349706) (lf 113263322349706)) (node (lf 679987) (lf 1130496976098770982) (lf 679987) (lf 679987))) (node (node (lf 99516339626131) (lf 98959939239947) (lf 87966836375584) (lf 99516339626131)) (node (lf 3154468903) (lf 819740897981153308) (lf 3154468903) (lf 3154468903)) (node (lf 1720468) (lf 1080990361923141690) (lf 1720468) (lf 1720468)) (node (lf 3482023) (lf 630578720528236552) (lf 3482023) (lf 3482023))) (node (node (lf 85232590831888008332066826) (lf 131948912001031) (lf 936856480538820676) (lf 85232590831888008332066826)) (node (lf 7986405399) (lf 819749694074175532) (lf 7986405399) (lf 7986405399)) (node (lf 53332287299617) (lf 1117010363385856086) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309873) (lf 792708307113869320) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000343173) (lf 3539313) (lf 6493947549655459119124) (lf 10000343173)) (node (lf 8265006124671490523280) (lf 1080990363466727526) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13490495621) (lf 8486403092794760036404) (lf 13490495621) (lf 13490495621)) (node (lf 1941733) (lf 1130488178931875862) (lf 1941733) (lf 1941733))) (node (node (lf 1695903) (lf 774704907143184412) (lf 882787995034877974) (lf 1695903)) (node (lf 1351817) (lf 8265006119719660945432) (lf 1351817) (lf 1351817)) (node (lf 1695823) (lf 8486529194683838267446) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 1130525563669954602) (lf 8121147479) (lf 8121147479))) (node (node (lf 47832447000599) (lf 1116991672695062580) (lf 90165859631140) (lf 47832447000599)) (node (lf 62126769446957) (lf 1026906483658801180) (lf 62126769446957) (lf 62126769446957)) (node (lf 122060220809366) (lf 8486466149786613104704) (lf 122060220809366) (lf 122060220809366)) (node (lf 3162383) (lf 6124994647185017716744) (lf 3162383) (lf 3162383))) (node (node (lf 10477894764999764770828) (lf 1026926274868150283) (lf 999913472794493008) (lf 10477894764999764770828)) (node (lf 1581237) (lf 1080958476085575724) (lf 1581237) (lf 1581237)) (node (lf 7181492323) (lf 1035953265466703962) (lf 7181492323) (lf 7181492323)) (node (lf 3309887) (lf 936823495189987336) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1368199) (lf 3408255) (lf 747678907909849108) (lf 1368199)) (node (lf 1351717) (lf 702645110793535512) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 8486529193584326639668) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132507192058031) (lf 1130496975293464602) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456909) (lf 85771235967004) (lf 1044957169407737878) (lf 11879456909)) (node (lf 783720904639398026) (lf 9150548914451132366872) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 1080969471201902650) (lf 16040845519) (lf 16040845519)) (node (lf 25233924214) (lf 138002265882694) (lf 25233924214) (lf 25233924214))) (node (node (lf 1253401) (lf 1026920777309929483) (lf 1071947978161831974) (lf 1253401)) (node (lf 16174817457) (lf 8265042150715703230492) (lf 16174817457) (lf 16174817457)) (node (lf 6376087579) (lf 8855464081656258527296) (lf 6376087579) (lf 6376087579)) (node (lf 3490073) (lf 6051252706886319079432) (lf 3490073) (lf 3490073))) (node (node (lf 1302559) (lf 1035937874518523976) (lf 1302559) (lf 1302559)) (node (lf 864795044384964764) (lf 8265105209906579554348) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1062977070778040516) (lf 1117018059967381604) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3342663) (lf 7453151215494289850380) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 738667310608580620) (lf 1106053)) (node (lf 18143888220177) (lf 123154631229530) (lf 18143888220177) (lf 18143888220177)) (node (lf 106115557105825) (lf 7379517383576880857140) (lf 106115557105825) (lf 106115557105825)) (node (lf 132506789404901) (lf 138004279656456) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9887580933094851559428) (lf 819738704125280280) (lf 909808494495481876) (lf 9887580933094851559428)) (node (lf 125906229502117) (lf 7896017195049270280216) (lf 125906229502117) (lf 125906229502117)) (node (lf 127557309112516) (lf 864791191127326774) (lf 127557309112516) (lf 127557309112516)) (node (lf 132506789224625) (lf 138004279853088) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161191059) (lf 1008900883591462956) (lf 127553684160538) (lf 14161191059)) (node (lf 103915460010125) (lf 8264916049926136627228) (lf 103915460010125) (lf 103915460010125)) (node (lf 132506252353681) (lf 131948912263226) (lf 132506252353681) (lf 132506252353681)) (node (lf 17248821441) (lf 138004683096174) (lf 17248821441) (lf 17248821441))) (node (node (lf 10268893321) (lf 123151745236999) (lf 127555160555568) (lf 10268893321)) (node (lf 1387137825643986964) (lf 1026906484061798428) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008928926440472734) (lf 8855464086054305038408) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244331) (lf 7674593206973476683784) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3359083) (lf 5682272796012252938260) (lf 1089541)) (node (lf 123708011454623) (lf 1117015860944044043) (lf 123708011454623) (lf 123708011454623)) (node (lf 1017928978064244931) (lf 7379562419573154644020) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 16175145161) (lf 1130485979774369812) (lf 16175145161) (lf 16175145161))) (node (node (lf 1187979) (lf 1026904286984699928) (lf 1044923084546768918) (lf 1187979)) (node (lf 127005875298467) (lf 900803493190123544) (lf 127005875298467) (lf 127005875298467)) (node (lf 15906463941) (lf 9150548930943806783542) (lf 15906463941) (lf 15906463941)) (node (lf 2023635) (lf 1130514568285077542) (lf 2023635) (lf 2023635))) (node (node (lf 10537345173) (lf 900818886352863239) (lf 999887084515426336) (lf 10537345173)) (node (lf 7449468967) (lf 819740900128636956) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 1117024657037197370) (lf 1761367) (lf 1761367)) (node (lf 3178761) (lf 6051198663690790535176) (lf 3178761) (lf 3178761))) (node (node (lf 711654513434574986) (lf 136347495383051) (lf 111056580591686) (lf 711654513434574986)) (node (lf 16577388711) (lf 819749696221659180) (lf 16577388711) (lf 16577388711)) (node (lf 141302345490593) (lf 8855446079352376918102) (lf 141302345490593) (lf 141302345490593)) (node (lf 3473717) (lf 7453367386077380771848) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074117765) (lf 3375481) (lf 720657308937617428) (lf 11074117765)) (node (lf 2886000675) (lf 131950455947370) (lf 2886000675) (lf 2886000675)) (node (lf 15369543813) (lf 8265105214304626065460) (lf 15369543813) (lf 15369543813)) (node (lf 62129856929895) (lf 1130496975025029142) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1140957193) (lf 85765799510027) (lf 936831191234428950) (lf 1140957193)) (node (lf 1908913) (lf 7896107267041817853976) (lf 1908913) (lf 1908913)) (node (lf 7449747535) (lf 1035927976967716918) (lf 7449747535) (lf 7449747535)) (node (lf 7986798679) (lf 138000521019440) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517438318590189256710) (lf 100064886734902) (lf 127554355396644) (lf 84023517438318590189256710)) (node (lf 11216124826914795126800) (lf 1116978477548388380) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1108007568553951382) (lf 1008911876090445888) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293455) (lf 7453160220494521352200) (lf 3293455) (lf 3293455))) (node (node (lf 86322065875085) (lf 105562176831552) (lf 130857453863000) (lf 86322065875085)) (node (lf 2040001) (lf 8265006130714777223212) (lf 2040001) (lf 2040001)) (node (lf 15504007363) (lf 126450951569498) (lf 15504007363) (lf 15504007363)) (node (lf 3440961) (lf 127552476348424) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9739988966106397196292) (lf 3539327) (lf 765693306419363860) (lf 9739988966106397196292)) (node (lf 55528894275589) (lf 702645111867277336) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166964805) (lf 864791188308705334) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957436039342) (lf 1130514567479771162) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 14026940553) (lf 810742499986800684) (lf 6272613645666841002010) (lf 14026940553)) (node (lf 1417261) (lf 83569997987864) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 1008916274136809530) (lf 62127843434569) (lf 62127843434569)) (node (lf 17249018089) (lf 16846225478) (lf 17249018089) (lf 17249018089))) (node (node (lf 18143619768329) (lf 100062672109579) (lf 127554489614374) (lf 18143619768329)) (node (lf 3691421747) (lf 963856088204754972) (lf 3691421747) (lf 3691421747)) (node (lf 794715) (lf 9150620994035402981440) (lf 794715) (lf 794715)) (node (lf 3277083) (lf 7453205256490795139080) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 1117002667811340360) (lf 6375612447) (lf 6375612447)) (node (lf 532539) (lf 1026915279752085548) (lf 532539) (lf 532539)) (node (lf 1892455) (lf 1117024657037197418) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 6272568601973985820684) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 765688907164893196) (lf 1597573)) (node (lf 53330676293661) (lf 126450683035659) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197630113) (lf 8412535051706494795828) (lf 141300197630113) (lf 141300197630113)) (node (lf 132506789404873) (lf 1130488178260787212) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95118293082253) (lf 83572212318232) (lf 127553281654804) (lf 95118293082253)) (node (lf 1368103) (lf 9150395792063801491480) (lf 1368103) (lf 1368103)) (node (lf 127557309112456) (lf 900819987072614454) (lf 127557309112456) (lf 127557309112456)) (node (lf 8892402629997261095088) (lf 1130500274499485732) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161240211) (lf 94567060553772) (lf 747685503771656224) (lf 14161240211)) (node (lf 8707709976289488486540) (lf 810733698726395932) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839151171) (lf 123152416636986) (lf 5839151171) (lf 5839151171)) (node (lf 3195139) (lf 5903588682303826657288) (lf 3195139) (lf 3195139))) (node (node (lf 10805780617) (lf 125351036928011) (lf 127555160703024) (lf 10805780617)) (node (lf 12685058197) (lf 810742494819418156) (lf 12685058197) (lf 12685058197)) (node (lf 122609909481630) (lf 1080973869248757832) (lf 122609909481630) (lf 122609909481630)) (node (lf 3391789) (lf 6494019600652427411464) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630585349) (lf 3506539) (lf 6272568606372032331796) (lf 4630585349)) (node (lf 123705863938193) (lf 125351439925259) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907571876035) (lf 8412580087702768582708) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630363545429098570) (lf 1130494775867523092) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695889) (lf 1035911484024225803) (lf 747680006213517334) (lf 1695889)) (node (lf 11208532105) (lf 1026904284635545624) (lf 11208532105) (lf 11208532105)) (node (lf 14027366541) (lf 100062672404534) (lf 14027366541) (lf 14027366541)) (node (lf 2056371) (lf 138004279902246) (lf 2056371) (lf 2056371))) (node (node (lf 12147990677) (lf 98965375369268) (lf 747687702794911780) (lf 12147990677)) (node (lf 16040468655) (lf 819740901202378780) (lf 16040468655) (lf 16040468655)) (node (lf 48934106488855) (lf 8412616123096857378880) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293449) (lf 666607516339306504) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 963875882433953856) (lf 127557308121158) (lf 1286173)) (node (lf 1499317) (lf 819749697295401004) (lf 1499317) (lf 1499317)) (node (lf 140752589668512) (lf 8855464093750886432854) (lf 140752589668512) (lf 140752589668512)) (node (lf 3359035) (lf 1044942874816839688) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3473785) (lf 6272631656766815633428) (lf 13221798021)) (node (lf 11208532131) (lf 1117024657037197323) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 9150548929844295155764) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584211047) (lf 1130517865746268182) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731785) (lf 900805696441352220) (lf 1071939182068809750) (lf 2214731785)) (node (lf 1400875) (lf 8486403077401597247512) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 1116992771199942710) (lf 6375989319) (lf 6375989319)) (node (lf 16712130775) (lf 1130525564072607792) (lf 16712130775) (lf 16712130775))) (node (node (lf 118209782161559) (lf 900819990092513334) (lf 792724799788285990) (lf 118209782161559)) (node (lf 132503030849709) (lf 8265006121918684200988) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882121) (lf 1080969471202115648) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277077) (lf 1044917586049024008) (lf 3277077) (lf 3277077))) (node (node (lf 103914654638229) (lf 1080969471201902603) (lf 103914654638229) (lf 103914654638229)) (node (lf 3959840811) (lf 7896107278036934131756) (lf 3959840811) (lf 3959840811)) (node (lf 195719848542276) (lf 1026943867457142880) (lf 195719848542276) (lf 195719848542276)) (node (lf 3195205) (lf 5534689831825006821388) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13490135177) (lf 105562176487435) (lf 792714904183635988) (lf 13490135177)) (node (lf 11611185315) (lf 7084324427007554584600) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964745) (lf 1008906378532044854) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856716849) (lf 138004279803930) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 94561892663303) (lf 6493992588950267789338) (lf 1204243)) (node (lf 26941055082509) (lf 8486511163792654336024) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540187664) (lf 1080973869248479290) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056381) (lf 1130525565817438282) (lf 2056381) (lf 2056381))) (node (node (lf 48930482233365) (lf 1116992772475125814) (lf 1044931881982099498) (lf 48930482233365)) (node (lf 3959873587) (lf 963856089278496796) (lf 3959873587) (lf 3959873587)) (node (lf 1826911) (lf 963880277460566088) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 1044923083607244808) (lf 3211553) (lf 3211553))) (node (node (lf 253975) (lf 117653784674315) (lf 253975) (lf 253975)) (node (lf 532527) (lf 8486511174787770613804) (lf 532527) (lf 532527)) (node (lf 61029808136231) (lf 1130488177992351752) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 5903651734897633214476) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 286725) (lf 3408215) (lf 7453178237092054122508) (lf 286725)) (node (lf 14966595743) (lf 1035945568885194763) (lf 14966595743) (lf 14966595743)) (node (lf 483359) (lf 1026915280154820652) (lf 483359) (lf 483359)) (node (lf 128108608643239) (lf 1130500272620437512) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 614411) (lf 702645113813434392) (lf 8781532965983954173972) (lf 614411)) (node (lf 12148121765) (lf 8412490000317058220056) (lf 12148121765) (lf 12148121765)) (node (lf 12101460473106039095364) (lf 1116992771199549494) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 132507192074417) (lf 1130500274231050272) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3422740499) (lf 864785690750451723) (lf 765696603746287642) (lf 3422740499)) (node (lf 103915728511147) (lf 1116976278525526040) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101206729) (lf 1035945568885194810) (lf 15101206729) (lf 15101206729)) (node (lf 974959) (lf 138004280246352) (lf 974959) (lf 974959))) (node (node (lf 10330573015638421454856) (lf 109955995090955) (lf 127554758049834) (lf 10330573015638421454856)) (node (lf 12148170899) (lf 1080949679992815644) (lf 12148170899) (lf 12148170899)) (node (lf 6376087639) (lf 1008916274136957000) (lf 6376087639) (lf 6376087639)) (node (lf 3162407) (lf 7453223270889304653832) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3391845) (lf 936825693676290060) (lf 1204363)) (node (lf 87046200935750735069642768) (lf 1026943869403299936) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5570601027) (lf 900818886352912436) (lf 5570601027) (lf 5570601027)) (node (lf 132506789388489) (lf 1130500272888872972) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11611119757) (lf 900803497686532120) (lf 8191048005539336503318) (lf 11611119757)) (node (lf 10847144912192639614982) (lf 819738701105381400) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175328513094792527882) (lf 8855337975369133785142) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974899) (lf 1130525563267301412) (lf 974899) (lf 974899))) (node (node (lf 29138736029701) (lf 1116987274916986924) (lf 792721501253402656) (lf 29138736029701)) (node (lf 3288719399) (lf 8264952078723155656732) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 1080989262411497530) (lf 14430134419) (lf 14430134419)) (node (lf 3318163) (lf 630578719320277000) (lf 3318163) (lf 3318163))) (node (node (lf 50031738740763) (lf 9060565050) (lf 999906875724578884) (lf 50031738740763)) (node (lf 3691405335) (lf 8264952087519248678956) (lf 3691405335) (lf 3691405335)) (node (lf 53332690018337) (lf 1035945568885227606) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211569) (lf 7231916385199915925512) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3441009) (lf 8781325800401094754324) (lf 4630683653)) (node (lf 8265006124671624773784) (lf 1117018059967332363) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15369576645) (lf 900818887560986676) (lf 15369576645) (lf 15369576645)) (node (lf 16175177957) (lf 1130517865612050452) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433735) (lf 1116976278524854279) (lf 765694405930991638) (lf 1433735)) (node (lf 1368201) (lf 7379562404179991855128) (lf 1368201) (lf 1368201)) (node (lf 129756332376204) (lf 1008906379203444790) (lf 129756332376204) (lf 129756332376204)) (node (lf 2023543) (lf 1130514568553513002) (lf 2023543) (lf 2023543))) (node (node (lf 47830433718291) (lf 1035926877187244043) (lf 792723700276658212) (lf 47830433718291)) (node (lf 1450033) (lf 963856087936090140) (lf 1450033) (lf 1450033)) (node (lf 103367511405016791359471638) (lf 963875879414054976) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260685) (lf 5682272789415183171592) (lf 3260685) (lf 3260685))) (node (node (lf 1946378253) (lf 1008911878707740736) (lf 130857453862982) (lf 1946378253)) (node (lf 1499289) (lf 1008900880973905964) (lf 1499289) (lf 1499289)) (node (lf 7181475939) (lf 123152416637018) (lf 7181475939) (lf 7181475939)) (node (lf 3522875) (lf 127552476200968) (lf 3522875) (lf 3522875)))) (node (node (node (lf 581639) (lf 3416479) (lf 7231871355800711905300) (lf 581639)) (node (lf 12013887651) (lf 7084252369413516525592) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 8486511179185817124916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960527) (lf 1130491477735243802) (lf 7449960527) (lf 7449960527))) (node (node (lf 5436219409) (lf 1008892087498440732) (lf 999881586957287446) (lf 5436219409)) (node (lf 90068884532267570048622602) (lf 8412679151501408124952) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 1026926274868150330) (lf 16040730831) (lf 16040730831)) (node (lf 1117028512710705334) (lf 138001863344196) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7896026202252887867526) (lf 1008906381149601846) (lf 91265371258918) (lf 7896026202252887867526)) (node (lf 132504104607917) (lf 9150449837458353291292) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769369) (lf 9150593972437638709312) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293463) (lf 7674539163777948139528) (lf 3293463) (lf 3293463))) (node (node (lf 846764701413228684) (lf 1008916276754251848) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685058221) (lf 8855337969871575646252) (lf 12685058221) (lf 12685058221)) (node (lf 128108474425541) (lf 1035953265735155812) (lf 128108474425541) (lf 128108474425541)) (node (lf 3227975) (lf 6493920523659648335884) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 7453205258689818394636) (lf 548883)) (node (lf 999887088878043286) (lf 123151745499143) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 175926222913568) (lf 1080958476085968940) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108013067185963174) (lf 1130517864806744072) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1663115) (lf 774702708119928856) (lf 999880487445512212) (lf 1663115)) (node (lf 15369412773) (lf 810731499703140376) (lf 15369412773) (lf 15369412773)) (node (lf 114912455598217) (lf 8265006136212335362102) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057856721) (lf 1130517866417356832) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10134659219) (lf 963864887586111532) (lf 909811792090808346) (lf 10134659219)) (node (lf 103915460059277) (lf 7084324429206577840156) (lf 103915460059277) (lf 103915460059277)) (node (lf 16174948497) (lf 125351037190202) (lf 16174948497) (lf 16174948497)) (node (lf 17249018081) (lf 138004682096728) (lf 17249018081) (lf 17249018081))) (node (node (lf 10268893333) (lf 9060433978) (lf 936845484885590064) (lf 10268893333)) (node (lf 29140480991253) (lf 1008892085552283676) (lf 29140480991253) (lf 29140480991253)) (node (lf 105784551419033653416149022) (lf 8412724213885960978504) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309863) (lf 6272640657369000624136) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3359079) (lf 936825694213242892) (lf 1597587)) (node (lf 123705863954589) (lf 123154631311456) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624713411) (lf 98963160514612) (lf 13624713411) (lf 13624713411)) (node (lf 15638241481) (lf 1130525561656688652) (lf 15638241481) (lf 15638241481))) (node (node (lf 647199) (lf 83572212580376) (lf 7674566193072293806102) (lf 647199)) (node (lf 15503515811) (lf 819738702179123224) (lf 15503515811) (lf 15503515811)) (node (lf 14027415749) (lf 8412679167994082541622) (lf 14027415749) (lf 14027415749)) (node (lf 1666396739890462770) (lf 1130500274633703462) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10537312403) (lf 98965375107124) (lf 127554086813728) (lf 10537312403)) (node (lf 385067) (lf 7084369465202851627036) (lf 385067) (lf 385067)) (node (lf 14094467220) (lf 1117019159478976570) (lf 14094467220) (lf 14094467220)) (node (lf 3514795) (lf 1044912088490803208) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897477251082) (lf 131950455947322) (lf 1044949475913236548) (lf 85232590957989897477251082)) (node (lf 65424633159703) (lf 7084369473998944649260) (lf 65424633159703) (lf 65424633159703)) (node (lf 12986944728738332016672) (lf 8412724221582542372950) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375413) (lf 8191147077034557440008) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074084997) (lf 3359091) (lf 693635711173345300) (lf 11074084997)) (node (lf 1335331) (lf 1080990361923141643) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 8855337974269622157364) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676909) (lf 1130491477466808342) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695919) (lf 810733703893778460) (lf 882787996242837526) (lf 1695919)) (node (lf 1908901) (lf 8412580072309605793816) (lf 1908901) (lf 1908901)) (node (lf 5436465227) (lf 1026920777712959542) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 138004279935018) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832446984211) (lf 1116991671687872523) (lf 127554355249188) (lf 47832446984211)) (node (lf 62125695672337) (lf 1035913683047759900) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108007568553951382) (lf 963875880487796800) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211535) (lf 6493929528659879837704) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397525) (lf 1026926277485690944) (lf 127557308186704) (lf 88521223397525)) (node (lf 1482905) (lf 1116987273641410604) (lf 1482905) (lf 1482905)) (node (lf 15504023779) (lf 125351439925338) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 8191291192222633558024) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3441023) (lf 8781397857995132813332) (lf 1122313)) (node (lf 55528894275619) (lf 8264843990133075312664) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768159698950) (lf 8855464075059188760628) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957436235982) (lf 1130500273828397082) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14026940557) (lf 1116978478555529244) (lf 1071984264730230806) (lf 14026940557)) (node (lf 95669055742090) (lf 1008889885857890328) (lf 95669055742090) (lf 95669055742090)) (node (lf 1071978771065200842) (lf 1116998268757737530) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 206716307161176) (lf 138002668585030) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143619768341) (lf 1035927978913873974) (lf 909818390100131878) (lf 18143619768341)) (node (lf 16174686353) (lf 900805694495195164) (lf 16174686353) (lf 16174686353)) (node (lf 6107521051) (lf 9150611986836148224064) (lf 6107521051) (lf 6107521051)) (node (lf 3162395) (lf 6493974564656153624584) (lf 3162395) (lf 3162395))) (node (node (lf 2214846491) (lf 1035937872303685643) (lf 2214846491) (lf 2214846491)) (node (lf 4362559543) (lf 8412679162496524402732) (lf 4362559543) (lf 4362559543)) (node (lf 1062977070778040484) (lf 9150666049822886068324) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3408201) (lf 666609716570521612) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1138821) (lf 3178845) (lf 6272640659568023879692) (lf 1138821)) (node (lf 35736342732825) (lf 125351037190151) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953460897) (lf 7896026217641687826484) (lf 12953460897) (lf 12953460897)) (node (lf 128108608659657) (lf 1130534357481406472) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9887652990688889487364) (lf 819738704393715736) (lf 8781559987581718446100) (lf 9887652990688889487364)) (node (lf 125905692565637) (lf 810731501850624024) (lf 125905692565637) (lf 125905692565637)) (node (lf 114362699776136) (lf 8855301946572114755638) (lf 114362699776136) (lf 114362699776136)) (node (lf 141303419117745) (lf 1130534359092019232) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10403111059) (lf 1008900883859898412) (lf 999883785980543002) (lf 10403111059)) (node (lf 6936768500368374268044) (lf 8412490002516081475612) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8855446076609906933904) (lf 136347495645242) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1157561459784024256) (lf 5460866824533992112136) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 88520954912905) (lf 123154362794042) (lf 909823887658270768) (lf 88520954912905)) (node (lf 169328347742228) (lf 8855464061865049227292) (lf 169328347742228) (lf 169328347742228)) (node (lf 123160269340830) (lf 9150611991234194735176) (lf 123160269340830) (lf 123160269340830)) (node (lf 3260715) (lf 747672310840082440) (lf 3260715) (lf 3260715)))) (node (node (node (lf 872488965) (lf 3391851) (lf 5903633724897170210836) (lf 872488965)) (node (lf 106113677893785) (lf 1117015862219309152) (lf 106113677893785) (lf 106113677893785)) (node (lf 1613893) (lf 7896071253637961613364) (lf 1613893) (lf 1613893)) (node (lf 16712016073) (lf 1130488178797658132) (lf 16712016073) (lf 16712016073))) (node (node (lf 1187975) (lf 1026904284635267083) (lf 6272631657866327261206) (lf 1187975)) (node (lf 8486322024707295297670) (lf 963853888912834584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624713357) (lf 1008906378532306998) (lf 13624713357) (lf 13624713357)) (node (lf 2023603) (lf 1130517866820010022) (lf 2023603) (lf 2023603))) (node (node (lf 10268876933) (lf 900818890580885556) (lf 127554086961184) (lf 10268876933)) (node (lf 909359) (lf 8264961085922410414108) (lf 909359) (lf 909359)) (node (lf 48934106587207) (lf 7896107289032050409536) (lf 48934106587207) (lf 48934106587207)) (node (lf 3211529) (lf 6124985639985762959368) (lf 3211529) (lf 3211529))) (node (node (lf 86871888846986) (lf 136348770959418) (lf 127556905418822) (lf 86871888846986)) (node (lf 16577388695) (lf 8264961094718503436332) (lf 16577388695) (lf 16577388695)) (node (lf 141302345375905) (lf 9150593984532266614870) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522869) (lf 7674728314962298044424) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221601413) (lf 3408249) (lf 7453205263087864905748) (lf 13221601413)) (node (lf 3422871587) (lf 136347495776267) (lf 3422871587) (lf 3422871587)) (node (lf 15369543813) (lf 8412679166894570913844) (lf 15369543813) (lf 15369543813)) (node (lf 7584211051) (lf 1130500273559961622) (lf 7584211051) (lf 7584211051))) (node (node (lf 2214731789) (lf 85771235573788) (lf 82469278236694) (lf 2214731789)) (node (lf 15637815433) (lf 900803494398197784) (lf 15637815433) (lf 15637815433)) (node (lf 5302214727) (lf 8855473083357955145782) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 1130514568956166192) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546404981246148614) (lf 864791193073483830) (lf 6494019617145101828134) (lf 84023517546404981246148614)) (node (lf 91882494649641645491191824) (lf 7379562406379015110684) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287348809) (lf 1026926274868363328) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326223) (lf 7674521149379438624776) (lf 3326223) (lf 3326223))) (node (node (lf 103914386186389) (lf 105560230330379) (lf 1071984269562069086) (lf 103914386186389)) (node (lf 16711688345) (lf 8412580083304722071596) (lf 16711688345) (lf 16711688345)) (node (lf 15504007331) (lf 1080990361923141722) (lf 15504007331) (lf 15504007331)) (node (lf 3473729) (lf 1071931485487562760) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79791760533807327459983364) (lf 83571943604235) (lf 7231916391796985692180) (lf 79791760533807327459983364)) (node (lf 10773132750418740527108) (lf 9150287705672744402968) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 40136939708425) (lf 900819985864540214) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080995317645164718) (lf 1130517866014703642) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11879587985) (lf 810742500255236140) (lf 6493974574551758274586) (lf 11879587985)) (node (lf 26941055131685) (lf 1080947480969560088) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 1026930672914726970) (lf 62128917192777) (lf 62128917192777)) (node (lf 140754200477928) (lf 138004682096710) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 48930482233367) (lf 100064887128118) (lf 1071947978161979430) (lf 48930482233367)) (node (lf 3959857203) (lf 8265105201110486532124) (lf 3959857203) (lf 3959857203)) (node (lf 745501) (lf 1080969471202246720) (lf 745501) (lf 745501)) (node (lf 3293467) (lf 7674566185375712411656) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 1117002668079775816) (lf 2080595991) (lf 2080595991)) (node (lf 4362526767) (lf 94565114265644) (lf 4362526767) (lf 4362526767)) (node (lf 61029808365639) (lf 1130480481410842632) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244363) (lf 675616914617319436) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138823) (lf 3342687) (lf 1044928581433901068) (lf 1138823)) (node (lf 35736342700049) (lf 9329000538) (lf 35736342700049) (lf 35736342700049)) (node (lf 1153027620096835744) (lf 819754095341912116) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 16175145191) (lf 1130491476795719692) (lf 16175145191) (lf 16175145191))) (node (node (lf 10537279629) (lf 864774695634010123) (lf 1071938082557329428) (lf 10537279629)) (node (lf 30239724199971) (lf 819738698957897752) (lf 30239724199971) (lf 30239724199971)) (node (lf 1663051) (lf 8265042165009354391606) (lf 1663051) (lf 1663051)) (node (lf 9445818464107209818288) (lf 1130511269615927332) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1220629) (lf 94565113888779) (lf 747685504979615776) (lf 1220629)) (node (lf 8707709974640019669132) (lf 7084360458003596869660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12470404365078690807826) (lf 1080987063388209210) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3227907) (lf 6051162634893771505672) (lf 3227907) (lf 3227907))) (node (node (lf 720660063086346376) (lf 125353654517818) (lf 1071953475720118320) (lf 720660063086346376)) (node (lf 12148056213) (lf 7084360466799689891884) (lf 12148056213) (lf 12148056213)) (node (lf 1843297) (lf 1117002666804592712) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 765686708141637640) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 675621312663830548) (lf 1409392645)) (node (lf 123708011454621) (lf 1080989263955099748) (lf 123708011454621) (lf 123708011454621)) (node (lf 1614019) (lf 864790091615698996) (lf 1614019) (lf 1614019)) (node (lf 1630363545429098538) (lf 1130496974890811412) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1302667) (lf 83571944275992) (lf 747680007421476886) (lf 1302667)) (node (lf 15637733541) (lf 1035911484024504344) (lf 15637733541) (lf 15637733541)) (node (lf 15906513037) (lf 1080963973643976758) (lf 15906513037) (lf 15906513037)) (node (lf 1859795) (lf 1130534359494672422) (lf 1859795) (lf 1859795))) (node (node (lf 12147925125) (lf 1008905281637974068) (lf 747687704002871332) (lf 12147925125)) (node (lf 11745452199) (lf 8855256896282189807644) (lf 11745452199) (lf 11745452199)) (node (lf 47834326425623) (lf 8486403099391829803072) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326217) (lf 7674512142180183867400) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236565) (lf 963875879145439243) (lf 122052099637318) (lf 18143888236565)) (node (lf 12282405017) (lf 9150404810258172526636) (lf 12282405017) (lf 12282405017)) (node (lf 1153045214564843680) (lf 8855473100950141190230) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391803) (lf 909801896486158344) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3506553) (lf 738671707447132180) (lf 1105927)) (node (lf 11476967587) (lf 6346382606463792283672) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 1008905279020679220) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584211023) (lf 137998776336406) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473609) (lf 963856091224653852) (lf 909809594007109654) (lf 3288473609)) (node (lf 58827026571307) (lf 900803495471939608) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731143) (lf 900825483422728250) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 138004279984176) (lf 16712130743) (lf 16712130743))) (node (node (lf 118209782145171) (lf 900819985864507403) (lf 882796791127900198) (lf 118209782145171)) (node (lf 12953460911) (lf 8412580074508629049372) (lf 12953460911) (lf 12953460911)) (node (lf 48934106505241) (lf 1116998268757950528) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162391) (lf 5903651732698609958920) (lf 3162391) (lf 3162391))) (node (node (lf 103914654638221) (lf 1116998269764829248) (lf 103914654638221) (lf 103914654638221)) (node (lf 3959775259) (lf 900814489514475564) (lf 3959775259) (lf 3959775259)) (node (lf 195719848542244) (lf 8855464099248444571744) (lf 195719848542244) (lf 195719848542244)) (node (lf 3227973) (lf 5682263784414951669772) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7379382255801213173892) (lf 117656804573195) (lf 8781442893991406600212) (lf 7379382255801213173892)) (node (lf 12148056227) (lf 7379472332187444281368) (lf 12148056227) (lf 12148056227)) (node (lf 48933703852101) (lf 1026920777309962294) (lf 48933703852101) (lf 48933703852101)) (node (lf 202317723713616) (lf 1130534358689366042) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1543675923) (lf 94567060160556) (lf 738675005982015514) (lf 1543675923)) (node (lf 1351106279510458404) (lf 8855446045267516456984) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 101553901350691461298454544) (lf 1117002666804314170) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2105581) (lf 138004280197194) (lf 2105581) (lf 2105581))) (node (node (lf 48929945329673) (lf 105557411708935) (lf 882798991359115306) (lf 48929945329673)) (node (lf 3691405347) (lf 1008892084881145884) (lf 3691405347) (lf 3691405347)) (node (lf 53332690034775) (lf 8265105225299742343240) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244321) (lf 6272631650169745866760) (lf 3244321) (lf 3244321))) (node (node (lf 6375596055) (lf 1008923973335646294) (lf 6375596055) (lf 6375596055)) (node (lf 532511) (lf 1008900881645305900) (lf 532511) (lf 532511)) (node (lf 65427854647335) (lf 1130491476527284232) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211601) (lf 6051225687487578062860) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 548869) (lf 3424599) (lf 693631314334793740) (lf 548869)) (node (lf 10671579287) (lf 1035945571368353878) (lf 10671579287) (lf 10671579287)) (node (lf 11732417493144888000542) (lf 8855464070661142249516) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 131407277777063) (lf 1130511267736879112) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155211) (lf 702645114081869848) (lf 909808493555925012) (lf 1155211)) (node (lf 11611185285) (lf 774702705905336344) (lf 11611185285) (lf 11611185285)) (node (lf 12101460469257547055112) (lf 7379562420672666271798) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 141303419363537) (lf 1130511269347491872) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5570224147) (lf 900814492534374444) (lf 792718201510559770) (lf 5570224147)) (node (lf 97318390292621) (lf 9150666008041444212760) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948553) (lf 117654858416186) (lf 16174948553) (lf 16174948553)) (node (lf 909407) (lf 1130534362313244752) (lf 909407) (lf 909407))) (node (node (lf 10330573015638421438472) (lf 117656804573242) (lf 882802288686039088) (lf 10330573015638421438472)) (node (lf 12282388643) (lf 1116978477548650524) (lf 12282388643) (lf 12282388643)) (node (lf 6376087631) (lf 109958277054536) (lf 6376087631) (lf 6376087631)) (node (lf 3211559) (lf 7674584199774221926408) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3424613) (lf 76971720097804) (lf 1335435)) (node (lf 87046201075363972919820304) (lf 1035951068658057312) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033746499) (lf 98962086772788) (lf 5033746499) (lf 5033746499)) (node (lf 16175145189) (lf 137998105100300) (lf 16175145189) (lf 16175145189))) (node (node (lf 6346382602072256233604) (lf 963853892201398296) (lf 6272613643467817746454) (lf 6346382602072256233604)) (node (lf 10847144912193109417990) (lf 8264961083723387158552) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12175328519692063694858) (lf 9150485880549023481910) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 811091) (lf 138004279885860) (lf 811091) (lf 811091))) (node (node (lf 10182728842672787832836) (lf 819754091852234763) (lf 882793492593016864) (lf 10182728842672787832836)) (node (lf 401455) (lf 8412526031313100505116) (lf 401455) (lf 401455)) (node (lf 14161584277) (lf 1117018059967332410) (lf 14161584277) (lf 14161584277)) (node (lf 3326211) (lf 7453115184498247565320) (lf 3326211) (lf 3326211))) (node (node (lf 50031738707987) (lf 7114014731) (lf 127556502732868) (lf 50031738707987)) (node (lf 30239992635415) (lf 8412526040109193527340) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332689952801) (lf 117654858448982) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244337) (lf 792708305905909768) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 6051225691885624573972) (lf 4630814725)) (node (lf 8265006124671624773776) (lf 126452897759334) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13490495621) (lf 8265042163909842763828) (lf 13490495621) (lf 13490495621)) (node (lf 1974509) (lf 1130525562193559572) (lf 1974509) (lf 1974509))) (node (node (lf 1695879) (lf 1116976279532273688) (lf 792716002487304214) (lf 1695879)) (node (lf 1908903) (lf 7896071238244798824472) (lf 1908903) (lf 1908903)) (node (lf 129755929673868) (lf 8855446061760190873654) (lf 129755929673868) (lf 129755929673868)) (node (lf 991351) (lf 1130517867088445482) (lf 991351) (lf 991351))) (node (node (lf 30238650343447) (lf 98965375500340) (lf 882795692824231972) (lf 30238650343447)) (node (lf 62126769446959) (lf 85767947239452) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215052822) (lf 8265105220901695832128) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293453) (lf 5903633718300100444168) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 1008911876090232843) (lf 999910174259609674) (lf 18143888187405)) (node (lf 2039991) (lf 1026915279751823404) (lf 2039991) (lf 2039991)) (node (lf 6778806339) (lf 1080987063388209242) (lf 6778806339) (lf 6778806339)) (node (lf 3211583) (lf 909801897425715208) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1122439) (lf 3359103) (lf 747678906701889556) (lf 1122439)) (node (lf 15235113123) (lf 7379400274593406222360) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 8855446060660679245876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927759) (lf 1130493676758532122) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731940489) (lf 1008892087766876188) (lf 127553415872534) (lf 9731940489)) (node (lf 90068884532267569981440010) (lf 8486466127796380549144) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 1035933474257109050) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 1130525565414785092) (lf 2039929) (lf 2039929))) (node (node (lf 7896026205551489900678) (lf 1008906381418037302) (lf 999890383050162214) (lf 7896026205551489900678)) (node (lf 132503030833297) (lf 7896107269240841109532) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426767385) (lf 8486529200181396406336) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326231) (lf 693629115311538184) (lf 3326231) (lf 3326231))) (node (node (lf 846763051944411276) (lf 1008916277022687304) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 9150485875051465343020) (lf 12685058205) (lf 12685058205)) (node (lf 125909316706469) (lf 8855473108646722584676) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260743) (lf 7231790286609372577804) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3473755) (lf 720652912099065868) (lf 548899)) (node (lf 1318945) (lf 123154362794074) (lf 1318945) (lf 1318945)) (node (lf 12953559217) (lf 9150666019036560490540) (lf 12953559217) (lf 12953559217)) (node (lf 1108016365787996326) (lf 137997836812296) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1155085) (lf 810731504870522904) (lf 127553281507348) (lf 1155085)) (node (lf 15369281669) (lf 7084360455804573614104) (lf 15369281669) (lf 15369281669)) (node (lf 128106595131529) (lf 8412580088802280210486) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057660081) (lf 137999447425056) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403094675) (lf 94564040146955) (lf 936833390257684506) (lf 10403094675)) (node (lf 97318390243469) (lf 7895981168451274506268) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353737) (lf 126450683035706) (lf 132506252353737) (lf 132506252353737)) (node (lf 17248952545) (lf 138004280361054) (lf 17248952545) (lf 17248952545))) (node (node (lf 88520954929289) (lf 6040272907) (lf 96762929397808) (lf 88520954929289)) (node (lf 169328347856932) (lf 8855446047466539712540) (lf 169328347856932) (lf 169328347856932)) (node (lf 123710025162911) (lf 1008916274808094792) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162411) (lf 7231871349203642138632) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597603) (lf 3408231) (lf 999876089399148556) (lf 1597603)) (node (lf 106113677910169) (lf 1080987064931844192) (lf 106113677910169) (lf 106113677910169)) (node (lf 14161584323) (lf 1080962874132086836) (lf 14161584323) (lf 14161584323)) (node (lf 136905372803273) (lf 138004279689228) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 647215) (lf 1008889888475185176) (lf 720658409657204758) (lf 647215)) (node (lf 12282355879) (lf 8855256894083166552088) (lf 12282355879) (lf 12282355879)) (node (lf 15906513099) (lf 8486466144289054965814) (lf 15906513099) (lf 15906513099)) (node (lf 2056439) (lf 1130511269750145062) (lf 2056439) (lf 2056439))) (node (node (lf 12147925139) (lf 864790093561856052) (lf 936836689329520672) (lf 12147925139)) (node (lf 7449468971) (lf 7379517370382741323804) (lf 7449468971) (lf 7449468971)) (node (lf 14094467220) (lf 131948912394298) (lf 14094467220) (lf 14094467220)) (node (lf 3547567) (lf 5534689829625983565832) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897410068490) (lf 131948912001035) (lf 999906875724726340) (lf 85232590957989897410068490)) (node (lf 11437512780695877238806) (lf 7379517379178834346028) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 141302345490641) (lf 8486511197877514797142) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391797) (lf 1044931879700398088) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221568645) (lf 3391859) (lf 6272613642368306118676) (lf 13221568645)) (node (lf 2617548835) (lf 1117019160485757030) (lf 2617548835) (lf 2617548835)) (node (lf 1876165) (lf 9150485879449511854132) (lf 1876165) (lf 1876165)) (node (lf 1941677) (lf 1130493676490096662) (lf 1941677) (lf 1941677))) (node (node (lf 7600842271574581133446) (lf 819740903416971292) (lf 8191237156723686408214) (lf 7600842271574581133446)) (node (lf 15637717129) (lf 864774698452910104) (lf 15637717129) (lf 15637717129)) (node (lf 5436465223) (lf 8855464076158700388406) (lf 5436465223) (lf 5436465223)) (node (lf 974951) (lf 1130534359763107882) (lf 974951) (lf 974951))) (node (node (lf 47832447049751) (lf 1116991672963498036) (lf 936838888352776228) (lf 47832447049751)) (node (lf 62126769446929) (lf 85769020981276) (lf 62126769446929) (lf 62126769446929)) (node (lf 135254360342678) (lf 8855401031261475225664) (lf 135254360342678) (lf 135254360342678)) (node (lf 3244303) (lf 7231799291609604079624) (lf 3244303) (lf 3244303))) (node (node (lf 88521223397517) (lf 1035933476472012864) (lf 1044957173300052048) (lf 88521223397517)) (node (lf 2039989) (lf 7896071249239915102252) (lf 2039989) (lf 2039989)) (node (lf 15369789635) (lf 1080989262411497562) (lf 15369789635) (lf 15369789635)) (node (lf 3375425) (lf 1044949471886704648) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40133852209157) (lf 3473791) (lf 6494019607249497178132) (lf 40133852209157)) (node (lf 29140078338053) (lf 8412417942723020161048) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646665) (lf 8855473082258443518004) (lf 1646665) (lf 1646665)) (node (lf 131957436235950) (lf 1130511268944838682) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10805715081) (lf 1116978477548142603) (lf 6051252716781923729434) (lf 10805715081)) (node (lf 94569476931722) (lf 1026904284635807768) (lf 94569476931722) (lf 94569476931722)) (node (lf 1712209) (lf 963880277192015930) (lf 1712209) (lf 1712209)) (node (lf 25233924184) (lf 16845045830) (lf 25233924184) (lf 25233924184))) (node (node (lf 13745439023113) (lf 1035927976698888203) (lf 936839987864404006) (lf 13745439023113)) (node (lf 8855301943827497320592) (lf 8855337961075482624028) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232909840411) (lf 1035933474525855808) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 7231844327605877866504) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 109960223342664) (lf 2214846487) (lf 2214846487)) (node (lf 4362559535) (lf 8486466138791496826924) (lf 4362559535) (lf 4362559535)) (node (lf 1062975421309026468) (lf 1117019159479009382) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3457353) (lf 8781316788803793485836) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204357) (lf 3195229) (lf 747674508655378444) (lf 1204357)) (node (lf 53328528777241) (lf 125351037190155) (lf 53328528777241) (lf 53328528777241)) (node (lf 17248559281) (lf 819754094268170292) (lf 17248559281) (lf 17248559281)) (node (lf 15638257893) (lf 1130484879725854732) (lf 15638257893) (lf 15638257893))) (node (node (lf 9887652997286160605194) (lf 83571943882776) (lf 936830092259754004) (lf 9887652997286160605194)) (node (lf 125906229436549) (lf 8264952076524132401176) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044949476249731208) (lf 9150449851752004452406) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9445818464107210014928) (lf 1130494776941264932) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013723795) (lf 1026915282369413164) (lf 127553684307994) (lf 12013723795)) (node (lf 8707709976289488486564) (lf 774704904928591900) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 1026943867054456890) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 5534653800828964536328) (lf 3162371) (lf 3162371))) (node (node (lf 10805780629) (lf 123151745237003) (lf 936845485422542896) (lf 10805780629)) (node (lf 12148170901) (lf 1035913683316555804) (lf 12148170901) (lf 12148170901)) (node (lf 123160269275294) (lf 1035937872572366920) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309867) (lf 8191102041038283653128) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3441003) (lf 6051207677487115059220) (lf 1409359877)) (node (lf 123705863938201) (lf 1035953267681312868) (lf 123705863938201) (lf 123705863938201)) (node (lf 55530236715075) (lf 864790090541957172) (lf 55530236715075) (lf 55530236715075)) (node (lf 9150666052579048063176) (lf 1130491477332590612) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1302673) (lf 1026904287253135384) (lf 738672806958759958) (lf 1302673)) (node (lf 11879637157) (lf 83568923983896) (lf 11879637157) (lf 11879637157)) (node (lf 15906463885) (lf 1026920777310224438) (lf 15906463885) (lf 15906463885)) (node (lf 2056419) (lf 137999850078246) (lf 2056419) (lf 2056419))) (node (node (lf 12147957909) (lf 963869285364187188) (lf 1071984265401319456) (lf 12147957909)) (node (lf 11879702699) (lf 8412535038512355262492) (lf 11879702699) (lf 11879702699)) (node (lf 52232775721031) (lf 900825484630753344) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227913) (lf 6493920521460625080328) (lf 3227913) (lf 3227913))) (node (node (lf 85772310036618) (lf 900825483422728199) (lf 114355115524166) (lf 85772310036618)) (node (lf 1107986125593821334) (lf 8412535047308448284716) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 140752589668560) (lf 8486529212276024311894) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359031) (lf 882780299661443080) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 720657310145576980) (lf 11074183301)) (node (lf 6644097059) (lf 136348770959466) (lf 6644097059) (lf 6644097059)) (node (lf 47833655337027) (lf 8486466143189543338036) (lf 47833655337027) (lf 47833655337027)) (node (lf 62129856929871) (lf 137998776188950) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3288473613) (lf 864776894657298439) (lf 999881586957139990) (lf 3288473613)) (node (lf 1908873) (lf 8265042148516679974936) (lf 1908873) (lf 1908873)) (node (lf 6375989323) (lf 9150620988537844842550) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 1130517867491098672) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279848181766) (lf 864791188308672523) (lf 765703200816054310) (lf 84023517546408279848181766)) (node (lf 11216124835161333678096) (lf 7896071240443822080028) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526963769431) (lf 1035933474257322048) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178773) (lf 675614716802023432) (lf 3178773) (lf 3178773))) (node (node (lf 103914386186381) (lf 105562445267008) (lf 103914386186381) (lf 103914386186381)) (node (lf 2039961) (lf 864785693569187884) (lf 2039961) (lf 2039961)) (node (lf 1035953273856082082) (lf 131948912394330) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522881) (lf 1044957168468213768) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205138888510980100) (lf 94567060045835) (lf 792714902975676436) (lf 9740205138888510980100)) (node (lf 10773348923200854310916) (lf 6715389545532692463640) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852103) (lf 963870381587251254) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407076245678) (lf 137999044771866) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14027071633) (lf 819749699241558060) (lf 720660607472500762) (lf 14027071633)) (node (lf 26941055131661) (lf 1116976278525394968) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750363153) (lf 1035937872303685690) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105595) (lf 1130517869235929162) (lf 2105595) (lf 2105595))) (node (node (lf 48929945346057) (lf 1080963975187660854) (lf 1044957170481479718) (lf 48929945346057)) (node (lf 3557187619) (lf 8412679153700431380508) (lf 3557187619) (lf 3557187619)) (node (lf 794653) (lf 1116998268758081600) (lf 794653) (lf 794653)) (node (lf 3391773) (lf 720650713075810312) (lf 3391773) (lf 3391773))) (node (node (lf 253979) (lf 117653784674311) (lf 253979) (lf 253979)) (node (lf 4362526751) (lf 1080958476085837868) (lf 4362526751) (lf 4362526751)) (node (lf 56631493189671) (lf 1130484879457419272) (lf 56631493189671) (lf 56631493189671)) (node (lf 3260747) (lf 675616915825278988) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 792710504929165324) (lf 1204359)) (node (lf 53330676293657) (lf 136348502523994) (lf 53330676293657) (lf 53330676293657)) (node (lf 1597507) (lf 8855256909476329340980) (lf 1597507) (lf 1597507)) (node (lf 136904835915977) (lf 1130493675819008012) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11611021453) (lf 900803493189844999) (lf 6272586621870053474326) (lf 11611021453)) (node (lf 56628540203047) (lf 7084369463003828371480) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979639883) (lf 8412616117599299239990) (lf 58829979639883) (lf 58829979639883)) (node (lf 9445818464106941382832) (lf 137999715713060) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 29138736029715) (lf 94567328989228) (lf 1044926383752790048) (lf 29138736029715)) (node (lf 8707709976289488437388) (lf 7379508363183486566428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1761491) (lf 1117015860944044090) (lf 1761491) (lf 1761491)) (node (lf 3252619) (lf 6272523563778688778248) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 126452897726522) (lf 1044957171152568368) (lf 1269787)) (node (lf 846776247694688404) (lf 7379508371979579588652) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510338137) (lf 9150666034429723279432) (lf 6510338137) (lf 6510338137)) (node (lf 3457325) (lf 7674611221371986198536) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 7453160227091591118868) (lf 2483134469)) (node (lf 123708011454617) (lf 1080989262411497483) (lf 123708011454617) (lf 123708011454617)) (node (lf 15369543875) (lf 8855301945472603127860) (lf 15369543875) (lf 15369543875)) (node (lf 1630363545428901930) (lf 1130500273425743892) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433739) (lf 83572212711448) (lf 8191102048734865047574) (lf 1433739)) (node (lf 1450151) (lf 83569997725720) (lf 1450151) (lf 1450151)) (node (lf 15906414733) (lf 1116992771199811638) (lf 15906414733) (lf 15906414733)) (node (lf 1859763) (lf 1130500274902138922) (lf 1859763) (lf 1859763))) (node (node (lf 6641530511650192507012) (lf 1008905281906409524) (lf 765702101304426532) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 9150404801462079504412) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 900825485704495168) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 666607517547266056) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 963875882702389312) (lf 15569977414) (lf 18143888236557)) (node (lf 1581239) (lf 864785690750566444) (lf 1581239) (lf 1581239)) (node (lf 140752589553824) (lf 9150621006130030886998) (lf 140752589553824) (lf 140752589553824)) (node (lf 3440955) (lf 936823494653034504) (lf 3440955) (lf 3440955)))) (node (node (node (lf 73735) (lf 3539321) (lf 738671708655091732) (lf 73735)) (node (lf 12013838499) (lf 6641530511643681980440) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 1026919677798596660) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449960551) (lf 1130525562327777302) (lf 7449960551) (lf 7449960551))) (node (node (lf 5435957257) (lf 963856091493089308) (lf 8191264178321450680342) (lf 5435957257)) (node (lf 58827831877675) (lf 9150485864056349065240) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 963875879145439290) (lf 7449862223) (lf 7449862223)) (node (lf 16577781975) (lf 1130534360165761072) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782210711) (lf 963870384875814966) (lf 882796792335859750) (lf 118209782210711)) (node (lf 12953460909) (lf 8486367050803601473564) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882073) (lf 8412724209487914467392) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211543) (lf 6125012661583527231496) (lf 3211543) (lf 3211543))) (node (node (lf 103914386137229) (lf 1116998268757737483) (lf 103914386137229) (lf 103914386137229)) (node (lf 1414162721943142426) (lf 8265042159511796252716) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1603336999258325028) (lf 9150612004428334268512) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342661) (lf 5903624713299868942348) (lf 3342661) (lf 3342661)))) (node (node (node (lf 106507) (lf 123154362793995) (lf 882786895523250196) (lf 106507)) (node (lf 15369281699) (lf 7895981166252251250712) (lf 15369281699) (lf 15369281699)) (node (lf 44535120437257) (lf 1035927976698921014) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317723713584) (lf 1130493677161185312) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1812111379) (lf 94561892663307) (lf 6272640667264605274138) (lf 1812111379)) (node (lf 1351106279510458380) (lf 9150593950447406153752) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15101206735) (lf 117653784674362) (lf 15101206735) (lf 15101206735)) (node (lf 2105533) (lf 1130534361910591562) (lf 2105533) (lf 2105533))) (node (node (lf 48930482233353) (lf 105562176487482) (lf 93464394514474) (lf 48930482233353)) (node (lf 3691405331) (lf 1026906483659063324) (lf 3691405331) (lf 3691405331)) (node (lf 6510338139) (lf 8412679177889687191624) (lf 6510338139) (lf 6510338139)) (node (lf 3277089) (lf 6493992579054663139336) (lf 3277089) (lf 3277089))) (node (node (lf 778271) (lf 1008923970718318603) (lf 778271) (lf 778271)) (node (lf 3959873583) (lf 8855446056262632734764) (lf 3959873583) (lf 3959873583)) (node (lf 13208400242012121219142) (lf 1130493675550572552) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342673) (lf 6272586616372495335436) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 286731) (lf 3490135) (lf 6272613637970259607564) (lf 286731)) (node (lf 14966579355) (lf 1080981567373705302) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 1035922479409578028) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394278) (lf 137997836664840) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1269899) (lf 774702707851493400) (lf 936830091722801172) (lf 1269899)) (node (lf 15369347237) (lf 9150359763266782461976) (lf 15369347237) (lf 15369347237)) (node (lf 12101460473106039078920) (lf 7896071254737473241142) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 141303419363505) (lf 137999447277600) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3422773267) (lf 963864887317676076) (lf 792718202718519322) (lf 3422773267)) (node (lf 103915460059301) (lf 6715389547731715719196) (lf 103915460059301) (lf 103915460059301)) (node (lf 16175079633) (lf 1117010363385823290) (lf 16175079633) (lf 16175079633)) (node (lf 210014640652382) (lf 138003608223832) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 88520954929301) (lf 117653516009483) (lf 882802289893998640) (lf 88520954929301)) (node (lf 12282388627) (lf 8412724189696705167388) (lf 12282388627) (lf 12282388627)) (node (lf 6376087583) (lf 1080973869248626760) (lf 6376087583) (lf 6376087583)) (node (lf 3227943) (lf 738665111585325064) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3457381) (lf 127552744636428) (lf 1597579)) (node (lf 87046201075363972919787536) (lf 1035951066443415563) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5570617411) (lf 1008905279020417076) (lf 5570617411) (lf 5570617411)) (node (lf 136904835899593) (lf 1130514566540247052) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 253969) (lf 83568923705351) (lf 6493974572352735019030) (lf 253969)) (node (lf 88859811120685952352403462) (lf 8412535036313332006936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 963870381855916086) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 1130534359360454692) (lf 811059) (lf 811059))) (node (node (lf 10268876947) (lf 819754097556504628) (lf 882793493800976416) (lf 10268876947)) (node (lf 7449485359) (lf 8855247889082935050268) (lf 7449485359) (lf 7449485359)) (node (lf 1720516) (lf 126450951569466) (lf 1720516) (lf 1720516)) (node (lf 3350935) (lf 7674476113383164837896) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 9329000506) (lf 909834882774548548) (lf 85231410240267290920763402)) (node (lf 3691307031) (lf 8855247897879028072492) (lf 3691307031) (lf 3691307031)) (node (lf 6510223393) (lf 1080981565830021206) (lf 6510223393) (lf 6510223393)) (node (lf 3260721) (lf 7674638242969750470664) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 6272586620770541846548) (lf 9463472261)) (node (lf 8265006124671624741008) (lf 126450951569419) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15369576645) (lf 8412616116499787612212) (lf 15369576645) (lf 15369576645)) (node (lf 16175177901) (lf 1130534358286712852) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433759) (lf 1116976279800709144) (lf 792716003695263766) (lf 1433759)) (node (lf 1450149) (lf 864774697379168280) (lf 1450149) (lf 1450149)) (node (lf 129756332327052) (lf 9150593966940080570422) (lf 129756332327052) (lf 129756332327052)) (node (lf 8121147495) (lf 138000118513706) (lf 8121147495) (lf 8121147495))) (node (node (lf 47830836387863) (lf 1080962875676033076) (lf 936838887815823396) (lf 47830836387863)) (node (lf 35737416605713) (lf 1008892084880883740) (lf 35737416605713) (lf 35737416605713)) (node (lf 135254830145746) (lf 8412679173491640680512) (lf 135254830145746) (lf 135254830145746)) (node (lf 3326221) (lf 6051207670890045292552) (lf 3326221) (lf 3326221))) (node (node (lf 1946329101) (lf 1026926277217255488) (lf 127556905533514) (lf 1946329101)) (node (lf 16711606425) (lf 94565114003500) (lf 16711606425) (lf 16711606425)) (node (lf 6778806307) (lf 1117015860944044122) (lf 6778806307) (lf 6778806307)) (node (lf 3244351) (lf 1044946173351772168) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1237127) (lf 3383707) (lf 7453232284685629177876) (lf 1237127)) (node (lf 8338730055520019054755) (lf 7895909108658213191704) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 9150593965840568942644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110620845065368920025317422) (lf 1130494776270176282) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715085) (lf 1035913683047514123) (lf 1071939182068957206) (lf 10805715085)) (node (lf 96218878664867) (lf 963853890255241240) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714443) (lf 105560230330426) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161176) (lf 1130534361507938372) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7896026205551422750854) (lf 1026920777309929479) (lf 127554489466918) (lf 7896026205551422750854)) (node (lf 12953460881) (lf 900805693421453340) (lf 12953460881) (lf 12953460881)) (node (lf 6376087627) (lf 1026926275271098432) (lf 6376087627) (lf 6376087627)) (node (lf 3408153) (lf 1044919785072312328) (lf 3408153) (lf 3408153))) (node (node (lf 846764701413179532) (lf 1026930675263766600) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12684992669) (lf 963864884297777196) (lf 12684992669) (lf 12684992669)) (node (lf 130307766132933) (lf 1080989262411546724) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293511) (lf 666609715362562060) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 738667309400621068) (lf 77978150488493595035746308)) (node (lf 18144022470681) (lf 123151745499147) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953559201) (lf 7084369478396991160372) (lf 12953559201) (lf 12953559201)) (node (lf 1108016365720846502) (lf 1130525561388253192) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 80999653353768227677749252) (lf 810731505138958360) (lf 1071938082557181972) (lf 80999653353768227677749252)) (node (lf 99517413499013) (lf 7379508360984463310872) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035209) (lf 8486367065097252634678) (lf 128107132035209) (lf 128107132035209)) (node (lf 141303419314385) (lf 1130525562998865952) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12013707411) (lf 94567328858156) (lf 84668301492250) (lf 12013707411)) (node (lf 103915728511117) (lf 774704903854850076) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085524113) (lf 7114276922) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248952513) (lf 1130534363252768862) (lf 17248952513) (lf 17248952513))) (node (node (lf 10805780631) (lf 9328869434) (lf 999895880608301104) (lf 10805780631)) (node (lf 169328347856916) (lf 9150593952646429409308) (lf 169328347856916) (lf 169328347856916)) (node (lf 123160269340878) (lf 9150593976835685220424) (lf 123160269340878) (lf 123160269340878)) (node (lf 3195179) (lf 747672309632122888) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 127552744783884) (lf 7158066364012550996100)) (node (lf 123705863954585) (lf 1117015861950873696) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235326147) (lf 1116991671687921716) (lf 15235326147) (lf 15235326147)) (node (lf 16712081641) (lf 1130534357749841932) (lf 16712081641) (lf 16712081641))) (node (node (lf 81605370723245044590002182) (lf 1008889888743620632) (lf 8191075027137100775446) (lf 81605370723245044590002182)) (node (lf 15503646887) (lf 864774695634288664) (lf 15503646887) (lf 15503646887)) (node (lf 14027415693) (lf 963870382929657910) (lf 14027415693) (lf 14027415693)) (node (lf 2023651) (lf 137999849930790) (lf 2023651) (lf 2023651))) (node (node (lf 99516339658901) (lf 864790088797028363) (lf 1044949473497317408) (lf 99516339658901)) (node (lf 385063) (lf 7896026204447548293148) (lf 385063) (lf 385063)) (node (lf 1605780) (lf 136347495776314) (lf 1605780) (lf 1605780)) (node (lf 3383707) (lf 5903624711100845686792) (lf 3383707) (lf 3383707))) (node (node (lf 711654513434574986) (lf 136348502523962) (lf 127556502880324) (lf 711654513434574986)) (node (lf 12282290327) (lf 7896026213243641315372) (lf 12282290327) (lf 12282290327)) (node (lf 123710025113761) (lf 1008923971389489238) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424565) (lf 882780298453483528) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 6493974571253223391252) (lf 10000375941)) (node (lf 2885984291) (lf 1117019159478976523) (lf 2885984291) (lf 2885984291)) (node (lf 1613957) (lf 963869282344288308) (lf 1613957) (lf 1613957)) (node (lf 1957999) (lf 1130494776001740822) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 85765799510023) (lf 909809593067552790) (lf 1187857)) (node (lf 1450121) (lf 9150449835259330035736) (lf 1450121) (lf 1450121)) (node (lf 6376005711) (lf 9150611981338590085174) (lf 6376005711) (lf 6376005711)) (node (lf 974935) (lf 1130511270421233712) (lf 974935) (lf 974935))) (node (node (lf 84022336846697872777953286) (lf 100059450884107) (lf 999889283538681892) (lf 84022336846697872777953286)) (node (lf 11215908654132681342992) (lf 1080949679992553500) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135254830145686) (lf 9150548936441364922432) (lf 135254830145686) (lf 135254830145686)) (node (lf 3260687) (lf 675614715594063880) (lf 3260687) (lf 3260687))) (node (node (lf 103914654638235) (lf 1035933474257109003) (lf 127558247759960) (lf 103914654638235)) (node (lf 1581209) (lf 864785692495446060) (lf 1581209) (lf 1581209)) (node (lf 15369789603) (lf 1117018059967332442) (lf 15369789603) (lf 15369789603)) (node (lf 3408193) (lf 999873890375893000) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133852274697) (lf 3506559) (lf 7231889370199221420052) (lf 40133852274697)) (node (lf 55528894341157) (lf 8486204919017992585240) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 9150666023434607001652) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080995317645164718) (lf 137999044624410) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11879456905) (lf 1116978478823964700) (lf 6125039693076896153626) (lf 11879456905)) (node (lf 95668988559498) (lf 1035911484024766488) (lf 95668988559498) (lf 95668988559498)) (node (lf 53331750412361) (lf 109957203165242) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130793) (lf 138003608223814) (lf 16712130793) (lf 16712130793))) (node (node (lf 48929945346069) (lf 100064618692662) (lf 999890383050309670) (lf 48929945346069)) (node (lf 1466419) (lf 9150485866255372320796) (lf 1466419) (lf 1466419)) (node (lf 12765570287405265141786) (lf 8855473088855513284672) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244315) (lf 720650711867850760) (lf 3244315) (lf 3244315))) (node (node (lf 270367) (lf 1080973870792310856) (lf 270367) (lf 270367)) (node (lf 4362559519) (lf 1008900880974168108) (lf 4362559519) (lf 4362559519)) (node (lf 1062977070777794724) (lf 9150666050922397696102) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3490121) (lf 5682272791614206427148) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 6494019602851450667020) (lf 1335429)) (node (lf 35736342732817) (lf 126452897726554) (lf 35736342732817) (lf 35736342732817)) (node (lf 17248559265) (lf 8264961099116549947444) (lf 17248559265) (lf 17248559265)) (node (lf 136905372803303) (lf 1130485979237498892) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887652997285959254020) (lf 83566776221707) (lf 999880487445659668) (lf 9887652997285959254020)) (node (lf 8412526040113556504708) (lf 8412526029114077249560) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127556839309448) (lf 7896107283534492270646) (lf 127556839309448) (lf 127556839309448)) (node (lf 9445818464107210014896) (lf 1130496975964553252) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14161207443) (lf 1035922479140667403) (lf 738678305724858400) (lf 14161207443)) (node (lf 8707655931444491223180) (lf 6715425576528734748700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 1035951066443415610) (lf 6107619411) (lf 6107619411)) (node (lf 3187075) (lf 5682227753418909384712) (lf 3187075) (lf 3187075))) (node (node (lf 10268876937) (lf 123154631229498) (lf 999895880608448560) (lf 10268876937)) (node (lf 99517816152213) (lf 6715425585324827770924) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008928926440472734) (lf 8855473093253559795784) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375405) (lf 1044926382142177288) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483101701) (lf 3457387) (lf 6124994653782087483412) (lf 2483101701)) (node (lf 106113677893777) (lf 1035953265466703883) (lf 106113677893777) (lf 106113677893777)) (node (lf 1459205866317692932) (lf 8265006135112823734324) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 61030076604459) (lf 1130493676355878932) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433745) (lf 1035911486239457304) (lf 738672808166719510) (lf 1433745)) (node (lf 1368229) (lf 1008889885857628184) (lf 1368229) (lf 1368229)) (node (lf 15906513093) (lf 1035927976699183158) (lf 15906513093) (lf 15906513093)) (node (lf 2056403) (lf 1130525563401519142) (lf 2056403) (lf 2056403))) (node (node (lf 10537312389) (lf 98965106933812) (lf 6272640672762163413028) (lf 10537312389)) (node (lf 11879702695) (lf 8486322014807327686684) (lf 11879702695) (lf 11879702695)) (node (lf 52232775720983) (lf 8265042170506912530496) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260681) (lf 7231790284410349322248) (lf 3260681) (lf 3260681))) (node (node (lf 86871821664394) (lf 900825487650652224) (lf 999913472794427462) (lf 86871821664394)) (node (lf 12953510069) (lf 8486322023603420708908) (lf 12953510069) (lf 12953510069)) (node (lf 123709957996704) (lf 1026938369899003990) (lf 123709957996704) (lf 123709957996704)) (node (lf 3522871) (lf 8191237149027105013768) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 8781370836397368541204) (lf 13221666949)) (node (lf 6644129827) (lf 1117024658043895920) (lf 6644129827) (lf 6644129827)) (node (lf 56629748359235) (lf 8855401024664405458996) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129856929839) (lf 1130514567211335702) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5435957261) (lf 864776894657298443) (lf 127553415725078) (lf 5435957261)) (node (lf 1044931881714614408) (lf 8412616101106624823320) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 7449731147) (lf 1080963973644107830) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 138000521166896) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279781031942) (lf 900819985864507399) (lf 792724798580326438) (lf 84023517546408279781031942)) (node (lf 11879702701) (lf 864776896402423836) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348761) (lf 105560230543424) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195157) (lf 8191029983444245594120) (lf 3195157) (lf 3195157))) (node (node (lf 88521223348365) (lf 1080969472745799744) (lf 88521223348365) (lf 88521223348365)) (node (lf 1116998272919437464) (lf 9150449846254446313516) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1876069) (lf 8486529217773582450784) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 1071984263790706696) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143287027277830) (lf 100064618266635) (lf 7453277320681902964756) (lf 9740205143287027277830)) (node (lf 10773348927598900822020) (lf 774702702684110872) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453641) (lf 100061598400566) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974385) (lf 1130525562596212762) (lf 1974385) (lf 1974385))) (node (node (lf 14027202705) (lf 819749699509993516) (lf 6272631660065350516762) (lf 14027202705)) (node (lf 24741897609229) (lf 8412724187497681911832) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502259728) (lf 109958276907066) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056429) (lf 138002265997386) (lf 2056429) (lf 2056429))) (node (node (lf 18143619751945) (lf 1116992772206690358) (lf 792726997603581994) (lf 18143619751945)) (node (lf 3557187603) (lf 8486466129995403804700) (lf 3557187603) (lf 3557187603)) (node (lf 191321466421276) (lf 9150666030031676768320) (lf 191321466421276) (lf 191321466421276)) (node (lf 3178785) (lf 8191075019440519381000) (lf 3178785) (lf 3178785))) (node (node (lf 6375596059) (lf 117656804606038) (lf 6375596059) (lf 6375596059)) (node (lf 532535) (lf 8412724198492798189612) (lf 532535) (lf 532535)) (node (lf 65428391780423) (lf 1130485978969063432) (lf 65428391780423) (lf 65428391780423)) (node (lf 3293515) (lf 8191029985643268849676) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 792710506137124876) (lf 1335431)) (node (lf 53330676293649) (lf 136347495645195) (lf 53330676293649) (lf 53330676293649)) (node (lf 4765294659) (lf 9150404814656219037748) (lf 4765294659) (lf 4765294659)) (node (lf 16712016103) (lf 1130494775330652172) (lf 16712016103) (lf 16712016103))) (node (node (lf 10537246853) (lf 900803497418096664) (lf 693636810684973078) (lf 10537246853)) (node (lf 10846928735012479320070) (lf 7379517368183718068248) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979607107) (lf 8486403093894271664182) (lf 58829979607107) (lf 58829979607107)) (node (lf 9445818463007429755056) (lf 1130514568150859812) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 29139004465171) (lf 1116987274648551468) (lf 765699903489130528) (lf 29139004465171)) (node (lf 1433647) (lf 7896017197248293535772) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 1035953265466703930) (lf 1728707) (lf 1728707)) (node (lf 3260675) (lf 6493884492663606050824) (lf 3260675) (lf 3260675))) (node (node (lf 50029725442067) (lf 126450682773515) (lf 936856480001867844) (lf 50029725442067)) (node (lf 1499191) (lf 7896017206044386557996) (lf 1499191) (lf 1499191)) (node (lf 6510338129) (lf 1008923970718351446) (lf 6510338129) (lf 6510338129)) (node (lf 3522861) (lf 765686709349597192) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630618117) (lf 3375473) (lf 675621313871790100) (lf 4630618117)) (node (lf 7084274890716363292816) (lf 1080989264223535204) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 15369543875) (lf 9150449850652492824628) (lf 15369543875) (lf 15369543875)) (node (lf 1630361895557480490) (lf 137998641971220) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695883) (lf 1080947482513244184) (lf 1044926383081701398) (lf 1695883)) (node (lf 11879637129) (lf 1080947480969297944) (lf 11879637129) (lf 11879637129)) (node (lf 129756332376260) (lf 8412724203990356328502) (lf 129756332376260) (lf 129756332376260)) (node (lf 1728691) (lf 1130511270018580522) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 1026919677798285323) (lf 1044928583044513828) (lf 1237015)) (node (lf 16040452263) (lf 864776894657544220) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151174) (lf 8855337980866691924032) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195149) (lf 8191020976244990836744) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 105562176700480) (lf 130849266401350) (lf 15944730714125)) (node (lf 12953510041) (lf 900814488306401324) (lf 12953510041) (lf 12953510041)) (node (lf 1859683) (lf 1026943867054456922) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 74772696842248) (lf 3473723) (lf 3473723)))) (node (node (node (lf 188423) (lf 3187075) (lf 6272640663966070390804) (lf 188423)) (node (lf 15235063971) (lf 6715317487938654404632) (lf 15235063971) (lf 15235063971)) (node (lf 56630687883331) (lf 1080962874132348980) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076833871) (lf 138004279771158) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288604689) (lf 85767946993671) (lf 936831191771381782) (lf 3288604689)) (node (lf 90067113590792198824411146) (lf 963853889181499416) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 105559156588602) (lf 14027448523) (lf 14027448523)) (node (lf 16577781943) (lf 138001863196740) (lf 16577781943) (lf 16577781943))) (node (node (lf 6715326495144419672198) (lf 100064618561590) (lf 909818389160575014) (lf 6715326495144419672198)) (node (lf 11879686289) (lf 864776897476165660) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769417) (lf 8486511185782886891584) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227927) (lf 7231817306008113594376) (lf 3227927) (lf 3227927))) (node (node (lf 720662262378037388) (lf 1116998270033264704) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953559213) (lf 8486403088396713525292) (lf 12953559213) (lf 12953559213)) (node (lf 1603336999258325028) (lf 1117015860944126048) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162439) (lf 6124985642184786214924) (lf 3162439) (lf 3162439)))) (node (node (node (lf 221195) (lf 126452897726475) (lf 7453367392674450538516) (lf 221195)) (node (lf 125905692565667) (lf 774702704831594520) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 100062672142390) (lf 48933166948361) (lf 48933166948361)) (node (lf 202317723467824) (lf 1130494776672829472) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 5570207763) (lf 94567328596012) (lf 747682205236772890) (lf 5570207763)) (node (lf 1351104630041640972) (lf 8855464059666025971736) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16174948559) (lf 1008923970718318650) (lf 16174948559) (lf 16174948559)) (node (lf 1941693) (lf 138002668650576) (lf 1941693) (lf 1941693))) (node (node (lf 10330573015638421454868) (lf 105557411708939) (lf 127554757902378) (lf 10330573015638421454868)) (node (lf 12282405043) (lf 1035913683048022044) (lf 12282405043) (lf 12282405043)) (node (lf 6510338135) (lf 963880278534307912) (lf 6510338135) (lf 6510338135)) (node (lf 3195173) (lf 7231862342004387381256) (lf 3195173) (lf 3195173))) (node (node (lf 10805829787) (lf 1026938371845161046) (lf 10805829787) (lf 10805829787)) (node (lf 483383) (lf 9150593961442522431532) (lf 483383) (lf 483383)) (node (lf 13208400242012121219110) (lf 1130494775062216712) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3277139) (lf 6493947545257412608012) (lf 3277139) (lf 3277139)))))))
set_option maxRecDepth 524288 in
private def p38604 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4df626c8eaea6f703949875257816a02ec92b5379a6f24dec70a81bb1c314dee0e281bd1c654de671a8e63037e386a9bbce3702d639329bac6750ce2186c30552c1a58201843a78789015e19941535365815e4a2c3c7533da6ca4cf4710537382e201c29b8c40706a94dbe997803301214c960309267264a0a929b6c84f0f0d4dae7288e3b1c024da60b6814ea6cf036c06a8df2a6cb0be417a8e96a6c71dec9b0c84f0e694ce60309338a6bf18dc758535d80be02bc9638156a6b714c429e85991d6d4d6607180aea6af219c3dc53558cf23c0a9a9c5f91de14d4623c8ef6a69f10ac263534d80fa0be4049534b89b63aba9a4c0df01b637ea9a3cd6d0cb24b2a9a2d2430dd14d0e16a8ecaa68337ec99fc2d51d214cf61798e1c832701240c9533b99ae19646685339806a01c2922d2450dd14cde75885f91dd14b4e9698092a66b218439f5261a4c20d42999c4af0d354cc677d82f305963a7a997ceeb095e3892996c39f24cd4cae73385f91cdd4ca606f80e31cfe47fc75953278866149a992c5f91d814c8e075932180a2029298fc2e10f0a21843c752c5a58a1e1a98ec06125e14c6e7329319859639e2605c65318154c5e23c8ec6a62b07ac0de9313815e0244988c74910be1cf2987c085008e0292986c6531a4d063603386f9261601ec0c6818903c14c2e37c80470092079238bc0330e4601d41508731001a1c5c3ef8464a613135c26d8ee8a5731fa4393c0af0e4e1d4a391c7830f161c5c39187310fce4ae2983c74d015d4c169598327256a39a47608ec51c02136c33c8dd31a52068c38ec0af0e921d3438b871d0e621f8c95cd2b900e94c0e42787e2a6030c2417552ff891a149a97ec6b70a4d4bee3c588190fcd4be603080631d5d4bde2728598a5eb0a84979c24b05dd4bc612882a0a5df138496f8061095e3b4c976c5990a623b44975c5f9084a11aa974c4250a7a11aa973c02905dd4b9694d8e82a5c7380c970c2d51db54b7e26d8ed09817302432e8c0aa5bb136c77752db8ebe053a96cc0710002053a95ec0e309a24af21a9c353015d4afe95f84d11c154b5e04792d5869e4b4e39f92d190c21e8a967d2c7015d4b0e96180aea59b213c3af52cb9ae619746b752c98dee1bd430c8696a58f1d7c962c84f0e994b0e3a792c1a42e053a95fc3272566382c95ec0af0cf20d4e3a883530f531c8c3d452bb857639e295cc00508c94ade15d8e10a56b01fc0408e68a567038c06d8e0a887b10f42f452b1810a075c92b52af90be1d6a956c085037206ec052804f1c6d4aae02f803701b205c4954c071254f02bc92ed25d0e614a961628ecaa54720ec3b84e9b9d3637f42398e9ca5430984177529f8a8e058293cd2790f0549a692d92631e0a2114934529d83e6053a94dc1cd25094a6642f8782a52f21843b65295863a4a4e12d82eea41312cc2578ef31dce3c1403184cd083e11bc9478f0f09ca16542cc859b0a624822948c85f0fbd4a3e266806303ee02bc3a4874d0e2e1c743fc87e309ee15ec231528d8eda4a2e430874a8feb1dc441d87f4a5131ddc1115287815e49743bb5285810e06ca92cd259037a021471752838e2e1cc403852818216057a93fc29f24fb1d8441d8788a4f7053c038875b24f3217c398527790c21d5a93acf05095e38ba90ac08b242949ce3b18251053e49c6391878aa4df08ec2dd526d90d220ce4318832a4d71e2c05787230ea149a68ff8f0ea4cb021c932526784a20a7a932c113036d498e1a79261815e497e3d0925d90be1d2292dc0e3069e1e8438b8749015e13347795259837206ec0de8e471c5e495e02780a4908b136477947298e52211292ac44d0bd1494e2238526a4a313b425f524f810e06da926c6c50dd11ede34b869f09c619d2396c72d0f6d48be91787b8a4971874379409b8136131a924c373248f1bac922c38f2487214c3d6c8630f5949061f28700a47f1b4422e853ea47b1104293523b82360e3a91cc11b0a51185e3848616a46f1b1437547cd84ba00ba397c72f0f9948d628e81390a511ed643387b4a4671474918c1310a5148be43387aa8ed30dc41c7472b8e561da230bc6170de548b631686f2a45708ec2de480190ce20023d7c8570f5d48a636a8557244f05242a052258d6a47ba911c33b05d14886324844d097d219638586f2872f1c1c33d886510ce20fa087c397021e04f290fc783243b217c3d0521b87be1c0290cc4751f85064e03280ed032601ea90bc83b0ec1097e101859484bb097412f86c0a42b13942545213873604f2908c6950d3e0ce427480cca083425c82085392115483e8ff8592849302cc06082448487092405a8242a41b1384289520b882203cc1b6520988c613dc903c7df240b217c3fc454f8d5a152c68245498a9e1ac42a452038b661c02900c5ad0e01164e704856d1c1d163e2c980c90b1d47fe10185af09c216528fec06501e2122c03d51fb852a0a0401751f98d9647de2b186eaa3eb193435b91f387ce1c028f8c6b723df0f8438051ed8dd2176c8f5c8531047218c41151e98d6e143e32687008a03140428780cca3cf219c43251e58d92157437541b1823206c28f1c6cb0dd5478628f8521005d477e32a8657015d47761a4867ea3b7098419d82b2a3b347642aa85591a6d4766699855f1a89475e8eb8c970abe32a28ebc5550ab2326a8eac45d0905) (ReplayFast.packedGroup 6 0x20416f486f90de02ba9d1c33505dd4e7e3a88745015e133c26a84d926de3a223ddc8630f754e7602e80d903da08840a792cd0ef54e660bb8e4a8e8f1f2c3a3531f8f2a4af640c8744861b0214074830d26414aee3db87d08e4f1c9c3fe433b84c20cec17752a18f2a003c92ec8190e41487693280c9040e19c4752ce5d1cb71c1473049d388ee2686057925d00e52476943822490df20ec3a7485590aa392c0be8df690ab05d40b98dfa9013396c74681711c19201e34486708f73218c40447b790ae21522c3c751015d1406403881f10dd0f661b9838e83670f643db850124ca247437c86b50d5a1bd437b85870f72268c4d3841b03fe06dc0d9929b005208ec18c831d05de0adc16580cb067a181c2ca869713420ffc65c8cc3267615f48e949a19a1e34642be8f0c8f73247437c86b90d5a1bdc1da82ad25420adc1de831512dd161e48e86f90d721ab437b840712de1e341da82ad134114062c385010f1b101c3dc8ea48a030f642c389a30f6e39ac19286f90dee140473492b525760c5473382c904a237e417080db0f1a48741a745018dea1be43db8587134e106c2808e6b07b20cec19e8e671cf6018498f832507fe100c38289711cee4af48ff8e728b0f14043db8e6b064a0f641cf82ad1cce01841de8587067a39ec9cc8e6303de102406f89d324c6136c73753999cf639ac192931f07e2100c3828e7723fe39cc4e992bca63f39ec73586f50dee1c1473b91ff1ce61a6c8fbc6791a5925be5e383f117a9161e0308e69256a094498f92668a031edc1ec86f90dea47dc73385010b0e106c1de896ea3ef247495092bb23ee2f1c1f883bd17a947de37c86f723ed4aee37c86f7134647de95d8314934f1ee467349a3a3ee2f1a2c3c3d90f6e247437c86f505321404203841b077a0f3c2c3491d8df21bdc0448085063224724b7c201040608c47248e77074e32e42be8cc28b0f01843db8e6b064a0f644d189a712de25c465c93a10f06217c3d0834f019e038c0668e730b0e47fc98cce7b13ab1c1473b49a787fe268e3db83d90df21bdc5e389a318fe0e9c724815f00520bbc98c83148a03399c3db8e6b064a0f6437c86f727324e7c7318501178e269c4d28ce707ee31fc9d087870786213c3c882e31cd20bbc12d831d01ce028c11f4501a73e398c9cc939d00ce399c3db8e6b07b21ee41e189d5019e036c07180d5047e091c6fc8e731c320634042850093ab1ee41cf832507e227529d0c0612741275603089d5069e1e9442787872743499c14f92f31cd14e7e73380610f6e39ac19283d903de102406f8ce713a60d3c93183ff0f4a13244278787054a4dd43328e7aa7334e749cc82011cc54e7673386b90d5a39241da83a727371ee463f539983d2399c03087b71cd60c941ec86b90d5a102406f8ce713a6355c3dc9263076a16141048e76a72b03249ba49a1a5420adc18a47b787b21edc4d086b90d5a499415e83b50f720d748fbc3ff17711ee61ff83f119211cbe39787b893432f1c1ae8ce70f6e499435c86ad057a0ed475247b785a239e21ecc7b707b21ad437b89a1058e0b4473285eb1a4209bc61583c90772339c752c3f718fd268693286b90d6a1ab437b82bd058e0b441da85eb18fe34841fb8ce707923a9461547b787b21ae435a86ad0dee268493287b723ee339c1fb8c7f076a0ee415b82c518563a642f5826f1a4147de17893891d7a499472986f90dea0ef420d8c7f03fe47dc1d382b71d551ede1789389134e1be437a87b719ce0ef41e883c9079e106c63f8d2f18562af40ff837103664a6c11d933d1a3209a48fc938da4860e323dbd2650d721ab437a86f7069234b41fb8c7f076a0b1415782ad0f6d268673583d9134e0bc437c86f5272a02dc06380cb1342399417982f91cd23864176833d002e39ec05287051cee16549c68d2d0692339c11d841aa71b1bd437b85070d3526861ec8e6b272a269c17882b7059237e406d938d1cce032c7358325134a2684734834104a20b943c8878f109e21843c387a324ce4bc41fb85f1272f0d5433b866aa72b0f644d382f105d639a4179931aa72719dc336538f86e60e329c4c08727114e3612d82ec87b30ffc1ec538985da0bac01480c7249d0f661ec87b910ce21441f89389077a0f149268d74a71332441e8924d19b10f661ec83dd06f20dcc1f8938918760ee464843d987b20ffc1f893191cca0bcc73586b50dee0b442f5938d1922332c1379388a71b0ef41dc8c3b04de359a1ecc3ff07b13a961378ea4a3ef0b64209929b267a388c17b8e9887b3499404383d90df21ae435686f507e24e3413482b7058e0ed4648938907a20f3c20d8cd9155607fc1c686c503661ecc11d87d7198621748fb538da71a0ee41e48c90a71b499437c86b50dea1bdc9c68c1b19220f441e78cd915564e3c179826f05ee332c2f582d10836388c9c8c1ff25354e3e35686b7071a1ecc3eb885d23ca1534657538d8d721ad435686f7076a0ef41e282c5055e30ec6ba85eb1ada1b146b3826f0b8247b2932c20524c94e2e043810d03a206d29c4c3bd0792306a958c0e725614e1e0b8816d1c6a4a6c70a53859cd218dc73845938b2637e22c3c4c909ce138c274858724c6038c7808ef50ada39ca2c3c1a30b0e39da9bac6b50d5a4dd29c1c32106463aa29c0d2f91d520a7c1268ecb059a3a5a9bfc425001d)) (q (ReplayFast.packedGroup 6 0x1d0c9c5808f1c3d0b6e72d81ff040e49949d683f308ce4dcc16d44678d5a1bd435b808100fa020c7408e211d863b04257853d0aa216ec76285a513f90b6e1f993ad0296396c0ff820724ca07a402e82db1d0203640b8927b015e1d34233884f00024b6a93dd3ad1d02032406386ad0dea1adc19983251d9a3af433886890b763b142a88ec10b4a14f42008cfe88cf396c0ff93ad1d0205c406c928285b7396c0ff926503d202ec02e846705b64e640b88e371c6a0cac019810d015e06d43a481b910be1cf404782f527d90b6e233814b1cb607a402e82db0002053c19592ce85b7119c0a58e5b03d202ec02e82db036a03e493d446783fe01ac06c934901a2119c74142db83fe01ac16d93e5065607a402e92a885b707a402e82db08ce4fba941c05d250538de70d938b1c69119e0ce81b303fe032406380d901ba3a2c70d84af27d63a2216dc1b9033a06cc0f4805d01a2119c16d92a888cf03440f4805d011e1cfc430874b065602ba1f9d3ad0296396c0ff820703d201747478ec901b2020419583f3015e1d243a6885f109e1ddc3af93cb08120af476c43f3a75a081c76480811cb607fc74781710192031c05d93f51df212a4777802b0856133426d81b51dca3c0478781b9007211cc25786711c561a2471b82f51db1052e72d829903fe081c0f480c9018e030405d805d073e0fcc75b8e8f275a03640b88ec901020cac15b8ea3006e093c95580710e62217c3ef871527ea3be42548eef005a107421582b3001e3b942f8814b08e6119a9fac4d31ddd3a6e31b8ef887e7396c14c81ff03d2032406380bb00ba3a6c9d98e7f02e24df49f393f31d524e2417782f1005200b40da84a903723ac404183f310c21cfc0478e1f060a3aac204832524c50fce3a58779015e0fcc11053f385324f9c9be8e5b03fe39fc0b893b303d2017404093ef86564aa29f3c033006a387c9c58e389d373a6c9b9c4dd09b221149cf8ef09d374f9c01b8e9b0fbe217c39893ad1cb607fc02e93ef1d0203649b953f186663b329f7ce9b0fc6213c3a681ff03d201740358081065602bc06c934927db0af474153eb8c6e201c74953e79d361f8c427874d03fe07a402e82b727d639f4040832b01b202ba9eec40906a93a6e72d93dd27ce0adc06480bb00ba01ac74f84a91d3a1074215853d1d36118a9f5d3ad056e3a5a9f3d3ad254a020472d81ff03d20cac95582c51d214f769d68e5b033a06cc0ff81e901064f7431b8e8106660adc9558e96a7bb0e7c72d805d27ba4f9c2f892e9056e3a729f4c2b71d4d4f9e06480c701820acc33a82591d4d4f7604193ad1cb607fc0f480c9018e4f9c33a8083275a01742f892e91d0e4f7476053e79d263b349eec32b25554f4e23984649cb749941038e5d0532393c72d939f1cbd4f462d284faa73f032406386050ce90a660ff820724ca07a4063805d27a64e7c7258e5d01b20cbc9e6829927a202bc3a6884f0f0e487606380bb24ce0a7c9798e50853349949cf832f03fe392c06c93d30d721ab414c83b500ba1be437a841b1ca610244aa921ca73f07fc03593dd273e4f9606c93491d054e7e9e981ff040e49940f480bb00ba0cbc9f0939902e238d4747938b021a386c0da807d03724f8c3c58819273d4f8e06380bb24ce0a7c9798e80a7c3017496c88190f160a7c004800324f54f769e981ff040e07a406380bb00ba0cbc9f093dd1d1e05c496c88190f16499c14f92f31d914b6602e87390ec64b629f0c32f27a607fc0f480c700ba03640688e1b27160c1471a8e8102da03ec933927d029d4f7619793d303d20324063805d27ba20ec3a78789053e0a9400385f1015e19d49efc4dd10894f769e993dd27aa4f7a962d2c505494f7e0ff80c9018e1c1474993db0ce14f763be876127a6499435c86ad05320ed40ff80c9018e4f643828c8927960da43388e92a7b73a443418e92a7b30fc463b53d58efa1d840f480bb00ba05c40a7815501f215ec0da81b904454f2e0f480bb00ba05c40a7822101f24f2a9e9c3a703fe499402e86f90dea392c06c832f27a6106c9e38409243a0ffc4bf521da4ca07fc7258409040e39749e681e9018e02bc3a4885f0f420d5433b921ca7a749941038e5d279a0cbc0ff8e4b01b207a406380bb00ba4f44057874910be1cf49e98e1700664f549cc8e31021a06d40dc8090a7af39644038e60a7ab49949e98e170066081c72e93cd065e07fc72580d903d2017406393d125514a0e9418748a7a749941038e5d279a0cbc0ff8e4b01b207a402e80c727a202bc3a4885f0e624e2c718803502ee01c29e8c08100fa39449e7c3051c2d4f3626c8e54a79706e40da53c989aa02ba9e3c3a71ca54f1608081f301020f6c1d381a727524b343b7528b801e02bc9458718a7871d4416f879590321e52949ce991d7a022494953c1a78239ea180c25b06014f061ed8ecc8fb7213c3ed53bf84b60c629dec7cb0fd10c16042830505d54eee264934b1d760ce49dcc6830ce14c4698880aea76f1d2c057528d87b602bc94681a6a76b0ce434a53b381b2034473f93911c3d4ec607e80fb1cce499472753af87b63af29d6c08906754aee95d840a8603022418082eca73305b49cc4855a6c60882404c855101138de02e80d12759385601980351c6e38541868e3ca75b023c03993aba6c21d029d4c101029d4e9e1ed82dea74b) (q (ReplayFast.packedGroup 6 0x392c06c820b00fe0cbc35c86ad076a07a406480c70df21bd43c587831032217c3a887a104524f1c20d8355134e19dc8ef86711cc108a610480310406392c06c814b1c9201fc727832f03d201743c588190ea202bc3c3884f0f221d1406480c70d6a1ab41148e5104a20f6c17286631cc208c633a93bb0ce108a60a582091c9201fc1018e4b01b2031c05d82eb060a0bc41f98e16841701fc19781e90192031c05d921d0f161e0c3c3881910be213c3a887a10f8e02bc20283db1ca20bbc175802d05e212a41a78e571ca6135c26593d680631ae4356813f006208a492b83a7076a4e843c48809074e04fc0a5820b243e04041d3832f0192031c05d805d1cb60f6c11882a5053e17c4125867505de4c863828ecc846307a43c588190ec6055c2bf85830ef208c4659526989b63a1a90fc14b04163b642098779264231c23c4c0310452495c1d3813f0d721ab41da93a1065e017406d921f0f1220249348f0e90130e9c40493a0a4d301fc19792691d920f6c9d88c7ea4d307a406480c701760bbc175802d05e212a493184d71df11e2602e832f074e036c90f93a100fe052c0f480c701761e2472d870524d24f049ecc2f105d5487e06480c70cea19c42f88677243e0a929d0c32f0296032406380bb25b64e843c1885f0f421c1473d86710cee4f6473580db06a94f6606480c70ce2052c9eac6831cf1396e72d8c76a797032406386710cea1ad435693bb8d06182a9d9c3230192031c33a86710be219dc150921fa43e0d529c1c2ef1d012136431884d0d551e2602e813f03d201ac3c45257845200c409f814b0d721ab41da878d24ae4b6c4049382a76307a406480c727620a943c588190ea202bc33193751e1d4ec606480c727614e0e1d3832f03d20324063805d270620643c582a5276317c432e86751e1d4e0e02e8763275205d4783532180fe0cbc06380bb00ba0f6c0d08ec905de0bac182824b05e238ac14f80d10066023c95ed2bd0f1520261d3832f027e07a402e806b04061e2640493a90ec220ec3c493e2a5b739dc1018e62a4af0e9c9ec83f11cb715e409f86ad0d6e160c2a58c74845300c409f814b0192031c05d86b90d5a1adc7338e7f04060ed475b822907fa15b475884a91d5e1544016853d05de3aa41ed887187ee31d21fec3f727b108a60188e7f04063adc9be80c7027e1ae435683b50296399c03f81e9019202ec02e83fd1d7619c433b82291d520bbc175802d05e212a4758856d0ef20d8c75580db064a0d4a3bccc8907fe337a114c0311cfe080c75b813f0296399c35686b707b608a466f85830aa23372114c0c7006239fc19580c907fa3aec338867704063adc9be82290ef2104c75547798296399c03f81e9016a02ec02e80db06a60bc417a82f31c3e4c8474a43fd806239fc10183ed8e0a3ada1d1c05d1cb500c60f483a3006205c406c832f27c100c61d1820d027e052c105803102e203640f480c700ba399c08093a907da4e743af8e1f037206ec4278e390f8e495c96d8ea906560ea61ed84048747083409f814b041615e4018817101b207a4063805d074e399c03f810107520e8c1f68e1f07fa06e40dd8e3924ae0bc496d8ea906560f6c438830d1d2a00dc1278eb505be1e443c7884f10c21cd43af877900e605442a9822690e3052c7338ea907b60cac1788e3900fe07a402e86f90dea1bdc755841b062a0e6c610838f0f661f5c438926326961c1a96dc2f100ba0c141848eab1d2a0c9401b834f00e24b669b087a487fb0fb470f814b1cce00c40b880d903d2031c05d805d04420b6c3be83fd07b620ec75487a705d60c14178834f1d550fb60a58e6700fe00c40b880d903d2031c05d805d037a088416d877d07b620ec754874305d60bc4019808e85b7040403f81a70ede1db442788610ebe1de40a88223053314c42cd858e80630fdc0b880d9029607a402e829905b6399c03f93a90eb61d8442f883b0e621d3c1f680af00623a5472dc03700e100c606c80b50176017403880310066387c18680a51d560c249c143f38066396a1f6c0c9018e1ad4356934b1d7619d42048eab2776182a16dc17101b2052c0f4939905b639ac1f98e6506020fb473443f382e203640a581e90192031c02e824d27c24b6419888191cf61e2c96d42db83d24e6416d817101b201749d4875b10be1cc41f98e23006601c29ccc17101b20c8c9f043f380ba05c40f493a90ec220ec3c4875b10be1cc406c80c9018e0fcc9f080710662000c01b89fd25b70a8c93dc5f10ce9396e0de808e93fb3b341808ea687e705c40f480d907db0ca49f0429985321be4106814b03c60b6e02e817103d20b6c9d4875b10be1cc43b0883b0f1205c406c81e90192031c02e93e100e20c8c1948331000600dc94982a3060a17c433a8ecc85b705c406c814b03d2031c9f08323065239ac1828e6885331be4106814b03c606e40b880d9027e07a402e8e6700fe04049d4875b0ec21d7c42f883b109e1cc43a7876f034e06a414c8eb1095e12cc7578eb31d5a11dc01c8072853301fc0f486b90d5a0ed43c683ed093a02ba0a5c1e90192031c05d86b90d5a499410381ff0532396c0a582db076a4ecc75b8e7f27ce4fcc754938905de0bc4014802d036a12a40dc8eb101060fcc20493d91d564f54182883b1c3e1d0c04743f382e24f9c9d98221273a1df49d8883b1c72) (ReplayFast.packedGroup 6 0x3b2415b87271d4521160a58031275a4ad40f4805d1d263b341018f0f108a02bc3a4885f0f424fa4393c2f3069d095e01893ad064a082c0a592b503d2032405d805d04ae39ec74993c10402080c7308f0f02022114057874b0e9a2184427876d0fc606b42b68efd09523bcc20e842b0a7a118c2398ee684af01740a5803104164eb419292b503d2095c393863705c602bc3a6884f0fc61e9617180c901760174382865d0f4a080c74484a91d0e1074215846508e63a123d2c0c90176017477c84a91dde1074215921e85c749a426e82e28e6b15cc0d34257a56a06cc12b87279d02080c381c7051d91095e0f483db0e061c1412b878f10c21d2c057926905c7136c1018eee84af1bd437b82e505c6095c12783491a5a1a5c31786251a5e47b469042db8ad6343a15dc53d26b9082e204820b0062032406386710dea1be4106841b05760b6c9d6832502964ad40f4805d0dee1c9c73d8ecd27821e2466f8ce70632498c92d849d1e0a12bc77e4727829600c49d692b503d2017432d926285b70d2406480c70ce200c49d6814b05b6339c4d393c1055e4d1a16dc0c9018e19c401893ad0ca63b3417993e885771bd437c820d00620324063820b0ce2106c9d6814b057610246ac8ce91ae60b747668e690e0a06940d083ff1d920824728817127390aee01893ad0192031c1058671064a1bd437c820d0836052c0f4805d08124ad41a98ce91ae6198c9e0420b841a00c49d686f90dea1bdc393820b0d2e106c19282db05760c521f9d3091de6134c77e42db8cee052c01893ad256a07a402e82db02fa3b1c3d282f307e50b6e33b814b00624eb495a81e900ba1cd49b98e1d05b60bd43d2c4090f1225bc1a986631cf50b6e0a5820900624eb40f4805d1cd239440de840902020b6c1ff939c8e6b017401b80710e6a213c3d293dc9c3b00c49d6814b03d202d402e937304124ecc7268e651c3a4ab474b83db05b54ece15d8030a6e70aec75152578e9202ba1f9c03126e6082415b8ea28417495c1f982f50dea1bdc018939f0d3e19dc0a593ad256a07a402e8ef1041638b426984af1df54dce0b882b71c990fce018939f07e5495e37a86f700624e7c34f867702964eb495a81e900ba1be492b8319095e4dcc7608ec309a60c9493053738dea1bdc018939f0d3e1be49d69257063212bc33b814b256a07a402e832126e610247378e7109a60d4a9b9c3210dea1bdc018939f0d3e1be49d69257063212bc33b820d02964ad40f4805d083610241ed835319be339c24e8efaa4af00c406480c70cea083437c86f5083610245de83ff055e2eaa3c4c40907b62ef2393c03126e619dc0a58031275a4ad40f4805d064a4eea1f9d3ad1d95082e9d68ecb06424eea018c14b03d20324063805d041600c410083f30ce219dc92b87271cce39fc75b937d00fe0364057874910be1e843c493dd1d551e2639383f30f123ae2393c0c707e600c4100820b017601743938e8f01b24f2c76c84092766092c12882ef1d911c9e92b80c9018e0fcc33a85f1006208040a581e9017601743938e6301b24f3c9eb82ef005a092c2548e5b010639c29ebd2b51cd24f4e1288e5aa79f13647374727a4ae032406383f30cea17c43388031040207a402e807f0e4e4e0c9dc8e5b09b23a1a9dcc0db01ba3a0c3448e8aa707031c05d824b04a24e0a393c0d900fe495c06480c707e619c433b81e900ba4f2c9dc8727277702bc204925fa4be0d529dcc0c70176136476884092766092c12882ef1d811c9e0a583f3279e01fc01882010c9e032406386712776495c0f4805d0e4e4ee29e7ce6b0f1239e29ddd3db1d054ee606480c707e619c433b93cb1db61a047688ed50b4a4ec623b84faa7430f6c6845257865e032406383f30ce202ec19583251d523aac1b082ea87e70fcc90ec333065e3aea1f9c3f300620804105814b03d2031c05d805d243a3aec73d8e931e1e211403f80af0e92217c39892571d9a0bbc12d8ea7074605f478552dd86d2106a92bc14b1cf601fc0f4805d108a02bc3a588610f1e1db406480b501760f6c12882df05e249640d381ab001600042b68efd09523bcc21593151dce38bc23984af251e3c1290ec3f30416052c3828eb71cee487476483db25ba48747648251029639dc03f81e9019202ec02e80af0e961d34430884f0f1e1f8c17286371df212a4777841d085617e490fd3d31dc948760a58e7700fe07a406480c701760174177802d049612a477c84d71cb617e477751df8ada3b4a3e3c6371a1d0fce01882010416052c06380d901b6034406e8e631d1e3a4c7418e1b1d160c142578e8104533a241ed86370ada343a018c20b0062052c0f480c700ba39247278e5d00fe08a49e687c71ca2477c730833107e6396c06d80d1279e394a8efc031029639241058e5d0176032406387c71ca2393c17593cd045201fc0f4805d0cea19c42f888091cb60c8c1b08e529cb749ac15047c78062082c72e93cd1c9e08a40a58e4900fe07a406480c700ba0ca43e38e610cea19c42f882a10f1620643a880af1013036c06e8e530d1239623e3c03104161c1472e47898192031c9dc420b806208241018e4b0416102472982d11cbd082e01882091c9e08a419780c9018e017410582a10be219d473083f38bf23952114c0c70176092c12882ef1ca1082e02e80310412052c7248e4f0406)))) (q (q (ReplayFast.packedGroup 6 0x3b96777847308ee3b942558f00a8231a44786540f9d6e3c3c35a86ad1dde5036307940b8bf2349a182c3350609502617a93f8a80f11dca02865109f1501623b805d08d215ec27b484581162112a01c42b280303a4263484589be03dc42284a8a7ff0b4478853fd8ca6196498681a1172925be02e8ef312de3b9a9fdc08b0062033c06d80d101ba4e7c177801f019a137c76a83051c514fe60198092a7ef17e417153f18e0a3bf277dc2c11df5068e03f803100ba068c2b493ef0116139c15a84a91dde3b2420e842b1dca00e423993f11e0212bc71580d127e60c7c19c833f1db23adc17a825105be01d49fad3610f214fce04584e7095200848efd1df0ce14fc603f805d01ba13349f8831f03ea4dca9f8c4cd01ba19c433a86770be213e490393eca7df15a42b58ef8a7cb132c02e842527c94fb602e93e588ee11920a5c05d06760bbc75b825b065e052c75153cf81b6034471153b98062138c33886890f8e4dfc9dc80cd00d24dd29dcced30df21bdc9dc47c781120bbc00f87c6a7730214713831905ea23fa9bfced31d861be437a86f701ea03ac744841b268f389c18c928f85ea1e228efc08b0a151f1e37c86f701120bac17780cd04b61f1a114c46300e60696298816902c1068e0d181a50452477c0618808a3bf0f6c4048ec9003e006c1774ef1a622023a422c021019908a62b683db0452007c00d8021018603141778844901301fc01886f90dee0f6c764808906760cf417582b505de3adc77c824b04b60cbc75180371de23c0427188089de3017406e84cb015e1d2c430871926fe3bba285c50b019908a62b683db04523b0415a8ee8901319c406686890f8f03ac18e42b581120cf4177802d09ce12a2116c5f11cb508a61ed856d0342068c03f803100ba1364114822d09da03d4271854f1d864e7c04580d100660334048831f262108b626c856d00fe00c437b820b0116139c254802d083a10ac263822d01ce0ad4066833d1d89082e02e8ec31dea022419d833d01ba082a114c4d900fe017411484ed09c6153c740939f01b200cc98a831f064a4ee4338454f89c61ad4356808906760cf433886750d02182a114c4d90ada01fc01886f70452022c27384a9005a107421584c7011a08b415a939f067a0bba15ac07f01ba11dc947422d863e0c9406682ef01d23af2114c05d1d123b0c77a80d901120cec19e820b85de11dc758825b065e3a7c0a5c0af006e4d1a018c0c70192052c10580db01a203740188e6b1c3239cc25788071de100c610580dd01a2036c06480c70452080c15a932f045a08bc018854f1df23c3c1ed87c68a9f1c141168809018e032410580db01ba0ad41178229040239842a78cfd0a6e3c2a404c3db0063031c06480310416036c06e82b5045e08a410193ad27d1153e114820304021ab435b854a845f19c476886891dd508b610580d101ba032415a932f0452080c06d80c710123bcc95082b50452080c06380c90062082c06d80d101ba202477993ad1d820f6c10093cf0d6e15b431b8f070a9e05d455e822d045e339c68c878d0aaa0f1c69748098ce2477c77542b58452080c100820b01ba034401893ad0d5a1adc2a88809056a4fa41ed8d0f19fa4fac31b93e527ad4fae787853d1cc14fa69908ec8856b202411482030416037406880db27ca4f5c2b682b51db14f9693a870527b738ac2578f00a7af3bf4950c7051df10ad601893ad0416034406e822904064e7c1ed8201279e040440480a902964ad4212856d1e1e18dc95082b51d454f3e9ce8e17095e39629cfcec91c423b142b684af1d85202635b822904061ab410085510416037406d8031275a0324063867110124ee49cf93d70d124ebc9e78ed8a7af3c041ed93cf8a7a33f29cfc20b01b6032406386710452080c068939f23bf1a247118ed9095e477a9cfc20b00624e7c06e8f02a7733af43448ec48453082c06c80d11c36037474584af1d1208a421084b91d0908a610580d901a2386c06e8e8b095e3a2401893ad1d024ee4749863701b63a0c054814b256a08a41ed8e8f0412392c08092a1056a39f2950c05d006e093c95082e4a773082c06c80c9018e4ee433853bb9cc204041ed81aca7673bcc74383f309a206f49974e9b8e0a3a6a92cce9324b20f6c17881ad00120b7a9cece5d0ada395a752c84f0e351c0e95a8703035a04047524703a7820f6c3815373815e4d1e3a4885f0e6201d2984ce81037638ea956c47702da01ca90fc16d02a1082e01882bd04153bc601893ad02963b6e0d993851cf53a5e7138e2f0ada3a4631b84a69c3b0cac9f8496f807211cc03a484589523b0a3d2c85f0e4f1fe427c471d837a2d0212bc32b07b6002c00681ad093e0b92105c20b1db60b14018420b829600c49d692b503d2032406380bb00ba1bd437b82570cea19c49cf85f10cee1a7c276832504160804101871d015e1d3442787e30e4e3c3472f92e90a7a3bec235841d09511c9e0a58031275a4ad419281e900ba02bc3a588610eda39bc7778ec11caa0f6c08081ad24c215b417a932f1dd11c7677884d91e19082e12b8031273e082c74842e380ba1c7212bc25700624eb4192820b02964ad40f4805d0df21bd442282e3015e1c9c3a68e631d02106c42783db19ce1f8c31b87a48e4f080c1058031275a0c9412b884502964ad40f4805d015e1d2442f87a10e0a) (ReplayFast.packedGroup 6 0x1fc02e80af0e921d3442f884f0e7a1fe43f194351dbe00e40cf8eaf26de3b44a00932f05ea024aa00c47d09ed4dbe04584a90856008437b8337108a5004066419f8462022c0d184e5095210ac0188595083a16642988ead065601fc0fa805d015e1d2442f87f90e9a213c3f194351dbe00e43a588610e321cf42cd8251001e067c9b794379dda120427b543580ba118c771c47908e63b8a118cead034608c477b8ee903463ab41188ef7006213242ca83db09961274a1a83f327730cfc9dc5435899250a49fd83f2a8531be437a8eeb1da247fc743841b27df102467353b98ce2141c7754ef7806213242ca859b07b607d402e84d3099a0fcc9a88ef523fe4ee47448ef7067205f4769840900ee4d8c1134231846250e298bc05d04593bee0fa807f27dd1cd62748ef284633ab4195807f03ea0174057874d109e1f8c3a5886107b6068c018856b04621664298935108c61db403f800b0e6908c6756832b00fe07d402e80af046215ac98b874910be1fe40d184e11dea11dc77d8ed3282719e427c53d380ba001403a53b18b3613ea98bc2311d5a0cac03f81f500ba15ac7588f09a66e4f4a118cead07b6068c37a86f704623c2498b8efd09d20cfc33893b9266319d4302869ea62f3ab4195807f03ea0174057874d109e1f8c3a588610f1e1db40d1803104ae50a4065833f28261662784c2311d5a0cac03f81f500ba02bc3a588610f1e0f6c7848eb11da6094499882de9e133ab4195807f03ea0174057874d109e1f8c3a588610f1e1db43a4885f0ff20b640d1803104ae0a6496993170b320d04298846308d611e42f8866b1dfe1a0478442319d5a0cac03f81f500ba02bc3a4885f0ff20f6c0d1803104620cdca148efd09d219c49dc85950cee3bd42cd93b0a8533ab4195807f03ea0174057874d109e1f8c3a588610f1e1db43a4885f0ff2068c12b8299262d08c60d186b50d5a50a477e84e9046150a6756832b00fe07d402e80af0e9a213c3f1874b10c21e3c3b6874910be1fe40d1803104ae0a6496993170b320ce4a09c531284a118a98bc03100ba4b4c2cc853108c611ac23c85f10cea3c2a969c4e109d23c1214cc05d08ee118c14c84f69d5b07d40d1807f262e022c27284a9005a10ac7568ecb056a0bbc176833505e2504c7798ed11dbe134401c932f25a650d2a09c4db099a3b9c93a896f00724eac0494ecb81161394254842b006216540ce86f90dea3b0475f84db099a11cc7668ec5095e4fcc8ff85031c42078c19c8e81083606f475e840916a53ab601884e50b3214c404584a908561074010802d00ba3b2c19d82b505de487419a80af0e921d3442f884f0e621f8c4b78ead286e3aba756c05d08c611ac23985f91d593b2e01884e50b2a166c04584a90856107402e8ec11d7e3b2c23987df0fc6217c42787f90e9a13dc0578ec5063e4fcc70e5317834650541f99429066607d40d1807f00ba02bc3a4874d10be213c3fc87e328264eb47618ec1275a01742128ecb09c20b047628ebd0cf211dc27d829908c53b2e018805d0b3214c498b846285834eb41608ecaa82750a40d1942b282650e62b58ee8a86f02243a6884f0f0e1d2442f87a10e620ccc018805d1da250d417882ed0052092c12d829f1d3a0e7c1d383a31caa05a40af543586660d3c1a884090cf250c674391ff1dd5504e044833300fe07d402e80af0e9a213c3c387e30e92217c3988031285e3ac499b82a1054a092c0068003073e0e9c177846b00e2395c0618531282550be03f805d015e1d3442787e300621094a17943301961664298943108c550ce044874910be1cc402e82ef04b63a5401b8075286311e475a542f884a022402e80af0e9a213c3f180310bf211ac298859901960bbc1258e5aa85b0174772542b866601fc0fa805d015e1d3442787e31d863aa4760803100ba10942fc846b27ca14c476284e10b3150a60d194151dfa0fcc7668089067648740fa807f00ba02bc3a4874d10be213c39887e326023bcaa13c53126b94c062129301284b11e47855301811200c402e846300ea14c401980370b3238bc75380cb260127f63a6884f0f0e1d2442f87311d9a022419d8ebb243a00c402e89fd066a09341d182ef053e05a400f8029073e0e9c0af8e60a82b13a4a0a93ad067e508e33a86051d955056a04941b283e5052a10c3a727c1507ea0e8ee91d82132c2a78eeaa83b134c2668ec30a9e3bd2a0dc325065e3aaaa0ac4e903ea01fc02e80af0e9a213c3f18787282a506676092f5067a49ea97ac05d1d5e3b04044833d25e9505601884e90b3214c402e820b084a11ac23185f108f219d419e8ec684173b0c2a7820aa81313a49fdc6b50d5a08c619c8230a7df04049edc3a726b9068e0d1856927de0b8c9fd4ee58bf2396a171cee500fe07d41ed82e29dcb034406e93da85c73c3c1968ee51dde136c02e80af0e92217c39e94151db20b8ca0c8f01095e502471554198dea1bdc27686790d36505e32e8d2ca82b3b947878eef09b60cb402e80af0e92217c398874d109e1f8c3c3941505823c32a0acf0f065a3bbc26d803100ba1ad43568eb70c1e09442fc82a7133a1194234839f074e00142988e5d00e6504e0b48164a7f7068c2b48f0f27de3bbc26d808b00fe3b2419d8eb7066217e49fd81f528254fee2b48ec927de036c9fd83351db1504e77282e31ddd)) (q (ReplayFast.packedGroup 6 0x166ca1b429980ba11dc404400583ea117c03f805d09d2139490e80af0e921d3442f884f0ff21f8c0028eaf1d62109414c400580fe07d402e80af0e9621843f8874910be1cf427280cb017e067c9d084770e6a3ba425284a10c6e001425353a180fe07d402e80af0e9621843f8874910be1cc435684e90d6a183c27280c5033e4e8477493d309414e8603f81f500ba02bc3a6884f0fc61d2c430876d0e92217c398819f00624e841ed81ad1a1a03e40058001020217e42318073034a39829d0c07f03ea017405793f713f91c0e2678eee88bf1c0c22f93fb0e8d0d9619a8364a6130174057874910be1cc403a80031cb50d9604482eb06ca0332381c45f00ba067c38187469d6b3adc69ac7051d751d1e77787051de51c0e0fa84c9019602fc03f84e71dd23abc19780af0e921d2c42f88610e7a1db43c787f10942001412b84a79d820c141758e2505e2024a22fc74727f6487423b84cd033e01fc0ce803100ba07d4057874b0e9a2184427876d0fc62024298845f01e6129c04584a9004200ac06683350e06063c0b044a78e9a213c3f1874b10c21fc4266819f00fe129c9f68d3509424cda70acea9060a387a69ac4cd033e129c3a588610fe201fc2508efc894f10949eb445f80ba133423b93fb0e9a213c3f188090e9621843f8876d0e92217c3fc873103ea1ab435a860f1a6a117c04584a9083a13e432c93ec88bf13b437a85bb08ee13340cf807f08be4fb499b85f9094e3adc73f865127a134d627686f50b76067c7878e9313fa16949d0445f833e01fc02e80050016109422f807303523a2410a8dc09013118c234841d084a50c499b8efc8fd321843f884a08e8f11dc266834300fe00c402e81f50e8e487405787490e961d3442f8861109e1cc43fc876d0fc620242988d351c2a1fa40b4818700e6001401a93ed1c8e17e471c47e98fd2166c27b4e15818a067c0ce803100ba1be4984816102d2062c03981e1006e385269ac07f03ea0174057874b10c21db406580bf033e067438193eb02960bbc29e824b285a393a404c74d109e1f8c3a588610eda1d2442f87f90e6207d405c8477099a067c03f803100ba118c2348005001601cc0d681a902d20f6c0dc84f713fa166c10a85f9048239fa3a3c1f5099a01fc02e8747101202bc1978eb70a6a3ad2404c7471a6a139c0fa80cb018a11dc26684ed033e00c402e806b0e921d2c3a6885f10c2213c39887f90eda1f8ca1d93ed0be219b433b868309f6166c3f4816900e612640008cef0afe20223f4c0b90826091a3a3c4e703ea032c05f8477099a01fc02e943f015e0cac197820b1d52109418282eb08c6387c17887e90e8e4fe2a1fc05d0e961d34430884f0eda1f8ca1d84629a6b139c0fa84cd09da01fc02e86f71a6a02bc195832f1d520c142614d3589ce032c0628477099a13b40cf803100ba01ac3a5874d10c2213c3b687e32876118c9f685310be219b4341943d2612059c0b08499077e33bc1f88d34a87b3c3429e8e5ea61307d406580bf00fe00a407c810b05de06b40d483db261150ee0fa819f00fe002c21281ad07b6082aa1cc0af258e054218fc6b50d5a0c7c33886750c161a0475983231da9481e19f9206a86b1f7c3f3885f10321fe43c584fb054219dc2f8866aa40f133433886750cee17c4903542f89b600c42cc853100ba50bc20e842528624cdc9a88468a863022c254542f89b600c42cc853100ba118c23584790bf23ad2903c469240e13ea9d8c7f909ed4c163a6884f0fc61d2442f87f908ee017421293e508c617e42988eab0b1e19e49d84d29a61a34a2756cead00fe0174a178ed30cf24982756c32706623aaa3fdc05d00d63af475485f92609068e019842501221d0439f884f10c21f8c3fd8298833f068c0cf80d901ba3ab4a18540d874e500631b8c7ea4eb13847754ead8346067c06c80d101ba503404280db27fa4ee41ed80cf006201ac35a86ad1d5a50a49fd940124ea183c2578eb3096617e4771849319e950a6034833701993ab60d184e51d59503671491ff1c35500635a86ad27f6183c11891ff1d123a4c73f8637281508c677a8f050c6e08c29fece8323fe3b529dcd20923fe3a041828e1aa41338a41828ec49dcf3b341828e2e9d5b067c06e81a309c215ac77a42318d6a1ab4a068eb2833f068c0188ead07b608c42728595033e3b9c904936f26624ee4a1486631de54cc637a86f709da13447798ee1867e3b82904c08b03461394254842b1dbe00c42ca841d05b2067437c86f724124fec7689331265e3bac04682f523fe0c6474381e3037a2c22998c03900ba11f403a87d98e6621843ec8436a413067437c86b50d5a3bcc30784d1265e3bac04691ff0a0e4ecc0f193fd169d3b9e0cf81a3006208c42728ead07b60cac37a86f709b61334773871d067e4dbc9f98ee1a66219c238ec08b09ca12a4215841d00560084018859507b60b6437c86f50dee4fec77084af23fe141c281831908361c747718cf9177e0d2466d471d8df206740f18ecf1c463a0c239871c9dc30cac03f803100ba3acc7708251007211cc03a873110be1c543c1800f24ce03f4080839f1c8639640c5815e9dcf022c0d184e5095210ac018859500fe067437c8ee7241249d4782847323fe140c74981e30e39067e0d18031046213942ca859b0b3214c404584a908561074756832b03ea) (q (ReplayFast.packedGroup 6 0x41c76a854f02973af40d284791dad041e00286f50dee13b408384c9099a4cc40a5869f0296134426684cb1de61c0c264819f1dd2022c25482b51d9610ac1ed8edf08fa510a3f4c3db074e31da0a5c4cd09a23bcc2648671067a3b04335819f0d6a1ab430583db1a2213c43108cee82130fc41aa410782121fa49d684ed000a1bd437b81070d36052c0cf8ef31d8219e41ed8d108fd3042427680050dea1bdc083869b0296067c3f44e9d80fe0174057874d109e1e1c931882d87ee0a7a3f4c6b50d5a3bcc3079300821300140a58ed0820f052c2768005033e01fc02e87e9020e4eb4404832509ce07d47748e9d1d81041e0fa814b0fd2193c0cf807f00ba0c94057874b10c21db492c83db1a1e06b40048109020e49ec68685c90d9a17f4426882ca4b301fc02e814b0fd20c94057874d109e1e1c92c9418a4f74c5c7575259833e01fc02e80bf019607d4757832f015e1d243a6885f109e1e843c392590be219b433b926106aa0bc41fe82eb073e499c76052599d5e017497892f48fd3001476842998ca637420a5c1f50fd20a649d68e1d00fe0174057874b10c21db43a4885f0ff21cc40cf800509da1bd437b869b2526052c23b803124b23b3433c84fb0e0a166c2ca8ec8853300143f4814b033e01fc02e921d053207d405742998d5a1ad4307921d09da1bd437b869b08ee00c43a4874d10be213c39887e30f0e0a6429885991dc24c049f5806724f54c0633c84eaa4f714c4018805d1d764fac03a8077000605a414f839f02c93b8676e87051db11fa600284ed029620240fa87e890131bd437b8ee08fd311dc03f805d0fd20cac05787490e96217c43087310eda49620d2c07f00ba001419580af0e9a213c3f1874b10c21db43a4885f0e620b640cf8031275e262c0d680f900160004080846300e6069472947e9800a506c3f4814b08ee01fc02e80af1a6a0ad419e927b101134d603f805d015e1d3442787870e9621843b6874910be1e84398819f1d524c2403a85f10002000c33581ad053e19dc1f583548fd3001475e82b5067a5054a1f8ed8829707d40cf800502964eb43f48e1d08ee01fc02e80af0e921d2c3a6885f10c2213c398876d0fc634d492cc3db033e01fc02e9258a5274ebc76e8d0f1d5b194c6884d3589da1bd437b869b1d7a3b3433c8dd50e0a197476493e509ca3b0a3f4c1f50fd11fee76c853d1ca51fa627380cb08ee01fc02e943709ce052c9d68005033e01fc02e8ebd1d860c9421287e8829707d40a544eb9baa19746e9414b800a052c90e84eb05b201fc02e80af0d5a1ad430784ed0dea1bdc34d84771a6a1fec75b8ebb09ca0f6c98293371a5134d616c921d1a6a1fee03f805d015e1d2c430876d0e92217c398819f033a4c2403a85f900024f040d644eb8dee1be400280cb017e0674276847702961fec17582ef04b60c74178807f00ba02bc3a4874d10be213c39887f90fc64a4ca2084eb1d5a4c0477e544188ee12cc27c867912dd1fee35686b50c1e1bd437b869b0ff63b32949ceab25263b74126942c829707d40a553938be24e4a0a5c4e9019602fc23b819f00fe510475b832f02964c2476485f107b619b478694438c6233baa20c4e7019650fe23b800500fe0174a0d80af0e922024a1f885f0be21fe433686770afe13eaa1bc32b015e1d24404885f0be21fe4336867709f14dbe9b78ef4a857132426684cb26de3ba2a12c7051ddd4fde77993d789c63baa9e9c4e909c63c029e8d2751d851fa605787e90e954ece2de85949d2315342cc42e3833e01fc7878ec905c63a4477c520788ee00c402e85990b2a14c42cd9206a5e7021404584c29d23109474852c59a1215fc67e5275884a128292cc1ad000201d274ec0af0e9621843b6878f0fe23bfa002c2bd000920263a6884f0fc61d2c430876d28764fb2403d2c5015d0d961949266861b0ce44034005800a0c34264836527f620244fec4c9006216540cf819d0df20fcc77584af095647fc28181e31dbe4ecc776847f16cd202626480310b2a067c0ce84db07e63c1442284ab0a060cd477193c119dd0d961b293df1e1e136c3a3436589924fea186c365000a27f40fa807f00ba00c49fd921d015e1d3442787e3101250bc3a4885f0eee1cc42ca859b1dd647fc7438eed02fa088c1d181b9037a3a741868e24901300c42cc853100ba3bcca12880893fb067c35a86ad017e032c27084e909ca4b4c93a8eb31dea183c2fc8dd11a1a18dc1f88653285635546e984a786c60baa1b2c4a727f63ad40fa807f00ba129c9fd921d015e4874002819f00621ad4356860f0e8e27f42fc8a171ba234341ed87050ca63b241b28dd293fb1d2c430878f0eda07d40cf807f1e0a27f407b83db04a206ac0d682df24b203f41788e4703864ac471744a7800a129c90e92f30e8d4e8678087051e094bce35a86ad0c1e3ad40fa807f00ba02bc3a6884f0f0e032c05f819f274217e468683db07fe1c1476492f3054d4e860fa807f00ba02bc3a588610fe21e3c3b6819f1e1e3c144fe84df27e23bfe12b84a0894f032c0fa800500fe017427384e31dea3acc7758425065e02bc3a6884f0fc6129423284791dfd12962f8866d0d063c0a22fc8610fe1001600284c9099a13449fd8ef2800b117c00293fb243a00c42cc853127f601fc0fa805d015e1d3442787e305321d2442f87f90b2a) (ReplayFast.packedGroup 6 0x4f3c04283db1316033419f8eab01520ff463b93c7079e2ad40af810b1dae05ec71e40a9806202b4271830d000a037406d814b07b6067c06793cf010a262c066833f1d56036474180a7015201fc02e86b90d5a0e7c1da9267077a063c4fe878a815b001406e80d101b6067c76a920907b60af419c86b50d5a129468682d10c1500160848005033e1be437a820b015a4f7c18f835507b6343c3318f0f23fe106c74981078812337a056c20b02121c0c0568069067e13243388031033e0f6c4c7850a815b1c74381822f041600140cf86f90dea0f6c05691ff0836337c2048e86815b041c0cf820b07b6262c381822f021200c475b80ad18ee0ff41d38e5d079e2ad40af810b1e0e05ec72240ad87b6067c75b80ab015a01fc018805d073e499c1de83c30f16337c40c84090ee63a3c0d580f5037208fa083c19f000a041c105822f0e061c741ed858105b21be437b932f095e0bd418c8bc08b03082c1ed819f02121604684858919fa13549be857913160b6400280310df21bd49bf8d3518ee0ff41d3841b047608f41e493cd168a2ad4612815f0242042c7204d35833e02ac056807f0062017435c86ad0dea0e7c1da926702b20ef43c585b913fb206411f8773037206aa38ec703045e082c08484d909a6041c002819f07b627f438e8ef693fb0b6437c86f71df212bc18c8e2b12df0bd45e047038416041c775800502121324404810709a6136477a871d1e0108be08484c9020e00140188ed50e060cfc11793f309a63b4a381c00504161c0c76843fd87fa1de2381c109020e001426984d91da61c7476c420b8212041c002819f04164f7c18f8355075e136c4fe8eee8a9f10243bc43af8df21bd478791ff08363a4c785840902fa1de41e18ac686ab04249ef81071e0a3c0426d89fc863f4b7c76e420b8212069476084d9283a3b2c76441a5856a507a0a5ced51d7a0cf43e341098296041c002819f00fe01740fa8325015e1d2c430876d0f1e06941058109064a07d403f83db1a1e263c0d681ab06aa002407e81b905be0bc417a82f3265e0c7c171c6371dd1042610581a5020e07d403f805d0296001408493ad064a02bc3a6884f0fc61d2c43087f10f1e1db40cf803107b6343c4c781ad0356002c00480fd03720b7c17882f505e60d541d7831f0e0a1974171846b0a62166218fce471c5e3a9c02a831e875f067c1ed898f00fe02e427084df05c63a5c38280a51c8e015475343559a1e1bd437b869b1d5a3c12105c109275a3b041058109275a041c76281a51d9a07d403f805d0296001419280af0e9621843f8819f00621be437a835507fa1de420d91ff0e0a0b8a1aad3ad00fe0e7c1d793e91ca216640809426841704249d681071d8a07d403f805d02960c94057874b10c21fc40cf84df27a1069608381f500fe01740a58109064a02bc3a588610f1e1db40d2833f00d2041c002819f00fe00c41ed898f035a06ac00480fd03720b7c17882f505e6082c2718675019a18140758e2c8417390c7148ea11012015405c80a4834b0cfc9d68ec509c6508a084c1f5029601fc02e81a5243a02bc3a4874b0e9a217c430884f0e621e843b6878f0f0e082c1aa819f020e48740fa807f07b6343c0d6800905be0bd4997810907db4d7c75d410983ea01fc0cf83db035a000407c898b0062017493392f100e20e7c084816902be4eea1aac20b1d5e082c0fa807f00ba069490e80af0e92217c3d0814b033e0d5414c8ef30213197432c81091a1d0d561058ec085330224057874910be1e844038e5b073e092c1fe82ed05e20d3a105c10703ea01fc02e81a5243a02bc3a588610f1e1db43a4885f0e62052c002819f0532082c1ed86ad0d6a183c0cf807f1a1e263c0d681ab1a1a002407e81b90cba0b7c723896f05e20bd402b8e2f063f03ac052420b834a07d403f805d243a02bc3a6884f0fc6082c75d8ea9063e50bc1f6431f819650ca105c19f034a1ab435a860f03ea01fc02e921d015e1d3442787870e92217c3d0814b063e0224105867724c20d5417883fd05da0e7c125829e84171ab435a860f033e082c0cf8005020e0a6403f805d015e1d2c43087f10e92217c398896f095649d477e431f9d9a4c942fc83ff1a190a6635686b50c1e1bd437b8eb30d363c14105c5f90532374a0d2c1f5034a082c195831f00fe0174057874b10c21e3c3b6810727ae052c0cf83db131e06b40d5800903720b7c17882f505e61c0c02e80af0e9a213c3c3874910be1e84933931707ee4e5a18fc10703ea01fc02e820b065602bc3a6884f0f0e1d2442f87a1034a4f5c0a5819f1d6609449339317073e0c7a105c10703ea06949eb814b00fe017419280af0e9a213c3c39418834b0694105832b0296067c03f805d015e1d2c430876d0f1e153c1ed898f035a06ac00481b905be0bc417a82f30e07387c9918e948a9f1d3442787870e92217c3d084e300ba499c978839f0be20c7e335867707fa0d52105c32b0296041c759825103ea3a741798ea105963c0a0d2c14b020e00140cf807f00ba0694271854f063e07d40578d350e9611cc4308ebf0eda1fc4255943b0942082a0d2c14b020e3acc762832f01120cf417782eb03ea092c1788e9c82970014768800503ea01fc02e81a51dba0ccc057874d109e1f8c0838703275a052a381cedd1daa3b84270942e834b0014768800503ea))))) (q (q (q (ReplayFast.packedGroup 6 0x3882422c005019e021c01881b7021a03e4932805d1d9a3c3c3d2808127be1d8441d874f108a02ba3f3c20b243a052c002803100ba27f42cc85311a1a022c254802d005610749278e7b1cce4cac26d846b0fce20643c593a3000a01749788e689a1b052c01889fd0b3214c4105921d0d5a1adc68692650a9934361f9800500ba39ec7338e710e6a17e4212830108d639943f3824d10321e2c15049fd8416052c002803113fa022c254802b249e4c624fec20b243a052c00281b300620fcc1b584eb066a4fa40408e9b1343021c01881b701f2499400280cf1cc24fac75d83a726ba211606c80d113a913ae37c84ea8e6b001476d414b857a052a15dc005036600c47398e7b108a4e120a5c00502960b8c06580bf036600c415d93f71cde06dc01482ef1d8218dc77488451dd50b8e06580bf000a06cc01884e125a613947398ef5036e18dc01482ef1d890aee105814b019600c415d884527410aee00280cf0416487406580bf036600c415d9265036e00a407c810d05de262c06c80d127d2275431b8e892536389a15dc4c9019602fc00281b31cf6399c738938501060c141778e1904960344a16414b857a001415d814b019e082c90e89a08297032c05f800503661cd427282e30295268606e84c9019602fc018805d0b0249940db802901f204341778ec11d5e395471f8081074e05b4961498b899200140d9805d033e0204057874d109e1d7c3d286371d62395c27b8e408f4b01747308e4709ee3aea0cfc4c9019602fc02e806b033e3aa47288083074e02bc963936a8b03001473740a988ee037426480cb017e0174054819f1cae3904040803502da268215dc20b0b020af404ac0cb017e00c40db802905de043407c9265000a06cc04a84e505761c9e0fc8e611cae0fb631b8e508577387406e84c9000a06cc02e82bb0e2e0204057874d109e1d7c1f6805d0bf2398472384f7874e4da215dc0dd0992032c05f805d01523bf4758819f1cae1c9c7204095a4ca1ab435a860f019602fc01881b700520bbc70e810d01f24a140dc847701ba132400281b300ba1adc06785510f4a0aec9f48081015e1d2442f873d0ff213e427b859b0b4a4b1416e8095131619444eace93253638ba4c5c57f1b451e9600280cf1c3a01747878ec91d6e39747228727810209441d3816d25810aee70e847701ba00140d9805d05761c5c04080af0e921d3442f884f0ff21f8c27b94070af639849ed8eba8e2f3b342fc8ea88577387406e805d2642020415d4581800a06cc73d8581275a1c5a2c0c0051cf60ccc23b80dd099206cc73385f90b021c5e9c284e513a91606002805d060a1c5c70c436b800a4c6215dc0af0e921d3442f884f0ff21f8ca02420b841608bc1b583390ce20aec9fd436b8dee4bca15dc03106d650a2105c20b045e1c7400280310d5a1adc05f84c909ce13a40678581057639cc9e98ef524ca06dc0418e590aa203e429e8cfd08021c9a2c0c00509d2033c26480bf045e1c7419c805d0296020419580af0e92217c39885808e4f0ffc9ae42bb857a0aea160c53d243d0aee00284e9019e139c26480bf045e1c7419c803105823ac40cf8e711df20cbc04082ba8583001427480cf099202fc19c8031058249940db802905de1c9c3a3c32b065e3aa2393c425010611dc117871d0672017405480af0be21d34336884f0d061f8ca1e84628583001427480cf099208bc38e83391cce0cbc05485f127aa19b2105c22f0e3a0ce400280310df20b041058e7309d7021c94281b7003a043427580cc841708bc38e82c1000a00c437c820b0e4e39bc0439285036e50a408684ea8e4f08bc38e82c127f5082e19c822f0e3a0b04338867704160cac040800500ba133423b93fb240e033c05787a50e911c76002803101b2034406e8e8b1c524a6c73942c1800a13a406784e7099202fc105832b010208bc19c803100ba02bc3a4874d10be213c398875f0b020b0473993d324ca06dc72c80f9021a1c0e29e921f1c851606002803100ba39bc93281b71caa043471f850b806a12960b6807085830014018805d015a39c477c9265036e395c07c810d0a7a487c72042bba4ca06dc72b80f9074e0aea105c22f0672001401886f90582082c9d68ec51cd250ac0439285036e0434252942909d703a407981e6894b001473492651ca2021c01881b7021a38ec0b680350366017427384e9033e3b240a5849f08ee14f4039835588c60c369488730845f138c186420ba7f60b0419c8005017e139c274820b0296067c067832f045d0b0606880dd241108be04184c90672001402e80af0e9a213c3f180ad1ce64f4c252926525d239620a5c005006239bc0a58ec0841700140188e6702963aa20cfc005006239c4761814ba5ce06da067c1f903fa39749328e76815b020c23b805d015202bc2f887490cda217c33b87268153017404192b927c9001600280dd01b6036405480cf057a02b2084c8490fae1f5420540ad833e02b41ed80a91a1e1ad4356860f1a1a19749ff40ad800a036c06e80a901b202b4067d3fd1dc102b6160800501a2385406c80dd277202a47738031033e001406d80d101ba02a405686b50d5a183c3a385f91ba2194c382941109d502b635a86ad1daa3c1490483db0e0a343c78086370cba3bd468684e526de183a054c00501ba036c067819f006202b4271830d0296) (ReplayFast.packedGroup 6 0x49947368e6f1dc600e41aa8074800f052ca0d80730116001401880071da239bc75780db24ca06dc08684f8800f052c039941b00ee022c0188007036e00ac254809509be13949d04007a83601dc002805d1cf639ac733932b09b6036c0549431085639b423993090e46001c15040a989ca0daa03bc0050062017427382b5286200ac215924f1cda39ac7378e67256a39a401c847301b601d4398885f0e921e0c05792f1099a17c4739866b0d0239e2039c005036601dc05493ad0e6a4994393807701524eb439a8087006206dc086814b02a6499400281b31c3a01cc02e819f1de6395c7208ec3006a05b404092830cc602ba0cfc07701524eb439a8087006206dc086814b02a6499400281b3015a387402e806b0df21bd404183ed033e02bc26a84d7093a132c7238f0f1e0a05b48ff841b1d26066c2048ac6833f00140d993ad07da01743a4885f0e62067c31b850b1c75067e3a4885f0e6201742858e46815301cc00280310dee160493280a903f207bc0678e4b23fe4a6c26140a9829601dc039921d0b02021c01881b7021a054c932860500ee48740a580730b0200140d980a9033e0c7c26a84d7093a132c1d78f04833f4e240418087006206dc08680f902a6499402e80af0e921d3442f884f0e621d7c3d2819f03464f9c72784a51c71068e041805d015e1d3442787870e92217c3d0873d05e200140d983510ca2396c1528003049a0e9c0498e4d0612385a0cfc05d1ca638f427b8eaa8153021c01881b7021a03e493287611a1901ce03b814b000a06cc05493ad0e6a49940a980ad0e4e1cd40438031036e04349328e1d07e60174105819f1d86395c7208081006a05b4057874910be1cc49a88072833f00c493286ad0d6e3a4470e805d010602bc3a4885f0eee1cc400281b324ca0fb40438031036e043494281b909c20b8c0cf81a30c6e4e1c4ea84090441082e39a8087006206dc08680f924ca0fcc00281b300ba082c04180af0e9a213c3af83ed058218dc9f5921f1c8d0b0602e8e3b05823b221f6c3ed1cc1082e02e8ec31cae390477c808102da14f4a1c40ad9da63af431b8edc815301dc0a58005243a02a493280ad019e0aec04a82e2815b052c03b921d0152021c01881b7021a03e401486ad24ca054c35b84031d2201dc90e814b0152021c9328153006206dc01480f9021a100c1f9805d0ff602bc3a6884f0ebe082c03b814b243a02a493287fb010e00c40db80f902a60fcc056871d27120bc43f347fb8d6e1ab42a886b50c1e020c77e8e571df24cdc29e8a028fcf1ab435a860f00ba268493192610bf24c341f588068e3b3b4c9e38e530ff6020c9ae40ad8152021c9328153006206dc01480f9021a100c1f9805d015a4fa442280811e11100e06582ef131502a635686b50c1e0fcc00286f50dee39ec7388e670bf202a40f780cf1cc647fc34d84031a5102a62fc8083000a39ac06d805d1cb6093498d40778296001401880a900ee1f9c0348809067e39bc0439285036e0334086871c93fb18c434f47e7829602a403b8581010e49940188153036e0434a0d8eaf057613e672a84f91c7d1c7637c87e680ef02a40a580310df201dc0439285036e0074086871d10120cfc06687e781ea03ac0f3471d815201dc93282bb0296054c0438031036e0434a0d9375067a02b4302ceb11cae390427cc3a702da4f8215dc00500621ab435b8e91019d054e01880d901b64b949e740ad884a134c041941b010e00c40db810d01f2499402e80af0e921d2c3a6885f10c2213c39887190ebe1e1c05681530417393c71c935b243d054e0438031036e043407c926500ba094400780351c620e9c93340ad810e00c40db810d24ca38ec728820b1d5101de05480051ce201dc19f86750c0a39e203bc42509a6052c0028e6b064a036c7339375067a39a412880ad1cea00c42ca859b0b3214c4002805d08f2118c3ef943510be39cc39891ff00ee05f473140ad800a399c9ba833d1cd209442698083064a036c02e80cf015e396c3a48e790be2217c33587f90cee1a04739847709f102a60a580050062017405f80cb0992138c274871d019e054c93281b70052043417784eb01523ba472a8e3f010600d40b692a88153052c06580bf0062054c0db802905de13ac0869265000a13a406784e3015a0aec2f88605015113ae19583251d7902a60548f0285771bd437b866d058a1a7a0cfc71d00ba38ec7288ec5006a4ab2056c0cb017e00c40a58153036e00a4177810d01f2499400284e9019e138c38e84c900ba506c0cf8081015e1d2442f8731057602b47588e570416390215dc71d1d663964721820b82da4ce2056c4c90296506c00284e9019e138c38e80cb0159054e00284e9019e138c38e84c9019639ac7388e731cde0c94056414b841600c437b814b02a64eb419b84eb05761cd4276808b0952500ca1441538296001401887e702a6022c2548e6f005606da0a9c7e7041648740a58005036600c402e8581010e499494281b709d606e407c810d066a27f42cc85311a1a34d431b8eb11cae39041d3803502da054c3adc75b10be1d540924d35a4ca3b0c72881f90ec1343602e8e611d9a3aec0fc83a724e61e924fec335284a21123b0c087006206dc08680f924ca00140d9805d0106135c31b8ea91c7639440b683a7029e1d8441d874f015e03640688e812536)) (q (ReplayFast.packedGroup 6 0x13e41f9804b1c360bd406a8bc705be12749b2404b8c0a0f6c1f986f903c61bdc20480df0f12339c59f82f5267a12749bc804b1df6131470b818923f918160028dfb251e37ca27cc3db000a380c7418e23037a2c2417b82c91d3113de0fa807f1d7a388474081bd01aa1024275c22516be2d5c3be849d10dd12a63a780ae811b018437a86f900ee106ca0d81f500fe041c0f4808d07b64b841b5856d1d1e102406f8ce7093a02bc3a588610eda1e3c03982f305923a8a1b5c6f50df2106c66f8409267d023604686f50df2106c276941b03ea01fc75e8e811d924e7c06f854f09aa02bc1cf874d109e1e1c9c041e98df21bdc18c81e303d20f6c1b583f30ada3a3c9478e2a87e7337c5e0840905ea386a1b5ce831c463b640de856d168907a675e8e211d023b240de84090ada2d5a083c0051c02380c6fd859307b6041a07bc0770df21bdc0f483f301ee12a4274859506d6123627b848c89533aa41ed84eb1d6d03de1f98ea907b601dc75586f90dea106c73f840919be15b407b8eb687e701dc0f483f3095213a42ca836b09f212322c0c4cb26b1123602380ed00ca1ad435686f50dee4c3c11a84bf00f6123434f850b8c1619aa27cc6f90dee13de164831489530184a0d81f506d64d0c1ed825109d63c0426584a889d71ab437a86b70ada151c2da92c4895303b403f8ed901c602bc3a588610eda1e3c16f82f1261e4ac40dc8e45094f03f40d344a58df21bdc18c8e231c5615b45e082c926790fce03b81e928361be437a841b06d603dc0d5c0e500c207d403f83ed07b60944201874b10c21db43c782df05e24c3c1f981b90356069c080939c8807100c76a8e8b1e02037c9e44403899602bc07180e11d050fce07280650df21ab435b930f03c2042c0c4929e87db1bd42dd8ebd1d023b2476283af881215b42d28d5083d3506c0fa807f000a37fc7058e011c06018407184cb07b60944057874b10c21db43c782df05e20bd41798df31bfa021402881e92562039c6fa80a501fa06e40d341e987b61bd40a580f789d24eca03bc0770176031c0f480f71ce2399c0418061065e4f2c76d8e7b06020c1417584d71cca3864178803d019e034c38292da86ab099c01742bb807a08a60699314834701849e241538ada1c140d1414b8dea16ec00285931c1e382c6fd85a51a1103de356807701924fec35a860f018e02ec35c80f71d623bf499b835501924fec77e8209254103de03b80c927f6487435686b50c1e0fcc97c807f03d2031c05d86f90d720fb41da80f704064ffc0a582d906020c1417582ef03c60bc4125815304523abc7278e7f1c2a3a542128101037a00f4069800f075e023a114c3a71caa392c70b85f901a6396a0a9c00502a637fc1698eb882a708a40a982d326a508a663e8cb703422cda0a9c0051c0e37cc6fd85f9037a2cda0a5c6ad0d6a183c114814b05a60aec75c40f78d721ab41f683b500ee03249fd80c70176054c23393e905a603dc17543ed80ee03249fd820909490d561da8e57074e31f466883db07e2194c7618c8f094e334a15dc3a705760f6c728414b82960f6ca004229800a38041ed822881ef03dc1aa83ec81ef1ab435a860f1d721adc35685510ad632dc653935327d63bca03bc07701120cd4177801f060a1bdc20184c301ee13840664403880612961678467800a384c20ec7051c1d100e03b83050dee08bc26143ed86ba0ff21d7cea50e810dae37b84c2819f4c44049407780ee033c0fa8eda819f07d4a0480ce86ab15b49ce83a71d6d0b8e35686b71d210b0659483f7167d0aee1d38e551cc20fb4a054229800a37fc6fb940d1c25054e0a9809482971ad43568ec10c1e1c5c2b58cb6812b1ae435683b5000a37fc6fb85930fd101de04a807702963b6a0d1cf0f0dea068a105c35b0199054e1ed81530c6e1c14a0741539e1e0b4c0a941a38b76068c782414b859e052a0d1c3db0e0a34242d28e9282a71c14788414b800a1ad43568dff1c12384c1ed86370c1e502c7034077a7f6001403b84e9000a054c0a582cf1c1d054e00282cf1c11052e97c84c9012a1d1c95a815310c21d2c3f080af059e052a0cfc60b0cd9052e2b692f909d2132411780050dea382c70383db084a052c2da8d08829715fc0a54153899202a20a5c4f508c502a63f8878f0eda15b477f40a7800a37ec0708e0a812b00141678e0080ef0b3c6fc407385be002412881ad1d6215b475b403189d22022003c83b0eb100160a5800500620174039800700d24eb42758077012a029c05581ef019e13942cc859528620aec298841d085649947358e6f1cf6398c77185af08c639cc3ef9205034502560458005006202547798e6f036e00ac25484e528490256045803100ba025405481b702a600ac07c810d0952132426f84e51dc2067c10580af010201f47288ec91c424a6c233420b80ba1d243a6885f109e1fe43af81a31cb21c0c78041a388ee504a0cfc05d1d9a39847238f05010200d40b689d281530014018805d1cd6392495a8e7b01b6136c057874d109e1f8c0549431083a10ac736847308c614c429e85991ced0256002803100ba499473592b51cf6036c26d80af0e921d3442f884f0e621f8c0549431005610742158e6d007211cc114407780d2139c19f91df1011001e03980050062017400380a70156033c272859928620aec298841d0856) (q (ReplayFast.packedGroup 6 0x1dc025815308ce4cfc75a80e5008e019437a86f908361ae43568409034a15ac2a78d57076a194c32e81911ab23554964807a834b037c030941b03ea01fc78793df0ada02bc2a7874d073e213c3c382c9053e093475341538dea1be420d81e302a63a4c3828e8e82a710240a987051c5606f42b58b5682a73c3c717856d037a2d5a056c6f5283607d403f8eab1d060c7c76e87051db202b40a985950b7a069476885f925de4bec0cf41a58112092c12682ed06123a620cfc0610541054e0308e830112032c27082ef1daa3b4412580e11dc902b603081f500fe388c06980af0e9a213c3f180a901964bb2054c0890df21bdc94a82ea80e71bd437c80770836012ca0d81f500fe1ad435686f7068202b4039808d00ca02a404280e5019a138434d92f90c1e067c1ed81530b021d2c430876d0f1e0694004856b0359069616f82e505e618dc1648ea6833f3b347408ec50812062633c92ca815301dc02586f50df2106c05681e301520f6c37b83190ad60fca0a9c2311dd502a6a0d8ea91d0238840308409037a13dc2b88b56811b00147098e011bf618dc1ed93ee80e701dc02586f50df2106c0568073020e0f6c0a9808d0151054e0f48107283606ac0a98eb6815b02b49d782da80970624025833d2729062637b86f900ee012c044833d05d60bbc12d831d0312039c00f82d9283607d403f81a5019a138c27492f9033e085c16a833d01120bac17880051bfe164c95982992726498210bc00505aa380a0cfc4e30d6a1ab437a86f70d3e067a0c4c04b067a022417582f105b201dca0d81f500fe06247588ed31d12018420480df034a498a0c4c07700960cf49ca86f70df2022419e82eb05de096c18e824b003e0bc416c941b03ea01fc00281a5031213a406680e5042e380a0c4c6f50df2106ca0d81f500fe062410b80e5019a138c2dd92f9044a3acc73f83af1d6d089603f81f52836100c3a6884f0f0e1bd437b82a10be219b416a869e842f00146ff8dfb269201840c7c40924c5062600286f51c063a0c76c80e50ada033427185bb1daa16940b2cd5107e23422025c04b0192031c9ba40a99d6e15b41b540738dea1be403b841b1d5202341f6404b80ee506c0fa807f000a1be437b804b1c123ac4761806104a20f6c0c4818f00e613a42ca91ff091901ce0028e09008e0f6c75880611da6506c0fa807f1df201cc430874b0f8a085c77a80a90332138c076806500f6059412340a9800a382403281f50d5a1adc20383a903320e7c1d380a91cad085e07184cf015d01ce0028e0901da01fc3b6878f00e60bc498792b10372129c720418f9d863b4c37c86f70632389c17a80d517820b7c3c788610e9602bc2c28ef923fe130a0c4cec307b63ac403080051c120194769864f283607d437c86f508363a2420480df012a039402380f70af213a42ca859b0b7a13b40b2807b02d2089c3bd877d109e20ec3c387a725e24f74366839682cb1ad4356848f0a1a142a07bccdf0dea3be42be85b919c102567618ed30df21bdc9a3404b80ee1ad435680f709c6012c8ff80f503120894116809500ca011c0cc82168153151c0b24095a3fe01dca0d81f500fe00146ff80950b26383c030825109aa02a40c788610f0a1f1412b932d07f9095e03383db03ea01fc00286b50dee101c1d4839f02be00a400a80f9035a1dc441d879305be0bc41798dfd09720b2c1e485e9052d08b61ed8077283607d403f86f90dee0c6411684a505ea03545e088f9178e15b424e8eb7015e09449e1422d800a164c4b78df2844b0f6c07a91ff000a1be437b86b71c063b64032856d03320b2418a8e9917820bdc7118047247a01ea0c4c0f523fe138ca0d81f5000a1ad43568e011d7a3aa4764806500c213542b681990312011c10bc07b091e182c282866a83130014700819923fe3b2407a807f1c42035405787490e961d3c42f886110761cf43b68817031209042cd858b1d8e14d4760418981aa01fc0dc81a90592000499e808e809703dc2718077283607d403f80050df21bd420d804b1bfe3aa47558e7f00ca03c41ed840901be25ec6738cdf093a15b40578eb70e92165442f859b0a061ddc1128227037606f40b48e391c3e013c03d404b8dea1be403b841b01ee138ca0d81f500fe018404685950b32166c298804b01d606241ed8251042e10c41aa822d1d1a118c12b84f9068e0b7c3c8884f0f0e20b227cc4b90a063a1466d84711d0d118e2698e8684af09441ed806103ea01fc0578efb0e961d347258861109e1db43c787e304ae3a1a116c06109c6102406f8ce7093a141c116866a886300146fd8e0d081212e42818e0519b611c4703421780ee03dc030808d28361bd437c841b09c616642ca859b009606241ed80eb0a6200147018e831dae01940238463086213e410d8217278a394c0c886058a0601ea27cc4b90a063b3c66d84711da1118e2698ed088630014701825107b601840fa807f015e3bec3a5874d1ca62184427876d0f1e1f8c768825784ae0b7c23182f108da0634987418989c616542cd85990dea1be420d941b000a380475e8e811d8e102406f8355031212e42818ec11d7e11c466d4355808e019404286b90d6a1ab435b83fd076a056c0ac91fd08620b241aa418983ea01fc0d082250efa20ec3a7941f015d012e298806103ea01fc37c86f70632078c27b83db04a2) (ReplayFast.packedGroup 6 0xbdc04641aba4ca0254a0d814b010e06dc07c810d035639fc73e8e35074e0934020829f03d3003c92e878a8357021c0db810d250a06e40fc941b24ca025407b80df081202bc931874905e2217c9c48777031308840b5937705e638ea07bc0951d5638f474c93c7049a49fc07b414ba4ca392c7298e4d03de037c204926305e20bcc9c48e50820f020c0ce81b324ca021c00286f90d721ab437a8e031bee052c192805f03f2106c9a48dfb020e10249c4833b05e20ed4931849d0a9d052e04181ff250a072c0dc929b24ca00147018df726ce37cc6fa832500be07e401d814b011e1cfc430874b0b0202bc70584d523fe383a0a5c00505e20bd49c48e00820f020c93280051c064d246fb8dfb00be07e420481071bea03ec0b5814b040e383c26a80af0e921d3442f884f0eee1d7c113814f02a20e7c2bd83fc829700149328df700be020c94281b904421dec3be884f10761d7c3a78151015e14c426484d50b32383a083c0051c02380c37c86f7271604346f98319249e0bd45e782070ace383a07bc0fb02d6053a025c2bd009502b6020800e809700c402581ff250a072c35b8528809700c4167804a814f1adc03b8526812b017c0308e4e809706740d99265010e00146ff8e091bf637dc030832f010607bc1d3804b1c26135c31b8e0127120c0418282f11bfa37cc069808d807a033a025c08300c2001419c822f1c16029c26580af0e9a213c3c3804b054e092c12882ef1c01012e19c80050be219b43418e10806300140258031058637e2018c04b058603dc1ed8095011a012c9d68005020e00c495b80051c061be437b8dfd062a02b2018c0050b26483c0184107800a380c70486f50dee384c0f491ff0d36062207bc04b275a4a9204ac2bd0095023637a86f90296106c02593ad000a1bdc0468e091da63a24761809508120f6c67380f7020e3bf4329865d19d2339430d8696820f4eb437c86f7067e13a44048671020e0ae418a41918972149a0c6c0df01a6388a083c50501e21ab435b930f031a141c10b408d8096052c37a86f908360b0c9d680051c06041c046833f09d2202433886811c21052e02580050322052c02582bf0355085e2a6858e83574eb40028e131c0218dc1ed82da8297012c19b814b09d219c434182bf034b00147084191857e38220a5c04b02960afc233414b80964eb411782bf000a38041ed814a8097012c0028df902a70b5473c4077809a47f2039c33d0ce9012e03f8077000a07d4a0d804b00e606ac10191ff02a638247588ed31dfa3bd403084d101c619e4057874910be1e843fc8191033203b4032823f048e4c2c2cd822c83234dc4769415380ee012c03981ab040647fc0a98191034a135c37a86f70d36506c0fa807f000a089410b8dff26523acc03280ed033219e411f82472616166c03d846d09f61ff43e587530b020fc44d4421780fe07d403b941b009601cc0d591ff0dea1bdc34d81530322135c0d282250d6a1ab411882d50c0e4d4c10b423180c2135c8ff92b3015e1d3442787e3000a47fc705806109ae381c21285f908ca11d470642258d6a1ab411282d50c0e4d54965422d80f611b427d41538dea1bdc8ff869b283607d403f86b50d5a101c0a984d7034a089416a860726aa0ef411683ff282e34a2116ccd30cba4cea112c0051bfe4acc7058061015e19e492f41a5800a4b8a0c4c0051c02382c1ed863723ed054e20391ff040600147098edd1d763c1407682c90996038c7538153031238bc17882f3261e3b3411d81a50b29085e1f88d2883d3001420e41ab8096064423382d50e0a3c320c8c0051c260b5478841539d4e035417c8188815b0bcc5e04073809601dca0d81f500fe1be435c86ad0dea106c03980bb018e02b47588ed31dfa3a24030840901be4fc477c8209076a395c4d383a718e20f6c33186531d864f641a940ad80e601dc056820902a5062675d806124c5054e35c86ad076a1bd437c841b03d102b603b804b02a63b82039c6f50df201dc20d804b283607d403f800500e638247588ed31dfa3a24030840901be02b49f88ef9031206442ca85bd03561df441d874f0f4e02bc32d93dc8323132411241899da63a2406f807f0df2389c0f180a9037a032c5af85950cc6166c48e40ad9da63a2420480051c12019477e86f50df2106c37b83411d8602541ed808501ca339c07b80cd0ca6138434d8ce880e71bd437c80770836012c03980ad02a606440c48005268107a62b583fc8313506c0fa807f000a1bd420480df03d23aec6ff934b031216542de81ab0efa20ec3a792f9015d062675d86b50d5a1bd437b84e10d363acc307818883d3037c20481f500fe1bd403081e909ae02bc3a4885f0eee085c1128595035616f2112c0610112032c17582f124c5085e0fa807f01be018426b80af0e9a213c3f18409000a085c2cc853125d6381a10bc089000a032c27082eb05e24afa0f4c06101be10240fa807f000a1bd470981a50b2a16f40d5877d10761d3c05784d31de506ae2cd80e5008e019411381690c090696030808901964b4c17582f124b50646a0d81f500fe1be40f180a9019616542cc859b0a62064473f8e9324d2386c03080d5015e1d3442787e325d63a1a0c8c1f500fe102406f81911c3e06f446a84ea832307d403f806109d606f471784d7015e1d34712884f084a17e43f1846a82a7)))) (q (q (ReplayFast.packedGroup 6 0x1ee43e58a4e8fcf1ee4527855b11721f2e1e3896d07a61f2a3dcc7e70f7214a440c851d13d6156450148198fce205e220852e8f731ee44299236902b1a9c2ec47b98f721f9c294881380fe020c28a851d1432280c407c5830add1fa604180810c861fa2404c6230bd115463708550900f147429548058e1a1c023ffc70d0a1a16f23fec51d0a511fee226852e8ff3110c29747f1846a16da3f3c7e714311fbe22685ec8fdb04340d747e98fd2292a3f3c11b0ae6239c09c8943133e1f9c3dec7bd0f5e0f623f4ca470c7b194c31e47e780fe02041ee83ff06e625b41f88943076e273a2a5c6e102b2152a3f1c70f0e011f8621985d88fbf04dc29647dd8b9e173401747c380fe02041f187c28473020c040863c845716ec11c822b01991f5e09c839c8fab0f843e5c9cf07d6267a3e4c34905f91f1622685268f87267c4a187b386e60f723d3c649148e28dc3d2c08301021e7a3d0c7b710691e7e2e1863e8f3b09bc4a147998106135c2c04793810a039c066478f8dfe12fa3c6d34f28611e2e0fc81f503fa428a3acc0f50eb10c36232830d00e900fe06a803f019d1e263c3918d08fe46123c3c47308f2461a3c1c7831ee20344805478381b2034c79247818c9a131214cc40903de0a623bfc1f9074e053a170c0db06520944170477d8146078a2eac5d50d811066282836c86570204195928c815b0e9c056927d053d0d961d380fb06ca49f40a744118832104438047778a3a149a3bac24d074649e414f47718b5e091a3b6c40d0e011dae0c5813c8ec308240af474d80661d32346c6930d1a1c023afc5c10bbd1d662d782448eaf191438047538a3a48f23a8c10b02cd1d3e9b182228097012c0d4474d8e4601c23a5c1bf02490a9e93e82a6844b1a2c07382248d171a3c34587008e931cc4116474782a24abc3aa47458b024a22003c00707d90b8617a803305c10c5e21887aa86270c5c37f83128e7f141434f473580a2039c188872783b60292217d36100e10b8617093f500e108c601a823100e110b6217842d0d811c96191871f81aa00f417c871e8e471ccc99a8090844b08942894721a5f61192054c1fd01511c7e03e92d6819f01f4067471d80c2396a38dc0630e451c660f692aa8e2f02049d34715864a4f72382c1ed27311c0e26693ec8deb01f49fc4593800a164a355c481243101d602e807480e3017403841a780fe069a14fc061053d024e03e809285c3020417041a980fe06a20d6c07f035911960318464811f01f404744a38106128a235c06308d511a603184688547018415142a780c20a9a152c0610549055e02f815682a3017c0a8415580be05520a7c05f029d128604184a0812301f4048468390ae2012331c8571049185e43187988c0b218c3ba43af909e0eba2c2c84f0f01160642f9256872f217c1cb45778fae1f522a7c7d70f85146e3eb87b28a171f5c3cf44fb903e207227cc81f101d13de40f87ee89d7211c41b44e1908e20ba264c8470fd9129e42388268863219c21844a590ce20c224fc867105512763e5881a891f1f2c3ee448d903220f21f9c83b07e5119e41d877c8807218420143a990c20ea2231c8610efd10c642586aa883b204c2bb4403902a15da1f9c7ff0a35003e392800e87db1c7c00743af8e36003a1d4c719001d0e5e38a800e8533036402e829886cb01841b2436b8202017c94e43558f1a269a1a9c08924450d1e384922c821f015408742b380d20aca177c08905dd0ba604482e885d7022417542ed81120bb20afc06702bd059e033816680f7019403d40a5810a02920b1c06702c5058603381608363021c0d841af810e06ba0dac08703690d0624d8030867f1b5c30b433b80d2476a19bc0051c1d0c7e0028e0c861300147054305800a3822180c0051c0d0b960028e0485bf001470142db800a37da15fc0051be90ae60028df885431924380429990aa01c212bc20100ce061c940424b81b64ce4118c73310c21d5c092422f908e1e72116c0db2671089625d9202842f105c380864907920a5a0dbc3df062906ae388921a831b0f8c0c4c64d0629052e38581078db21bca07bd2d10f1d02be38883df0a1d02b60fa8061074e4ea2054c5830b0a4d7204bc2030b31025640c87c8811b141425f404b90be1daa018c04b00624994002808d1c123b4c72b82c30592506c02f8eb11d3e0e9c126829f0f1620643a2809503fe4a6c9428e27037201f406a82f9007a023a04ac031009602340028e0905863ac41648e9f049a506c9328e5700be0e9c14f878310be1e8435c86ad076a3b4c0ce81b30df21bd420d8e8901be1024638834f05ba0bc49c48ec2811b06740d992650df21ae435686f7020e0b0c16a82c9076a025404681ff25360664942831d0372072c9c4839d0e8e397c04b933d0152101c11d808303f202b493184c909aa12742ca8eb7074e2ec2056c0d51c5902a635686f50de60f5a04bc747012a020c7558e3d1c463a6475e93c700820bdc126829f0f1620643a28096811b1bd437c841b24ca025435c86ad076a041c041819d0366506c1fe849d093e052c0fc81ab018e02d40468e831cfe39f41d3938327c61e2c40c87510e4202bc06a8e3701f602b2046c1f92836499404a808d271603dc06f8409015e498c3a482f110be4e24987877703720622046c18d01520234204933d24c502367118e991d7a) (q (ReplayFast.packedGroup 6 0x1ec442c83910d461ba2309c5cb0c25205640a838e9037194c2e1881b0c7125461c1812d073924ae32885c90c71112e1f3864d01460c6221cc439089600ba421c6631085249e2e185db0f971f2c41449138f5a0e42487c0850112192c148831a9217111c24b48f790021502309c6130bd11a06340851291e70da434f48c9851617aa44cc8530f5a0f62442c97b110a22644d388f7121e232445e85711225232648783c911e60f3c44580871192249c09081a1206205243fe890a91ff191451348d38bb6231e25387b091330f4446389510d962264466c8530dd1226644288ff07a2231c4a888cd11a61eb41e783c9113224ac4a2c37102420e3a493c023002623be1e783c90279233645e89d5132e09a4466811b073624ac1b883910a3621748fc83cf113123361ef8893810a021c0f2488587a2231c4bd88851126254245ec3e1010a021c50148938d96022c011801301120f3c1e4889912560dc4449813d11a604841c787ab1002263c3fe89890aba052428b8541207240f42b68a4e912724ac1b88899010a021c1f089430476265c8fc88530f5a25e41c7488587a2231c50c897b110a0f844a1823b112625942b8896091270f3c1e483e11286104c11d8893010a022445e88cd11de0be47f883a7202523be86083a722a52336162901b05f245e245ec3cf07920f844a184130476224c04488bd13a60b1489f48bd85e2004c01283e1042e250a449c3db05ba28dc4b98945117a28ac9c7924323f122161e483cf05e228644bd8013004a2214209840f119a224c1ed8a37042e27aa449c40f0826008c009813d05e20214044802511de249c44981211fc241b417c821720b123be0118013027a021404480871352068452589cf1fc20be447749cf9156048449c48ef91de41641d382b720bd26a67fe909d22020e9c17c90fd056e43da466c3ff119923a63d7938e910b0f3c1e4897b1352221416e88e8910b22140118013027a02244e7904d207205cc83849cf910a02244e790a502de447a4e7c16b02f2430a4d4c023079e004c1e4813d12f6021404389cf05ba26a45278a551fde3fe40b588bc93530f3c1e48023002604f44e782dd1351295617a82f7038a43cc16390ec949f02140438fdb05ea0bdc82482c72089292e0428089202e06fc8364a4790a61eb49c74a37810a021c17b82f31ffd289e04580850a0e130a510c5c30bb5273e04489cf144206f40df904c9443273c04280891fc206ec8034a19811600c24d4c9a911d1280e11d81e293a742cc1d3913692f3046c0f248efa0720f6c81848c79366231c4bc88ef034228824bcc3e1128608ec51985711441231e0428087118e23bc1f0897913aa248c4e980850112021c4f58a5505ba3ff417c910093d7021404480871ff643dc17a90f892f30f244a6897906f209a49c787ab26ae0f744d3892305ba29524eac3e1010a0224043831313a7104c0f148c793a627540dc80850046004c0448087079e0f24463813d129a04847ed904505ee411a4eac1b9010a008c0098089010e0f3c16383c9118e04f44a681211fb6412417a904693a7248c042808913a6248c1ef808501120b1c326831893a70d7418949a187c626824d3c64d07be021404489a6939f021404480871ffa43c40e290469353068450d49a786ba0c624d0c283063525ee05d802302ce25ec3fe499f889a0a5a4c5c513098525ee01180bb0316057a4b7c085010e08d40f1496d8a0616f24a1c085010e078a48ec4470eed1a9635086a50a7d098e13182650d81245e04083210b0d239e030824d072d235608088109173020c26a858090df0cbc0fe930690cf035406f8f1890c70934139486189621c0242fc0f30406033242bd1d122e217e48de48558bc2213e8f586e89097019c2a448478b86177a422c7a10c7520f633e883b8e52216241cc5c10b92332a41bc51d0a9920c68388637213520be0b6817b218d20b6191832720d5209e17a882690570c841919012904f023c98f93a48e471c8c03a4825a2b245cc06d84d71021207e0218124903b1afc294481987521cca409c0710e664cd437a481180be50e2406c5d10dbe1b023f4c421083e462207bc321069e03dc9d247d58c9217b23e8c2050226059a0aac1ed259e05523dcc7af0fa11e9e05181e68d07479c383462d8b82176a2b7c49f1041153e2a788e70ae628622a7c56f0a9e20e43d3454f8a9e13e4409923c8adf15bc51b854f0f72293c04180810d0618b45258a470c7a170c41a88390cc613e42ec84331026149a341c683144e1ee4527870b0de61ab436d87010faa25b22b7c683144e1ee4527870b0a9e286403f80830c4e041c3798a030d5a1b6c28b858312da15bc40684eb0fd21f54380480b8a4e1f0e35d85e88f3b16fc31f454f8f72293c2a7870b144e1a0e2b88a188a9f153c34189168a9f153c3e1850e8d0720743418a3700fa02042938813101a08bc40c879d05fd1f0e40e92fc8d071ee452788250d05153e40e854f146e207c3dc8a4f0d0718a4379454f903a1a0c08d85271026202c40883990f5e153c4a183930f8609bc48b4825903a207e3588526903b113451b8433148e170c3d2881b8bb2198c41a48198f720f3452747e78d4e177a341c68313d51f2e28d838c8d07286429485150a3a204c501880b0d9e160c34187e70a821ee452787cb117205241e2896c8f97) (ReplayFast.packedGroup 6 0x3434347869109561c048ac916b07320c9c4a48155118a34a46ff415580d2456406d80672176016c0b48195223607b40aa882506e2041418b838e91770b841e388bb1c53157c2b088c5026224662ba88ea91770b843c1825f08da387c06280b3236a144c3408691237e463445d9129032a34a434548bb80d2458c06d833100ce434c0b8883183da5082416c6dd17611e0e30480c5018216548e046379a521f8c123460988f237448e742e185c2182423c90988c1b1eb41c9460985c24232246c60d0d5e1822170c25f08da0f1c06280b305c2421c2898681211e12342af85530ffa2822246c8bb210e1a4483a80db091a128e2b88a1c891b00dc03490650662019c81d908700b61bb442d84fb0b5605c40f6857507461cc43998799266a421404884af1fcd0b8612f846d1c3e11cc23c90950453031405985130d020b840349063210617e419884db0cee030c00f822920fe1094246863705de41ba114c06920c61a4483980db21060cc433b80c3003e12bc3458fe500fa08a4174906f05ea4c7495e86f485c31a4433b84ab09721a2c3c190910186007c04184d304520ba42518d2902d241e47f5883105c241c2114c0c10166016c00e82f107ce0f7c0d78245105a413c7f1907b209200cc1988228905b019c02d80db064649841a887a3266a1bd47ee81ed1fb11e0e06080b300d2019c02d801d20c240dc8338fdf01b620b426980330f060bc41f383df019e06bc12281f303da43ba3c1c06920d6419c061801f05d2417c17a86371231128e033805b0946410c83d905721263fb406d832302e207b404184d300664aa2251c06700ca016c26d8e290f06414c81e90771fd205c40f6807d0066128a714c5f90662136c061806700b6007c0418425091a18dc17490391fc241b4826803301a205c40f684a380e24d842514a5183ba029245dc2cb20b516a62d490f5037e40222d4c1c50376400227ac6a90d4614fa12fc25f0b52120406280c10b2e384212fc5a908fa1204279825f02d2383c70f83c7018202cc6948247082e0a8427a489582e240fa446c067215205b482844f58e0219145288a571476170c277c9790dd9097e2d4848109de13d4062806700ca384412f819a89eb11f424083c7118a1bb4429882309e921de362870689eb1474296844d116217642e188ba89df16a42408e2909de13d41e3811b10ee231437688530f5a15d44418139111a0f6444a4e39874e0cbc0aa4877832a44a4034916300ce434c2988bb10dc221da2d4ce29078e019471c855f0ac216a42a98a09118a3dbc0ca87fc9c7338a40328fbe9c6f193405184c69c6b18d416882cb0be23e8c7bf8e31849a28aa717c0651fa138b621284a09c57030400e924e9c5311d46e88e109c4b0b4434d487780b60e9c197887702a9388e1cc83e102620f5a70fc0c5018201942ca83369c3b247c4a4826f1481386e3d6838c9c3317042ec489991321bb2709ce131e3206fc7ad4e13838a06ec78b430d84de1782006ce1312c5000e0068003061929463228a509c2f190c2f44e158c5e281a709c4f312e905060a28141251538460328fcf08ee46ea707c06708ee434c0b891289c1b0e8c398829d0b01382e36c8bb09c1301a4032847509023e3a703c7cb0c5938160328fd30bf23efa701d2d906a1380603383a721bd0f1e6e883c69bff01a403380651f2642ec0b8911a9bfb01a403380651bfa3d240bd90369bfb01a4032817502de3cca6f9cdf31bfa27ec2b089e09bfb155c2ad89e29be722b444f855311492ec603388368c3b0314059833f0c3a144a1e3c3d100d237cc8b7806721c60f1c1e980c101660f54123913102e20f145d84df3878e37cc1e883d507a6019c86a8479018202cc12390af146e01943198dfb8882125a6f9c3c70a720f4c0ba83d5078a01a48b28bb1874e22421e9c06700ca3f3c7ab85391f810f1e033854913f60f4c6f98df9137237ec45283c7176137ee06080b300ca05a410e82471eed37e61e08bb1976225726f9c3d11be537de338860c9be7019c2a489fb137237dc6fc88a5078e37ca6fcc0c10166019c0b4821d048e42ba6fbc0670a9226e44fd80c101660f5412388a5043a05d489843d380ce1524034806522de3e5485e8175114a0f4c1e38df5937237ce1fb895c9ba7019c2a480c50166144c8e490e1236e11e429c89e09ba3031406085949a6b34343804d29818202cc12383e10481343606280b30c8a144a5d8c06700ca0e9c7ab4a55a2ea47042fc91d2915315c44544a4f8022007c324864d052d1e9e1f387a694970d0c16b4a3793c6227c10e89b68d030314059868094570c8c38e471b8e36067a413c6bb0d7e099a3fbc24d01cb0cc40cf4047808e039403d47f380320084013802d0fb74784295474389961c5e25084370fb61fca333c0b9016e19d2251c32701aa4c1a246c4a30cce12343fb400987b60bd438b81a70002002441347178ee64a8c3ca87430e2e000c0474a2785e20bd41748f9c943315b40d648278642209a34ec05f03f6161a0c3c18702c11a6634c86fb0d39280e0dc81a1250a3d8a4f5c45300aa17b24eac1d30fd9274e1f381e303ce043492749cf8f1a130a4d4c49b0c71269e38689898a0e16f24bdc06700ca08f40cd497990a625ce41185d892cb147437086c092c3170c2ec46a192c2129c2ed86a10d4e1ba4921839092c3))) (q (ReplayFast.packedGroup 6 0x219e032886700d2019c0b48e0b11aa20ae7aa8f931eea3ca47b28e091f3d0aee0a081550d2621fc25584b9096e26ac41582e324020e6428385af01860304059801d002223d44ea8a4b06da0c0c1f3813d02d20aec705c06900ce01947a78f8f1ede3c8c7b08f9b1c1306f40d142bb80d2019402d8f971ef23f1c7958f891ece0cbc15d4a4b80ca3eb247ac9ab00d2019452542bb8106134c15d48d580d2019c0328f591f2e3de47e38f670a720c8c0f6808309a62352415c5af05c623d46fc882a85c70314060806705c537e61cd801d002248046e9c3e1079e04f247ac065060a48042068fac9057101c1a1882b07be0c72415c8f500ca219c061806700b6007c17488751056374c7048f811e8e3e1c7b48f8303da37e426992869c1300f496a80929bf305cc0f682269ba701a4032832306423e2a415c06510ce01a4033805b1e463c647928f15105607b4269926291eb030c032801f05e20ba44cf8f1b05e63c72478c8f107aa0f0c48f88f517631b2c4e8d3450ed126ae0aa846d0d2621fc2838900933f0bd417c8f7a92fb281c4dc8349120d240606080c5089a166447dc82d1c1618d245dc8fb07e22402440c88113560fc44eb488180ca0d244be89d105ba194c7d0487f80ca3f3c7e0884b07a611d42388fcb1faa3edc165887f0df61bf4388870d05a226e45038fab09720d2418e890690ff01947e08fcf08e23edc23a8fcb07a6212c0348f95066e030405985b9032a22942b28a091bf208fc0ec8783896e1c021a0c2f5019d0c160628065004250c41a083048d271a4c0a0846d018a03043c1847708f221fc5128609105a165c30d8dd290ff11b4034887f22e245b434091730cba28a23c1c0650f0637447e7487f878e28bc2fdc5fb0bf220c637386838d062142349c693018a03043c191bb0a4e14742c8469382aa019c032869309da17d43c191bd1f7e434c16580dd09420b448c683230e4a44a470788308e4b030405981950482091c0dc81d7080e1c948124693828205541e38a2f0d260314059846d0a2610cc70f8783090646f43f584c90d161eb442c83990dce24ec351838e8f0705041e38a2f02aa15942ac88ad13f604d45d8893b0dc249344b1871d90a61eb43b44693945e01a4033916121a246d42ac89fb17621b841d389628beb01a48b18e0922c112868a48481228d0eae8dc8481237905560aa80651e720eac235d087090242221d5c06502aa3ce48458067207611ac2d79089033605d423f907d1c5612e4825905103be0eac7f3446b8282055484684ed08da031405983c7145e144c30d8a2508d615643fe89fa88d70f1c51786c70dce216442884c91002120c219852d0a2a147491f89fa885311e423b909482ab055423c87fd212e109e06280c10b310eae0de888282ab1ff40328f3f08da05541d58df31e790eae03280671e5a128479785871e79095612a82530861002e2fc8331260e4c0c235800b0852109c9ae83ab074a17ce3738595886221422c3c1730a722292250c5af08bf3cf423a8f3a82ab019479f80671e5a05040aa8f2f1e7a11d429c8f3b0b5e27ea0aac06500ce08340cd414180ca166c0aa845f1e7a117c2cd815500ca05047df445f8b360f1c06280c100ce157c2a98a090b2a15220a0c3c71c52050210fc3e7133d05060a0815500ca3e1c1658fd0828305541e38e291c5e05541e3825f028238a42368e1f018a02cc0328fc91eea144c686868f043e34a4380421f832a3dd20a0c26902aa11b406280b300d201940a0851308be087c34482d6843f11b40a08d0d018a02cc28984a10d26387c1e3870100d212340338065081a0e641b085870abe215c7e98f551f2621fc4e684db066207b4126821f0e39161e1348067149a387422e85eb141213de35d86af0a991286034826900ca0b5a22fc0c5016611b40aa81410a26097c70f83c7003a0044250868b08be10cc22684f7073204f227bc13907ce13dc70e44a182aa097c1e38131079e117c21984a109ef157c376848709ee216a250c8eb0432276a22fc0c501820194293851d0b223f3c2388fb68283097c1e3806900ce01947c88f531f92157c2a98a0917621b841d3897682070c8c02d93b70b0e28ac1d492710bf617d40818105053e10c40a088510dce2312170c45b033d05563c182e104be11b445d847308f20554376885310b6208c3d684fb0b5615c42ba82cb1c3e0f1c03480670be6220434086911c02117c89d90b707261a2c3828399073e388c465445f81b20834034806700b600dc22f915d22e642ec6ff84ab064e07b4038916b0f321cc222fc2772196439c25584db0bf2436c3fb84250942117c3c24277849a0c8c01b80d902e21c1403883a50e621ccc1c7929908c609dc70c819e9c0301a40339159230e466c86391430956136c198919312e7020c38c488181b201a403390df22da05c40f68825865e50822f9c0c50166144c2f985f785a246522f9c06922da019c86f8e010e09055645d84790f060b8412f846d018a02cc03481550a2645b4165914d05a2465406d8323062e38043ba431780d245b4191806721be0304059816902e244b412082470372075c203871f2055055645d84730f060b8412f83c70c36293422e81551412189452085c117621b0c383897310d1055626d864f078e220423c847308da387c034845d0bf217cc2fb916d22ba) (q (ReplayFast.packedGroup 6 0x44cc8b890e50cb646620a2c1550d2602b413b847906821e8c0348067028a42b486390bb01b20e641658323216e089c004c06711023fd403490bb0646030c060801f13aa0ba485090c303d606f4004422780ce11e403490bb049a0364060805b003a00441f389d5027a42840b4807f03d60e8c398929905c216020a2c155015a09dc23c87a3028203040a29123059603640b881ed22860e8c39b84670446275488381bd0972407a0a2c155015a09dc23c87a3028201a406d8145223637fc16581ed227600dc038873708ce10241134145815a09dc23c84ab0bce12e41788483028a020c81445e7815a09dc349850702aa22042f3844d08da23ec056827708e605541cc882b12fa11743418349125a27344e3861f04de1a8443c4683928e28ec2f0c26f0726231c2f045e790ea120e19184790956051480690290596134c38c9010828b0c8c06d847900b600cc049874126c24db403881710596445c12688bb028a0a7a1a0c0ab090611e42398005018601a4033805b003e1c0425b91ad219645743c385af095a036c1919127234e07b432684bb09a60ba4810834122f5120e23c847308ee0014236806900ce016c8e5916d2352437c8ca85bd0e020b2c06d81950c8a179c8a688fb006e193425e902b05f223c445d427782aa1a4c05680ab000a019c13b83ab090611fc240919f21a20b2c0ba85bd228e06543d1870105a2462c32684bd110e0be481144838bea0eac002846d00ce016c86991b508fa03748d082cb0b7a45240ca87a3006e1c0432285e705a223ec8c688610c9a12f419191b1204a132c4334277904a46f40568067104a434c34981550d0616bc894817101b2050413b91a1007201c403390d30b5e44a40f6817101b21cdc233822705a210248c6427780ce2094869869302aa02b434185af225201a48b184ed08660b2c24191490fd6208c3d682d104ee4632412c0ad0d26055434185af10fe44ac03390d703da05c406c8069104a459a43fc0ad0d26055434185af134e02b423f869302aa1a0c2d7887f224a2354168878891ab019c86480690cb6456a1a0c033068121fe3498155015a1a0c236890090f3295c1a489da9027036c0349139202a00dc17c881290570e6400e80111ba51a0e0558005237611fc24091a3236e16e43d18782815702ac34187050b5a463c16891c08e0b0eac168918b09024632341c47708f20b8c2d685f723950b8e8e782d1232d02ae034806700b6036c055847708e611e41718683235a472487191cf059616cc8a79131097200dc0f688bb20591a0e03385b10b5a44b486f865b874e1c12171d16f0b5a45b2055c069015645942d685f4815702ac19182e301b6196c8dd91490b5a0b2c1d5465b82ea07e4a1040ab86460b8c06d87110156196c34181750eeb0e9c3ba465b849a036c43c42e380ce434c86a84810b5a4342055c32301b61c2c38687110156196c20482e28cb7196c341817528411a0e8dd85b12251196e03390a90b624352171c9d713b64934362865b0d0502b6349815508da019c032887f05c602b44158fbf0bea3ef47a78fc308f63ebc1658f81049a2354388870d0b620b447b78fa501c2102443c84f113ad235603282cb1f02019c7a78fbd00b616f40ca87a30e0219142f382d111f63e9443084bd0c9a038c1918fbb1e46132c01e886785f223c4067482b80ca21fc171846d00d2019c02d882b1eaa3e4c7e48fd108de13347da82cb1f0e093446a85bd032a1e8c38086450bce0b4447d8fa9097a193407183231e5200f417c886711e3221c0a3890691ab01a40328f93049a3f440338f550e2216c41688f751f52038443cc32303da016c1d38409053e21e4935482b80ca21fc171846d00d2019c23a84711f223d4c7e68fb30a7220ac388870b0b620b447b98fa702e6235420489da91ab037c02d86c5249a21448f3870709b6102443c8e3890570194061801f0b7a1e8c38086450bce0b4447d8fa7097a19344838a271e4d1e8e0ca801d00220e640ec813c8577118c3d1421f80ca06c64158fc2831f191c38040ad8d26055443f85af05c601a4033806500b6087c0d880ad1f7e3d547c98f751f0e3ed40f680451fa20b447d4832301be0aec90088bb1e5212bc4408fc505e2020c269818e91770c8c12682f910cd2206059801114a1219e067809308b61d049b6819e857701a40328f9306463efc061805b003e12b432684bb1f8a0ba479484d3057502b60aa869310fe087c0d885af0b5a0b8c061806700ca007c4338f4f1ede05cc7e182d11f4a02b4380864d09760ba4791899f110e0f2c47840ad80ca3f0c1688fa500d23e3c1918f81049a01a40328f8f00ce3d3c06089d5015a3d82433c5af018201a4033806508e23e347a68f6d1efe3ee4126817303da0b447d1832301be219c90089d5015a3d7a433c06500d23e341918f7f0186016c00f84ad0c9a12ec7d882e91e42134c4cf803d019d0aee4cf80ce83630b2c1638a4b0736293c28385af05c603140618011003e48046fc81b107ce0ba414b85e90b9619bc44088ba83630b2c1cd80c100ca0074008801f027a149c0b486bb036217a414b83070622382c15d882b88e23ee215dc06900ce0194415421f8d26055443f85af05c60304008801f095612e425b89ab24020e6415d82c71496087c2268297060e2754433421f803a004400f821f0279) (ReplayFast.packedGroup 6 0xcc2bc884b018202cc01f90792102000425b816902e210a41659055047e417490183e703b6241c17c8fea807f14f40fd846d08f211cc00285791096031402d82bf0d16281c16f878701b6000403681710596449c8a2822511764082019c579109601a40339069217645748b882bf0a7a00ca010c0ab0282002c00480050af2212c03480670042458c83290b908fe14dc15f915b22ce00ce3458032804302ac0a0800b001200142bc806700b60084869903b218a11fc15f80db0646432486b84b70596480c85a90a9095600dc0be81f1219e01c445c8730804302ac0a0800b001200142bc884b004241d43c4918d057e12dc29b870123221a3c019c2df140d008605581fb0282002c00480050af211b406280c300b6007c191802102ea05c48449129057e480c25b8277234208942568781204a46c426a82e9007e0bd48be40218646002c06d80ab03f65082004c0050af2212c23680c5016601a40338513004200cc0049089231a434c8b180db06461a2c0fd87a3225205c4a10400988da00cc34085791096008406280b30a2600140618067003e11cc34582290f46033c06d821f042e05a4170888105d20e6400490ac873315e4425853d02e2241c80682f5223d087e26c8579109601a403390bb22e6446c29e82cb064e21ec38c913a842f036c23985791096019c02d8001215a432c0f882cb097242dc7fa80371175000626c805b03f614f443d8000819f11cc89182cb1c01000606d83230b022044398800100e100ce2bc884b004201a4033806500b6007400880cf044e42648cc917121ca12ac25c80db064607ec8e3902f117200cc16b873d0e6202441cd8071037205a409e40cf8af2212c010846d018a02cc289867700d2019c02d801d002242248c690d322c609dc06d81fb064612ac25c91b1204a020c26a88b90066498439e873101220be403881b9229205a4909402188da11e46f9802113f611ac2d1908d032a44aa010c5530ab20f54517400b819e05040558579109611b4010800b1be6065410b853508d60e6210bc06700ca161a005c46d0af2212c03380651f523efc7aa84d903f614f47e8887b00ca01a47c980671eaa3efc18f80c50166144c02d868b0d021e8c7e98e051eea280406f861d00162822010c0cf028202ac2bc884b0186019c0328011003e0afc010831f1f523efc7aa853d043e1a2c20686fb0c9a12ec2dc897d120e0ba410b8f28881b212c032831f0852480c4dc84091ee9087e0328fd1004302ac2bc80cf057e050442580650042087c25b8483034a1c04901870b0819120e0328fc2804315e415f80c50042120c34585e7a86200c2241c579057e212c061806700ca004400f848306023e947a785370bce1c042dc864d0976241c4be82e9042e3c8a2f3c0650e2216cc4dc84091edd120e2368579057e212c034806700ca136429a847110f6281c16f8fa309061bc438885b313723db41a682cb0a4e3d347c681ed1c6a1aec3ea448380ca0b9442580c30022007c38085b90c9a12ec483897d05d23c8410bc217133d0b7e27680c50186030403284b7059612e418e890709061c043e3933d05bd120e3788711141226e48ee883b24990afe37e87a30b71033e0a080ab0af2212c236806900ce019402d82bf1e6a3ce47968f331e7a13640fd853d064611c47a08f37096e117c4dc846b0a0e281c25c834d06923c4c06782cb007a3cc2235c46d018a02cc28989fb0cee157c70a8a0888bf212c06280b300ce019421485131be61a2c207819a88531c44380840f0b710506032814108520b447a04429828210a423c82d1213110a6168908c82ab0554214846a82ab019422f8f38828302ac0a0848302a913762d18f728907120c37e8579109611b406280b300d2019c16387a30b720b442898689091a137423c917121ca474429e85f91401137613b84ab00d2019c8e1914b22ce435c89591b309ba0cc44b944838dfa15e4425846d018a02cc03380650f4616e416885130d12120c7df85879e9e3dbc29b85a313f5120e034848d0af2212c033806507323d547c98e050a7a28021ccc0650a6a27ec2d18f78828305040aa434180ca051471784751f9905060558141082a0c1423680c5018602cc033868d05a2144c163836d0e1616cc17883990906089c23c84b9226643948a88341205d120e0558579109601947e8840d8156019c032853514123de47ac924d0b0e214c1e583c30f5a24d43b4895c873301947e182770972019c895914b21ae409c1a0c0d902e200dc1d193ab012509de8d2847f2379089e2398479235d0506182857908da1c040a085b91a1a05520a2c479028905561a1806505a2055435582270e0a3ef2113c4791f9905567178705028b11dc8e54141860a1c0406180c10166065420982470b6a1a34056c64d06d902ae0a081550d2602b413b847708f2051405582d1239502ae2398479015600140f584b70e021e8c11342e1803a00441f183e70279089e06180c1016601a4033840d058e0b448a8913322e2439401b80d902e207b403887310e6e4a642338223044e0db434491d10bf21fda113c30f13aa40bc0de911483d70b448d74145815a09dc0aa869301560d040a287a30b7905160aa8693015a09dc1a0847908e601a403387a3028a449c865915d0cb61e1a0a2c1550d2602b413b847906821e8c0348067028a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb442d88fa910963f3c19180e303f614f443d93da81a706e4266806501f6030c02d801f03b6073c1f38f291eca0ba406b81f306563e7a010c065063e030405984ab096e3f1406985af2406212c7e784290a7a08fc0e780211ec9034e25b80c5018202cc31b8512815b00ec03e80fb03da0e6c06987410e7a4b341d785810536053a049c1fb0a7a0542038c141062e002403380ad062201c4417918d0902462c8c884b9203a034403390c500d2455c1659141065e1dd2038c46d062205040048317006a036c049816d01f601c411884b90bea0c8c11687310e661ce494c92770f520b2c250824d033e17c406080b30022113409281b9014a0bc41a78351080e19dc11f83d50c6901c604980fb02da01a4038815522cd01c604980fb02da036c01a80710e624abc165877f1025024e06d803500ce434c240817b21a201c486b8733266a12e47f9809305f20b2c85a408f85f20934191871f011e101c3a0858526da218c14f8389073e0f5a047c2f9011d0c461cc800883470d2420540ad8346104c056425fa34a11f48dc40ad818602cc32280ac84970b1c2f541a385a2104c032830108da030c06080b300d2019c00e83ab0496068c122823f0eb2141c0b4920b060606bc3c5916721ae0d948bf41a387ce068a125c0c50166480c3468512834706e41d5841300ca0c0406180b300d2019c00f836d0d1a141c0e78d2902d20ba48b390d722fe068c8884231875612e413b422183b61c020a0c14104424484168912a8443002418b814100ce42a407d811b111a01a488c8155845a1cc4957877e82830c5c0338221062205540a081ed21a212048694141862e00240bb803500d2019c0a0916121a2462c07d824a82830c5c004817701b200d412f814082ab08c412f83170622002406c803502aa0ca212fc59b04bd0ca603382d121ad08c61888221062e002403390d101f605dc06c82308623088400480c1003a06e40dd8311035e4432188c01d03720304004831708fa06bc0dd817701b201a4033805b0b5243fc84f9109222207b4259910b05a2020c265910504a308b419192a682ab07b40aa422183de0882111c1e71105088618b800908da031405982230a260884128831100ca0c04345868d02ee00d4813919107364eac1164311818a02cc23685131a1a12bc03283010e021a2c346868523860cc40bb80d900b646cc8c887990e91094606280b308da144c032830100d21a2c8b3422188da031405982230a260c5c004822104a21a4433b817701b200d403887330e724cd43d4839b0e2a4072128c221062e00240bb80d9006a01c439993350736409a110c0c5016611b41118513062e00240bb80d9006a030c0338011003e12e4257825100e21cc4399873724ee119c1108329062202941f282e9052e18941d190c901f604921d1c03500d2019c02d916721ae46cc8bf80fb08290ca606c80c300b6007c1d183610d121a4417484270652470c3cc91b286530cc41949180874700d4204918901060e8a213c06900ce42e48af9155227245a4041832d09ae1c621d1c06900ce455c8629185228203ec3f488e684470c5c004817701b200d4111842f0ef5088e2cd8317001205dc06c80c1003a088c0dc83a3035e16a21d1c4b90733046c2974251816606e400880a5037605dc06c8035018201a4033805b003a0c2c18881af221643ec881910921fe427c21083a301f60944399431780ca00241cc83171f7d097e2d2825e882b1084128439b838a0e6a128c08104a20ea21cdc0d301210c5e03280671e9e05bc08d80c1003a0c5c791839b1ec206bc0e684148737046c1cd84270ffa27dc0d08984884f1ff446d439b80ca019c7a7816f01f607cc0a8875d24ee4a5c18b8f23023606e409281a900863ebc2598fbb0ada3f041cd8415833610363fe88a4873712f40328301018a03040ed87010b621ff42c8431780ca019c7a780fb1c563d840f98747062d0e6603280671e9e14c47df8537084e3f0218bc03b0e950b86358852885bf11342f482bf8d7614b2114c6251445087e2a98559078e28ba10bc6fb098d07c603486dd0c1505560b881418e9e01c2081c8590dd9033e20a876c81570f9c11f403f849a0a7a019c6590bf900862b689f680171b243754009815615e4425806900ce01940a0800902aa002c01984d9068200847d48fc91eaa3e4c07183230a7a21ec165869d1f0e49c412683a7053d008601983410af2212c236806508ea14d40108df313f6065426e402190960082019c0650af2212c0338fbd1f7e3d3c7e185a10a6e27ec010c5b50b6e1bc40ca8a090aca2292005c5791096019c0058021090243440ba8537114a0f540ca8a090b6e157c4fd4021875617d42bc8067236a463486980dd099e0c8c0fd82cb094200dc01087252252169443e871880430304059805b0b6a16dc3888195047e06e40eb902500fa0be4778400b8af2212c034806709b2051423c847722da437c8ca82cb03f614f406d8001229a21ec0b4806d049a0c5c51585b508ae1bc40814009828202ac2bc806700b6002c0028009004211cc23c8033007e40fc86390cb21ca0afc06d84b70596480c85b90ad006e12e40f888bb1fe900fe055814100160014004802108e611e40198579109600fc8d79099233212dc15f8001240605c4899403f8156008429e814100160014004847308f2) (ReplayFast.packedGroup 6 0x1c340c740ad84b20aca055c66b019619b2054c4630f09024e02980a481231b1c2e089790dd1023e2e080718b2a1ba2004c5f901c90006034806708da00240388001012211e401a847308ee42ec86590df21ca12e41688ff5218e0344047868121ce17e416590b7269a4af43fb408f80ce00040388009012211e423b90df08e6432c87282d1218e12e47fa8035011e438c2d790ad038a05dc14c408f80ce024423c84732196019423b90df09723fd408d8579011e066c85685b9038a05dc37e8222811f024423c806708ee437c23990cb096e019416d85790852212c03490bb21ca0b4486384b91fea034425590db006a03040599203059642dc17c8093047e06e41f381cf011e241c850861f08ba15b450b409380ce01a404884792176439423990cb08ee437c16890c7064612e47fa80d10956436c269808300b605a411687310b0207dc71590a08123019c03282db023611b406080b31eaa11d42388f531e9a3d6425584b709720b447a88f151e960244049884b08be3d5c29a80a914121c2c2dc870105963d1c17c890707aa02aa054c06700ca3d54060801d0aca22944fb819b0ada08d40d78f428127019c0328f5505b6046c2d7920103363d141658179038a3d1c44182f907ce221a048c7fd08d614d410f403b8e82161413a4021a862130a006c2d1049500169d28795122d0006038800d08ee11e40008341001217dc034916d02da03ec0aa4001801200340b6811b00ce0194000819b081a0024006816d00e2019408d80670002066c439847308f201a402d8459000a45740f591270f0e03640f68250800b01c422c845d001200340b680650236019c000819b10e611e4034805b097200148069133223603441689123045a0c8c39892990b020534152400582da38ac032811b00ce066c0ef8883038a06ec8024001800a01c4006800902da03ec2d7884b000212ac25c8021114a14f401d4001800a16bc4258009001a05b4038847308f201a48ae91ad03d600043c340218012046c002897b0b5e212c106859b00e2003423c816d01f612ac25c803b03f6136429e8093004221ec4dc8765093a1bb42c5885d0aee102c1fb83f901b602a201dc071001200d423c8069239e45bc81691c505c601f4212822d0e62239c165914e804314f40484005801200340b68071004200142bc853d10960244452400580e200840068479001205b423b80fb023601a40338065078e23140cd803b000a0d048b682d102aa4652002c46d000a031405985130d16182201dc40f13b626bc1f583c312ed00862368071001a11e4004816d000a046c06280c10166019c032803b1a1a144c01088ad033602b4347868b081e091492083e70dda24ec488899310a60dcc3d6838d04de08a2056c071004202b4304800c815b15e429e884b13f5008601d8071001a11e4004816d0042089c25c902f01a215d43a64021818a02cc236803b0a260024006816d00e211cc23c80fb00d21a44010878702aa4572010c071001a11e4376885b09f6031401d800902da11dc08d80c100d2016c25c87fd0b22008422a853d08b245bc81680ad0b5500ee01d80d380ce37442a4403b80e2003423b8479018a0304010853d0b224722010c009001a05b40388477006a11e407d811b00ce01944fd88a50dda066c42d820d09f616ac04985750eb5003603880090236003429c80210ffa27ec2af846d012237ca010c071001a11d4010800902de14e408d87fd023603040338065114a27dc0cd823511b6280c4c24021801200340b780710a72046c010803b01a616bc11a884b11b615cc4fb40d38ffa27ec2af809187aa282201dc067114a15242bc85af012100860b785390236019c032819b004212e4715803a812322b41e3855f118900ee08d80651c26077c4414021914a046c403400d801203ec0388065001a00847ba81ed0076133422c84d31f9205447e2875d09564cd47da8043073612bc794403b801a0194004811b00ce00840cd8f7500d23e4c1d3887303da019407d805b01224b0c06f803a812301a40328f93064600ee7d482d11fa1008600680710012019401083411f9211bc2668fb50076034c04880d701f6019402d92c300fa020c79484b31f89035e03280211f92002408d80c5018207ec06b8e1081a7019403483a71f2500ee03480651f260c8c01d409180ca038c01dc2d11f5100860068065063e01c4004846d018a02cc010851300761c3c2078d34807711b406280b3001201c400680210a2601a40328f9301f6030412281b901a63ca401d81410eba1d8c99a9271012203547d486891fa6381416387f71f0d050603280690efe3e4a069c065063e11b406281db044a3f42010c0fb0182019400e859b0b5e212c7e781fb09b214f404988a50eca08d424e88db0b1606bc7b281bf0ada3ca42578fc4801b002408d852f00ca00240b58f7502d201a47c9831f00e2046c23680c1016600847e480d3048e34a420b83a70e0201a403386450a52003435886bf0769034e038846d0012046c0b4806502d63dd401080c50182034c20b85b501af1ff42cc40d388da01c40328009023605a40b58f7500423f24266834100d23e4c06080b300b608fc0dc80d301ae1bec16886451f5214a43fe832301c647d425e897d1e52051c03e803b2625035e03880651f9213341a080691f260c7c00480fb0e02)) (q (ReplayFast.packedGroup 6 0x158c5714e09a64e211a2e8c6dd0d8205362e8814c811b1914220808c935f174c4d7413f9002145c2c18541027e0ed2700c58317d1239e21988e69bff0e6c4794df98dba0552081c1030bb51e5632285050f2923de47b88509a5314b421987cb8f96211a2d3c34923ba169c20547af8cc61ebc1c9838d02361a9c694852c9be7147c2944dd38aaa158c56f4289887614b213dc27b051200ba6e8c6df055e17443054dcf8c8a131a6e1c0e301ed040e25381028c8319045914d979b2e1bb2002c32100090c9e0718679064e49822f9c6cb0be536663738d97a3d628826cac09f03cd35fe0ce81e09a6b10cc3bb4d298866177a62dc57d0afe369a628c43b0a4d2e2e2be857f15bd2c8e2e1863a95a30dc4542c26f124d0426084867e94a315c461a4a4b8f5a1d9a515c139102d289e220886094330dc470341078c66041a50bc0b90b2d281e08b81629407126c92848bb8ca6234a3eac8bb0fa9280624d8433097d27b62bf848293ab145c2bd9228907f0d2433e449f893e20fa4e3c6590cf926de329834911a520263218808935f0aac3054791849e0ebc3c893a49357190c2f7499f8ca619ea4c5c625130b0a342f74845908a1ba2228c6490032027c228868092fb172432e863a92f7021404580b1017e262a4bcc001113d25ce2e7827d0bd9251e095852c92671724328863a925b1b2c3648c128f87149c37d87c2925724ac54a855d18a124ae2b185551521245e3298140921f2bd42ab8da8920f158c2aa855f15a1240605880bb048e250a47dc8fb0aba15946bd48fb95aa1564570487990f2247a340c681098923d636486cb195123ce329887691e31b7c15785cb0c2a181a440c5150d52220210fc583043d239e28a852691ab194c42988511066479c31e856710ed234e41e924c918f196433d48bba49a21448f385670efd22e632484d2911b046c92348878afe15540a048838b061c1a440d23b0a5921fe28e87c490f74dec24a48758122301a439c45d00651a8636286a08d071a0c1c946a1a49a47b442986a71c350c3613786a102360c34437c4330a5d0c361378855061a1a8c3e54867809e0292431c6bb0a4d1e1e43185750f0d218e6e1857317152186098852e909f2ee44a28a84906315542af8d7e8cdb15f4336482f9b9e15c46ee482b8b0615f46d94825904a371c2b98b8e904b15c42ba8b849027027c22784c6902331742b88c60901f203c591857318b5203e2b8857516411fde65f857119691fb66a985711ab91fae5ab857116b11fa62c18daa8fbf47ac37347d584461c923e3c11b0ed11ee62e7827d0bd5184632185cb0c2217a23d4c759108d1e8e15585d304cd1e8646983928f33139c34c47958e1e23ca3c5c84f12c11cfe1a1873e8f131c94936877e8f0f15c45c0477f8cba1b3438345f386e217ca3bdc57f0e0d1db622e85590eda1baa3bac49f10a11db642c84e10bf91d962e086c723d9165628385948eb7172432e84568b47193c2d1869a8eb3231c1c9474fa76a1a7a3a6c6250d3d1d2e063823e8e9309bc382c70523c51d1e1b8938d0dd504661b481188e87141c2dd473f841a102a39ec5070d291ce636386e88e6f09bc399c37107191c9e13783928e4b172432e86388e47139c307471b86e21c6a38ec2af0c1d1c6e134838c89bf137c273869a8e33139c33a4715850e0c52382c37127191bd625584df0a4e1aae28f94308d3b156456b469389be144a348c0b928611a3e1ec838f06e231ea344c6dd0c1d109e1ef842688c7118c3754685825600ba341d2430dd91a06a1884df098d19be6c5856515ed19b62bf8da08cd7113c3ef4641906a198c4b046378abe15646d7461d800227c2309c001136d182600089ec8bef00a401582ef019650c22c2c0c7019216122fac19d0f65169638587008b470d0c20545a1a5761baa2cac70d0b69162e252883e80e3172436380708b0f0f64921924c8b0b0bbc016943083d71b1c0f5892a89bb120c1cdc39b10d5134e2218612899703d428944ada71a1bb2111c6c5044620d2250c833093b210433d44838d9a1964383446b8f5e0e4a233c6530cba365a231c60d10a5117e3dc840a88b31ecc917938e88af11742fe442f8b921974320442987e23492213c35d063906ee0dd8d98884b18542f544158a360e3a207c71d23c5103628d87688757114414985ec87471414311844309290e6e3db924c873307fc066436590a649321afc6250bd50d4e000893286a30a1c2f743418d8a47b2195c00111b10ca63d0863c862f1884246431180f2066a171c0b7016a0bbc01481ae85b70d7c18e40338d9a00ca159c4210e850a96030886e838b13b40e24277807a4d32113c22704ed07de0fb8a18853700dc43142998a2e203a13ac6450e7d061e100818681a3034437a422980fe020c7388e6f010239a49d68e67056a39ec35a86ad045109860da802b250a097e06485e684b3081c06f425187c6243a125c22d1331000e2fc8002846318c424a422d80fe02043d942298bf2183c2a7422584de0bfa111c7b70dd1087e367870683f7039c39341ed81a21c8a0f5c7a10dd5073e19e866e8007000c38d41c588ee097a0ddc6590ca636520a2c1451f9a1aac7e84145828a0eaa0c7c24d065e0a7a0bcc2070fd90556360842d029b174c01741418d8a20c208cc70f0d350396130835281bf046492740d787ce) (q (ReplayFast.packedGroup 6 0x19c87183d3026202540b888a8812b1b3c01a855500d245bc03390e3237614ec005811b018202cc89882470396101c88981f3020215c40d48773012a49241978404907700d42b889368ecf0f1c36c8540853b0a742ff47478dca0f5a004c4db049a0022396c0350aaa1c7a390c06900ce45bc1d390e28e3f15c44fb46a98b3e19ea005c3a711ee002a2c8c4732355150601a857f0afa27da26cc57f13c10906223880883e318c416b40359cfe28bc01a89fb03e228941208a2d0cb20e6c1fac57910950906032800113c618c412043a380ca0906282849883e300d44fd80670002278c31084f703e105ae33e808f90761ba201ac035144a023c4b1800113c6188473d408f811e0fdc4e140359cfe28bc0b58963006a24ec1b883f500e228a201ac03502d6258c0a483cb115905ae26c8e7f145e0f0c45683bd077224ec2ae800113c602cc0608247048200d4034806502d61a0c13482d706c224441d1826f1445136673f8a2f078622b41de89c3077224ec2ae80b30182091c12085f1006a1b2406280c300d20194516816b0d0609a416b83430ce6168432c81711fad05ae0b6816b1ef1090612089631cfe28bc364800113c618ac51183b909b224ea299c3730861136673f8a2f0dd2214c41185c10bb210cc428899304931eb41b988810861090601a8e7f145e1b240338065029222b41e783cb00021ba449d89e310a60dc431587ad14460e3c048811b08662184124819a811f00d41e783bd115a05244b140359cfe28bc033803521a6157445686c907860f2c4b1893b06e2090408d808f07eb145c5064241915a0f2c49d83c312c60dc473f9245145d00d673f8a2f0d9200d41e183cb12c624ec1b882410a66023c1d0c11b2489023e73f800113c628bc03485290ff21ac435d8a23011e2894310860a848300d41e5893b0786258c1b883cf138639fc0b4800113c61cb451786c910fa019c0328f550e8e491c1fa811b0336439410686210b42289406d84610e4100d63968e7f145e14c40338065115a157401a90ad112a09041e489c3042604e4471424180ce019473f8a2f115a15747aa85310e5a00d485680d91cb20004364887d12764794923846310a21aa401b880100ea15049b084d8806b019c0328f55115a000443e80c5018202cc1238241080e0f241de84131276258c86383a1065e036c38f903f006a01d49b0859121c6136626c82a48e3f06e4106811b03ae05fc7fa87670e3e244a396ce8100ce01a485c8e7f145e1b2429880c501820f0c1e5896312760dc41d6872d10ba1bac29a859121793a0603380691cfe28bc456855d2175206640c80749cff0f141e889c307ee258a73ecb2304d20b6418a43a380ca0e8a73dc06900ce1b7c73286bd0769134e32184d29cf3098c17741e9849a07a40c7478181461e026e8c6211ba11e5631887949c1b1c4493743ab8c9a0eaa3f7c6490fdd09de06a82769b8f192c6e341878216061a390c0611c1900262fc87210011117e22f83d89cef012403d45e98bd21ee421c4e7587c6143a739c3e30e0139c61f3850e86bf190c1af4e2d86e6217e090924686730ce442f48c98b9623224f2c0c7019219c238cc44d0c861c34283874f0d2a184438c84be915f22bc32186250f722794226843d0bde17a435d86bd0d5e14b40958e6f005e019c7168e629cdf021404584c49cdb089c7e84e6b82b61532716c2b70769135626a856d1c59279631286430e1e489492a498b8dbe0abc305443d8b9a10f2457c64308a6262a451c8af0abe158c45148af915e15944f24e6987c208ec0f34e6787e22a6a732c6df0c15398e30980011cc30fdc4ac4e5f912604c44804dc78b9e09fc2f546698cd20bba6d4c1ff249d20ae4158da91b8d3976274867486b30c6c18e835905dd396e09882350b72077c12c852882530f940f381e30252396a17dc2dd05f537e628e8df88fe710fc3f94e5b810e00ba3ccc6fd03cd13fe0458e5a840b13fc3cc415f87ee0fc45d44113840a044c0af425f860a078c0f3808704be043402b80311cb710ac01748959cb2415444a8f3c9cb339647aa8177215939660b5816d1ee9097e016802904be493a27ec0b509f9394636f8e530d81391e7238e50920f0fc463948fb920e23ea72bc1170d8139561c08383005d394e1c28387005d0f6e8c183db2229394667583ff192936a62bf8da89c9f25441ce8381005d393628b8583247d392e8f0802f025614a2724c0a3098521c61f8887097172e2c575858315c1391e1fb83f1190515460ae85509c8b0fc44c04e43817203241234e4186e60dc463c4a47948e493204cc09903c50e6e1cd88768f4309bc3d0478d8f1a130a5ecce4117b2159453e4e418ab2157453d4e3f8dba181a3b0c54d0ec2151a71ec631092138ee6488acd0292352a71cc2af027d38d62208503247a14bc28f8e350df6131c25f81d7242a16da71ac5bd0b6a075c90a84c09c5f00044824e2b85b2126c31f4e298b8618e209fc6cf027d388e28684989c3f140c2494e158b06385241ec653107a48da70ac517244d384e219809088af194422b4e118c5e1bca707cc0d04de31ba24ec823093936ae36d83468f1b13943c64d8b8c664742284c6d70e16492a27ec0b90b31033628484fd019919be6c58dab24661d4c3374d8b8ab215746c54af795ee15746d54d8b9b16289c57b4e0b8aaa) (ReplayFast.packedGroup 6 0x3852487cdd3121d288e6bc857f1b051f3602a87cc9343065c4d0447f88fe288c23c847508e23eca23fcd511d5211fc23d8fbc9d53467c2408fae9aa335448d04ea78e1616d2752c13702560532751c6490a06110c25f4ea1826a1ff274fc64f11e13a761a18e9b89da19fa74cc64723e53a5e91e86b1068d1a16324844d087a385c35d85cf0a5a19ac3424e95889a218273ec1491cf93a3e327839a9aff0ac413347518c3e219208bc1170ea214a221cc62b087130ee08d8d7e9857172c3f74c1b9d1e30ec61583ff077a306a749c46f1d110d46221862b06a13a4631586a49d1f0fc46154e8d8a3e399c14447438e1a1d0a745c5790735184622686109d1317042fe4d519aa246d238ac64b07be0d7438a4df18d8e0244219873910a609244284def84de381a6f6cded1bde19746f84ded8ca619646f64e878ba60bba19ec33d06251276329849d12c13a1632c825486430c8434f47618a9a042c3b0439186e60e42469c65911a53a0e1ff8bca8ee70de4426418384de208c3d687730bb5017e02f805d03051a96221853a8c031b4435286008e9702dc3a54e818ca62c8a122c0b101760912727c2dd12651f5e3ee82910fad292e1f182911c9d2616090817f14961da23dcc871190d02be35680ae8bd3191440244398bd21ee43ee8439130939fe227852c9cfb1bb40bf872b10b539de283869e939f1bfc4e74e678056006409e4e598a06131a72bd1cd0cf24672724cc5b1b89386e103924e9c0711042634d51944611f47df4d0997ba15c45ed42558b820952672c37110bd31f6328867a8a57111c29586bb10111f5e32585ec87cb0f943eb4ba78866126c3c0428f851e04ec1ce4919923200d2557c4bf098a03ac0524a2f8c9a3922197c64b050e0cba2c0c4cf03fa16024fbc9f707ee0ffc5574a2d87c2106a514c03908fa28923f2c7e5006e28a208ac1151cad28a693c8074841308240b04a2581ba01d2355c4e50d55288e5118fb508ee46a2511c46f08e63f22421c64706c2210a4fdc7390eea27ea50ec4291ad528365068c8d14230ffc6714a0d87ee0fc463d44a389460fdc1f88c7c82bf057c5d583ff177927f664583ff19c127ee2e0860082f705d40bd817d206527de7338a9c93c7305c5d9826f197d270e1f883f718f126860788e76920f0fdc48348e588ee11bc7dc48c98c922322094c6491385006e04280891341004e00d8085004e004c01289e313ee04a4470857111c927de49c857111fe24f2472c8ff11c9278e2ba857311fe2842202c085010e10124e1c44d1cdd0a5e0098025052d264e07180f691270f9409c8892852f0d8414b45a98dfa2402047c5a9011d1a8e35189931e360bcc78f499385ea0bdc7be4963829240d2045c08b010a130249dc3bd11091a8e78e8f7b05f23e62334c6fd0dfe0d844fe4017855e0d84323861b05ae0f0c023831d06261bf434f869701e219a400b807a857f113415f87ee882b25843c588290d461052489c6c90fbf1f7c4b049118ca61b14373883d0e5a216247bc8f71a1215d45a248f78ae615c45a3481b898e130c219849b10351fae3f585750ae63542471d23d0882147c34048ad82621e9a454c5cf04fe1fba43ec44d108b38dc37a878090870f8c1418314823f0ddc08f838e9077126c71447e790461f9c70d4253849a094c1c647e5849a0a8a3c1c6cb268a1cca3b9c6a7071909d6318836104e91a5654c826f16010c8619086948ed71b7c1da476386e60b741ee475d8b921944422472d868606a22f5cf8508f2451a25ec6150b960d3e324925486730a1c32585ea864313a419c42bb897a0882139c375071d093e06d8321049e00dc179834f057609ca0acc51d0dc205642a6471f8bce10ac018419b8a3a1ff429380570335152e28e854a8c731b143c545fb8ffa151e02b85268a83194c31d453b8c9217ba26dc507097d128e67283ff191d000e26d8002867b0cf417744a18b6a03d42dc408f9fce41440de904a807b023c33f403b807a0be401d827688d311a40be8171218d11a67a581731f5110963c185bc880b0f840f142e984c60ba21dfc2610571066e085876a82cf1ff438885b9033614a41df8209022f045c0b343d3974e0f645e440f7849e0bcc07b43ad971229bc10e8b5c86d71c2c2de40ed81da091a197c5cb08490c5e02f8061075906de32381b68317062c153c10b02c509b606d8e0300e9016602c829684ab19ec0e6c8430bb106be136938e8353170c25384eb1cfa176a0d3c65308360d0c469418f894218e20a8d2150a8d053e02c84fe820307340ff81af003a1e4a07dc05d26e5025603483168017002c06280c10b2e00d40348067012a1b14080923710a205442bf83d3237645bc87190410e420cbc29d85fb01f607e40b6814f04aa0a9a0a8c0950202002c06280c10b2e1504000806900ce01948dd916f21c63f3c84b81410bf6136c23480fb03f205b43f2921702a104063968095820202545044101806a15fc1e384a2812b15041e3400b806a1c7c2a083c7018a03042cb800b143a15c401a400b90761b3c01a811b018201a4033801d002215548dd916f21c614ec0058095037204f40d7816922260dac3b19271031e118a04ac6cf006a1554034916f00ce438c8dd853b001620ec08d80c1003a004404a813d035e05a488981f302020dac3ae92972492069a04ac0350aaa)))) (q (q (ReplayFast.packedGroup 6 0x27320e6c34306c2295c0e6867e883329042e08065000227c424c80c3016601a42ab841905ad155e520891f00ca00044f88499092e10cc08382690bbe20a42bb81a30a0a295a084c3f5046e165c083806700ca16ac30988c5148218c416885c114ae155c48f88790211155e08382370c260b2c1688597118a155c109893711d5155e11b86130b560b2c168855682df019c032817b1e8a05bc79745578b2e231406080b300ce019400e8011126e08fc40b813d08821d4c1dc8493141225dc2818149006a155c85646138c6616aa084c8b108d204243e784ed10461f8424945ab87ea08dc000861d13ce0f341e282d105960d4c4ac83711c0e09bc482893706570d4c2cb8979020e0304059806700ca0074008832a87eb08dc1fa862b0c5218721fac06512160fd227dc06721c90d1e3b3834687eb08dc00081070c3a0f1473042378b2e000436383f509f616ac374885d0aee08dc4bc89e70c26218c1638287116238ba431c06900ca0b5c43186088c270b2c0008eb113cd08de309862b07ea13ec11b85aa9163041c0338065069211a40d142378be20314061867309ba196411b8579109627fa431c34302d513ee1fa8001116213ec4f3898110c6385a458c3f50b2e00044c088bf12f2111c45849818c6218944f348bf8b2e041c06080b3117e1ce44bac035048e158c10e9132917f000422689e68e73019471145ab800201944f78a3b0c56242a1fac1070b821ce4429882313b622fc1fa8e13077216ac1fb89748b570ee439c88530b821b1c4c084fb80ca18c424b43f58e72216c27d8e13020e165c00080c10166019c032801d002226fc4f78353061a24141fa8e37065708fc195813d02423aa444a43f58b2e00042768507006a28dc005856307ea16aa6fdc5031399260600089590a4e14543b989809b1704e429748bf8b2e01944bc88bf0c621f8424b49db8e7221643948853104617042eb86e50be201a403286770c5a1764134843311a60d0c16b8635092613b446349d780d201947028f92937f26fc4e6c0d3001526fe0328e1e8b2f0f0c2cb423780ce0e6c11b85350a6e43620b5c6c702d526e61b0893682d719440b5495f8c9e20fa2cbc5971cc5246608d82be9197215451a461380ca37ea2cbca2707960f543098065102e046c22084930a06246436586e910a61eb43b485971195254e1a1893683e301a403281f0926f0f9c051864d0639239688d83a72159184e30985030e43019422084928c2700d42b8895e8b2f15cc49b456f8b8211742ec856f006515fe3238e728a1301a442b423780ce26fa083c237020e00d406280c100d2019c06989b90016165c2bf83c713b615540a087210cb2254c30989cc820f08dc28481071371184e1bf876a8a13239411b8677018a030c03385090c2617c432c8673137f46fc29e90e68c27019c30990e50a7a46f2309c9cd0c42184a284c8e5046e14244ed86c50dd621448f386130906275c38345098cee184c06280c30a12273433986591b1523964df88e513b526fe11b810713721b3c374885123ce3a3c2c189be9d1f08dc309839b0906275e32780951399239611b8107137219dc30980c5018614244e686730cb2019c31991c30a7243aa083c61300ce212c27b857911ca276c385810691cb1a2426e89cc8d1301a47478688846f275c47282370c25239601a8571137d08de286861300ca18c475a4099846e02622c8c6c90d9625720e2c1c51f9a16448dc41c5838a23947e147c386f20dcc60b42df8c920b7a313c627088e1f0c37944f18caa13c433d4ed38d62494a5bdcb7b0b062dca768d3ad06290e6604383989d9f46bc8de846f23953b3603e8083200519e68da867923193b2e3268e589d9344d489585f922393b1e2de82030b6938f62868e3c9d8b1ba4429883302d60bcc31d4ec18d8e194439c875d0eca05ac42c80f70e52038c33d475d8d8e1d7275fc69f1a7d35de69883f11aed1446288869a8d3f0fc467c408f88ba023a298c53111f6363c2ab8adc81271c34283869f098603a4049427b8d7e147c290827b07c9360647d8ae91b0215846d9417984b205e42944207840e1394927802b2861024e2618093097d3af6051864d0d013aee134938e9d73148409e4eb78a423aaa758c7c50d761fba6e0c57318bd360e2b98c5c971315cc6df4b69971215cc6e04b3f96d215cc6c1474d968e048455b46978aea309a19ec28706c226ac34b8dc70e9a12e419e419b83360fdc59f419b967e066c1f383f11d6116362c685509d5f05cc7964a938dc217ec3fe813d021620da52eca5d0ae62a4a754c21302f63cba0cdc3e70dc20f8c28e819a82bb16340ae8548967f3abc1ef83e307ce3aa43fe811b1d6e2cfc2b98cde9d6f161c5b185731ab53abe1f183df07ce2c6e7578b1a9d6b12643094eb198ee15cc59442c19d620b02759c279050a00ba758c3f107fe2caa757c57318691286250823f0b713aa628e8ea881cf039c11f49fb8d8e27ea756c21d04262d1a755c0a102793aa636c819b83361532171c2e3062538560008a368a7f145c2c1853e8ef7049c099802e8e9b190c3a647718d9e1dea26dc2030ee1059e11e816686a319341a8428f87c60a3a1b1c64509b506de1b181b68bf714742fd4e118d5a1ad430580aa86b3191c1ac44d18e123842193c4d1064d374e364876c84bf1be412f4d518d9e) (ReplayFast.packedGroup 6 0x1f6a1ccc001073113de00087cc84f7000413d44d980023aca24cc0010ef511960008ea486430004190445780021a1221cc0011495109600087d684570004115414d8002053220cc0010ba1053e000814e87eb000472843e580021f72105c00104150f1e0008438873b00046fc4359800213fa1a9c0011c950d1e0008e54819b000406643458002394a0aac00102a90cfe0008792865700049084305800247ea017c001005d08de00091e083e309a408a416f8c9e38a20b3c64f107504be09787a6829709a4213414789360d8a08ac35d126d034e1868bda80a7014c0fd40cf846a1e9a062c64d01460c6a060c7290e5a19f2059c0a303c901a6420883e80cf14c46c040659b52079a01ac1ff039608fa00fc0a30f4e07941ac80291b5100760858160800704540b0400180060f44000400b8b92115a000c01d0002002c03282d1092d0076220800080231c4491540018002000c008801f04761c4430e83e1046e0c141a384250eed000600183c906a600041de89590c3a002c1ae8e2f060a00441f0801f0e220074380401f8c3a000c005835d046e0c1401a83c9077a033c00089791c5e0d4c4ac8563003b1d24060401180060f24008801d046e04f43fe8011003a08dc1ce813d003e205c4bc401f80d2000c1de85910016104c008801d046e0e7409e8067003e2572033c06700ca007c46d893519ca04840a3401f8aba007a034c011003a08dc1ce813d0016000c1ae8067118a23ac5048949024201a416883bd0c3a1a944bb8e1d12c501a6163800a80b7157473e401f8006019c03284131129002e11b800b00b60e74032806905ae125c527801f08860f1c02c405b80160e741958003060a01a4032801d00220b5c13483bd000218741a989590e0a0d1c069884b0ffa1ddc09e84b707c24802005c003079e0e741958dfb00b6000c00583e1073a0cac18282cb01661c440b787011d620d1202dc61d073a002c00186210c560ef41658a4112ee0cfc49b8e1c80170e7419584ed0006019c032801d0022002c4758949046e04f44628121077a0b2c000861d029625dc02d81f1128a293452b87b10e5219ec2fc8f39211205d481d400b873a0cac00e8011046e04f43fe800b02ce122429740b380060c1406280b30a2634343f1432b8e420caa1e3c003060a06ac4e643a38a2a14a219fca4d14322522195c32b067e18740b3c7fd00ca000c0b3839d02df0d1c001800112f20d4c4f0816f077a25620b7c6c90002000c3888ce5029223640b78a2c873b0f24001433f8656000c38885bd04760cfa1a3c3470aca15644524347913e15744f04345905a191431a433f8006007400888ee8657000c01a80010c3a0f3c1de83c912f2256400583530ac61b2c28e8371111a000400183bd12b21b2c1e789790ac60f241a98ce511b214b4195844d126e279c3a48e2e8657000c1e789790ac600041de895907920d4c170c2690e0908de1e78002801300241ce4095827202520e6c139103a0f920bdc81d073905be001820d0476261446c414b80d237f4834414782f63abc0b741099ed6429c0ba9122820f0b8443240c38ca220fa060c64913cd02561f280098d7e14b2001c5970002041c18280c5016604240a580c105a2051c04a897913d20b2c02d800909da144c06189e10d9247942ae803d10b20d241a2834d0e52241433d864d126e000c19581cd0b5a39ca061c0010186016a04ac1090182188404a400380ce01940018fbf0a7a3d52001c06900ce000c8b190d3229205243f2400380d2019c001853d2175073603480651f9e45bc00191ba828f27bc3108a4880b7187c31089f08013000408480c100b6002404a80c30c422782061c067109613dc2bc8688812b041c1f8899c80b7185431589e88013041c0008e450012030403284930866188436486e910b21ca442988230212165c000806900ce019445b854f146a232c2ae85d90cfa19ec2e385c501c6016c7df8f931eaa13340a38e3080b7019c02d8037144a2064398814325221c0c8694009801218243278109012a2912004c0c10d921ba4429882305a204242cb800100d201940e6897913ce1574510878b0186195433c841f08ca00249de8f9322da1cec51440c381820b44374885d0aee165c4bc88b101850736032849308661e2c3108a3481870304374885310660b4400089e7120a0b2c591878b1c520b64219849b0f02063419540c1829603040618069091a031433840c18212000403289e9093203040848107078a0fdc4b540c18a0629342cb88b7020e03040598974829704240a580010c3618c44f4414b8212052c0848001039a1ce44f48001020e0fdc73d8958839b165c06080b3006a091c1d1861d12f238542b191328297000419f89e90e720d1a084c109039a052c38486f30db61b640008107046e1ce47304237800200d41e3834709b1052e0e683c507ea08dc08481cd018617c406286730b2e0304059806900ce3b2428482470296106427d90bf0bf243aa27dc5391be9106603380651f8605d486b42378212073406185f1018a19cc0338065078a0fd411b84fb02fa3d621fac597020e0fdc448423782e605c44eb41cd82120fd411b85970002041c06180b300ce01944f888c51482073420c821d006a1ce41b6887908d10736032800113e2126427684970866170403481cd05ae0a0c7428a570e72)) (q (ReplayFast.packedGroup 6 0x2b9a009c3cb00250276326809d05b5006600c80a100ae1a02009c3c90025006e18e831b06ae0bba009c01304f602a428e86dd07c60a0c4a8864d00361024168824d031a0a3c0a6819e81531b9413d861b00260ee4326801b065e1884398828308120b5416880a90aca27da054c3e312a2193418e80a1029a1b1437488531066063449b816305e20e242f880a9064210cc14d89e10fbe0e72190c2d90c9a149c358823706420b9c24d84bf130a183a14dc64d05362444506429b853638ec305c3f118fd0c8619089e10f3e0e7648587e0864318f49cd829b87fe27bc144c5731699093635f8288815342dc86390bb1eaa0c9412680a905350ad60b689f6833f1b0415a860e815302a40cf427b8792004c13d84090c9a006c1f1828306420ee419786e50e6225441ce80090276053429386b10c15102614193ad057a06321cec64d00360f8c141895107720cbc219843b089e0d1c017814d055610241ce8e111c7d10260b186c5081215942ac8ae30f162b9a204d0e522e20e9c50687df27350c863238361128e011c18e427b8792004c372895d04f6258c389427b9cea1adc91e40138026185446440138772004a049c5070c8a23fc190401387960f24009827b0dca25e433c87310e421b1441e86e710a620cc30d84090c8a1cf4049864f093628341608e290f2715cc65c44098d8a20f4373885d0aee214c419870d0c8a1cf404987930c9e126c1a1840914220ffc7148ce68813102420546798e421c3428687ff0b6a091e2e88096842b186c4b1401384f60e24009867912f209ec30d8247048644cc4fb82c1042a084c4fe424792c623ea009c0b10176091c009440993e227da1a5c409226509ee1dc83c906961b1437488531046241c4d58893027209ec296843312c227865048cd6935726ac2b989e094130ffc69649ff95e615c457d49e19ab232ec1f58d1086970ee41e5834b13c21b94398883d079203dc1aa49f184260b0241ec5590aca2acc1ff8aa086973a844bc40f7a46e214c41986c50ca620f4506815f16460d2c6cc834905ba03da4f7c3ff1a1d27a659a85731969279e2b98d56872b2c242b98bc08707299c2b98ade87032c1c2ba8bb285130e041c183951cfe0a2401747d78d961b9c42c872910a620cc6cc85c30ca620f42a083ff0fad278651583c90c4227844aec50312b9278647b83f10fd5276e7058af68ee3194c3b849a993522e1c2b88b7c93af0fdc565429584923202140c139012a14b414a8280939b058c15385210a5126fe6628575167526ae59d8b6107d62d3a4d4c575171126765c685731b89264e36486cb19552626220864d247a205c28f85211d561a024c2c4e30ce11fa622389aa8893112402a852e8cdb19b43f44981a71e1ccc63d49479da20b5a49ac6c7126921ee35d894707c9131e3228505088221ec26349798dba14743b087fc92ef1c1461b497584262a924b5cbab04de32324b1c50512bb11042484959889a14ea4a4c3e30c8e210c141836106760c7416b83cb008d24d636486cb19591c6e38d893692672cdc48fc57519810cf6323833c87470e8c4264281850208da0e6c1390fe6073429485210609242e1fb8ccc920f333469183eb1ad124161ff8c2c8aff15fc42182b5856a00c2477c04705ad23ae2ba8d5c91b72cd42ba8cbe84bf12e412f88be91b348ac25c8e688a47148c1d6428b85163ac2405c6491015232e22385270a76147c462c52111610f1e16f812b078d22fe38891ee916f192c0d548b1851a09f4017412d8b9a173c09648a58ba216ea44fc12d0871225661383f1186d22462238860875b1b847354219875a084c10c8af8911b15d46af480b889a202a43cc5cf0931219639e864510ca024a13ac70d06cd08c62828645088209d4263937b0461219632789a890c715d45bb47e98fd236fa418c8311b1902d605a8a169097151c017483b8aba1594676412d827604b2416c81d0a52149c21d8498903b147c11b8499089e14ba2a3c5470a510c862ca8321134d1cf638686450e791f962b98d9e836b15cc575410d821a06d23f1c6bb08ca14a2096c12d005d1f865ad85731aa50ac61588e648fbb04ac00047db86861b6a3ebc9930cf51f363e387fc8f27191473b477b8e1e1d9e11d89888e93288c2be85831af51cfe1f3877c8e771c841eb473996de15cc6c447318ce633ec1ff8ca48ce719cc2ef83ff0be519ce33986a50e621ce41ff8c11061a1a840f88bac8e730ffc64e473199e6308c18686a103e22efa339c73107fe19ca398c7210be51cb616e8e808e43224c33cc1390cf119ce2ef8c730d9619cc679470386ba1b6a2e3c0a30b8d1b6e388823b145919ce09c81cd0a5e09a433940c18ca60302352c907190a241c344c3ff19b51a162ba8c448cff17046f8467984f614a2339c43310a9106628e84188cab08dc294461d8426068a309cb410aea33c2304c49b0bf30b743cf45f3965a15cc64c45df968215cc67744fb89f6363a2e8c0b9019208fa2e3c5290a42019603281e48b5b09a428445ab989a2a3c2ae8c408b2f364c56b855d1af9164621d802e8b173a7471b45578e661da4134811b0a1114e621988810be514c66c48ad30aba35e2289c2dd0ca224cc2c5883e8a131e9c39f893689ff365c60d40c587ce03121b3ce5b026208d429784b90b79082e1b3820a89f715d45b740018002) (q (ReplayFast.packedGroup 6 0x10cc510804510661e9442c84e100e20a742e4846d10b61cac293852f139a145408d87731d8204ec07d817b8ae62b1a09dca6316c20524107405d96aa15cc6a1405b827614e404e821b068e24d40bd805d0dce216439489cd042215cc57689cd0292084c02d90ad038e07043a585d11fea04048504211962629b406181491726083e31890e4830315cc55a417b8dce2164394817b030210e20bdc6e702f6214a0c0c631098d05ee4118961086617242a1416b963e15cc627416398a62dd44a28ae2827714e404e821b068e107c49a86e710b61cac1f1828312a2058c1fb837b02762d6c565814911d60a0c1f1838904a205ec85b8d6902361d740b5824f030104ee14183e308da24d437388531066208c51089610f4a10cc022837d0276298c2ba8ac882771b9c42c84e100e20a7442d872b10a2200409d889301f7052402d8181041e084407d413b82762d621bec82312c210cc2e4893504a2149c28a87731d8233a21bdc9350dce214c5aa8d4706f615d46a2437b9046258421985c904a2149c6a685150ee63b0202ec93500b901c62e4865f08c217f202ec6e710a6208c5108961008a10cc41987a50b9211b4293852f0a2a046c3b9807106fa0dec02e85ef956a15cc530429d8b92198414e45438a4e14543b98cfd0ae62d0a20fc98901390d1e488821b0b8214e449a86e710a6024421985270a2a1dcc10ec2891a1d086e04e8539126a087410d8b5d0ae6355210dc5a3068e1b9c42988231442170c4b080450866153c23686e710a6149c2978515023621341be837b00ba29bc2b98aee80bb1b9c42d872b10a220040a4805b0a86060410d841f00b9168e1fb8d488aff15d46d6421d843a35b2288ccab061a2eba229c5c512c110fe219835688732fac0618db8874b1ccc0b38768813b0274372873a868f0fac68f421d87d6349a04ec6e5013a0f5a10cc6250a75059e1348918825b189438c409d85160272074c7ef025204b415f409d8a72027407481670aea05be2b98cb282cf19cc1218b2f166e2cac10e845d225103a604e80e90fd504ee4ea8b5681d302741f588f6813b027429c89350dce214c41980e9273604ec3868167190a32346478c870b861db432785070c8a38944324167926a1b9c9cd816f10ba15dc42988331046128c33985c90e1a059c5538cab0a0e191410985a31ba5059e4b0843302ce29d41b186091535059e386821308160d0c283864506c6059c34d416f926a1b9c4298833160e2cdc59a80910a0e19142198b290c1212fa09dc9350dce216439484e110a6208c339894712c204ec0b78c8f1216324a0b7c9350dce2164270872910a6208c4b0885d0aee15cc0b7890b197505be5db8aa90c3a334a09dcb3b165e002c59b40e9813a14e410c834707ee0e9450889350dce214c41189610866170c419857319be1dcc28a852d0276191440c8363014a126c074816f0a2110961f58ab8874b24d42128b5316b62d745aa85c30749109621286730b920fac5a1865d1ba510961f58b4a868f24d4373885909c219cc1fb83471226172437388590e521384429882312c2242c6a683a58cba1db21a3cd6f0fae359210cc09d0a7224d43738851100208641a38d3d1a9635b46b38e3b08ba02442a28543086615e428a88190e864ac42964347868e0e941f58abc874b24d4373885110021b941f582130e62349c6908d05012211740a4805b0866150c08d85150a590d1e5af833b87d62d3210cc539126a1b9c33983f710b213846a58d6d1ace21cc6b9409d8a721b9404e82190c4a25241eb42198dca0f5c04e83610c8e14e449a86e710a620cc141894910860f8c16c831d008e0d54128831f04320cec4be891e86772cbc59a8b2d11921e7c219849b0d1612fa10cc09d04a20a0c1f1895102c614e449a86e710a620cc42182d906760d544be83470486223410c88e4868f0fdc5ae42518c8e0a0c1b083e3063a1c3440280310afe4cca04ec6e507ae027429c86e5050e0e9412886e3084a10fc22985e308720d1c29286c105aa0c7a212c3e312a2109409d8008874b0944325843d1b8e17bc229889e813b1b941eb86730a7224d4373885909c20e9404e8947999a3324665800b195502761f182830ce61b9431a89350dce216427088531046251c4b08433001204ec04e807b1cd9251e6688cd7195e21ce2e08872874b0a0c1f1895102c619cc29c86e50c6a24d437388531046251c87289750b86258421985270a2a21341d28e6d058645c24bac6e50c6a0f8c4a8816321ca0fdc71d4947926a1b9c42c84e112220fdc6b289139ad2002c6a349118dba359a485c6511d2631f2449c11b00110cf6312833c803f0f9c00f45118e1a144204cc3df013114fe367853e8503224c14047e98c461fa20e6c893039920662838dce89b703d426d41e980fe3b32030c06103d1017602e88188873094421c49078d963392464c5591225115e0948456884b0944212400b8da2002a427c823061a170c4b08baf175210cc41ec6c904911ffe15381630fbf148429646dd87d6348233cc3eb151517c651085c5886609a41ab453980261d1a204cccb061a2ee21cec50904d226021abc0c51c561e02190c4350b8a176216dc21d0aea25d210ecb33043a297a14dc5c310c90a3e37688530f5a208c2e1853912c109ee4278b14849b21bc4b0419f9b062c92054c5650ab2) (ReplayFast.packedGroup 6 0x16542728096801301c40048007026a14bc365809080e3002403840ff8b861764473843080e31b2c038811b0a5e0246219878b0fc101c636586e910a61eb43b48b1a8013001c74a800880831bf41b34009800e0f2c0038009026201c406780410122156433940918d9604c403886e710a6216441187ad09c248c413a852f0ce610cc4b089cb187235a46a9891306e20e346b28269103a0aac41382d911a901c611a83110fa2078437e896c8097012c3aa40098d96001c03891d900122332038c00700e204c4048844d057e0a041348976812304c422682bf050209a43828a5080e31b2c373885310661eb441180911aba170c4b08a21086609a404a835700e1024650686cb051e36643c58269086615c404a8c3480132184219882312c222443f640078012001c07f8aab0aba15946578ca10eee25e448e843319a2024466540ff800e03fc1fb8acc81ff03fc004856507ee001c69e89790eee35b448e821a82c7306c08d89d081ff00242ae800707ee352a074c5731b49001e003887f02c5001e00380e9154e058c0da851d0e421ff429380ff1511058e00380e902c606d652f85731545058e074800700122a842aa8aa50ab238d454f40e981d2002400381b510fe058a0dac0e90012159400381b502c715745978573194d03a600480070aba15942b180e9039a21fc0b141cd9952247464d40e98012001c2b280e9036b1ddc21986390ea63272074c55d0aca158c07481639c6a325a07fc11b08661052074ccbf195225e43bb8e131981003e39982691d21001e00480ff000e06d443f80e90516003a074c6cb0dd2214c3d684470a4e1fe4088851f02c604a407441b5800e03fc00481cd049a38d443f800f801e05ae3c182691d61003e5488559151d001e07f86cb001e1ba44298823000e1474293843312c21092003c0ff0012001c0b5800901fe001c0da817b888208420b1c81702361da452e4007801e03fc0048721049a38d4003869d15c5001e0038678801f03fc56580ff001e29e45688a8d0e4205ec53140ff81fe21fc004816307d620ec004800f0aba158c07f816307d60a4436586e910ba15dc42987ad0ff2111c08d85270ed21aec088851f101238d414e82db060a084c2b981a31b4d0c1646e80e9860a03a216dcbe70ae62c3214ecb1f18ae18745cf429190fe33fa0c0c7e516e5058e07f80090aca15740b1891d0d11058e3658d330ff2046c6a186e910a61eb43b48c330e4215cc5aa40ff87ee058a020cc33179a2b446a3400f801e010407f416b85b61b942b985310ab22b7a07fc16b01fe275c0b586cb053a0de40c040ff82d603fc3658a6d053a0de453041b5852215d40da429194d61554533416b87ee003c0208163801215943398753001215743658d47053a0de466e4041852203a2007c0ff001205ac0b140078d961ba442987ad0ed21e0c02088510f6a0dc418b88330b861e943c5826b000e213408f857308460fb400783f3091e156421b41638d961ba4429882302c62624547855915221ddc43f835482c71b2c374885310460dc4922811b0ffa14bc2198961089a058a16dca670ab229920b1c7ad0dca058c2ac89890b2d05ae00485650aba03fc36586e50dd2214c3d6816b10fe0d442d5894516c905ae36586e910a61eb4411816b0eee1ff4219811b12c21da44c48c4682d71b2c37488530f5a058c3c584330a5e046c3b4816a81ff1c841fb82da800f010437488531066170c3d2878b04d6213407f8423000e207a1a3c6e910a620cc1a3424d8d961ba44298823049a2a54495855f0a3a2a3c293844706ab10cc4b08a96849b1b2c37488530f5a208c3b4811b0a5e1ff447d824d088e276a1a3c5c30f1617148f642db85b62a341b886cb10fa0a7456542db8012159416d83510d490b6e00485650dca1cc471a80090ac615743658c3719c21f0c6a283a10ff90a7637488530b861e2c473884c85070afc3f7826d826e04ac1f242519c6e0d6451740fb8b1624da009c43302362052004c355001221fc00980fb00121bb44298823049f1ddc219896113d1083e46d8381061a083a07dc009246a1d1a02ec2dd0cba2c8a009c3f700ba1b2c37388530f5a208c0048acd01f62d7c4a28c1b002635b43bb84331c320a2c6b340fb81f601740098d6d039a362c10dce131acd03ee365805d0dce214c3d680090f9a306a02ec05d10fe002204ec62508ad01c661b873717a101763a383f70026002402e8d650faa354a02ec6cb0dce214c411805b9a6a2582004c09d00ba016c07d860b00b601c44f480710e8e03ec02d809d0a7224d437388531046258421980090423257428182d50925063628185270dfa1e3c35585b4801324d437388531046288442e857710b21ca4419893300120e0416d80c308160bcc3cf849b011a26fa004c3e305e224d43738853104625842198a21008a09a4236885d0aee216c395883310b20b6c004864d0816046c1a18325031a06a416c86510f3e09b424d8185011a2ab2107cb170aea305a0e3c5c308a503ee02d8539126a1b9c4298823153a323c6488c8d1072258421980fb1b1604ee5958573191103ee373885310463234510826912c220cc607896b087e2cac7168c7080b7016c038c09d0dca28ac1eb405b813a016c02ec62b088e125c164853a80b7027429c893504360d1c02d805d0fc21b9c429882312c2))))) (q (q (q (ReplayFast.packedGroup 6 0x493442987ad0e2215cc65c8769038206cc287427b96720ffc5a641198676101c08c827b249a214442986c50ae604ec5f985c30f1610cc20f83ff04922e5a20fd24d10a6208c51085c310b21ca44198bc91732194c45d854104d6370c33d413ba49a214c411830d1836170c510813b120a307213dc33b083e0ffc21141198676046211ec4411c79046608c823d04f610dc212423d8232108c11e8424886f0c342ba843187fe305a13dc27b0aea2f0a13dc30d0d2d08f618683ff162d04663228507047a193c08c423d8a0e191492688530f5a0e6c0a7857918361d0c186823d04f5109621285710ae62c42212cbef0aea2c3a211cb09061a2c6220fcb07061a2c5a20ac1a1077d0df61be830d12550f8e2e983e28813147c62843f59da6189a1f9c3e70b8d0fbe38888d88413061c10485b887db18dc41843e58a2e14ca136c6bb04da14b20b0c7df02c10f8e1c28d7e875b14741d6813c81df03bc18e43cd85ca1a9422e84a2879710b412e43b98d82099c11b43a184120ed212ec25d0ba90e7608d805087030e0465886d119a90e0636986d51b790df61be85630aaa29f21beca810aba2fa21bdc99d0aea15c45c1433b87720cea0bbc17703450de636486c71b6907ae63e8a0303d50d5633d84ed029d0d462838e250e790d2e54083478aea296a19dc3c9079a001c7234335938627f2196c6450a0a380a18bc6f509890c3e026807a822f080408b423f9d8e08fc2de430b8d261312047c2c10d4a0b9404784a285cb1ee41ff887119b90b8676782e1235611d48d242e188f611c48dc42db958e15f4564429d8ae2378214ac56d1f8d06c60d88e6c8517348c1ff8ccc80cf0a2c03341bb88ce06ea145c8fb051505c68998fd102e24392113cf87229a11dc8a441b1844e06c2149c30905ca11bc180428b851615842a98ae885172bf42ad8db2849f316c127425b8292331a127cdb10b06392210dc51d0ffa1b643b0420f8c56232a0f7c3e5068a25920d7c129089a21ea0c6c7750dd1014602882be81d713f42db40518252113432487f30d02014400088a9014a02e407594312441040e38685950a0e0d8c76392f681cf1c344d3850702063b1c073416f8b9219743bf85350bf9058e2b2855915c5053e411883312c22804714413b8d8a194c762412f88820632081c5070f1a165207ec80d029a0fd2004c647001103de49b80c5066a39e2070c79f1646108426b871680970fc468f403d926e112c71b8a2f04b617dc0a7400986c20abc30d88ef0639001e004803d000e1e4c59c4007800e3a5400383cb007a00240258007046a306c45684088097002401e8cc30ae232e201ec21b000e0f2c0048007007a493442988232466093a01ec03d001227a40038009009600f465586c90dd221742bb88590e5225a44b38c8d0b3605a40dc82751c6a033c6668c9d176a068c278883f23ba195c070812e807b00f43bb8091886618e201ec009012200f4429882312c210cc025800700f214bc098829d0be61b1401e88531046258421988510b86213c07e82110ab203da048c6c50012012c00380cf027619342e186e90f1647b4429885910a210cc134852f1cde149c35b86bb0d7e147c40e868101220634185830f0be6099c07e8559032a0b141a5919881fb304c1248c74812319342e185e901820a5460e404b8096001c0488009000e040c07e804a825f07bc3a240fd80121bb442987ad000e03f409785750ae22cc2092c129057e1fbc093813307c903f609882bf04d203f42b88c17271e31e207ecc1500b74e3c63b404b800e0f2c00480070206016c00480070dda214c428820f01fa06e40b492330096058a07ec5710fee278c6cb404b8f761eb40b78c19176a31ec3478763035e03f409283ef009505be4278c1482c732344278c0e80b70024003805b0207040c09785710aea2cc4081ca272466475a02dc10300b604be0b78b328207040c376885d0aee214c3d68131051604ba02dc57502061bb442e857710a6208c0b186c90516236c02d8b2e85171b2491981310a1224b465582690d41058e2b8857502061bb442e857710a61eb45988131025f0d1c1ce8c1882071bb442988331046322c64685750b86040c4b085c5165500f637486c90a2224b2004c03d000e02440048c1b0d961ba442987ad0e6609a41b8924502360afc01ec28b001200f40978c1b0dba0c341f58bc6825f00246b3828b001200f45ea830d183500f6004803d025e0cec2b983eb1a1d04be4f38b5e807b00243658007007a1ba4429885d0f5a15dc2ab83cb183500f6003923300121b2c0038d4b007a358411a812f02c61e9a01ec5550079067e15f844d11520a4c000403d8012067c6b986cb0dce214c3d68007144e0f2c69e8c1b09e600f41a1871a833f001c9198009000e352c13a8009000e35842aa81310796007c1708c1a8013002443f800700120b6c75086cb0dd2214c3d6851d0a521ddc08d84330ed21e2c0cf43118112021418d43058b8617c43c542db801248cc003429d934e4ac440c412f846a04ba147c7a51c521e7c196879085170f2c00342818c92110c2818e59049b4dec249421b812e001a067c131019d01e62818079092508466e08b2680130fdc00441cd8d0a2c720dac129115220743e24009800e002404bc649025211343e289731039024609a87fa80e31c34286896d097e) (ReplayFast.packedGroup 6 0x114c5dd45438ae22bd21e3c643078d1506267832501c613ba29dc33b0a2d14e642891e710b21ca41ee45358aea29a2298c3b70a2f145c1e28a8907a20fdc546452b8dae1d4224fc65910e6127c33d4517953213fc54b888f082110962128e4c89ff13fc5468515877a026a288c055022102fe05e80bf0ce914365e583f117ad114e2298cce8a031024425418f8ca619340c7434f9836393c6134211869e1134094826c836b140410840a580a211343248133081206d434080a50d222aba280c50118d6052c61683f1077a30f2280d24d10b213843628c1b0a0238d443f8c4b18ae1d6c25e8c6c8a0331942b88c5e852711b42f485071032011c14944ff87e22a2a27ec6bb0bca14b218ac5831aa507961f380a303ca03120c6c6c7031a17fa039c68700e60c52271c4e3092113ce19d813c884310843ec44f19056052c3364111827a0444293418f8b86028c40d84ed031d117e17d88e90f350f7632986a911e507960f282d90be906761ec87ab26ae0dcc1f380c5126e0b641a183dd08be0674106877c89671e3445289ce86730a1c75840dd8c961adc35686b50d721be4143833901ba00c425982d1063913be2c093b089cb161492744c79a56131c1f88d7089bf1c3c74c44c7898e34aa265c8af078f188c1e344c7877a0ffc66a44c58d9e194c44140dd8bda1bdc36040d981b203748554237826e08da24ec4c716da13146ce869f1a7e0f2424e869f1a7e0f2462584c51b3a493442987ad099609a49c78cf889971a7c69f83c9189613146ce8cf91232161a263c5731b0d13162628ca307fe33e2262ccf907e20f0469f449d9b22312c1868be3093a09a45238cf8893b028c32684271d7d123e247849d077a34ca260c3d1097f0ef43984069830601a224ec3f119d9123e64b83ff19d9120629a853d21c9089e11385eb090211d47c0448383b20fa223dcd4107e233ea191ce83177500fe191803e88e30d141da44678d4213fa0bac14b0c8a05d435d84671cde11be232852c88cf052c0ba86bb24621104219814b02ea16fc3f188ff114613ba0bac61b131505ce0b981751ef1114e13784528233141c386864502321a6a230c26f0ebd115e38882a083cf04c4020823503cd114e19d8c1e881b2a1c16e8ac0824f10340938b8e881b0cec633851d0a4e10cc3fe811b10fe37749188453198e115c2068828824f14742a3812706761ff408d81b9027a1184414851b08ce0f0c663446786761da463344618a3a1182093c7fd024e147457e8453198e0cec633812b171e25143d884a708c321fc29384331bba115e4b08dde88a7148c19d8c670a3a149c21987fd023621fc6ee8547081228cc09e8ddf08a62ffc26c8457018a378416c86530c81114e137845288af0d8426c893688a71ea46ef4445954a0fdc56444438ab60b9221fce43099510f60b690d281db1bf43cc81e503fe03b221cd34507250eae34a8a8684ff09fc1d5852684ff192c2e7827f0bd90eae35d83ab046d10de36f871c884b140424142418c86188c120852b087a21e2211c6e710b21ca40f5441f8d921b1c6d644138c2a172c4c5441188123ac446287c485ef0bdc8bb44058bc609b21e9c507139d063e24e8ba7031d0df62048353089e04dc2974355808225ba18cc6e50abe15c45698753121d0b4e2ba85710aaa2dc2166c089010a0c62159ce87275a3992155c2690236007a13cc0a1088a3b2a12fc2d3059a24da0e2c65306a9032606380c90ce906ce91e8eb9102d01e619d8441247a205c76580791d6d06c613c82850fba13620a5c00701370cec04d413b856638a204dd24d10a606c409d843310462584060809b0c9a028c1f086c5029607940ce81b3082224dc13488548297046c0a541b18182026c926885310461e9c08d813b086625840a5c64d0146306c0a5860c82770304422809b81820f8404d813b0c8a1c3c3ab91f10a4e104c01884df0e3d04ee212852f080e4934429811b07a604ec20f83ff0b0e2e5a04dc0c106fa1dec04d8011096e097a04dc0c107c2108c202809b036214b421b80010d621aec4f282aa83630df438880c1036e175c33981c50e2206dc0d841c585a21b6a04dc37d0e2203041b383e1036e175c33984230dca18d404d84391cd2011c25d81c4813722fc04d81a48873175c372837d0e2203040db86350ce606c600889a10361026e04d807a86fb0df4212d24d0866214c411896107a50df63bb837c884704dc6ca437d81820f841be870f25b90df6060840507c24934429882308720df46ca83d3144225841348433086e14b400080c70d7e0bac3d143d39836060c4d1437da49a214c36280c1023604c41be842510a61eb406083e102760f4c3298422887349344298823087221bc70c89610276301a21cd24d10a61b14060811b02620df421288530f5a03041f0813b07a6302c2114437886e0782155c2ab0c1d10de06f852c884b306c0c19249178d108e429882312c210cc42c8729106638a433d867d093613b41a184bf0df6106a04dc0f1013509ee2e08dd28183030400341c1888209ea0dbc503088216d4293852f0b7a1aac95884c08233193c0a740c18d8a07043c5843302320f7c92688590c9a03040db837b04f70f7c38891e90a4d06de926885310460704510826902320f7c419870f036e0b643cf849b00621d5a0e0c33b0f0e306c13d811907be)) (q (ReplayFast.packedGroup 6 0xce6007809515790c6655c8ac1157a0ce418c8a7686730b6c429836102310c66186853a85b749345604241828221fc55c4141867617bc5608517061a29dc92688531066208c3628305157902561b288330482208c3628095060a0904926885106ca208c2e185d908660cec362851704920c6204ac3651046090451082690b861764219924d10a205042cd834b0d8a29dc12480950a2d090616d81410482222c54180fb02820d1c120c33b067215c457682410a2d0ce655c887d063315d453042dba49a2164428872923ce0f7416d833b249a214428b836510461b1457f85c30bb210cc1248abe85b70cec28b82db04822afa16dc539249905062b885350b360bc416d83190ae2050448b88ab0cba27fc57780fb02ea2bb216dc57d171629fc55a833910a62164428872923ce0ffc1ee8aa30ea627fc45783f115da0b6c0c1853086731b1418c86e68467044429741a9878a0f444fb400995b6002419c8ac280130f4429d8233067a127404e823315ba07c492685c302960d04186885904d229ec1f3864706c200240d4865d15b10cf61198add067a07c42e18341061a22ec134895314f50cf61198add0bae493445d885910a20d0c39491e707ba2b5436d8ac307ee06ea119cadd114222745328233093a085e9268653117621642ba839b064a1ca410b867a8467299456e924d0672214c561857506d22b5408c823286730fc4558433387b2145a197c75908c109fe223827e84ef191413b42b18ba60ac20cfc129033d0c9e094841085bf24d41c04209836a31ba0b7c6cd02dd039e32280e680e31914038410b8216082213bc70d06a108ce09681f08433155424741bb83e207d41e2823304ee0ce4926859b077a216439488530f5a086424e81bb05be3aec61541bb84321274926885310b221443dd872923ce0b7c116849d03760fc443b8401136a34ec4698217118d0b7e66d8bbf069220fc469864f11e233d2148d38f0a6609a42df87ee846708cc13bc9f30821090652381670b0d08ce1de8219093a493442c8729097a06ec1cd867b0b3e036c1f88d36843304b41e288af089a086413484fb249a214c3d6938f0c2508c62ba8b4083eb07c4405895b12ae18943148615093a329464f924d09ba216439481f5165a493442c872909ba234c46385750a81085e07184cf09dd07d62bc865910fa2eb441f88c7190a13b42cf8e0d193507c667984c107e234e20f5c1eb18ce225406a8c650e1e017419e851518c107ae1e8889481ab306c02e80d500ba0cbc63181eb112a017438a83c105b21d7463341eb982e06c61ff800e81ab31840c7880e80bb003c02e8c67078a10c202ec0d518c61b1c5d1805d18ca1ba44298833069d017640780d518c61b1c49e86e910a620cc07d805d18c103ee32184ca81ab12f463080d5101d01760078ba300ba306a06ad24d10a620cc06a8ba3001e05d463280eb8e5a306a06ad24d10a620cc41186c5060a306a021c26f0b860dcc16e938f08b21f2c3d88043045e13ac11282fb0c7618fc06a81bf0666135c0fa931280e711043a98503036e085c43392b101d5003e039800f1a2a06c419a400f81b603ec0398c790676309c06d86cb0dd2214c3d6800e836301cc04d83d11a3903ee1fa8d1c80e701cc1de8ce080e70cec61380db01f636ac68e81b103d6345492688530c1a07c406d80fb1b56347419d8c27061a2f0c1b08269126e0d8431886470a0a023411882050d3219a403941f18676309c06d80fb1b5634740d881eb1a2a49344298631061a2f0c1e18ab710ba15dc3238407132226540ba82431d5a3464282840b07f6053c193912e83d7036c07d8dab1a3a0cec61384d30fd2345c13486c7087106c607d833b184e036c4cb81b11a2a09041e3874c8363046c06d80fb1b56347419d8c270d4209a40f540fb81f60f1468e40fb9a360cec61380db03621d4c2208cff0d921ba442988590f5a1ca41c982691d2234541868bc301f623da0f5c7fd19fe1b24374885d0aee0afc47b8d150676309c18686a10b5a2f0a0d8c11b102e036e00f84bd003e345c0d88d1b0c4a151c68e80db0d8e1b9c42987ad12b209a419d8c270726046c16f41b18a8e347406d801f0d8e1b9c42c87290c9211340f58d1881b7007c67880db156e156c14840db81b60f5468e40db803e33c42ac8290803f33c468a85471a3a052c00f8ab701b615640ac8cfe81b70cec68a8c270a8e347400f8ab711ee036c08d81b119c20c343768bc310a6217441185770a1209a42a941b184661e9c2b040db81b63384926830d10a62f0c0f8860c81b71a0c18686ed04d22f0c42e85770262142200fc33b1a2a151c68e8cf1184e15942ab8ce1061a1bb45e1885310b2217441187ad0e5215dc00f8d1b0d420c84134827104d6036c009c0fb0026142206dc6ed10ba15dc42d872b10a61eb43028991132a2d1c7568121023e102c0bf83af03f215cc3a0876f04ee06b40e4401f8cee33c468a833b184e151c68e85650296155c67086ed10ba15dc42d872b10b213841868bc3132226543628361003e09a449b8017168e3ab468b8121081606141fd83f901b64984332845b1d11007e376885310460c345e18997095a1a0c353811b024217746f98b47086606c400f4561861a2f0a2abc5471a3a145468a4553944234622a3c3c507a20cd2108c62b0421096e12d8db288a7) (q (ReplayFast.packedGroup 6 0x21c36c854c810f48cc01581410ffa07441ae81cb010e066c20d86fb00ae04ac28e850080af4efc18e4055804a008c070402b8ea6015c165802b00ae03a402a86e10a3a1ddc1e580ef85920692015c057050a015407780f3004600ac3fe40f381de066c287864d00aa0f0c20c92f3059a1a344bd87fd0b66250c27940ef8a3a1b840778776818b0b440d2405782b21ff432680570dc220da015c51d12ca03f4232802a80af066c18880550dc214740ad877700ae03bc216802f04c6031419d83ac81df00c4215815081d317ec02a80dd12ca17340cd864b050e0c4429181ee80ab056407980ef070e0e141bf851d00aa201c09e80e90e7d03ce0798385070e03fc042859081ff03cc077838706fe147407f858d0ffa274c1e1813c81ff0e141bf8387033614743a9864d0a0204a400d897b052e0b32079c38500a903be1c280ef00ab066c28e864d014239fc02a801a81df1ae40cd850f070e0e141bf80ef0ffa16cc2d8854b04a204f2077c387070a066c20b80f301de00ba079ce5f048903be077843b082e05643c0824281df0e141c383590eed03a61c38e1b0aa2493a073c04701de01ea070c02f120204f2015c02b06762a4a054c17102e602a2015c029004600ac24c40d38a5e149c4138236817714bc0268654815b14bc024823281533d640be90b0814b138c0e7409182d2052422e855b21a60a9c844407186763152033cf551f9e14f47df405d80ba1bf437f86f923e60f7c12180670a52147c2908071047e02c426c407187be090c37e85af094202ec26c406780ba1cd437e86ff0df247cc1ef874b0ba2090c0cd818700ce13b42d7812f0dfa1bfc37c91f31ce6399ca18810d07a61bf437c86ff1ce647cc02a8233050e0f7c25085250866043c733830703362794038852b078a097405682cb01c101c61658055027a03e406982b70919019e37e86f90dfe39cc8f9805d07be174473394310e6a130a02ec05d0dfa1bfc37c91f31ce6019a02ec0710dfa1bfc37c91f307be17443a5805d048602442d784a1040202a407384ab025e1bf437f86f923e60f7c25080a50176066c03b8e731d1a113422780e9028214ac16886ef06260bbc13185250d4a03cc4fb82e5094611748698fbf02da4222074c3450ed60f1431a40a58dfa1bfc37c91f307be128405d819b00ee13b42198e73014a0c0c1b08e8d089a113c07086f308e20502070c6b10d6614a409e80f901d20f1407080f393ee110c35240e982821dac069c0d3001203861ed81f681a735dc2638ded04aa2872054d3ad057a0c4a052c313275a0b5a048c0710dfa1bfc37c91f307be12cc12140718dfa1bfc37c91f307be1d2c2e8833f0406090c0508071097216d2038c6fd0dfe1be48f98e730465019e2978019046501761cc810101e60b8a004c07100ba019c71a8409008200242b280910866362c75e84ff061a2f62048c05d00ce01c40208e35001218e4054400980121574247404190c208d40f38041246204c425c81e104b21fc2038c05d00ce38d419381f10ab2058c6db83cf04ea033c6a38db9136e2faa033c07100ba019c2ae86c90ab21ba442891e7012202943c5843301a62d9c08184c50939034e297807900e502965b58a71102e04d408d8c1b0b0e2d32048c5590aba15cc0488d8515e2205c09a811b1836161c68740918ae61b2437488531066208c2ac855d0f1628843d2804501c20b6404888a715a608f410b8af281230304364878b086614bc2ac83bb012201cc0698c4281231b243c584330a5e04cc37488531046288413485270d761adc358885101fe0dbc3268e6f105a0aa41dc406780e2030402e80670b8602442b986c50f161ba4219885310a202942b283830776313c1248cfc814b27d44fc848f047a085c6d3409180ce01c4048833b163d024636285c30f161ba4219885310a209245a1407180e202440528b74812315cc0528da080e3024402e855900e215cc05281f11426285411e82171b9901c603888e116ce083c5be4071814a07c422080711726160c6ff40a5814a0cec18c409180ba019c2ae8559012215cc5c880a514e102466c28dcb143609fc140406781d22de202ec09100ce05bc51382150aba102422088171b163af408d805d17d2003c186837313b6491445c841e842b2b8436486e910a6110440b87ad1b16046c28b818187b2003a0b7c6e50ae2157c2aa848f144e243a033c0910dca019c1f681310a5e05bc2af821882df1b14219878b089a19ba048c09105a606042ac8b3f07361e1c32e865316d208541bd40918b3a02443c38b7b03021b142b985590dd2283c505874910b2214410b84e123ce093c0b789630c322da2048c24d0b3a21f4051864d08120cb43378681012236ba126c3650b3a0d1c126800f0f760cb46cf8daf0ad20ffc1f88763195235141db81ea865b15742ac8b8b144e1d22126c59d0f0e2dec0c085730ab2283c5058749042e1104127832d0a0a09321a3ce0117dd0d0628e8760867b4e3c00743399442306a0fbd115238e473c8de81f70fea135218cc44d00a2144475842db83520252120ca21067609bc28b414186760f5a04ac09502822ae204acabd012a090416d885310661c9445c8aba812b0904560849b157a0254751800e84830b6c42c8319157e002455e82411566138400584bd15750c665608319025a0ce218ccac10632) (ReplayFast.packedGroup 6 0x214c3dd80af17da291c1348189126e0b645bb87b30342368a071c0e307a23522071c3f11a0500fe502803f249a214c3d6828304d2038a01fc03f02d632b201fcb770afe493442987ad025a36ec01f80e3a71e340a01fd24d10ba15dc5028269024a25643f78ae5080a0ef45bb861d1a9100ce32c85c1073e49340c684dd11a61d9442c803f09c21ca49b68033118e1334071812e829307ac6ef8bff08be003a099cbbf067633ec0f8830d184501f603e821680c301f4030412f80fa0a92094c07d0751046603e8396822b01f4254411380fa0eba00bc1150232044c19d924d10a620cc60d85c30c36005c0ba886482270464089811504de186c00b924d10a620cc5f0817505350466926885123ce214c411833b0232306c62489610efe10cc3bb848f0b06310a08cd24d10a6044c13786450a0e04a41de811882532f845ef865d029d04661b0811919ee0fc469e411584d2044e19d836510461eb419c8a21271e33da087c6b50e3e1c8c018410988d20422080c55b1eaa3efc0a4845d196d03fe62f8bf5061a373202dc73300b503de1ce839281e707943978508810311440d787ee80ff0bd417c913c808700642a18afc803301f403f80e9159e2c0c19d85171186006408a8a8701e62c04040804281e703a4567807f00320f8438882a10d6a1fba021c33b0a2e03a4567807f003204545438b0307560e4c16d87b1045e1f6c17d4019812a29cc03f8b030676145c00c8a87081a010c3d887ab045e13ac9ab897d0ec6131c0e18c2b044a2c02021c04306760cca00cc64d01d22b3c1ef804314e601fc38881c10a1e098457a81a11c660ae400c80e6808729cc03f80e9159e1c44581833b0a2e230c08d8051102e2c0416d8043150e0f7c32691e90a1e39fc57a80e7082901fe04a833b0a2e0dcc0748acf0e2203cc1ef91e901ee046c581807f160209a469440f7812a03a4567871101e60f7c19d851704d22c0c03f8b0107221ec425391e91c1103ce03f8b01160609a419d8517150e03cc1c987b1094e0902079c33b00fe2a1c5808b030a2e230c04a804380fa010a040c04305b501fe134808101e61ec43d5822f26ae025403f833b0a2e2c0c0748acf150e103417d876305fe0d0c0df86db14e503ce134833b01e6145a040c2690676145c23580e9159e020406ec3df01ba115a040c095150e20d4581812d160a393c04040f3a71e0b6a074c3f105b5020e08d81e4810312f4263407f8236067a03ec08100fe01f43d288350f6e198c37689611a6a002203ec08300f9020603e808101070fc44d2408180fe088c087807d080e03dc040854f0c2201f41f889988103020c040842e80fb01fc03e86e90d8a01fa03ec0f300fa03a4429833b10661eec08987a5020103a642983bd0f7603a44d6812d001e15c44c640e9867608b41ff892480fb03cc094807f013601f44b483ff133101f603e812f01fe22dc074412f867624941ff892881d3214c3dd822d001e21f4074407d90a620cc04180810c7a01fc04d88530f5a185c03e808112e228e448d833b18361da40b382fe825303cc4298129076e20cc3d287bb020304cc60d40ff820203fa094c33b10a604a40978c1b10a61eec099c22d134904be419807f01021d7411c8e9f0a9d04a63dd833b0227092c49f40f381e6240c4bf833b025d043e03f808301020ca492640f381e601fc08986e90d9200ac4dd40f390a61eec19d892f045a25fa03fc07f0ae603cc4e083f1131903de4d683f113b101fe03f80f311a20fc446b407f821e26c4079810f13ba0cec4a58129124201fc040822d01ee11643dd811b04d21f3c2844129821e03cc4ee807f010601f4040833b129626c411684590f7e09a4137822f09d6290c3e48a5906be1e74529410f81e6043c1e2813302520fc4099c9c50ae22702089c11312fd04be497807f010203dc22c826f023609a415f89c882530fdc4a7411387fe2552087c70b021e39c4080c08300fa020411480a31c420404713410f8e16020c03e8081021e08a49c48e211d864e4425782070b75043e079833b021e1c2c0db410f821e24bc49483eb078a2492087c10f0226240c1f888fc82271694089897f0252142c11788490fa604bc32289ac825f1c2c1a481a3041a3a6c2de412980fa020411289990f9204b44d6410f8e160d9c087870b0ffa1ddc24181dd03a616f425581e8821f043c09781130252261c2ad8982825f01fc041890911fa08b43e084f905322432094c1130a56260c4c3807f00fa153c22e902503aa443a089c07f00fa020411680f708b21efc08d826f045e041c08987c90c522722089c62f0c5228f2087c07d0102226c4448897045a1efc11782250f9222cc09688c081e70f4407941018bee139207fc261045103ce07988ed0ae6287a079c0f30db60d7449080f30db60d0c041807d01020da452c82fd0f2e129431e8a5281e703cc1e88571143d03de3de822c81e70f4451840e98aea2342070c33b186502be28a80ae81670f7460d40af815e0c3419d8a51112902be19d830d03d615c41f88c24813306040f540878336021c059923301c200ac0a0840912761474074812b013213dc07b4099815e021c015809904ae1cfa04cc54901e6021c04c8753242a483451740f3a46603a4070802b09be0502074d23300561474356876081c348cc015821a810f48cc015851d0226)))) (q (q (ReplayFast.packedGroup 6 0x4e3c1ec82690105017e05980d100be025c5f9803b249a214c4118bf112c210cc2e187ad10a222045e086c50a65025e01d805b061a354c4db8dca80bf017c059803b249a214c3d680d1271e343c45d803b249a214c3d680d1271e0e240598bc10692025a02fc05f00310346059803b00b60cec61a8c1b136e2e82060c33918b902ce059833b18bd02ce01d838901fe006402f803b249a214c3d6938f1a21025e02d8c35271e337a048d24d0b0e291c429811b04d21eec0f2405b80b6024468583ff077a32d2048c5150075020692688530f76161c61d876280b7024401d8019249a214c3d6808104d20ef402d40918032024419d893901f6317a048c03b249a21448f388590e52006419d8091010209a404b8a470165025e00783dd1a1d024601d801906760f84388823b034e306c6878a4700bf09a4040403b9a2600ec1ff8cbc80770ef402f401f803e067200cc019078600641ea803b01220fdc65e403b8206006404883d51ab5006601d8091022206a400c4091820600ec0608097012103060748ac6812f0f0c0604091867600ec0488c5d012e145a048c0910d8a00ec226924d10a621443d688810522025c16d40918206354c1f88d0a8077044419d81690076005c037c07304f206ca01dc091020600ec02fcd5b07e2344a01dc0f302160484362856501a2047410984630b421bac4838e2d10be0c94429885110b60dd41bb860510021cac02f818502fe00ec036806f03f207240d6876f25464b34089811502ae11542c484f4823b044436281031aa604b46ac846304d230ac22686491aaa108c6ab40d18aca1b14079810b0242040c926924910a6216c41186050f5a060c306872b023e09cc13880d10426337a068c05f030a05fc0688321022503463a0876f01a207240f981ac82170cec612833b020604061f88c3481e70444080859b01222e14362833b0aca1bac429882311be2c84079841316fa1a84190826b04e22d14924841d023a0462080c091170a15940808b71170a2dfc079839f08ba04442cd86c50dd6216427088530f5a0cec590810b16fa09ec4fd833104a60a7c2018784821704440968b8300162e02079c33b1642056c079410181222e14362833b0aca1bac42987ad164205a43fe8a9302361da45984091820602445ab83c50265024609d811102ca040429487fd02d214ac1e28a07012104060b2811102761c2c0b4852b02d6042c048c3c50e1602441fb8ca7196e156c22e86ef2379024609086f309a20b54314809107ee329c65b8cbb020215bc23e849e812332d46d080911b9105ae36c83c50681059608183c50ef104ee19d83c5182a040c19d83f7186904ce1fb8b3081e7040c07980c11969044608187eb022215d41f88b4482230594081c3bd020604cc19d8111002e04ec590815b82d62cc2088c7f9088e3ac422483cf022104ee09986c5067604ec60a887f194e31dc2ac8e2d012e2a8a09dc133067605ac1ff8c248267030419d8c5d196a2df45d88121079e2bb2081c3d1197a0ffc689407380e6205a079c39f000d03566eb80af17f101f669886531a5d011632e804480a3378c3298de4808b19646f3401f823603ca00bc017078a005c1e886a4802f056c19d801f00a207c492688531046005c19c8c1b12c20114926885310462584219885123ce216439488330eee123c09d81030939005e0ad805103e2052c926885d0aee21448f388590e52214c41987ad1046007c350826904e201f40998087091e005c1de849d01aa04ee4b08653133e131409d413382b601440f886c5061a4934429882310a22f844b085c30866092409940d5802634f203ec6c5249a214c411885101aa01f45b540d58d8a4934429882310a215cc6c2807d92c2170c21982490bbd01460ad801f00a2175c0b581ba80a304b424e833b1262306c028807d1639014619d8c1b025a1274028871107c208ec0d34051867621f45ce8c1b025a12744db8c30803f007c028839f03760cec0f585711885014600f81f102b6001c1e481f50d961ba4429885910a21eb439491e700a222bc24e816b016702cc06a4051839a1f1c028401f82b6052c926885d0aee216439488530f5a208c19d801f093a05b4326802b001207142338d8d183609a42ba8b6b0146004c2138d3c82db493442891e710b21ca40578be107ba2f7200fc15b015e34240ad814b249a2144429833b0056123c00486c908ce09a400f8d8d0aea26e45b5401f9066208c2eb830512c2170c0e68433049208c400f415b82b633ea0b3c7ef089a0a3413e87dd1161056e0ad873919f60f24626816d02ce175c1ff81ba82cf2f940b3849d03e209bc9c787b109d61cb46cd416d90fa12fa0b3c47b0e1e36242b885731b1e1d9c5b7415b87e235020acc0cd045616ec2738221098504be692826f185d038e8e391cf0ada445206ec7fd02c501c619e81ea807f01c457280e3098e493442987ad01ba352419d8c55007e340c9c783d904d2046c09080f316ed01c61e18070807f038c01f4071995a03742d1403f807e36d45f684c706760c3462a403f97da038c263803f00e103761e884c701ba14546da40dd898e0cec62a803f17da04bc06e8dac825f131c0978db502b232b416f8071268a0e920acc12f1b6a131c0ac8bed007e0edc62a415990fa218a097c4c700e2166c0578bed07be0d74681859b249a) (q (ReplayFast.packedGroup 6 0xfc45854071867601be58d80190ae60fc458c405f8676493442987ad104628842ed86a7071a306a02ac015000d013e6928429009e0ffc667404f877a35aa01eccd907fe34ba01cc47f0926005a005c961180a30040058bea8067006418a8424804f09bc197401d803a0f14172401d867630cc6a7801d004e351c01985c31a9500ce08d8d4f0d8a0cec619924d10a6009c6a3803307160e8a019cd4f06761a8461940279a9e493442987ad067630cc0198027158a049413480f68067353c0138ac5137a00cc01c8d468067353c01988530f761eb419d8c33061a2f340418cdc807304c46f9812509fa059a019d24d1a9d009e0138d470dca00ca013d24d10a61eb401389bd067630cc14182690726113408d826d0fe6059a019c0e11a9e009c6a5924d0b86214c41188330306258451085c51799009e5aa833b1866048400ec58719b9005619d817b003a0f4491e86b10882009c43086330de616a400e923d0d62009c319837d135e0074319801508821d4c2c783d100323a5c24b82c90586034c05282e5066a128c2bd8a54804f00741ea801d088202b43198496803b0cec01c8015004e00cc0a5801d135100e63248039003a1104293881704661aec4f54039902e046c01380150ea600cc01c803b1c8223d49224039902e04d4013801d101d00ce00e8825004f007403c8072803b38d4220852f042204e408d844110c2006400a8753003a052c019401d88822184021801d02721d4c00a84f100aa163c013802d02361ffc00c868103ae00f4857805f1eae05f4027401d8882218409c8753002a13c402a858f02361ffc00c846d003a00f401c805f85aa43a200ec009003900e60dc8f57219a00e40f68ff703ae12d425d80d921ba108403a40558882218400a8795028100ce4ed89930dd600cc429403d807a010a013c441004e39bc1be404f803a00ec00783ff198d009e09b81390882218400a86ff06fa009c4428054807b15c412d40338ae21eb404c401d829619b40a586ed0516214c42887ad23ce1a3c4798c1a802b0f0c19d801d088200cc00a82328067007419d8817088200cc09e804f0079007671a8753088200cc02f924d10a61eec3d6803b1cde0cec0f5809900e2003c08d82690a5a37cc0f286b10d761afc340809f00020aa413382eb018e00741da405f87860cec02f806f078a209202fc3c508821d4c71a83bd00be1414318808d092a20ac00c849b0c620b3c10294311ba2131c2b887891bbd017e220852f1c6a0f1438987530b1e20ac01980190102077438086b7066e029c14e92ff059e017c72b8f0e8103238c019c64d078a1bec0db80330c9220bc01983c500320cec32686fb036e191414e857117fe07ac13783bd02920d246b140338102192432686fb036e1914220924d10b21ca401986df055e0ef404880af012a14b400c86bb0ae2181c6ed895f1ab9025632686fb036e0244057833b249a214c3d686490236006440885710301024632686fb036e0cec926885110a619242208753012200642b881eb17ee2fa400785c31079024601d8bfa8067193419d86490066193437d81b70c8a19241e2833b08821d4c1de809081030ef404086450c9a1bec0db87530c420f1419d864908820244019c0331836301c601867f178d00ce3a986490c9a191437d81b7249a21448f38033007e03543b88c088067493442891e70ea600cc5f58bf713da3012019c03b00662ff2048d24d10a2214c05783790122359461c8d670b9209246714091815e0de4926885d0aee2164394885110a6024404a80d50b4e379204ac5c9018608241248d22812302bc926885d0aee21643948de70b4e3762040c6210c8a19241e2833b098e02541de80910102026c60d85130411026e1b9809b1bde37a204dc3730a262a146f540818c8a34bc0408d30812335ac0488d74812b19341e28095077a2f5a04ac4070c9a0f142864091987e2a141b98cea8103192432686fb036e030c420803b1bba060c0f5401d803a058202fc9e50156065c024801d06760b0c6e88055068a1daa01ec3171c05001e1938007079e00f404d801700be159406e8aa702362ec202fc03d00be0f3c048809b246e0204207811b0032214440087fd0dca0ffc6808d510129020604d8bb513d20f8411d8ccb010231ea048c09b0121017e04d805f012300ec0d88cbe80bf1c0c38883df007a47a402f92391761017e02f864d003206ac130809b18f606840a983be80bf026c59a83ff1691016e2b98018807b0f2404d8c1907fe30a201dc571003300641e883fd078a006601d805f00320c3401e833b184900f601d805f003202bc048924d10a6208c4b08433106600f40a385f8803300f400c809d0166016c1f88d52816700f400c898f01f6342a02fc0190166030402f887d1a15017e00c80b30076493442987ad007a017c19d805b0201030600c80b3012200ec92688531066208c362830481672f0402d83f1179d024602d8d5707e2343a02fd38f05560f6201ec01900be21f401e805f0076493442988331046006419d8c1b0182071c62e403d8032017c01d924d10a620cc41186c5007a37541828dcc807b00ec02d801900be493442e857710b21ca442987ad1046024466f803d1b961a841348012807b00ec926801900be216439488bb133e0d0c276803c812300ec00c809100bd025e3dd87ad0107) (ReplayFast.packedGroup 6 0x33c000844f002a001c017893701ce0312003c0030026000421d844f000e098c29283f2800f02241a940038026000421d844f002a001c01283450016002417680e505d6099406380cb0e3e0ed44b280028013006c00a80070002113c21d8025068a0c9c926885310661eb419d80050012032c2f3802d023604ac29283d901fa306c5d28c6905ba25f2016c015000a0c9c00b800b01ba1ff40038009055a032c0638025000210ec1be8529104e037c00c943105961664071400b802a0f0c0034009802a001c000844f087600941a2801b0052493442987ad0012002c9c783d904d2046c32a870d0c8a0aa41f182670d6a09dc0648e5d02b1002e1938023067600141f88c388013006c1938023000a002c00483f11ad1002e016801b000210cc1938015000e493442c84e110a61eb44118017067600146018ba5271e0f64134811b07c61ff4005402d804a0df2004c02500360c9c92688531066008c00283f11ace393c0048d64804b006c0148001089e0c9c00a924d10ba15dc42987ad00460cec00280250112021405880bd1396250448a835511fe01641b6807b07b222d451f81770d45006e193800513360c9c0028d210012347c3ea8018801300540038001089e10ec1a28013055e00643f180090a3a25940a880308013004c1938015000e49344288023001204fc00d4021802a00642b880da802700042198015000e1b0c37086df0012004c0168021064e005401180050af20114003924d10a2200442c84e109920e7c00b91d508ba48fc2768601090a1514082851900d60b2c113803700c100b619380230035008600a80070dc2002436f800108660c9c92688590992005c0118005004213b48ea8044804300840098015000e1b840048007002e0ecc16a8067237611dc8e440218042005400386e1064e00143364021805a09dc01686450d5a201400a80070dbe000421d864f01923a2c283870d01ae23fc322874302b2014c0658020802700b43228015000e1b8400486df0d5a00cc3278667017e0324009870d0a0e0cac3a781588027005400386e1064e005c0118005007e46f422e8012807f005400386df0dc20c9c002803f110e375a019c023000a0c9c00a80070dbe00cc022c04b1ac900ce00a80070dc2002400383b110ad00b600a80070dc2002436f8327000a1b9431a80ab23a2011402840018eee0004014c01500320c9c00280230ae2036c1f88d5c800321144308015000e005c024802d0c8a141c40c8293102607740ed80010a5a1d0c01482a9070a1ac41d0402d805a00cc1938005004601345e9403390c20c9c00a8017000a058c003924d10a2008c19d8055187200746718899023614b400c80330d621afc71c8d6480ab0fc492688590e5220fc19380050ca63482026c3f1178900b6193802c80930c9c92688590e52008c002808b1396245447f84ed23ba28fa017c2cb01dd00b601180051ad20fc46914023877a015200dc0050027351c1f88d00801f11bc3604005801e052c92688530f5a004c3dd80050106006c926885310461764219800f10a21b14124401b803215cc2e183bd07e22d7a009c0230032005400b800f0296493442e857710a2200442c872910a620cc3d68823073e0014178802b0012004c00d811b021a1834138826b005a258419084330ae60e3c44088cf16860ddc14781290ace15ac3c2923f09ea0a8c5a58473055e3d72016c00f249a214c00288590e5221742bb80130439006e002924d10a62164394885d0aee003c00980191046017c0078df3000a052c926885310b21ca442e85770056002400988510c9a14b473786810d621afc29080a1005e00ac00c857316860aa409f40138c9a0f9c05180131be6019434080290866006c13487e68027028c1f387ad1046193408d860d04d2006c0168681086625840094023802a003c9268853000a1934011811b00921834134804d07ce04c4073404d8296001492688530f5a003c011811b07b2006400a83891046013402fc43312c20a22026c3c31d1a19340238680804701340118029017501360358019002a005c007814b249a21642648853104600140378433009a25843f38071005600242428025001e005400b814b000a017c682845d1a4e05344c5825f0511017e154838504d2493442987bb0f5a21440f283d900e6099c2df805f16f204841e18ae680e70b6417387b303422de422e8b9505aa0aca038c14b002a005c002924d10b21324326802b1be60024017848709da4bca037c06f029600541e1804680df00143268df30d01004e134893706c20d74696801319cd003e926885310460cec19c82691066306c00285c312c210cc1ab851500dd001628a833b00e20014007830d036a0d2445d8c1a80e301c492688531066003c002833b036a03ac6104071861a0016002833b17362ef492688530f5a0f6408d885100321ff400e805f0b862f52002c33b000a0fc45cc4005801e1a84135924d10b21ca4429883307e22f2447c8bc7117637fc4cf8e81069a07f4267800480bf1b241f2400f80be0d94322833b001e02bc0c185071836053c3278276801f005400b864502ea0d94411800f0082141c4098071086620641b1829303f607743a18df32429003e19d8175001e2e641f88b9a801f175c00c8571001e19fc06a407192c221d202fc07100be09bc00c83950ae6))) (q (ReplayFast.packedGroup 6 0xb14165800d0092007c036804321a646848a49163074e050c02d80608033014c00885af0012001c02f8051003214bc29484ab004e01a4024801d803600f2008c00900a6001c02f803f00ce002c2da8ec7004a00a429785990172008400d8051007a012400f801d087a0042014c2d5002e00e2013c1ff01bd000e000852f00d614a412c80070912001425c81df00050096000807b002a005a010c199061d002e00a802700421bec00d8025008e002c012801b0586001c00989cd0052009c010807b061e02dc05c80b50ce201c40324025800e004c00d89cd004a00a401380a9003215c402b40258052009c010801b00b2015403c401f808a01247df4017832600b403c8029032a007c25880250e02076400b4025863e0c240418300803f001c0c9802d00f200a4009803105960b442928195002e39c415d801f009a018a00fc00900f2009410185990196017c01b82e90095005e003801f002e0132016c1930676065407a84ab096e00cc01a801900de164c014870103b20174016406980d246c2037c0e3011601fc0374009800a0022038c0231bed002600980230056009c0044055804e007c023819300a901be8d991c10ada4442035c0270b7101a68dd856d221d019e003811680cb00fc028807d14a9018e0098009803215c402940038012000a02fc00907990166004843e80af00242224055801203b2029c0090669014600482e4806b002401a4001820e0002027c00905810136753800080870024506403f8012128a01ec00913ed00de004815e8067002426d402f86d60002016c00907d100ae379800080531bc400040278e160002012c6ef0001008e36b800080431c24000401f8012090a00ec009212a3f2415a90de80370f5400040178012091a009c3c50001003e3198000801b18a4000400b80ee03c4185400987a20002002c61f0001000e00083c5011d000619380050012000401e800c800300041f8800c8003000c011800b001a000400d807500d1002e386800300820e240118073002a010c00380530092002c8a482cb0125000e00a800b0002001c06780430026014c024800f0005004e006800106e6007c134802c801f3bb406b400d802a002c0068007003a01340078017019e025c02188030092004a00bc00f001a01341b98007003a00540058001005e01041378043071a01243d58801002714fc00c400f801a0092005c00b000a003c1f3800d000e005432680a307e2015400e83ff008a00dc00b80668017004c005800700a6019c00a80448027003402683f70025000e00d818f0005002e002800b001e0f9c32680a3002f0df415882d100ad003e0048001000e009c0148053002a0114033800f0d76006400b818310d1003e01480090002009c137800700a6005402280670f5e003c4358019002f0034026800700a6087c1fb864f086e004a007c001000a009c004826f0f5e21ac014866b002a001c02980210082010c024859b008a019c00b800b0372018c35a86bd0d5e0534007800301f210cc3e587a9108e013c1ba81231042046420e821f027e193c03a86030e7900860108029804e0024000826f06e600b2013c00d00dd0026006833b0011003600683bd004200642b883ff005100460409088800f009c0028027067621fc0438011000200ac003804f005b249c001402b80e201ac1ff8072804f1ff400886d907aa0d02008c87f06760f143fe811b0dc200ac28e8001000a04ac09b80110006170c0168777086610ec280834505522584414851b0066019c0048027012100ce01f8154805b00b43d08058802300643fe8005025600442b8806480230f843bb815d0476004425c924f03c5003600686db01090036019800d06d22794028403386b60f4401980cd011a00341e88033041613a4028c2bd05a21232019c8bd00090036019864907a2003445f8004801b1ad4006403387a2019c1ae836906860cec0448001006610cc3bb86cd012a0824028805f0cb221b43838583003102561ae836906860cec1e8808900be1ec4393809187b2008a02fc4a70e5218b44e3805e811b38340024033800238644118841011a17844e38032811b271c104408b9faa0a547b34089823614bc1f7808587a2001200bc455002d020e23a8016810311dc00b407f88f2005a036c06d002d016e21a80168093156c00b404588ba005a01fc6ad021d002602483f10089001e02283ff007e01141f883bd0091001602d800707fe00141f883bd0011012e025807f20320bcc80e407f80fe0bda03ec48121ae14dc8de407b89220b8400b4079828a005a027c37306e2004a025d13d201e0bd48a0403d87e20082012c03b0095000e001803d07e20092000c001009d01d6000807c80e7000409740438002010a038c00108a501be000850c80d7000419140678002131a032c001024d017e0008e0e80b300044a640558002277a029c0011a0d01460008c58809b0004675404b8002358a024c001187d01160008c2e807f000460f403d800235d201bc001192900ce0008c0c805f00045eb402d8002248a014c001198d00960008d2e804700045e5401b800234c2009c0011905002e00089b2801300045b1400780022d42002c0011679000e00083bd0079000619380010046001400c87e10ae60fc45a4400180060f9c32680a30002112c163831a800300a400183e70c9a) (q (ReplayFast.packedGroup 2 0x458a005c053001200bc0008007000626840c5806b001600ac358802300be44ac054803d008206440278179204e06f4888400180a60024017800b000e003c01580010d62062c293848b01520072004c01500a6002c004802b00021ac400b852680130044004800700be00fc0338051003226840ca8017007a) (ReplayFast.packedGroup 1 0x2600ec0038053001200bc00080030316268400580510036001416882c5007a00fc02f80490212007c89490d30cb6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38604 : (runProg 6 (evenMask 217) (s38604,get4 s38604 0) p38604).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h63 h64 h84 h92 h93 h99 h102 h106 h108 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s38604 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R Z6925 u99 99),(R u1 Z5 1)⟩,⟨(R u71 Z736 71),Z4602,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z5298,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R Z2637 u52 52),Z5984,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3967,(R Z7148 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z899,Z4777,Z899,Z899⟩,⟨Z1836,(R Z5428 u93 93),Z1836,Z1836⟩,⟨Z2910,Z6304,Z2910,Z2910⟩⟩,⟨⟨(R u1 Z398 1),Z4202,Z7332,(R u1 Z398 1)⟩,⟨Z1103,Z4892,Z1103,Z1103⟩,⟨Z2061,(R Z5553 u93 93),Z2061,Z2061⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6680,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4374 u93 93),(R Z7672 u99 99),(R Z570 u28 28)⟩,⟨(R u121 Z1270 121),(R (R Z5032 u109 109) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u63 Z2409 63),Z5678,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3491,(R Z6799 u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3775,(R Z7012 u108 108),(R u65 Z27 65)⟩,⟨Z779,(R Z4644 u109 109),Z779,Z779⟩,⟨(R u1 Z1666 1),(R Z5327 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u84 Z2702 84),Z6056,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u102 Z292 102),Z4003,(R Z7184 u108 108),(R u102 Z292 102)⟩,⟨(R Z940 u20 20),Z4804,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1893 u38 38),(R Z5450 u117 117),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2939 57),Z6384,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z452,Z4247,(R Z7437 u99 99),Z452⟩,⟨(R u7 Z1132 7),(R Z4944 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5573 u93 93) u117 117),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3325,Z6723,Z3325,Z3325⟩⟩,⟨⟨Z609,(R (R Z4405 u93 93) u117 117),(R (R Z7799 u99 99) u108 108),Z609⟩,⟨(R u31 Z1352 31),(R Z5200 u109 109),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2459,(R Z5790 u109 109),Z2459,Z2459⟩,⟨Z3545,Z6828,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,Z7050,(R u1 Z43 1)⟩,⟨Z806,Z4686,Z806,Z806⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5354,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R Z2745 u61 61),Z6148,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4039,Z7227,(R u71 Z327 71)⟩,⟨(R u84 Z1003 84),(R Z4824 u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5489,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6468 u99 99),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z496,Z4292,(R Z7515 u99 99),Z496⟩,⟨(R Z1177 u95 95),(R Z4967 u93 93),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2212,Z5596,Z2212,Z2212⟩,⟨Z3375,(R Z6746 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u46 Z659 46),(R Z4439 u109 109),(R (R Z7830 u52 52) u99 99),(R u46 Z659 46)⟩,⟨(R u92 Z1427 92),(R (R Z5227 u93 93) u109 109),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u57 Z2509 57),(R Z5818 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3595,(R Z6866 u99 99),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,Z7096,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z849 65),(R Z4737 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,Z5397,Z1782,Z1782⟩,⟨Z2838,Z6232,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z343 7),(R Z4092 u109 109),Z7284,(R u7 Z343 7)⟩,⟨Z1046,Z4869,Z1046,Z1046⟩,⟨(R u71 Z2012 71),(R Z5514 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3060 121),Z6612,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z541,(R Z4340 u109 109),(R Z7613 u99 99),Z541⟩,⟨(R u84 Z1221 84),Z4988,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2260,(R Z5634 u117 117),Z2260,Z2260⟩,⟨Z3427,(R Z6772 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R Z701 u110 110),Z4478,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1542 126),(R Z5254 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5850,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3644,Z6889,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R Z6939 u99 99),(R u1 Z15 1)⟩,⟨(R u71 Z749 71),Z4614,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u31 Z1614 31),Z5304,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R Z2662 u99 99),Z6008,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3983,(R (R Z7154 u99 99) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z904 84),Z4784,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1856,(R Z5435 u109 109),Z1856,Z1856⟩,⟨Z2914,Z6328,Z2914,Z2914⟩⟩,⟨⟨(R u1 Z405 1),Z4219,(R Z7370 u99 99),(R u1 Z405 1)⟩,⟨Z1108,(R Z4923 u93 93),Z1108,Z1108⟩,⟨(R u102 Z2071 102),(R (R Z5559 u93 93) u109 109),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 Z3301 126),(R (R Z6696 u52 52) u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z574,(R Z4388 u93 93),(R Z7712 u99 99),Z574⟩,⟨Z1288,Z5037,Z1288,Z1288⟩,⟨(R u63 Z2418 63),(R Z5685 u109 109),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3503,(R Z6804 u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,(R Z7023 u108 108),(R u65 Z31 65)⟩,⟨Z787,(R Z4658 u117 117),Z787,Z787⟩,⟨(R u1 Z1675 1),(R Z5334 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u84 Z2707 84),Z6084,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4018 u109 109),(R Z7195 u99 99),(R u7 Z305 7)⟩,⟨(R u84 Z945 84),Z4808,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5474,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2947 57),Z6404,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z472,(R Z4259 u93 93),(R (R Z7470 u99 99) u108 108),Z472⟩,⟨(R u7 Z1141 7),(R Z4952 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5578 u93 93),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3335,(R Z6727 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z621,(R Z4409 u93 93),(R Z7808 u108 108),Z621⟩,⟨(R u31 Z1360 31),(R Z5208 u93 93),(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨Z2472,(R Z5794 u109 109),Z2472,Z2472⟩,⟨Z3550,(R Z6835 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3832,Z7057,(R u65 Z63 65)⟩,⟨Z810,Z4698,Z810,Z810⟩,⟨(R u106 Z1753 106),Z5358,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6172,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4056,(R Z7265 u99 99),(R u71 Z331 71)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4831,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1977,Z5494,Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z6484,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z503,Z4306,(R (R Z7548 u99 99) u108 108),Z503⟩,⟨Z1197,(R Z4973 u93 93),Z1197,Z1197⟩,⟨(R (R Z2237 u99 99) u108 108),Z5620,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3382,Z6751,Z3382,Z3382⟩⟩,⟨⟨(R Z673 u30 30),Z4447,(R Z7843 u108 108),(R Z673 u30 30)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5232 u93 93),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u57 Z2518 57),(R Z5823 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3611,(R Z6874 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3882,(R Z7103 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z864,(R Z4743 u109 109),Z864,Z864⟩,⟨Z1790,Z5403,Z1790,Z1790⟩,⟨Z2858,Z6248,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z363 71),(R Z4108 u117 117),(R Z7290 u52 52),(R u71 Z363 71)⟩,⟨(R Z1072 u117 117),Z4874,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2023 71),(R Z5518 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6632 u99 99),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z546,Z4347,(R Z7617 u99 99),Z546⟩,⟨(R u84 Z1226 84),Z4995,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 Z2299 46),Z5640,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3437,Z6779,Z3437,Z3437⟩⟩,⟨⟨Z705,Z4494,Z705,Z705⟩,⟨(R Z1547 u93 93),Z5278,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2607 u122 122),(R Z5858 u117 117),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3651,Z6895,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R Z6955 u108 108),(R u65 Z19 65)⟩,⟨Z769,(R Z4624 u109 109),Z769,Z769⟩,⟨Z1646,Z5315,Z1646,Z1646⟩,⟨Z2693,(R Z6024 u52 52),Z2693,Z2693⟩⟩,⟨⟨(R Z269 u38 38),Z3990,(R Z7159 u108 108),(R Z269 u38 38)⟩,⟨Z908,Z4790,Z908,Z908⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5439 u117 117),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2923,(R Z6344 u52 52),Z2923,Z2923⟩⟩,⟨⟨(R u65 Z422 65),Z4226,(R (R Z7381 u52 52) u99 99),(R u65 Z422 65)⟩,⟨Z1119,Z4930,Z1119,Z1119⟩,⟨Z2076,(R (R Z5563 u93 93) u109 109),Z2076,Z2076⟩,⟨(R u126 Z3306 126),(R Z6712 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u92 Z580 92),(R Z4393 u93 93),(R (R Z7716 u52 52) u99 99),(R u92 Z580 92)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5043 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2449 u109 109),Z5695,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3521,Z6813,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3801,Z7037,Z35⟩,⟨Z794,Z4667,Z794,Z794⟩,⟨(R Z1706 u99 99),Z5340,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u84 Z2711 84),Z6104,(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨(R u71 Z318 71),Z4026,(R Z7200 u52 52),(R u71 Z318 71)⟩,⟨Z958,(R Z4814 u93 93),Z958,Z958⟩,⟨(R u102 Z1956 102),Z5479,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u121 Z2956 121),Z6428,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u106 Z479 106),Z4265,(R Z7483 u108 108),(R u106 Z479 106)⟩,⟨(R u7 Z1148 7),(R Z4958 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,(R Z5584 u93 93),Z2189,Z2189⟩,⟨Z3351,Z6734,Z3351,Z3351⟩⟩,⟨⟨(R Z647 u109 109),(R Z4415 u93 93),(R (R Z7819 u99 99) u108 108),(R Z647 u109 109)⟩,⟨(R u92 Z1376 92),(R Z5214 u109 109),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2490,Z5799,Z2490,Z2490⟩,⟨Z3568,Z6857,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R Z7075 u99 99),(R u65 Z67 65)⟩,⟨(R u1 Z823 1),(R Z4710 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1757 102),Z5383,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2826,Z6188,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z335 7),(R Z4067 u93 93),(R Z7273 u99 99),(R u7 Z335 7)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z4840,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u7 Z1987 7),(R Z5499 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3032 57),(R Z6508 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z515,(R Z4316 u93 93),(R (R Z7562 u52 52) u108 108),Z515⟩,⟨(R Z1205 u20 20),(R Z4977 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2241 u99 99),(R Z5625 u109 109),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3388,Z6758,Z3388,Z3388⟩⟩,⟨⟨Z683,(R Z4454 u117 117),(R (R Z7851 u52 52) u108 108),Z683⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5240,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u121 Z2547 121),(R (R Z5828 u109 109) u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3616,(R (R Z6879 u52 52) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3886,(R Z7114 u108 108),(R Z162 u20 20)⟩,⟨Z884,(R Z4747 u117 117),Z884,Z884⟩,⟨Z1820,(R Z5418 u93 93),Z1820,Z1820⟩,⟨(R (R Z2875 u117 117) u127 127),Z6272,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4190,Z7295,(R u71 Z367 71)⟩,⟨Z1076,(R (R Z4879 u109 109) u117 117),Z1076,Z1076⟩,⟨Z2036,(R Z5525 u93 93),Z2036,Z2036⟩,⟨(R u92 Z3115 92),(R (R Z6648 u52 52) u99 99),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z551,(R Z4355 u117 117),(R (R Z7628 u52 52) u108 108),Z551⟩,⟨(R u57 Z1239 57),(R Z5021 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5645,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3446,Z6787,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),Z4506,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5286 u109 109),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2613,(R Z5869 u117 117),Z2613,Z2613⟩,⟨Z3663,Z6905,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R Z6975 u99 99),(R u65 Z23 65)⟩,⟨Z774,(R Z4631 u109 109),Z774,Z774⟩,⟨Z1652,Z5321,Z1652,Z1652⟩,⟨Z2698,Z6040,Z2698,Z2698⟩⟩,⟨⟨Z287,(R Z3996 u93 93),(R (R Z7168 u52 52) u108 108),Z287⟩,⟨Z917,Z4797,Z917,Z917⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5446 u109 109),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2927,Z6360,Z2927,Z2927⟩⟩,⟨⟨(R u65 Z431 65),(R Z4238 u117 117),(R Z7416 u99 99),(R u65 Z431 65)⟩,⟨Z1126,(R Z4938 u93 93),Z1126,Z1126⟩,⟨(R u57 Z2097 57),(R (R Z5568 u93 93) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3319,Z6716,Z3319,Z3319⟩⟩,⟨⟨(R u92 Z589 92),(R Z4399 u93 93),(R (R Z7728 u52 52) u108 108),(R u92 Z589 92)⟩,⟨(R u92 Z1326 92),(R Z5194 u93 93),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5702 u117 117),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3528,Z6818,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3808,Z7041,(R u1 Z39 1)⟩,⟨Z799,(R Z4679 u117 117),Z799,Z799⟩,⟨Z1741,Z5346,Z1741,Z1741⟩,⟨(R (R Z2740 u54 54) u61 61),Z6120,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4031,(R Z7220 u99 99),(R u71 Z322 71)⟩,⟨(R u84 Z999 84),(R Z4820 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1963 102),(R (R Z5484 u109 109) u117 117),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2960 121),(R Z6444 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u106 Z485 106),(R Z4284 u109 109),(R Z7494 u99 99),(R u106 Z485 106)⟩,⟨(R u71 Z1165 71),(R Z4962 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2198,Z5592,Z2198,Z2198⟩,⟨Z3357,(R Z6741 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z652,Z4434,(R (R Z7825 u52 52) u99 99),Z652⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5218 u117 117),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R (R Z2503 u108 108) u110 110),Z5804,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3589,(R Z6861 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,Z7083,(R u65 Z71 65)⟩,⟨(R u65 Z840 65),Z4723,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,Z5388,Z1770,Z1770⟩,⟨(R u63 Z2830 63),Z6216,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4074,(R Z7277 u99 99),(R u7 Z339 7)⟩,⟨Z1023,Z4844,Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z5504 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3047 121),Z6524,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z529,Z4322,(R Z7584 u108 108),Z529⟩,⟨Z1212,Z4984,Z1212,Z1212⟩,⟨Z2250,(R Z5629 u109 109),Z2250,Z2250⟩,⟨Z3417,(R Z6762 u52 52),Z3417,Z3417⟩⟩,⟨⟨Z690,Z4459,Z690,Z690⟩,⟨(R u31 Z1458 31),Z5249,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5839 u117 117),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3633,Z6884,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3923,(R Z7124 u108 108),(R u84 Z187 84)⟩,⟨(R u84 Z891 84),Z4771,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1827,(R Z5424 u93 93),Z1827,Z1827⟩,⟨Z2888,(R Z6288 u52 52),Z2888,Z2888⟩⟩,⟨⟨Z387,(R Z4197 u93 93),Z7309,Z387⟩,⟨Z1088,Z4884,Z1088,Z1088⟩,⟨(R Z2053 u38 38),(R Z5529 u93 93),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 Z3199 126),Z6664,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z559,Z4364,(R Z7641 u52 52),Z559⟩,⟨(R u57 Z1248 57),(R Z5025 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2401,(R Z5672 u109 109),Z2401,Z2401⟩,⟨Z3470,(R Z6791 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z4591 u109 109),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z5293,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨Z2632,Z5968,Z2632,Z2632⟩,⟨Z3689,Z6917,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3718,Z6926,(R u1 Z6 1)⟩,⟨(R u71 Z740 71),Z4603,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z5299 u117 117),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨Z2643,Z5988,Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3974,Z7151,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z901 84),Z4778,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1839 u52 52),(R Z5429 u93 93),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2911,Z6308,Z2911,Z2911⟩⟩,⟨⟨(R u1 Z401 1),Z4203,(R Z7336 u99 99),(R u1 Z401 1)⟩,⟨Z1104,(R Z4899 u117 117),Z1104,Z1104⟩,⟨(R u102 Z2067 102),(R Z5554 u93 93),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u63 (R u31 Z3229 31) 63),(R Z6684 u52 52),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4375 u93 93),(R (R Z7683 u52 52) u108 108),(R Z571 u28 28)⟩,⟨(R u121 Z1271 121),(R Z5033 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 Z2413 63),(R Z5680 u109 109),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3498,Z6800,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,(R Z7017 u99 99),(R u65 Z28 65)⟩,⟨Z780,Z4650,Z780,Z780⟩,⟨(R u1 Z1668 1),(R Z5328 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2704,Z6060,Z2704,Z2704⟩⟩,⟨⟨(R u102 Z293 102),Z4004,Z7185,(R u102 Z293 102)⟩,⟨(R Z941 u20 20),(R Z4805 u109 109),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1894 u38 38),Z5451,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2941 57),Z6392,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z454,Z4248,(R Z7440 u108 108),Z454⟩,⟨(R u7 Z1135 7),Z4945,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),(R Z5574 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3326,(R Z6724 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z615,(R (R Z4406 u93 93) u117 117),(R Z7800 u99 99),Z615⟩,⟨(R u31 Z1353 31),Z5201,(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨Z2461,(R Z5791 u109 109),Z2461,Z2461⟩,⟨Z3546,Z6831,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,Z7052,(R u1 Z44 1)⟩,⟨Z807,Z4687,Z807,Z807⟩,⟨(R u102 Z1750 102),(R Z5355 u109 109),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u126 Z2809 126),Z6152,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4041,(R Z7234 u108 108),(R u71 Z328 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4826,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5490 u117 117),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z3018,Z6472,Z3018,Z3018⟩⟩,⟨⟨Z497,Z4295,(R Z7518 u108 108),Z497⟩,⟨Z1182,(R Z4970 u93 93),Z1182,Z1182⟩,⟨Z2213,(R Z5617 u109 109),Z2213,Z2213⟩,⟨Z3376,Z6748,Z3376,Z3376⟩⟩,⟨⟨(R u46 Z661 46),Z4442,(R (R Z7832 u52 52) u99 99),(R u46 Z661 46)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5228 u93 93),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u57 Z2512 57),(R (R Z5819 u109 109) u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3596,(R (R Z6867 u52 52) u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,Z7099,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z854 65),Z4738,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,Z5398,Z1787,Z1787⟩,⟨(R u63 Z2839 63),Z6236,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z344 7),Z4094,(R Z7287 u108 108),(R u7 Z344 7)⟩,⟨Z1047,Z4870,Z1047,Z1047⟩,⟨(R u71 Z2013 71),(R Z5515 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3069 u127 127),(R Z6616 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z543,Z4342,(R (R Z7614 u99 99) u108 108),Z543⟩,⟨Z1223,Z4989,Z1223,Z1223⟩,⟨Z2261,Z5636,Z2261,Z2261⟩,⟨Z3428,Z6774,Z3428,Z3428⟩⟩,⟨⟨(R Z702 u110 110),Z4486,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1544 126),Z5255,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2589,(R Z5853 u117 117),Z2589,Z2589⟩,⟨Z3645,Z6890,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,Z6940,(R u1 Z16 1)⟩,⟨(R Z754 u95 95),(R Z4621 u109 109),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5307 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u99 99),Z6012,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3984,(R Z7155 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z905 84),(R Z4785 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1857,Z5436,Z1857,Z1857⟩,⟨Z2916,Z6332,Z2916,Z2916⟩⟩,⟨⟨(R u65 Z415 65),Z4220,(R Z7377 u99 99),(R u65 Z415 65)⟩,⟨Z1110,Z4924,Z1110,Z1110⟩,⟨(R u102 Z2072 102),(R (R Z5560 u93 93) u109 109),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u126 Z3302 126),(R Z6700 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u92 Z575 92),(R (R Z4390 u93 93) u109 109),(R Z7713 u99 99),(R u92 Z575 92)⟩,⟨Z1296,(R Z5038 u117 117),Z1296,Z1296⟩,⟨Z2423,Z5687,Z2423,Z2423⟩,⟨Z3505,Z6806,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R Z7027 u108 108),(R u65 Z32 65)⟩,⟨Z788,(R Z4660 u117 117),Z788,Z788⟩,⟨(R u65 Z1692 65),(R (R Z5336 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u84 Z2708 84),Z6092,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4020 u109 109),Z7197,(R u7 Z315 7)⟩,⟨(R u84 Z947 84),(R Z4809 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 Z1951 102),Z5475,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6408,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4260 u93 93),(R (R Z7472 u52 52) u99 99),(R u106 Z473 106)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z4953,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z5579 u93 93),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3337,(R Z6729 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z623,(R Z4410 u93 93),(R Z7810 u52 52),Z623⟩,⟨Z1361,Z5209,Z1361,Z1361⟩,⟨(R Z2479 u64 64),Z5796,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3563,Z6836,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R Z7061 u99 99),(R u65 Z64 65)⟩,⟨Z811,Z4699,Z811,Z811⟩,⟨Z1754,Z5360,Z1754,Z1754⟩,⟨(R u126 Z2816 126),Z6176,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4058,(R Z7268 u108 108),(R u71 Z332 71)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z4832,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u7 Z1981 7),(R Z5495 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),(R Z6488 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z509,Z4307,(R (R Z7550 u52 52) u99 99),Z509⟩,⟨Z1198,(R Z4974 u93 93),Z1198,Z1198⟩,⟨(R Z2238 u108 108),(R Z5621 u117 117),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3384,Z6753,Z3384,Z3384⟩⟩,⟨⟨Z679,Z4448,(R (R Z7844 u52 52) u108 108),Z679⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5233 u93 93),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u121 Z2535 121),(R (R Z5824 u109 109) u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,Z6875,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3883,Z7106,Z141⟩,⟨Z873,Z4744,Z873,Z873⟩,⟨Z1791,Z5405,Z1791,Z1791⟩,⟨(R (R Z2872 u117 117) u127 127),Z6252,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4114,(R Z7292 u52 52),(R u71 Z364 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4876 u109 109),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2024 u99 99),(R Z5519 u93 93),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6636 u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z547,Z4350,(R Z7619 u108 108),Z547⟩,⟨(R u84 Z1227 84),(R Z4998 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 Z2304 46),Z5641,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3441,Z6782,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z707 7),Z4495,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u31 Z1554 31),Z5279,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R Z2608 u122 122),Z5860,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3653,(R Z6897 u108 108),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3742,Z6959,(R u65 Z20 65)⟩,⟨Z770,(R Z4625 u109 109),Z770,Z770⟩,⟨(R u92 Z1649 92),Z5318,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2695,Z6028,Z2695,Z2695⟩⟩,⟨⟨(R Z270 u38 38),Z3992,Z7162,(R Z270 u38 38)⟩,⟨Z909,(R Z4791 u109 109),Z909,Z909⟩,⟨(R (R Z1866 u99 99) u108 108),Z5440,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2924,Z6348,Z2924,Z2924⟩⟩,⟨⟨(R u65 Z424 65),Z4228,(R Z7392 u108 108),(R u65 Z424 65)⟩,⟨Z1123,Z4931,Z1123,Z1123⟩,⟨Z2081,(R (R Z5564 u93 93) u109 109),Z2081,Z2081⟩,⟨(R Z3315 u127 127),Z6713,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z583,(R Z4394 u93 93),(R Z7719 u108 108),Z583⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5044,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2450 u109 109) u127 127),Z5696,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3522,(R Z6814 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,Z7038,(R u1 Z36 1)⟩,⟨Z796,Z4668,Z796,Z796⟩,⟨Z1712,Z5343,Z1712,Z1712⟩,⟨(R u84 Z2712 84),Z6108,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u71 Z319 71),Z4027,Z7203,(R u71 Z319 71)⟩,⟨Z969,(R Z4817 u93 93),Z969,Z969⟩,⟨(R u102 Z1957 102),(R Z5481 u109 109),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2957 121),Z6432,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u106 Z481 106),Z4266,(R (R Z7484 u52 52) u108 108),(R u106 Z481 106)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z4959,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2191,Z5589,Z2191,Z2191⟩,⟨Z3352,Z6735,Z3352,Z3352⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4416 u93 93),(R (R Z7821 u52 52) u99 99),(R (R Z649 u93 93) u109 109)⟩,⟨(R u92 Z1377 92),Z5215,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2500,Z5800,Z2500,Z2500⟩,⟨Z3570,Z6858,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,Z7076,(R u65 Z68 65)⟩,⟨(R u1 Z825 1),(R Z4715 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 Z1758 106),Z5384,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u63 Z2827 63),Z6192,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4068 u93 93),(R (R Z7274 u99 99) u108 108),(R u7 Z336 7)⟩,⟨(R u84 Z1015 84),(R Z4841 u109 109),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1990 7),Z5500,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),Z6512,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z517,Z4318,Z7567,Z517⟩,⟨Z1206,Z4979,Z1206,Z1206⟩,⟨Z2247,(R Z5626 u109 109),Z2247,Z2247⟩,⟨Z3390,Z6759,Z3390,Z3390⟩⟩,⟨⟨Z684,(R Z4455 u117 117),(R Z7852 u52 52),Z684⟩,⟨(R u92 Z1439 92),Z5241,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u121 Z2548 121),(R Z5829 u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3617,(R Z6880 u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z163,Z3895,Z7120,Z163⟩,⟨(R Z885 u20 20),Z4749,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1822,(R Z5419 u93 93),Z1822,Z1822⟩,⟨(R Z2876 u127 127),Z6276,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4192,Z7296,(R u71 Z368 71)⟩,⟨Z1077,(R Z4880 u109 109),Z1077,Z1077⟩,⟨Z2047,(R Z5526 u93 93),Z2047,Z2047⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6652 u99 99),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z553,(R Z4356 u117 117),(R Z7629 u108 108),Z553⟩,⟨(R u57 Z1242 57),Z5022,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5647 u117 117),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3447,Z6788,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),Z4508,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u31 Z1558 31),(R (R Z5288 u109 109) u117 117),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2625,Z5956,Z2625,Z2625⟩,⟨Z3665,(R Z6910 u99 99),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3757,(R Z6980 u52 52),(R u65 Z24 65)⟩,⟨Z775,(R (R Z4636 u109 109) u117 117),Z775,Z775⟩,⟨(R Z1656 u95 95),(R Z5323 u117 117),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R u84 Z2699 84),Z6044,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u102 Z288 102),Z3999,(R Z7169 u108 108),(R u102 Z288 102)⟩,⟨Z928,(R Z4799 u93 93),Z928,Z928⟩,⟨Z1871,Z5447,Z1871,Z1871⟩,⟨Z2928,Z6372,Z2928,Z2928⟩⟩,⟨⟨Z440,(R Z4239 u117 117),(R Z7419 u108 108),Z440⟩,⟨Z1127,Z4939,Z1127,Z1127⟩,⟨(R Z2105 u42 42),(R Z5569 u93 93),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3321,Z6717,Z3321,Z3321⟩⟩,⟨⟨(R Z594 u108 108),(R Z4400 u93 93),(R Z7729 u108 108),(R Z594 u108 108)⟩,⟨(R u92 Z1328 92),Z5195,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2454,(R Z5703 u117 117),Z2454,Z2454⟩,⟨Z3530,(R Z6822 u99 99),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R Z7046 u99 99),(R u1 Z40 1)⟩,⟨Z800,Z4682,Z800,Z800⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5348 u117 117),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6124,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4034 u117 117),(R Z7223 u108 108),(R u71 Z324 71)⟩,⟨(R u84 Z1000 84),(R Z4821 u93 93),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u102 Z1966 102),(R Z5485 u109 109),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u121 Z2961 121),Z6448,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u106 Z486 106),Z4286,(R Z7497 u108 108),(R u106 Z486 106)⟩,⟨(R u71 Z1167 71),Z4963,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2204,Z5593,Z2204,Z2204⟩,⟨Z3359,Z6743,Z3359,Z3359⟩⟩,⟨⟨Z653,Z4435,(R (R Z7827 u99 99) u108 108),Z653⟩,⟨(R u92 Z1423 92),Z5220,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R Z2504 u110 110),Z5808,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3591,(R Z6863 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3863,(R Z7088 u99 99),Z88⟩,⟨(R u65 Z843 65),Z4734,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,(R Z5390 u109 109),Z1771,Z1771⟩,⟨(R u63 Z2833 63),(R Z6220 u108 108),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4086,(R Z7279 u108 108),(R u7 Z340 7)⟩,⟨Z1027,(R Z4845 u117 117),Z1027,Z1027⟩,⟨(R u7 Z1996 7),(R Z5509 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),(R Z6528 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z535,Z4323,(R Z7605 u99 99),Z535⟩,⟨(R u84 Z1213 84),Z4985,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2251,(R Z5630 u109 109),Z2251,Z2251⟩,⟨Z3422,Z6764,Z3422,Z3422⟩⟩,⟨⟨Z692,Z4462,Z692,Z692⟩,⟨(R u31 Z1461 31),(R Z5250 u109 109),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5840,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3635,Z6885,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z189,Z3939,Z7127,Z189⟩,⟨(R u84 Z892 84),Z4772,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1829,(R Z5425 u93 93),Z1829,Z1829⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6292,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4198 u93 93),(R Z7313 u99 99),(R u1 Z389 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4886,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2055,(R Z5530 u93 93),Z2055,Z2055⟩,⟨(R u126 Z3201 126),(R Z6668 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z561,(R Z4369 u93 93),(R Z7663 u108 108),Z561⟩,⟨(R u57 Z1250 57),(R Z5029 u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2402,Z5673,Z2402,Z2402⟩,⟨Z3471,Z6794,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z723 7),Z4594,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z5294 u117 117),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2633,Z5972,Z2633,Z2633⟩,⟨Z3690,Z6918,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3719,(R Z6928 u108 108),(R u1 Z7 1)⟩,⟨(R u71 Z742 71),Z4604,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u31 Z1574 31),Z5300,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2646,Z6000,Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3976,(R Z7152 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z902 84),(R Z4780 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1842 u52 52),Z5431,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2912,Z6320,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z402 1),Z4206,(R Z7346 u99 99),(R u1 Z402 1)⟩,⟨Z1105,Z4901,Z1105,Z1105⟩,⟨(R u102 Z2068 102),(R (R Z5555 u93 93) u117 117),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u63 (R u31 Z3231 31) 63),Z6688,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4386 u93 93),(R Z7705 u99 99),(R Z572 u28 28)⟩,⟨(R u121 Z1276 121),(R Z5034 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u63 Z2415 63),(R (R Z5683 u109 109) u117 117),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3500,Z6801,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,(R (R Z7018 u99 99) u108 108),(R u65 Z29 65)⟩,⟨Z782,Z4654,Z782,Z782⟩,⟨(R u1 Z1672 1),(R (R Z5332 u93 93) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u84 Z2705 84),(R Z6076 u99 99),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨Z294,Z4014,Z7190,Z294⟩,⟨(R Z942 u20 20),Z4806,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1895 u38 38),Z5452,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2945 57),(R Z6396 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4255,(R Z7461 u99 99),(R Z462 u42 42)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z4946,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u106 Z2171 106),(R Z5575 u93 93),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3327,Z6725,Z3327,Z3327⟩⟩,⟨⟨Z618,(R (R Z4407 u93 93) u117 117),(R (R Z7801 u52 52) u99 99),Z618⟩,⟨Z1355,Z5202,Z1355,Z1355⟩,⟨Z2463,(R (R Z5792 u109 109) u117 117),Z2463,Z2463⟩,⟨Z3547,(R Z6832 u99 99),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,Z7054,(R u1 Z45 1)⟩,⟨Z808,(R Z4694 u117 117),Z808,Z808⟩,⟨(R u102 Z1751 102),Z5356,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6160,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4042,(R Z7241 u99 99),(R u71 Z329 71)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z4829,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5491,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6476,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z499,(R Z4300 u117 117),(R Z7542 u108 108),Z499⟩,⟨Z1191,(R (R Z4971 u93 93) u109 109),Z1191,Z1191⟩,⟨Z2214,Z5618,Z2214,Z2214⟩,⟨Z3378,Z6749,Z3378,Z3378⟩⟩,⟨⟨Z663,Z4443,(R Z7837 u108 108),Z663⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5229 u93 93),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u57 Z2515 57),(R Z5820 u109 109),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3608,(R Z6870 u108 108),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3880,(R Z7100 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z856 65),Z4739,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z5400,Z1788,Z1788⟩,⟨(R u63 Z2842 63),Z6240,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4096,(R (R Z7288 u52 52) u108 108),(R u71 Z361 71)⟩,⟨Z1049,Z4871,Z1049,Z1049⟩,⟨(R u71 Z2018 71),(R Z5516 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,Z6620,Z3071,Z3071⟩⟩,⟨⟨Z544,Z4344,(R Z7615 u99 99),Z544⟩,⟨Z1224,Z4993,Z1224,Z1224⟩,⟨Z2262,Z5638,Z2262,Z2262⟩,⟨Z3430,(R Z6775 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R Z703 u110 110),Z4488,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1545 126),Z5256,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2596,Z5854,Z2596,Z2596⟩,⟨Z3647,Z6893,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,(R Z6942 u108 108),(R u1 Z17 1)⟩,⟨Z758,(R Z4622 u109 109),Z758,Z758⟩,⟨(R u92 Z1643 92),Z5310,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R Z2664 u99 99),(R Z6016 u108 108),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨Z247,Z3986,(R (R Z7156 u52 52) u99 99),Z247⟩,⟨(R u84 Z906 84),Z4786,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1860,Z5437,Z1860,Z1860⟩,⟨Z2920,(R Z6336 u108 108),Z2920,Z2920⟩⟩,⟨⟨(R u65 Z418 65),(R Z4223 u109 109),(R Z7378 u99 99),(R u65 Z418 65)⟩,⟨Z1114,Z4928,Z1114,Z1114⟩,⟨Z2073,(R (R Z5561 u93 93) u109 109),Z2073,Z2073⟩,⟨(R u126 Z3304 126),(R Z6704 u52 52),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z577,(R (R Z4391 u93 93) u109 109),(R (R Z7714 u99 99) u108 108),Z577⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5039,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2434,(R Z5689 u117 117),Z2434,Z2434⟩,⟨Z3517,Z6810,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R Z7031 u108 108),(R u65 Z33 65)⟩,⟨Z790,Z4662,Z790,Z790⟩,⟨(R u65 Z1694 65),(R Z5337 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2709,(R Z6096 u52 52),Z2709,Z2709⟩⟩,⟨⟨(R u7 Z316 7),Z4022,(R Z7198 u108 108),(R u7 Z316 7)⟩,⟨(R u84 Z948 84),Z4810,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1953 102),Z5476,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u121 Z2954 121),Z6420,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4262,(R Z7479 u108 108),(R u106 Z476 106)⟩,⟨(R u7 Z1145 7),Z4954,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z5581 u93 93) u117 117),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3339,Z6731,Z3339,Z3339⟩⟩,⟨⟨Z625,(R Z4411 u93 93),(R Z7812 u108 108),Z625⟩,⟨(R Z1365 u28 28),Z5210,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2488,Z5797,Z2488,Z2488⟩,⟨Z3564,(R Z6837 u52 52),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,Z7070,(R u65 Z65 65)⟩,⟨(R u1 Z814 1),Z4702,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5361,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6180,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4064,Z7269,(R u71 Z333 71)⟩,⟨(R u84 Z1012 84),(R Z4834 u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1984 7),Z5496,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6492,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z512,Z4308,(R Z7557 u108 108),Z512⟩,⟨Z1202,(R (R Z4975 u93 93) u117 117),Z1202,Z1202⟩,⟨(R (R Z2239 u99 99) u108 108),Z5622,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3385,Z6756,Z3385,Z3385⟩⟩,⟨⟨Z680,Z4450,(R Z7846 u52 52),Z680⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5238,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u121 Z2541 121),(R Z5825 u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3614,(R Z6876 u52 52),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z156,Z3884,Z7107,Z156⟩,⟨Z881,Z4745,Z881,Z881⟩,⟨Z1818,Z5409,Z1818,Z1818⟩,⟨(R (R Z2873 u117 117) u127 127),Z6264,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4115,Z7293,(R u71 Z365 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4877 u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2030,(R Z5523 u93 93),Z2030,Z2030⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6640 u99 99) u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z548,Z4351,(R Z7623 u108 108),Z548⟩,⟨Z1232,Z4999,Z1232,Z1232⟩,⟨Z2310,(R Z5643 u117 117),Z2310,Z2310⟩,⟨Z3443,Z6785,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),(R Z4498 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u31 Z1555 31),Z5280,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R Z2611 u122 122),(R Z5864 u117 117),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3656,Z6900,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3743,(R Z6964 u99 99),(R u65 Z21 65)⟩,⟨Z771,(R Z4627 u109 109),Z771,Z771⟩,⟨(R u92 Z1650 92),(R Z5319 u109 109),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u84 Z2696 84),Z6032,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R Z271 u38 38),(R Z3994 u93 93),(R Z7163 u108 108),(R Z271 u38 38)⟩,⟨Z910,Z4792,Z910,Z910⟩,⟨(R Z1867 u99 99),Z5441,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2925,Z6352,Z2925,Z2925⟩⟩,⟨⟨(R u65 Z427 65),Z4232,(R (R Z7393 u52 52) u108 108),(R u65 Z427 65)⟩,⟨Z1124,(R Z4933 u117 117),Z1124,Z1124⟩,⟨Z2083,(R Z5566 u93 93),Z2083,Z2083⟩,⟨Z3317,Z6714,Z3317,Z3317⟩⟩,⟨⟨(R u92 Z584 92),(R Z4395 u93 93),(R Z7723 u108 108),(R u92 Z584 92)⟩,⟨(R u92 Z1317 92),(R Z5047 u117 117),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5698 u117 117),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3524,Z6815,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3805,Z7039,(R u1 Z37 1)⟩,⟨Z797,Z4674,Z797,Z797⟩,⟨Z1715,(R Z5344 u109 109),Z1715,Z1715⟩,⟨Z2713,Z6112,Z2713,Z2713⟩⟩,⟨⟨(R u71 Z320 71),Z4028,(R Z7208 u99 99),(R u71 Z320 71)⟩,⟨(R u84 Z997 84),(R (R Z4818 u93 93) u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1960 102),(R Z5482 u109 109),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z2958 121),(R Z6436 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4278,(R Z7488 u52 52),(R u106 Z482 106)⟩,⟨(R u71 Z1158 71),Z4960,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2194,(R Z5590 u109 109),Z2194,Z2194⟩,⟨Z3353,Z6737,Z3353,Z3353⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4421,(R (R Z7823 u99 99) u108 108),(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1393 u95 95),Z5216,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2501 u108 108) u110 110),Z5802,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3572,(R Z6859 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R Z7078 u108 108),(R u65 Z69 65)⟩,⟨(R u1 Z827 1),(R Z4716 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1767,Z5385,Z1767,Z1767⟩,⟨Z2828,(R Z6208 u99 99),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z337 7),Z4069,(R Z7275 u99 99),(R u7 Z337 7)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z4842,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u7 Z1992 7),Z5501,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),Z6516,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z518,Z4319,(R Z7571 u99 99),Z518⟩,⟨(R Z1207 u20 20),Z4982,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2248,(R Z5627 u109 109),Z2248,Z2248⟩,⟨Z3412,(R Z6760 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z686,(R Z4456 u117 117),Z686,Z686⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5243 u117 117),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R Z2556 u117 117),(R (R Z5832 u109 109) u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3619,(R Z6881 u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3907,(R Z7121 u99 99),(R Z164 u20 20)⟩,⟨(R Z887 u20 20),Z4769,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1823,(R Z5422 u93 93),Z1823,Z1823⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6280 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4194,(R Z7300 u99 99),(R u71 Z369 71)⟩,⟨Z1079,(R Z4881 u109 109),Z1079,Z1079⟩,⟨Z2048,(R Z5527 u93 93),Z2048,Z2048⟩,⟨(R u126 Z3195 126),Z6656,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z555,Z4358,(R Z7630 u52 52),Z555⟩,⟨(R u57 Z1244 57),Z5023,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5648 u117 117),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3452,(R Z6789 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4589 u109 109),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u31 Z1559 31),(R Z5289 u109 109),(R u31 Z1559 31),(R u31 Z1559 31)⟩,⟨Z2629,Z5960,Z2629,Z2629⟩,⟨Z3666,(R Z6913 u108 108),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R Z6985 u99 99),(R u65 Z25 65)⟩,⟨Z777,(R Z4642 u109 109),Z777,Z777⟩,⟨Z1659,Z5324,Z1659,Z1659⟩,⟨Z2700,Z6048,Z2700,Z2700⟩⟩,⟨⟨(R u102 Z289 102),Z4001,Z7176,(R u102 Z289 102)⟩,⟨Z935,Z4800,Z935,Z935⟩,⟨Z1885,Z5448,Z1885,Z1885⟩,⟨Z2929,(R Z6376 u99 99),Z2929,Z2929⟩⟩,⟨⟨Z443,(R Z4240 u117 117),(R Z7421 u52 52),Z443⟩,⟨Z1128,Z4940,Z1128,Z1128⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5570 u93 93),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3322,Z6719,Z3322,Z3322⟩⟩,⟨⟨Z599,(R Z4402 u93 93),(R Z7730 u52 52),Z599⟩,⟨(R Z1339 u122 122),Z5196,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u46 Z2455 46),Z5705,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3531,Z6824,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,Z7047,(R u1 Z41 1)⟩,⟨Z803,Z4683,Z803,Z803⟩,⟨(R u102 Z1744 102),Z5349,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6128,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4036 u117 117),Z7224,(R u71 Z325 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z4822 u93 93) u117 117),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u102 Z1969 102),(R Z5486 u109 109),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z2962 121),Z6452,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z487,Z4288,(R Z7505 u99 99),Z487⟩,⟨(R u71 Z1171 71),Z4964,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,(R Z5594 u117 117),Z2207,Z2207⟩,⟨Z3372,(R Z6744 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z654,Z4436,(R (R (R Z7828 u52 52) u99 99) u108 108),Z654⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5222 u93 93),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R (R Z2506 u108 108) u110 110),Z5809,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3593,(R Z6864 u99 99),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,(R Z7091 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z845 65),Z4735,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,(R Z5391 u109 109),Z1773,Z1773⟩,⟨(R u63 Z2836 63),Z6224,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z341 7),Z4088,Z7280,(R u7 Z341 7)⟩,⟨Z1032,Z4847,Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R Z5512 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3058 121),Z6532,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z538,Z4334,(R Z7608 u108 108),Z538⟩,⟨(R u84 Z1219 84),Z4986,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2252,Z5632,Z2252,Z2252⟩,⟨Z3424,Z6766,Z3424,Z3424⟩⟩,⟨⟨Z695,Z4463,Z695,Z695⟩,⟨(R (R Z1472 u30 30) u61 61),Z5251,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2584 u52 52) u58 58),Z5841,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3641,Z6886,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3947,(R Z7145 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z894 84),Z4775,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1831,(R Z5426 u93 93),Z1831,Z1831⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6296,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4199 u93 93),Z7320,(R u1 Z392 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4887,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z2058 102),(R (R Z5551 u93 93) u109 109),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u126 Z3203 126),Z6672,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z564,(R Z4370 u93 93),(R (R Z7669 u99 99) u108 108),Z564⟩,⟨(R u57 Z1251 57),(R Z5030 u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u63 Z2404 63),Z5674,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3472,Z6795,Z3472,Z3472⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4595,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u31 Z1564 31),Z5295,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R Z2634 u52 52),Z5976,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3696,Z6920,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3722,Z6934,(R u1 Z13 1)⟩,⟨(R u71 Z746 71),Z4610,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,(R Z5303 u117 117),Z1606,Z1606⟩,⟨Z2661,(R Z6004 u99 99),Z2661,Z2661⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3982,(R Z7153 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z903 84),Z4782,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1844 u52 52),Z5434,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2913,(R Z6324 u99 99),Z2913,Z2913⟩⟩,⟨⟨(R u1 Z404 1),Z4218,(R Z7349 u108 108),(R u1 Z404 1)⟩,⟨Z1107,Z4922,Z1107,Z1107⟩,⟨(R u102 Z2070 102),(R Z5557 u93 93),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6692 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z573,(R Z4387 u93 93),(R Z7708 u108 108),Z573⟩,⟨(R u121 Z1277 121),Z5036,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u63 Z2417 63),(R Z5684 u109 109),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3501,(R Z6802 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,(R (R Z7020 u52 52) u99 99),(R u65 Z30 65)⟩,⟨Z783,Z4655,Z783,Z783⟩,⟨(R u1 Z1674 1),(R Z5333 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2706,Z6080,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z304 7),(R Z4017 u109 109),Z7191,(R u7 Z304 7)⟩,⟨Z943,Z4807,Z943,Z943⟩,⟨Z1897,(R Z5473 u109 109),Z1897,Z1897⟩,⟨(R u57 Z2946 57),Z6400,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4256,(R Z7464 u108 108),(R u106 Z470 106)⟩,⟨(R u7 Z1139 7),Z4949,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R Z5577 u93 93) u117 117),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3328,Z6726,Z3328,Z3328⟩⟩,⟨⟨Z620,(R (R Z4408 u93 93) u117 117),(R Z7804 u108 108),Z620⟩,⟨(R u31 Z1358 31),Z5205,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u46 Z2469 46),(R Z5793 u109 109),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3548,Z6834,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,Z7056,(R u65 Z62 65)⟩,⟨Z809,(R Z4695 u117 117),Z809,Z809⟩,⟨(R u106 Z1752 106),Z5357,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u126 Z2813 126),Z6168,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4044,(R Z7244 u108 108),(R u71 Z330 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z4830 u109 109),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5492,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u57 Z3020 57),(R Z6480 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z500,Z4302,(R Z7547 u99 99),Z500⟩,⟨Z1196,(R Z4972 u93 93),Z1196,Z1196⟩,⟨(R (R Z2236 u99 99) u108 108),Z5619,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3380,Z6750,Z3380,Z3380⟩⟩,⟨⟨(R u46 Z670 46),Z4446,(R (R Z7838 u52 52) u108 108),(R u46 Z670 46)⟩,⟨(R u92 Z1430 92),(R (R Z5231 u93 93) u117 117),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u57 Z2516 57),(R Z5821 u109 109),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3609,(R Z6872 u52 52),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,Z7101,(R u71 (R u65 Z125 65) 71)⟩,⟨Z859,Z4742,Z859,Z859⟩,⟨Z1789,Z5401,Z1789,Z1789⟩,⟨Z2848,Z6244,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z362 71),Z4103,(R Z7289 u108 108),(R u71 Z362 71)⟩,⟨Z1050,(R Z4872 u117 117),Z1050,Z1050⟩,⟨(R u71 Z2019 71),(R (R Z5517 u93 93) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6628,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z545,Z4345,(R (R Z7616 u52 52) u99 99),Z545⟩,⟨(R u84 Z1225 84),(R Z4994 u109 109),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 Z2297 46),(R Z5639 u117 117),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3433,(R Z6777 u52 52),Z3433,Z3433⟩⟩,⟨⟨(R Z704 u110 110),Z4490,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1546 126),(R Z5277 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2598,(R Z5857 u117 117),Z2598,Z2598⟩,⟨Z3649,(R Z6894 u99 99),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R Z6952 u99 99),(R u1 Z18 1)⟩,⟨Z759,(R Z4623 u109 109),Z759,Z759⟩,⟨(R u92 Z1644 92),Z5314,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R Z2665 u99 99),Z6020,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z268,Z3988,(R Z7157 u99 99),Z268⟩,⟨Z907,Z4787,Z907,Z907⟩,⟨Z1863,Z5438,Z1863,Z1863⟩,⟨Z2921,Z6340,Z2921,Z2921⟩⟩,⟨⟨(R u65 Z421 65),(R Z4224 u109 109),(R (R Z7379 u99 99) u108 108),(R u65 Z421 65)⟩,⟨Z1116,(R Z4929 u109 109),Z1116,Z1116⟩,⟨Z2074,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2074,Z2074⟩,⟨(R u126 Z3305 126),Z6708,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u92 Z578 92),(R (R Z4392 u93 93) u109 109),(R Z7715 u99 99),(R u92 Z578 92)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5040,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2448 u109 109) u127 127),Z5691,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3519,(R Z6811 u99 99),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,(R (R Z7032 u52 52) u108 108),(R u65 Z34 65)⟩,⟨Z791,Z4666,Z791,Z791⟩,⟨(R u65 Z1695 65),(R Z5338 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u84 Z2710 84),Z6100,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u7 Z317 7),Z4024,Z7199,(R u7 Z317 7)⟩,⟨(R u84 Z952 84),(R Z4813 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1954 102),(R Z5477 u117 117),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2955 121),(R Z6424 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z478,Z4263,(R Z7481 u52 52),Z478⟩,⟨(R u31 (R u7 Z1146 7) 31),Z4957,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R Z5582 u93 93) u117 117),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3341,Z6733,Z3341,Z3341⟩⟩,⟨⟨(R Z646 u93 93),(R Z4414 u93 93),(R (R Z7813 u52 52) u108 108),(R Z646 u93 93)⟩,⟨(R u92 Z1375 92),Z5213,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2489,(R Z5798 u117 117),Z2489,Z2489⟩,⟨Z3566,(R Z6856 u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,Z7071,(R u65 Z66 65)⟩,⟨(R u1 Z817 1),Z4703,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5382 u109 109),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2825,Z6184,Z2825,Z2825⟩⟩,⟨⟨Z334,(R Z4065 u93 93),(R Z7272 u99 99),Z334⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4836,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u7 Z1986 7),Z5497,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6504,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z514,(R Z4315 u93 93),(R Z7561 u108 108),Z514⟩,⟨(R Z1203 u20 20),(R Z4976 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5623,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3386,(R Z6757 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z681,Z4451,(R (R Z7849 u52 52) u108 108),Z681⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5239 u109 109),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u121 Z2542 121),(R Z5826 u109 109),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3615,(R Z6878 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z159,Z3885,Z7110,Z159⟩,⟨Z882,Z4746,Z882,Z882⟩,⟨Z1819,Z5415,Z1819,Z1819⟩,⟨(R Z2874 u117 117),(R Z6268 u99 99),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z366 71),Z4116,Z7294,(R u71 Z366 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4878 u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2035,(R (R Z5524 u93 93) u109 109),Z2035,Z2035⟩,⟨(R u92 Z3106 92),(R Z6644 u99 99),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z550,(R Z4354 u117 117),(R Z7627 u108 108),Z550⟩,⟨Z1235,Z5000,Z1235,Z1235⟩,⟨(R Z2321 u61 61),Z5644,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3445,(R Z6786 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4502,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u31 Z1556 31),(R Z5285 u109 109),(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨(R Z2612 u122 122),Z5866,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3658,Z6901,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,Z6971,(R u65 Z22 65)⟩,⟨Z772,(R Z4630 u109 109),Z772,Z772⟩,⟨(R u92 Z1651 92),Z5320,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2697,Z6036,Z2697,Z2697⟩⟩,⟨⟨(R Z272 u38 38),(R Z3995 u93 93),(R Z7167 u108 108),(R Z272 u38 38)⟩,⟨Z915,Z4793,Z915,Z915⟩,⟨(R (R Z1868 u99 99) u108 108),Z5445,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2926,Z6356,Z2926,Z2926⟩⟩,⟨⟨(R u65 Z428 65),Z4235,(R Z7407 u108 108),(R u65 Z428 65)⟩,⟨Z1125,Z4937,Z1125,Z1125⟩,⟨(R u57 Z2095 57),(R Z5567 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3318,Z6715,Z3318,Z3318⟩⟩,⟨⟨(R u92 Z586 92),(R Z4396 u93 93),(R Z7727 u108 108),(R u92 Z586 92)⟩,⟨Z1322,Z5193,Z1322,Z1322⟩,⟨(R Z2452 u127 127),Z5699,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3527,(R Z6816 u52 52),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3806,Z7040,(R u1 Z38 1)⟩,⟨Z798,Z4675,Z798,Z798⟩,⟨(R (R Z1734 u38 38) u42 42),Z5345,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2735,Z6116,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z321 71),Z4030,(R Z7211 u108 108),(R u71 Z321 71)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4819 u93 93),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u102 Z1962 102),(R Z5483 u109 109),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u121 Z2959 121),Z6440,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4282 u109 109),Z7489,(R u106 Z484 106)⟩,⟨(R u71 Z1161 71),Z4961,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2196,Z5591,Z2196,Z2196⟩,⟨Z3355,Z6740,Z3355,Z3355⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4422,(R Z7824 u99 99),(R (R Z651 u93 93) u109 109)⟩,⟨(R u92 Z1421 92),Z5217,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z5803 u117 117),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3579,Z6860,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,Z7081,(R u65 Z70 65)⟩,⟨(R u1 Z830 1),Z4722,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1768,Z5387,Z1768,Z1768⟩,⟨Z2829,Z6212,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z338 7),Z4071,(R (R Z7276 u52 52) u99 99),(R u7 Z338 7)⟩,⟨(R u84 Z1019 84),Z4843,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1993 7),(R Z5503 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),(R Z6520 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z519,Z4321,(R Z7581 u99 99),Z519⟩,⟨(R u84 Z1209 84),(R Z4983 u109 109),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2249,(R (R Z5628 u109 109) u117 117),Z2249,Z2249⟩,⟨Z3413,Z6761,Z3413,Z3413⟩⟩,⟨⟨Z689,Z4458,Z689,Z689⟩,⟨(R u92 Z1443 92),Z5245,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2560,Z5838,Z2560,Z2560⟩,⟨Z3620,(R Z6883 u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3915,Z7122,(R Z166 u20 20)⟩,⟨(R Z888 u20 20),(R Z4770 u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1825,(R (R Z5423 u93 93) u109 109),Z1825,Z1825⟩,⟨Z2878,Z6284,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z370 71),Z4196,Z7308,(R u71 Z370 71)⟩,⟨Z1082,Z4883,Z1082,Z1082⟩,⟨(R Z2052 u38 38),(R (R Z5528 u93 93) u117 117),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3197 126),(R Z6660 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z557,Z4362,(R Z7636 u99 99),Z557⟩,⟨(R u57 Z1245 57),Z5024,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z5650,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3469,Z6790,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z720 7),(R Z4590 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5292,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2630,Z5964,Z2630,Z2630⟩,⟨Z3668,Z6914,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R Z6988 u108 108),(R u65 Z26 65)⟩,⟨Z778,(R Z4643 u109 109),Z778,Z778⟩,⟨(R u1 Z1663 1),Z5325,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u84 Z2701 84),Z6052,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u102 Z291 102),Z4002,(R Z7181 u99 99),(R u102 Z291 102)⟩,⟨(R Z938 u20 20),Z4801,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1888,Z5449,Z1888,Z1888⟩,⟨Z2930,Z6380,Z2930,Z2930⟩⟩,⟨⟨Z446,Z4246,(R Z7430 u108 108),Z446⟩,⟨Z1129,Z4943,Z1129,Z1129⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5572 u93 93),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3323,Z6720,Z3323,Z3323⟩⟩,⟨⟨Z606,(R Z4403 u93 93),(R Z7798 u99 99),Z606⟩,⟨Z1341,Z5199,Z1341,Z1341⟩,⟨(R u46 Z2456 46),(R Z5789 u109 109),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3534,(R Z6825 u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R Z7049 u108 108),(R u1 Z42 1)⟩,⟨Z805,Z4684,Z805,Z805⟩,⟨(R u106 Z1746 106),Z5350,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6144 u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4038,(R Z7225 u52 52),(R u71 Z326 71)⟩,⟨(R u84 Z1002 84),(R Z4823 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5488,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u121 Z2963 121),Z6464,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,Z4291,(R Z7510 u52 52),Z493⟩,⟨(R u71 Z1174 71),(R Z4966 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2210,Z5595,Z2210,Z2210⟩,⟨Z3373,Z6745,Z3373,Z3373⟩⟩,⟨⟨Z657,(R Z4438 u109 109),(R (R Z7829 u99 99) u108 108),Z657⟩,⟨(R u92 Z1426 92),(R Z5223 u93 93),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2507,(R Z5817 u109 109),Z2507,Z2507⟩,⟨Z3594,(R (R Z6865 u99 99) u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,Z7095,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z847 65),Z4736,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1779,(R Z5394 u109 109),Z1779,Z1779⟩,⟨Z2837,(R Z6228 u52 52),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z342 7),(R Z4089 u109 109),(R Z7283 u108 108),(R u7 Z342 7)⟩,⟨Z1044,(R Z4868 u109 109),Z1044,Z1044⟩,⟨(R u71 Z2007 71),(R (R Z5513 u93 93) u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3059 121),(R Z6604 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z540,(R Z4338 u109 109),(R Z7612 u99 99),Z540⟩,⟨(R u84 Z1220 84),(R Z4987 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2259,Z5633,Z2259,Z2259⟩,⟨Z3425,Z6771,Z3425,Z3425⟩⟩,⟨⟨(R Z700 u110 110),Z4464,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1541 126),Z5253,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5848 u117 117),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3642,Z6888,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3955,Z7146,(R u7 (R u1 Z205 1) 7)⟩,⟨Z897,(R Z4776 u109 109),Z897,Z897⟩,⟨Z1833,(R (R Z5427 u93 93) u117 117),Z1833,Z1833⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6300,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4200 u93 93),(R Z7325 u99 99),(R u1 Z396 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4891,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z2059 102),(R Z5552 u93 93),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u126 Z3208 126),(R Z6676 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4371 u93 93),(R (R Z7671 u52 52) u99 99),(R Z569 u28 28)⟩,⟨(R u121 Z1265 121),(R Z5031 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u63 Z2407 63),(R Z5676 u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3489,Z6798,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z733 71),Z4598,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5296,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R Z2635 u52 52),Z5980,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3703,Z6921,Z3703,Z3703⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38604 ok38604)
