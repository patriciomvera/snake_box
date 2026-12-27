import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s41055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 909811792090497050) (lf 57349)) (node (lf 8338730055520019054755) (lf 1144040758518464614) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 9371972912422530613306) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 134701315325990) (lf 1859683) (lf 1859683))) (node (node (lf 900799099506311300) (lf 3440987) (lf 7453367401470543560740) (lf 900799099506311300)) (node (lf 130304007577741) (lf 102266795671606) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410416455883) (lf 8265123246295321624660) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315693613) (lf 138004682096744) (lf 7315693613) (lf 7315693613))) (node (node (lf 1204243) (lf 918817896196046872) (lf 909831583702794302) (lf 1204243)) (node (lf 65425170161703) (lf 139654620758136) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728707) (lf 1130514566271811592) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 666609716033650700) (lf 8523800679) (lf 8523800679))) (node (node (lf 84122707067016) (lf 954865381221548043) (lf 84122707067016) (lf 84122707067016)) (node (lf 17114325179) (lf 8412553067204515938358) (lf 17114325179) (lf 17114325179)) (node (lf 122610245001371) (lf 1130534358420930582) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 7453178241490100633620) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335429) (lf 3359035) (lf 765696604954247194) (lf 1335429)) (node (lf 10846928735012479320070) (lf 139648178307096) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736546106338197510) (lf 9150539933640156676168) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13134568226422339960868) (lf 1130512369932877872) (lf 13134568226422339960868) (lf 13134568226422339960868))) (node (node (lf 81000834017446539126980612) (lf 3539301) (lf 101166210482214) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 125356808634426) (lf 7449468971) (lf 7449468971)) (node (lf 100344827939107644646129676) (lf 9150621005030519259220) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503584176538181550126) (lf 7453160220494521352200) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7748434236364146507923) (lf 13690830859) (lf 1071965570348154950) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 7527172396562072010796) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653364884) (lf 1130496974353940492) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 206716307161192) (lf 693631314334793740) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 981886983952621706) (lf 954873077803057163) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12685090993) (lf 8043735279319965663286) (lf 12685090993) (lf 12685090993)) (node (lf 761941) (lf 137999044902938) (lf 761941) (lf 761941)) (node (lf 3244301) (lf 765693306419363860) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 101166210138144) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 8265060162915189489688) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453641) (lf 1035937872572366920) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526599) (lf 1130525565012131902) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647215) (lf 3482023) (lf 101166478983210) (lf 647215)) (node (lf 1369121227842879504) (lf 125358016593996) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6375989323) (lf 8486529217773582450784) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 909828288926007304) (lf 974931) (lf 974931))) (node (node (lf 116558434312324) (lf 17046683659) (lf 116558434312324) (lf 116558434312324)) (node (lf 11585104751532957909034) (lf 9371864818334892130348) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1108007568218308758) (lf 1103473178103300116) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 893021) (lf 828755799320117260) (lf 893021) (lf 893021))) (node (node (lf 4228128799) (lf 1144026464867303500) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 9150593966940080570422) (lf 14161584323) (lf 14161584323)) (node (lf 12913288357932668928030) (lf 138003608223776) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277083) (lf 81370840432660) (lf 3277083) (lf 3277083)))) (node (node (node (lf 188423) (lf 3244369) (lf 999910174259494944) (lf 188423)) (node (lf 59926403964965) (lf 9371954879332323426328) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490503876) (lf 9150566957436944203852) (lf 13490503876) (lf 13490503876)) (node (lf 66527500738633) (lf 1130534361910591562) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7600842271574581133446) (lf 3391869) (lf 909823888732012592) (lf 7600842271574581133446)) (node (lf 3959840803) (lf 136354072559706) (lf 3959840803) (lf 3959840803)) (node (lf 12396576851988690042896) (lf 1130480481410842632) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023635) (lf 8781559980984648679432) (lf 2023635) (lf 2023635))) (node (node (lf 6715326495144419672198) (lf 94567328989228) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548475) (lf 1008900881645305900) (lf 1548475) (lf 1548475)) (node (lf 52233044189211) (lf 137998775877654) (lf 52233044189211) (lf 52233044189211)) (node (lf 14093884496544902529118) (lf 909804095912099852) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214797329) (lf 119856096428122) (lf 2214797329) (lf 2214797329)) (node (lf 97926090784102505085681668) (lf 9150485882748046737466) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587295) (lf 134701180977188) (lf 17114587295) (lf 17114587295)) (node (lf 3227943) (lf 7453277321781414592534) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548869) (lf 3309873) (lf 6493992588950267789338) (lf 548869)) (node (lf 6778363941) (lf 94568200896536) (lf 6778363941) (lf 6778363941)) (node (lf 7822338331541218279556) (lf 7822338331533634011208) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504023779) (lf 138001058709546) (lf 15504023779) (lf 15504023779))) (node (node (lf 106507) (lf 3244383) (lf 8191264186018032074788) (lf 106507)) (node (lf 8707709976289488486564) (lf 119858981978166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 981897982156300426) (lf 9150566961834990714964) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1941709) (lf 5534689829625983565832) (lf 1941709) (lf 1941709))) (node (node (lf 1812127763) (lf 1008889888743620632) (lf 104460584615998) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 8264961094718503436332) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1744981) (lf 1130525561388253192) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 8781316788803793485836) (lf 16712130791) (lf 16712130791))) (node (node (lf 101165338624136) (lf 981886982677020730) (lf 101165338624136) (lf 101165338624136)) (node (lf 17114325167) (lf 8043681236124437119030) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029609626) (lf 1130494776270176282) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3449251) (lf 765693303332274196) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597575) (lf 3522875) (lf 101165405175834) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 8486276976612030644248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007486189767) (lf 8486484168583169130568) (lf 127007486189767) (lf 127007486189767)) (node (lf 1099008066820260004) (lf 138001461477438) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 918813498284261508) (lf 3309929) (lf 1071957877524906022) (lf 918813498284261508)) (node (lf 11879702699) (lf 112163608428616) (lf 11879702699) (lf 11879702699)) (node (lf 1062970472097464516) (lf 9372062998708729348180) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718415) (lf 7305604282303086018568) (lf 17114718415) (lf 17114718415))) (node (node (lf 204821) (lf 14630871130) (lf 111057654448202) (lf 204821)) (node (lf 9076653869361651925142) (lf 8412616112101741101100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967005383) (lf 1130514566540247052) (lf 14967005383) (lf 14967005383)) (node (lf 136905708437688) (lf 101164465258508) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2214813709) (lf 1026930675532202056) (lf 2214813709) (lf 2214813709)) (node (lf 12752191664) (lf 954863183674900534) (lf 12752191664) (lf 12752191664)) (node (lf 14832853197) (lf 137999849668640) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 792714905257377812) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 909820588183601184) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 8043735262827291246616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933703852101) (lf 1144024264971468872) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805726941351) (lf 138001863278660) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302673) (lf 3473779) (lf 891806191687614506) (lf 1302673)) (node (lf 11879702701) (lf 139651667968076) (lf 11879702701) (lf 11879702701)) (node (lf 7449862223) (lf 1035951066711900256) (lf 7449862223) (lf 7449862223)) (node (lf 1007667) (lf 7453340364479616499720) (lf 1007667) (lf 1007667))) (node (node (lf 10256632912558071889926) (lf 900814492802809900) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105016045559979) (lf 8486457131592242069548) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526426865737) (lf 1103486372243030036) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056381) (lf 7453277316283856453644) (lf 2056381) (lf 2056381))) (node (node (lf 6375596059) (lf 1008922874092453972) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 9150611981338590085174) (lf 15235342531) (lf 15235342531)) (node (lf 123710025195679) (lf 1130494776941264932) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490077) (lf 7453178242589612261398) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1237127) (lf 3342675) (lf 130849266532384) (lf 1237127)) (node (lf 11068532859376786292772) (lf 100067101294636) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13490487432) (lf 1008918473831350348) (lf 13490487432) (lf 13490487432)) (node (lf 61030076801067) (lf 16442523728) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 3288473613) (lf 3506557) (lf 909834889216999492) (lf 3288473613)) (node (lf 12282388627) (lf 15033253984) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 137997836353544) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 5534689831825006821388) (lf 2056371) (lf 2056371))) (node (node (lf 48929945346069) (lf 900819990360948790) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638576148527) (lf 1026915280154820652) (lf 34638576148527) (lf 34638576148527)) (node (lf 50033349713947) (lf 1130496975025029142) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204310388927) (lf 76972793921548) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2617548835) (lf 1035951068658057312) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342723) (lf 8043735281518988918842) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690018337) (lf 1130496976098770982) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 101165136936982) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548875) (lf 3424565) (lf 7453232287984164061210) (lf 548875)) (node (lf 94569074278532) (lf 112160387203096) (lf 94569074278532) (lf 94569074278532)) (node (lf 8412670172896167501956) (lf 8486421118188385828936) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007331) (lf 1130514568553513002) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155211) (lf 3440993) (lf 828755801064947750) (lf 1155211)) (node (lf 8707709976289488437388) (lf 12214681654) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921925) (lf 1008922871877861460) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 7305577260705321746440) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 11543863340) (lf 891820485338775620) (lf 10403094675)) (node (lf 105015777091735) (lf 9150404810258172526636) (lf 105015777091735) (lf 105015777091735)) (node (lf 51132995510293) (lf 1103463281961631756) (lf 51132995510293) (lf 51132995510293)) (node (lf 2089207) (lf 6051225687487578062860) (lf 2089207) (lf 2089207))) (node (node (lf 3959644179) (lf 102261695397895) (lf 3959644179) (lf 3959644179)) (node (lf 140200551866551) (lf 900819988146356278) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321755) (lf 1130507970409906202) (lf 6510321755) (lf 6510321755)) (node (lf 3178761) (lf 81369766297620) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3277119) (lf 7453367395972985421850) (lf 1597587)) (node (lf 1035927981061849222) (lf 837753100688637976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486430125394151096454) (lf 8486511190180933402696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 16443179096) (lf 1892455) (lf 1892455))) (node (node (lf 139275) (lf 3457387) (lf 909818390100131878) (lf 139275)) (node (lf 11745452199) (lf 125357748158536) (lf 11745452199) (lf 11745452199)) (node (lf 8707854107422429315212) (lf 9150593986731289870426) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960177) (lf 909801896485847048) (lf 16040960177) (lf 16040960177))) (node (node (lf 696341) (lf 15301959780) (lf 696341) (lf 696341)) (node (lf 12416639129) (lf 9371846803936382615596) (lf 12416639129) (lf 12416639129)) (node (lf 14966907031) (lf 137998105378828) (lf 14966907031) (lf 14966907031)) (node (lf 1007723) (lf 76972793528332) (lf 1007723) (lf 1007723))) (node (node (lf 6241394709) (lf 954875280517398604) (lf 6241394709) (lf 6241394709)) (node (lf 5033730115) (lf 8412697182392592056374) (lf 5033730115) (lf 5033730115)) (node (lf 1008927827197329612) (lf 138001460477984) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3162391) (lf 7453340371076686266388) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3342667) (lf 12348751904) (lf 13221568645)) (node (lf 837765199746654346) (lf 954846691000483864) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 48933166948361) (lf 8412670172889455689804) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365720846502) (lf 138001997496390) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433739) (lf 3424633) (lf 909820590197129258) (lf 1433739)) (node (lf 1450157) (lf 126458065109076) (lf 1450157) (lf 1450157)) (node (lf 14966972615) (lf 9372063005305799114848) (lf 14966972615) (lf 14966972615)) (node (lf 13651140118577370775602) (lf 882780300735184904) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10268893331) (lf 954857688331354156) (lf 10268893331) (lf 10268893331)) (node (lf 105015911276699) (lf 8265123224305089069100) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287234073) (lf 1130514567077117972) (lf 53332287234073) (lf 53332287234073)) (node (lf 1941725) (lf 909828289194442764) (lf 1941725) (lf 1941725))) (node (node (lf 10671579287) (lf 116557561544788) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 1144014369366818870) (lf 1613893) (lf 1613893)) (node (lf 140202833862863) (lf 101166076616740) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244321) (lf 82469277925398) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9739988966106397196292) (lf 3473749) (lf 7453250307880231714852) (lf 9739988966106397196292)) (node (lf 97318390292645) (lf 116559775957036) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979623499) (lf 1026932872340865100) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261609002) (lf 138003608223832) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 5435957257) (lf 3408255) (lf 1071965575314260038) (lf 5435957257)) (node (lf 20669939748) (lf 15301689444) (lf 20669939748) (lf 20669939748)) (node (lf 6107586627) (lf 1130496974085505032) (lf 6107586627) (lf 6107586627)) (node (lf 9224480056518695862450) (lf 6124985642184786214924) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143619751945) (lf 1008906381149601846) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823216672815) (lf 9371981911925203976236) (lf 69823216672815) (lf 69823216672815)) (node (lf 104576584816600607743361050) (lf 1130511268676403222) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1148555360443547838) (lf 7453160227091591118868) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 11476967587) (lf 1144037459715145824) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 8265123232001670463546) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944728738600517664) (lf 138001058676774) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309867) (lf 909809593470238742) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 7231889373497756303386) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 125354526933016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027628456416746422278) (lf 8265096218100487585864) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731139018789) (lf 134701583761450) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1155085) (lf 3391845) (lf 855785095410728998) (lf 1155085)) (node (lf 4228259887) (lf 112162668904506) (lf 4228259887) (lf 4228259887)) (node (lf 44535388872717) (lf 1026937270387376212) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324271) (lf 666607518621007880) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013723795) (lf 12482723851) (lf 909835983359918150) (lf 12013723795)) (node (lf 135802102669463) (lf 8264979109117012951084) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544200349672429617172) (lf 1103466580496564236) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2023607) (lf 828747003226963980) (lf 2023607) (lf 2023607))) (node (node (lf 120409073901723) (lf 918844280247222279) (lf 120409073901723) (lf 120409073901723)) (node (lf 9371806279240076607646) (lf 8412634131997808754742) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6510321749) (lf 1130514567479771162) (lf 6510321749) (lf 6510321749)) (node (lf 3293449) (lf 738671708655091732) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3178821) (lf 909811794104107034) (lf 872488965)) (node (lf 32438613270563) (lf 8412616101106624823320) (lf 32438613270563) (lf 32438613270563)) (node (lf 57729259987013) (lf 8486529204579442917448) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273252903) (lf 1130512370872401982) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385035) (lf 3260783) (lf 7453277332776530870314) (lf 385035)) (node (lf 16040452263) (lf 139651399532616) (lf 16040452263) (lf 16040452263)) (node (lf 5436465223) (lf 9371972930014716657754) (lf 5436465223) (lf 5436465223)) (node (lf 1949872) (lf 7453232278088559411208) (lf 1949872) (lf 1949872))) (node (node (lf 954846693886673028) (lf 1106026) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136351858475160) (lf 8412634126500250615852) (lf 136351858475160) (lf 136351858475160)) (node (lf 122059885166742) (lf 1130488178797658132) (lf 122059885166742) (lf 122059885166742)) (node (lf 2056411) (lf 8191093036038052151308) (lf 2056411) (lf 2056411))) (node (node (lf 1279072873855746060) (lf 1035940073810214988) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 5570650179) (lf 9371927874227233570870) (lf 5570650179) (lf 5570650179)) (node (lf 69825498701855) (lf 16844980256) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293463) (lf 909808493958610964) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074183301) (lf 3490125) (lf 909835981346619424) (lf 11074183301)) (node (lf 26941055131685) (lf 8412724187497681911832) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 9371900864724097204300) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870067985174806694) (lf 138002265931850) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695879) (lf 3539321) (lf 101166881767472) (lf 1695879)) (node (lf 450611) (lf 123159932829786) (lf 450611) (lf 450611)) (node (lf 53331750412361) (lf 1144039658134257764) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007251) (lf 891787499989942280) (lf 2007251) (lf 2007251))) (node (node (lf 100615985488019) (lf 1026915279751708683) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150620029082) (lf 9150566939844758159404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691900403601361141784) (lf 134700107366420) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2089087) (lf 7453340366678639755276) (lf 2089087) (lf 2089087))) (node (node (lf 14966579351) (lf 1026940568519524363) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 8265042167208377647162) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070879) (lf 1130512369127571492) (lf 14967070879) (lf 14967070879)) (node (lf 3195173) (lf 7453232285785140805654) (lf 3195173) (lf 3195173)))) (node (node (node (lf 84122371432581) (lf 3227993) (lf 792723701350400036) (lf 84122371432581)) (node (lf 103915460059277) (lf 126455380754476) (lf 103915460059277) (lf 103915460059277)) (node (lf 99740291179273090748661770) (lf 9150621000632472748108) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742821) (lf 138004682096728) (lf 7315742821) (lf 7315742821))) (node (node (lf 9731940489) (lf 100064886702087) (lf 12348883024) (lf 9731940489)) (node (lf 1499191) (lf 136354877866086) (lf 1499191) (lf 1499191)) (node (lf 14698586323) (lf 1130511267736879112) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 7010429357724455305228) (lf 2023543) (lf 2023543))) (node (node (lf 84122774184073) (lf 100064887128118) (lf 84122774184073) (lf 84122774184073)) (node (lf 96114251522628260181950494) (lf 7379535399074901999670) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 121510733439131) (lf 137998776336406) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195139) (lf 6051225691885624573972) (lf 3195139) (lf 3195139))) (node (node (lf 12013854883) (lf 1117018060974129252) (lf 12013854883) (lf 12013854883)) (node (lf 125908377215173) (lf 9371927876426256826426) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101313244) (lf 1130514568285077542) (lf 15101313244) (lf 15101313244)) (node (lf 3440941) (lf 738675003700281370) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 90117) (lf 3211569) (lf 84668301180954) (lf 90117)) (node (lf 1351717) (lf 136348770959466) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 9371981919621785370682) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040483) (lf 137999850209318) (lf 6913040483) (lf 6913040483))) (node (node (lf 900803497552822404) (lf 3473755) (lf 8191237164420267802660) (lf 900803497552822404)) (node (lf 103915460010125) (lf 109963377180726) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410282221763) (lf 8412697198885266473044) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315497005) (lf 5460866824533992112136) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 954846693215076376) (lf 909831584239665214) (lf 1543675923)) (node (lf 65425170161687) (lf 7379517379178834346028) (lf 65425170161687) (lf 65425170161687)) (node (lf 1728659) (lf 137997836746760) (lf 1728659) (lf 1728659)) (node (lf 8523800631) (lf 666609716570521612) (lf 8523800631) (lf 8523800631))) (node (node (lf 101165338640532) (lf 954865384912748602) (lf 101165338640532) (lf 101165338640532)) (node (lf 12819292335) (lf 837769593363054646) (lf 12819292335) (lf 12819292335)) (node (lf 120410684874907) (lf 134700509429786) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 693635712381304852) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597573) (lf 3391803) (lf 765696606027989018) (lf 1597573)) (node (lf 10847144907794593103878) (lf 7379472332187444281368) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113812943986883) (lf 9371900862525073948744) (lf 113812943986883) (lf 113812943986883)) (node (lf 125909316706469) (lf 1130514568956166192) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112709673787525) (lf 3359079) (lf 101166210547750) (lf 112709673787525)) (node (lf 4228243495) (lf 126456320278586) (lf 4228243495) (lf 4228243495)) (node (lf 100344827939109294114897932) (lf 9371981933915436531796) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718439) (lf 675614716802023432) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 13691347020) (lf 111056580640842) (lf 1220629)) (node (lf 135801968320663) (lf 7822320301741961707564) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098995421161226388) (lf 138001058463756) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 206716307161176) (lf 8781343810401557757964) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 981886983751221386) (lf 954873081494143048) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 104466222612656) (lf 8265096208204882935862) (lf 104466222612656) (lf 104466222612656)) (node (lf 761933) (lf 1130534358689366042) (lf 761933) (lf 761933)) (node (lf 3326221) (lf 765693307493105684) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 909818389160312864) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 8412634115505134338072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745223) (lf 9150620998433449492552) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143526567) (lf 138001460822078) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81605370723245044590002182) (lf 3359091) (lf 101166479114282) (lf 81605370723245044590002182)) (node (lf 1369121227842879504) (lf 126457528238156) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7449731147) (lf 1026943867457142880) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 101164197216264) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 819749699509993516) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 8043735273822407524396) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332287332425) (lf 1130494775867523092) (lf 53332287332425) (lf 53332287332425)) (node (lf 208915397443676) (lf 7453250294686092181516) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 6375612447) (lf 981901276059746388) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 9371954895824997842998) (lf 15235326147) (lf 15235326147)) (node (lf 12913288357382577569822) (lf 16442523680) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293467) (lf 81370840498196) (lf 3293467) (lf 3293467)))) (node (node (node (lf 319495) (lf 3260753) (lf 1071967769371164704) (lf 319495)) (node (lf 59926403964941) (lf 8486529178191163850776) (lf 59926403964941) (lf 59926403964941)) (node (lf 110514207752328) (lf 9371927886321861476428) (lf 110514207752328) (lf 110514207752328)) (node (lf 1621353597059760200) (lf 16442392656) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1187857) (lf 3416479) (lf 96764003221552) (lf 1187857)) (node (lf 3959840787) (lf 139652607492186) (lf 3959840787) (lf 3959840787)) (node (lf 12396644407632502292496) (lf 1103463281693196296) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023603) (lf 74772696924168) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 1116987274916986924) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 9150593961442522431532) (lf 12685107373) (lf 12685107373)) (node (lf 51133398212635) (lf 1103472078725873686) (lf 51133398212635) (lf 51133398212635)) (node (lf 14093884496544902529086) (lf 909804096448970764) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6509830169) (lf 1117012563684425818) (lf 6509830169) (lf 6509830169)) (node (lf 97926681079912863791333380) (lf 8043699252721969889338) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9371954918371161129118) (lf 1130525563267301412) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260711) (lf 792716004769005590) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548871) (lf 3326257) (lf 7453223280784909303834) (lf 548871)) (node (lf 10773348923200854310916) (lf 100065759117336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412634141899923931268) (lf 8043699260418551283784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789635) (lf 1130507971483648042) (lf 15369789635) (lf 15369789635))) (node (node (lf 221195) (lf 3277151) (lf 8781559996377811468324) (lf 221195)) (node (lf 8707655931444491223180) (lf 123157516910646) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 981896882577490058) (lf 9371927890719907987540) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1941677) (lf 5682263782215928414216) (lf 1941677) (lf 1941677))) (node (node (lf 3422773267) (lf 1026904287253135384) (lf 104460584681534) (lf 3422773267)) (node (lf 101717107957927) (lf 8412535047308448284716) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133264076869) (lf 134699302060040) (lf 51133264076869) (lf 51133264076869)) (node (lf 2040055) (lf 5682272791614206427148) (lf 2040055) (lf 2040055))) (node (node (lf 1269787) (lf 1008908580441292858) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 8265042165009354391606) (lf 17114325151) (lf 17114325151)) (node (lf 9224362949183415074970) (lf 1130496975293464602) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3514795) (lf 101165002129428) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3162431) (lf 101165405241370) (lf 1204363)) (node (lf 127005875298467) (lf 774702705905336344) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503794375) (lf 981894677043822664) (lf 15503794375) (lf 15503794375)) (node (lf 1099004218327990436) (lf 138001998348358) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 7527046280383705464964) (lf 3359083) (lf 7453340380972290916390) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 116561655005256) (lf 11879702695) (lf 11879702695)) (node (lf 990904631520952460) (lf 8412724223781565628506) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718383) (lf 7453178234893030866952) (lf 17114718383) (lf 17114718383))) (node (node (lf 5704458261) (lf 15033171975) (lf 6980042832) (lf 5704458261)) (node (lf 9076626847213796245654) (lf 8486403088396713525292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967005335) (lf 137998105182220) (lf 14967005335) (lf 14967005335)) (node (lf 16712106168) (lf 855760899175350284) (lf 16712106168) (lf 16712106168))) (node (node (lf 6241394715) (lf 109960491778120) (lf 6241394715) (lf 6241394715)) (node (lf 12617973936) (lf 9150539923744552026166) (lf 12617973936) (lf 12617973936)) (node (lf 15101305045) (lf 138000118136864) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 909828289731313684) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9463472261) (lf 3457353) (lf 909823886718533664) (lf 9463472261)) (node (lf 102815948431523) (lf 8265096191712208519192) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729796874309) (lf 9372062992111659581512) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143297191) (lf 1130525565414785092) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433745) (lf 3252619) (lf 909820588586516522) (lf 1433745)) (node (lf 11879702701) (lf 119860995244116) (lf 11879702701) (lf 11879702701)) (node (lf 13893198023) (lf 9371981940512506298464) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 7305793433487435923464) (lf 811091) (lf 811091))) (node (node (lf 10256632915856673923078) (lf 918828887084204043) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 103916399648923) (lf 954857686116761644) (lf 103916399648923) (lf 103916399648923)) (node (lf 48933972287513) (lf 1130507970007253012) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007277) (lf 792710506137124876) (lf 2007277) (lf 2007277))) (node (node (lf 4228112407) (lf 1026937269984591883) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 9371972910223507357750) (lf 14161633475) (lf 14161633475)) (node (lf 15101321423) (lf 1103475378200330276) (lf 15101321423) (lf 15101321423)) (node (lf 3522845) (lf 693636812966674454) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1368199) (lf 3375445) (lf 828753601907441700) (lf 1368199)) (node (lf 11068532859376786292748) (lf 102266124582956) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1663051) (lf 9150593979034708475980) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 16845176912) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957261) (lf 3539325) (lf 107764488208452) (lf 5435957261)) (node (lf 12550824099) (lf 136354475212896) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 1103472077786349576) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 5682263784414951669772) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768329) (lf 918834388870463542) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576148511) (lf 9150611975841031946284) (lf 34638576148511) (lf 34638576148511)) (node (lf 104576584825608357357961290) (lf 1130500273559961622) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140203773386943) (lf 76972793987084) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2885984291) (lf 1035951068926492768) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853827) (lf 8265096210403906191418) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332689952801) (lf 1130500274633703462) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 7453340372176197894166) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286739) (lf 3473717) (lf 6494019610548032061466) (lf 286739)) (node (lf 125355869642914) (lf 116558433779736) (lf 125355869642914) (lf 125355869642914)) (node (lf 1630279) (lf 918844282260521032) (lf 1630279) (lf 1630279)) (node (lf 1035953273856082082) (lf 138000118448170) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1269899) (lf 3490145) (lf 7453250308979743342630) (lf 1269899)) (node (lf 1433647) (lf 136351656640566) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 9150593983432754987092) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 7453151213295266594824) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 12214255627) (lf 107758045757508) (lf 12013707411)) (node (lf 135802505339063) (lf 9371765739143089799212) (lf 135802505339063) (lf 135802505339063)) (node (lf 12544200349672429731908) (lf 666609718919331852) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17114783927) (lf 6125012663782550487052) (lf 17114783927) (lf 17114783927))) (node (node (lf 6107127827) (lf 102261695397899) (lf 6107127827) (lf 6107127827)) (node (lf 140200551866543) (lf 9150485880549023481910) (lf 140200551866543) (lf 140200551866543)) (node (lf 6241869909) (lf 1130511268944838682) (lf 6241869909) (lf 6241869909)) (node (lf 3211529) (lf 81370840039444) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3309887) (lf 891797395594592282) (lf 1597603)) (node (lf 1035927981531652230) (lf 7527172385566955733016) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1646665) (lf 1008916274808094792) (lf 1646665) (lf 1646665)) (node (lf 65428391796839) (lf 138003608961118) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 253969) (lf 3506539) (lf 8191264187117543702566) (lf 253969)) (node (lf 12819226795) (lf 126457259802696) (lf 12819226795) (lf 12819226795)) (node (lf 1062970472097415308) (lf 9371954915616207143002) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1949932) (lf 74772696530952) (lf 1949932) (lf 1949932))) (node (node (lf 117108257235091) (lf 15436144742) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622839) (lf 7822338316140471222316) (lf 16711622839) (lf 16711622839)) (node (lf 16577716375) (lf 1130534357749841932) (lf 16577716375) (lf 16577716375)) (node (lf 1007707) (lf 6272631652368769122316) (lf 1007707) (lf 1007707))) (node (node (lf 1279072873855795220) (lf 981896878281670732) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 5033746499) (lf 8486484158687564480566) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 138001997414432) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 855765300040679444) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 12348882976) (lf 10000375941)) (node (lf 837764100167843978) (lf 9150539907251877609496) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729259970569) (lf 8486457149184428113996) (lf 57729259970569) (lf 57729259970569)) (node (lf 1071983720075411622) (lf 1130525565549002822) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695883) (lf 3449251) (lf 93465468338218) (lf 1695883)) (node (lf 11879686289) (lf 14227947604) (lf 11879686289) (lf 11879686289)) (node (lf 16040714439) (lf 9150621013826612281444) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 7453376393276635529224) (lf 2023669) (lf 2023669))) (node (node (lf 100615985504407) (lf 981879282806915083) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015911211163) (lf 8412697176895033917484) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769369) (lf 137998642053140) (lf 66526963769369) (lf 66526963769369)) (node (lf 1941693) (lf 101164465651724) (lf 1941693) (lf 1941693))) (node (node (lf 12819095707) (lf 1117009264881107028) (lf 12819095707) (lf 12819095707)) (node (lf 55530505150531) (lf 7527172404258653405242) (lf 55530505150531) (lf 55530505150531)) (node (lf 140202833862815) (lf 138001058660388) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277089) (lf 82470351667222) (lf 3277089) (lf 3277089)))) (node (node (node (lf 79791760533807327459983364) (lf 3490133) (lf 765702102512386084) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 119858310889516) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829979639883) (lf 9150611993433217990732) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176133265261412394) (lf 16442523736) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3288604689) (lf 3441023) (lf 111063023091786) (lf 3288604689)) (node (lf 20669939732) (lf 136354743648356) (lf 20669939732) (lf 20669939732)) (node (lf 6107586579) (lf 1130500272620437512) (lf 6107586579) (lf 6107586579)) (node (lf 2040053) (lf 6272559594774731063308) (lf 2040053) (lf 2040053))) (node (node (lf 48930482233365) (lf 1008906381418037302) (lf 48930482233365) (lf 48930482233365)) (node (lf 11732412989545260630046) (lf 1116987273641803820) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610379350219) (lf 1130512368188047382) (lf 122610379350219) (lf 122610379350219)) (node (lf 1148555359906676926) (lf 675621313871790100) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12013838499) (lf 1144037459983581280) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182403) (lf 8412697184591615311930) (lf 125908377182403) (lf 125908377182403)) (node (lf 12986944728738600452128) (lf 1130507971215212582) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326251) (lf 909809594007109654) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 7305676349792728727578) (lf 1106053)) (node (lf 125355869642884) (lf 126454038577176) (lf 125355869642884) (lf 125355869642884)) (node (lf 98531217785703672605851654) (lf 8412670170690432434248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134568226422340206660) (lf 138000118644778) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 3020038157) (lf 3424613) (lf 882806693175001126) (lf 3020038157)) (node (lf 7449485359) (lf 116560715481146) (lf 7449485359) (lf 7449485359)) (node (lf 59928551661581) (lf 9150611997831264501844) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438291503) (lf 675614713043927048) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161207443) (lf 12483387450) (lf 108857557385286) (lf 14161207443)) (node (lf 105015642841255) (lf 8412553061706957799468) (lf 105015642841255) (lf 105015642841255)) (node (lf 117112149942421) (lf 1130488178260787212) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 7010456379322219577356) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868947) (lf 918844280247222283) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819341497) (lf 8486421108292781178934) (lf 12819341497) (lf 12819341497)) (node (lf 6510321741) (lf 137999044706330) (lf 6510321741) (lf 6510321741)) (node (lf 3326217) (lf 828753600833699860) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 84669375381530) (lf 1409359877)) (node (lf 58827831877675) (lf 8486403077401597247512) (lf 58827831877675) (lf 58827831877675)) (node (lf 40136939708425) (lf 1026930673317609544) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 1130514569895690302) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647179) (lf 3285391) (lf 792726998811541546) (lf 647179)) (node (lf 16040583343) (lf 116561923440716) (lf 16040583343) (lf 16040583343)) (node (lf 6376005711) (lf 1035947768177016922) (lf 6376005711) (lf 6376005711)) (node (lf 1933488) (lf 7453250292487068925960) (lf 1933488) (lf 1933488))) (node (node (lf 116558434312338) (lf 1138794) (lf 116558434312338) (lf 116558434312338)) (node (lf 1531963) (lf 8486421102795223040044) (lf 1531963) (lf 1531963)) (node (lf 135254830104726) (lf 137998641659924) (lf 135254830104726) (lf 135254830104726)) (node (lf 2056379) (lf 738667311682322444) (lf 2056379) (lf 2056379))) (node (node (lf 1302559) (lf 112157300195339) (lf 1302559) (lf 1302559)) (node (lf 6644392003) (lf 8412724203990356328502) (lf 6644392003) (lf 6644392003)) (node (lf 69825364451407) (lf 16442392608) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326231) (lf 909808494495481876) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221666949) (lf 3539277) (lf 108858631045152) (lf 13221666949)) (node (lf 26941055131661) (lf 8486511163792654336024) (lf 26941055131661) (lf 26941055131661)) (node (lf 57730333745161) (lf 8265123241897275113548) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755045) (lf 138002265997386) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433759) (lf 3187075) (lf 7453340386469849055280) (lf 1433759)) (node (lf 483379) (lf 125358956118106) (lf 483379) (lf 483379)) (node (lf 53331750395977) (lf 9372063007504822370404) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007219) (lf 909801896888844296) (lf 2007219) (lf 2007219))) (node (node (lf 10671546515) (lf 1035922479140667399) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150619963546) (lf 9371927868729675431980) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12691900407449987383320) (lf 137998642249748) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 69826975227999) (lf 7453367388276404027404) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14966841503) (lf 1035947770123173978) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 8412616119798322495546) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202699612367) (lf 1130514568150859812) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309861) (lf 828755799991205910) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110511187435657) (lf 3277145) (lf 909828290805055524) (lf 110511187435657)) (node (lf 103915728511141) (lf 11543593004) (lf 103915728511141) (lf 103915728511141)) (node (lf 99740291233317385855918090) (lf 1117004865827848268) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742797) (lf 138003608305758) (lf 7315742797) (lf 7315742797))) (node (node (lf 11879456909) (lf 10201686040) (lf 12348883032) (lf 11879456909)) (node (lf 34638307680295) (lf 139653412798566) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916739) (lf 1103490769484300296) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 7231790286609372577804) (lf 8523817079) (lf 8523817079))) (node (node (lf 101715094462613) (lf 900822189384204346) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819325111) (lf 7527109351664846848054) (lf 12819325111) (lf 12819325111)) (node (lf 121510733373595) (lf 1130525562327777302) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227907) (lf 6272586620770541846548) (lf 3227907) (lf 3227907))) (node (node (lf 15235080355) (lf 1117018061242564708) (lf 15235080355) (lf 15235080355)) (node (lf 117111478853765) (lf 8412724206189379584058) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101313244) (lf 137999850012710) (lf 15101313244) (lf 15101313244)) (node (lf 3457325) (lf 765696601867157530) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 84669374922778) (lf 155653)) (node (lf 3020202019) (lf 139646433312779) (lf 3020202019) (lf 3020202019)) (node (lf 125908377182341) (lf 1144016568390074426) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 1130534359494672422) (lf 7181475939) (lf 7181475939))) (node (node (lf 900803498022609030) (lf 3490139) (lf 7453376408669798318116) (lf 900803498022609030)) (node (lf 130303739076749) (lf 112162400469046) (lf 130303739076749) (lf 130303739076749)) (node (lf 8043708269824413548682) (lf 8486484175180238897236) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13429720636300764741676) (lf 7305541231908302716936) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1812111379) (lf 981868290979348504) (lf 8191264200311683235902) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 7527091331768779194412) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569923) (lf 134699301928968) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 8191020978444014092300) (lf 7986798647) (lf 7986798647))) (node (node (lf 828746454143238280) (lf 981886982408585274) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819292319) (lf 9150422830154240180278) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675210) (lf 137999044313114) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326211) (lf 8781343814799604269076) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204359) (lf 3440955) (lf 7453277323980437848090) (lf 1204359)) (node (lf 10847144912192639614982) (lf 7527046284777389129752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512067) (lf 8265123239698251857992) (lf 13490512067) (lf 13490512067)) (node (lf 130307497435301) (lf 138000521101360) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112711552868493) (lf 3424615) (lf 999900283486847014) (lf 112711552868493)) (node (lf 7449468967) (lf 12483117114) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 1117009263874359380) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 6272586614173472079880) (lf 16040911055) (lf 16040911055))) (node (node (lf 172051) (lf 14228185172) (lf 111057654382666) (lf 172051)) (node (lf 7010591510958326464662) (lf 8043681230626878980140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 1130507969470382092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307046488) (lf 738667307118886924) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 8043618172539877081226) (lf 981894679258415176) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12752224440) (lf 8412670160794827784246) (lf 12752224440) (lf 12752224440)) (node (lf 15101305051) (lf 134701180551200) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 7453277320681902964756) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483200005) (lf 3260743) (lf 91264834125856) (lf 2483200005)) (node (lf 90068884532267570048622602) (lf 8486421091800106762264) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933166964745) (lf 9371981927318366765128) (lf 48933166964745) (lf 48933166964745)) (node (lf 127008828350631) (lf 1130534361105285182) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187979) (lf 3391859) (lf 7453340383171314171946) (lf 1187979)) (node (lf 167129056133136) (lf 13691076684) (lf 167129056133136) (lf 167129056133136)) (node (lf 6375989319) (lf 9150612004428334268512) (lf 6375989319) (lf 6375989319)) (node (lf 1007715) (lf 101164197281800) (lf 1007715) (lf 1007715))) (node (node (lf 84022336846697872777953286) (lf 837764092583575563) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957843482) (lf 8265096202707324796972) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66526963769429) (lf 1130496974890811412) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056429) (lf 765688908372852748) (lf 2056429) (lf 2056429))) (node (node (lf 2080595991) (lf 981901276328181844) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 8486529194683838267446) (lf 13624729795) (lf 13624729795)) (node (lf 15101321435) (lf 16845176864) (lf 15101321435) (lf 15101321435)) (node (lf 3391773) (lf 6272586621870053474326) (lf 3391773) (lf 3391773)))) (node (node (node (lf 581639) (lf 3293521) (lf 6979977248) (lf 581639)) (node (lf 26941055082509) (lf 1035911484293300248) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514207752328) (lf 8412724216084984234060) (lf 110514207752328) (lf 110514207752328)) (node (lf 61030211084331) (lf 134705073340496) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1140957193) (lf 3441021) (lf 909831590682116158) (lf 1140957193)) (node (lf 12550856883) (lf 125359358771296) (lf 12550856883) (lf 12550856883)) (node (lf 12396644407632502259728) (lf 1130485978969063432) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056419) (lf 74773770665992) (lf 2056419) (lf 2056419))) (node (node (lf 18143619768341) (lf 1144008872681259052) (lf 18143619768341) (lf 18143619768341)) (node (lf 1548461) (lf 9371954890327439704108) (lf 1548461) (lf 1548461)) (node (lf 52232909905947) (lf 1130493676490096662) (lf 52232909905947) (lf 52232909905947)) (node (lf 14093884496544902398014) (lf 909804097522712588) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10625756950164884619280) (lf 1144034161180262490) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 97926681115943859833552900) (lf 918836585679126586) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 134701181108260) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 909828289865531414) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3375413) (lf 6272640667264605274138) (lf 155659)) (node (lf 125905692565667) (lf 102264782405656) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670170696942895236) (lf 8265060189303468556360) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789603) (lf 1130511270018580522) (lf 15369789603) (lf 15369789603))) (node (node (lf 352267) (lf 3318163) (lf 999889283538616356) (lf 352267)) (node (lf 8707709976289488486540) (lf 125356540198966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 981897982089117834) (lf 8412724220483030745172) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906676941) (lf 666607513789169672) (lf 15906676941) (lf 15906676941))) (node (node (lf 5570256915) (lf 83572212711448) (lf 891820483728162884) (lf 5570256915)) (node (lf 101717107957911) (lf 8486322023603420708908) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133264076821) (lf 137997836943368) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130743) (lf 7453160222693544607756) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959676955) (lf 1026922976333217803) (lf 3959676955) (lf 3959676955)) (node (lf 105015911309487) (lf 8412616117599299239990) (lf 105015911309487) (lf 105015911309487)) (node (lf 9224371956382669815962) (lf 1130500273828397082) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3547567) (lf 855765297221861396) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3211583) (lf 101165405372442) (lf 1335435)) (node (lf 819750800901554310) (lf 7379517368183718068248) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15503777987) (lf 9150566955237920948296) (lf 15503777987) (lf 15503777987)) (node (lf 9003074083391570215076) (lf 138002266783818) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918828891648401546) (lf 3391851) (lf 7453367402570055188518) (lf 918828891648401546)) (node (lf 12819243183) (lf 119860189937736) (lf 12819243183) (lf 12819243183)) (node (lf 1062962225558880396) (lf 8486511200076538052698) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203773452495) (lf 101164196823048) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5704458261) (lf 15033524320) (lf 130849266532432) (lf 5704458261)) (node (lf 9076653869361651826838) (lf 900814490588217388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14161600663) (lf 1130525561656688652) (lf 14161600663) (lf 14161600663)) (node (lf 2056315) (lf 909804095509102604) (lf 2056315) (lf 2056315))) (node (node (lf 1812111373) (lf 1117002668079775816) (lf 1812111373) (lf 1812111373)) (node (lf 1597507) (lf 9371900852629469298742) (lf 1597507) (lf 1597507)) (node (lf 15101305037) (lf 138000520839200) (lf 15101305037) (lf 15101305037)) (node (lf 3293455) (lf 101165002588180) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000343173) (lf 3162443) (lf 96764002959392) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 8412670144302153367576) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120437257) (lf 8043735291414593568844) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805189808295) (lf 1130534361507938372) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695889) (lf 3375481) (lf 909820589123387434) (lf 1695889)) (node (lf 1450159) (lf 123159530176596) (lf 1450159) (lf 1450159)) (node (lf 14966972619) (lf 1117015860944126048) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 882780299124572168) (lf 811059) (lf 811059))) (node (node (lf 10256632915856606773254) (lf 918828891312324652) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103916399583387) (lf 9150539918246993887276) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426865689) (lf 1103490770289606676) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007261) (lf 792710507210866700) (lf 2007261) (lf 2007261))) (node (node (lf 6375596055) (lf 1026937272601968724) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 9371981917422762115126) (lf 15235375299) (lf 15235375299)) (node (lf 17114603743) (lf 1130496975964553252) (lf 17114603743) (lf 17114603743)) (node (lf 3178785) (lf 101165136347158) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1630343) (lf 3391829) (lf 7453232293481722200100) (lf 1630343)) (node (lf 11068532857727317475340) (lf 109962706092076) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 50032947060803) (lf 9371954907919625748556) (lf 50032947060803) (lf 50032947060803)) (node (lf 58830516477995) (lf 138004682096720) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214731785) (lf 3359103) (lf 108863999836230) (lf 2214731785)) (node (lf 12550824083) (lf 139653010145376) (lf 12550824083) (lf 12550824083)) (node (lf 5704933443) (lf 1130493675550572552) (lf 5704933443) (lf 5704933443)) (node (lf 1859763) (lf 666609712812425228) (lf 1859763) (lf 1859763))) (node (node (lf 48930482233367) (lf 954863185889493046) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823216705591) (lf 9371972904725949218860) (lf 69823216705591) (lf 69823216705591)) (node (lf 104576584825608357357961242) (lf 138001058545686) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1148555360443678942) (lf 675621310113693716) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 2886000675) (lf 123154631311456) (lf 2886000675) (lf 2886000675)) (node (lf 125907571876035) (lf 8412670162993851039802) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332287299617) (lf 134702523793446) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244331) (lf 855766399552307222) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548883) (lf 3506485) (lf 828755800259641370) (lf 548883)) (node (lf 1026915284114751620) (lf 119856968712216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56629748359235) (lf 9150503904843137646664) (lf 56629748359235) (lf 56629748359235)) (node (lf 1876069) (lf 138000118513706) (lf 1876069) (lf 1876069))) (node (node (lf 1400971) (lf 3514795) (lf 828759099599880230) (lf 1400971)) (node (lf 3288719403) (lf 139650191573046) (lf 3288719403) (lf 3288719403)) (node (lf 42336231399437) (lf 9371954912317672259668) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 666607517010395144) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161191059) (lf 12214951990) (lf 107759119499332) (lf 14161191059)) (node (lf 101717107859607) (lf 7379535393577343860780) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544200349672429731860) (lf 1130484879725854732) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2023655) (lf 6272586616372495335436) (lf 2023655) (lf 2023655))) (node (node (lf 6107389979) (lf 102263910383674) (lf 6107389979) (lf 6107389979)) (node (lf 140200551833775) (lf 7822338321638029361206) (lf 140200551833775) (lf 140200551833775)) (node (lf 6241869901) (lf 1130512368456482842) (lf 6241869901) (lf 6241869901)) (node (lf 3227913) (lf 1071938082556870676) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 909811792493494298) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 7822320290746845429784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 9150593976835685220424) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616135) (lf 16443179112) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385041) (lf 3539307) (lf 909818391173873702) (lf 385041)) (node (lf 16040452267) (lf 13422641224) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 1026940568922259546) (lf 1695823) (lf 1695823)) (node (lf 15973843120) (lf 7453223270889304653832) (lf 15973843120) (lf 15973843120))) (node (node (lf 117108257235077) (lf 15435874315) (lf 117108257235077) (lf 117108257235077)) (node (lf 136901614297241) (lf 8043699245025388494892) (lf 136901614297241) (lf 136901614297241)) (node (lf 16577519767) (lf 1130485979774369812) (lf 16577519767) (lf 16577519767)) (node (lf 1007675) (lf 7453223273088327909388) (lf 1007675) (lf 1007675))) (node (node (lf 1279072873855795212) (lf 1008918476045942860) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 5570617411) (lf 981884781439172662) (lf 5570617411) (lf 5570617411)) (node (lf 69825498701915) (lf 138002265882656) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 891794095985967124) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074117765) (lf 3440973) (lf 909831583300042784) (lf 11074117765)) (node (lf 837765199679471754) (lf 9371900836136794882072) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 57730333810761) (lf 954875278302806092) (lf 57730333810761) (lf 57730333810761)) (node (lf 1108012517094375590) (lf 138001997692998) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1302663) (lf 3473785) (lf 93465468403754) (lf 1302663)) (node (lf 1450129) (lf 136353669906516) (lf 1450129) (lf 1450129)) (node (lf 16040845519) (lf 9371981942711529554020) (lf 16040845519) (lf 16040845519)) (node (lf 2056437) (lf 891787498379329544) (lf 2056437) (lf 2056437))) (node (node (lf 10671562903) (lf 981879286095626284) (lf 10671562903) (lf 10671562903)) (node (lf 102816351084699) (lf 8486484153190006341676) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426767385) (lf 1103503964429336596) (lf 66526426767385) (lf 66526426767385)) (node (lf 1810621) (lf 101164465717260) (lf 1810621) (lf 1810621))) (node (node (lf 14966579355) (lf 1144030862913814612) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021443) (lf 7822320309438543102010) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967070927) (lf 1130507971080994852) (lf 14967070927) (lf 14967070927)) (node (lf 3326241) (lf 7453223278585886048278) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9740205138888510980100) (lf 3539285) (lf 765702103586127908) (lf 9740205138888510980100)) (node (lf 103915460059301) (lf 123156845821996) (lf 103915460059301) (lf 103915460059301)) (node (lf 58829979607107) (lf 9371972922318135263308) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288167125515646877738) (lf 8255242328) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5436088337) (lf 3506559) (lf 111063023157322) (lf 5436088337)) (node (lf 169328146415636) (lf 139653278580836) (lf 169328146415636) (lf 169328146415636)) (node (lf 12470404363979179180050) (lf 138001058430984) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2007269) (lf 6493920523659648335884) (lf 2007269) (lf 2007269))) (node (node (lf 48929945329673) (lf 1026920777309929483) (lf 48929945329673) (lf 48929945329673)) (node (lf 11732696719070832476190) (lf 1144008871808679980) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122610379350171) (lf 1130514567211335702) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162371) (lf 675621314945531924) (lf 3162371) (lf 3162371))) (node (node (lf 15235063971) (lf 125351439925259) (lf 15235063971) (lf 15235063971)) (node (lf 117111747322053) (lf 8486484160886587736122) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944727638820388896) (lf 1130512369261789222) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3375405) (lf 82470352060438) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 7453250302382673575962) (lf 1138821)) (node (lf 1368103) (lf 10201415704) (lf 1368103) (lf 1368103)) (node (lf 12027736542807803314182) (lf 8486457146985404858440) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13134568226422340206628) (lf 1130534359763107882) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 5167489029) (lf 3457381) (lf 891813892429758502) (lf 5167489029)) (node (lf 3154468903) (lf 119859250413626) (lf 3154468903) (lf 3154468903)) (node (lf 100344827939109294114947140) (lf 9371972926716181774420) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503516619794991923246) (lf 828744803935240200) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013756563) (lf 13422878792) (lf 108858631127110) (lf 12013756563)) (node (lf 105015642841239) (lf 837764095804915756) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510330671253) (lf 137998104789004) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440295513) (lf 7305604284502109274124) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 837756402512576650) (lf 918844284475113544) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819341489) (lf 918834386655871030) (lf 12819341489) (lf 12819341489)) (node (lf 794717) (lf 137999044771866) (lf 794717) (lf 794717)) (node (lf 3178765) (lf 7453232284685629177876) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 765702099425329184) (lf 2483101701)) (node (lf 58827831894059) (lf 9150485864056349065240) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933703852103) (lf 9150611991234194735176) (lf 48933703852103) (lf 48933703852103)) (node (lf 108203214782563847118798918) (lf 138001460625470) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 385055) (lf 3309935) (lf 792726999885283370) (lf 385055)) (node (lf 1450033) (lf 119860458373196) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 1117012562409242714) (lf 7449747535) (lf 7449747535)) (node (lf 1007735) (lf 7453277314084833198088) (lf 1007735) (lf 1007735))) (node (node (lf 954846693886673028) (lf 16643981323) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576050203) (lf 918828889097732140) (lf 34638576050203) (lf 34638576050203)) (node (lf 135254024700054) (lf 1103472078591655956) (lf 135254024700054) (lf 135254024700054)) (node (lf 1007725) (lf 828753600296828940) (lf 1007725) (lf 1007725))) (node (node (lf 2214846491) (lf 112159515033676) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 8486511180285328752694) (lf 13356277955) (lf 13356277955)) (node (lf 12913153249393756454942) (lf 16845045792) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195163) (lf 8191264177221939052564) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221798021) (lf 3178833) (lf 111056043720736) (lf 13221798021)) (node (lf 59926672416811) (lf 1008889886529028120) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527523827993837576) (lf 8412697194487219961932) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 57731273498697) (lf 1130525565817438282) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695903) (lf 3219847) (lf 891809490222497840) (lf 1695903)) (node (lf 417811) (lf 126458467762266) (lf 417811) (lf 417811)) (node (lf 53331750363153) (lf 1144050653250650218) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056439) (lf 909801897425715208) (lf 2056439) (lf 2056439))) (node (node (lf 12282159251) (lf 1035922481624170540) (lf 12282159251) (lf 12282159251)) (node (lf 9224218816401005428890) (lf 8412724198492798189612) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103972048137830297449857048) (lf 1130534358286712852) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 69826975096895) (lf 7453376395475658784780) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 999903581552459926) (lf 1035947770391609434) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55531042086981) (lf 8486403096093294919738) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699612319) (lf 134701180911652) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162407) (lf 7453250300183650320406) (lf 3162407) (lf 3162407)))) (node (node (node (lf 684626317392527492) (lf 3359067) (lf 101166076461092) (lf 684626317392527492)) (node (lf 97318390243469) (lf 136350985551916) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291233317385788735498) (lf 1144026463994724428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742765) (lf 1130534363252768862) (lf 7315742765) (lf 7315742765))) (node (node (lf 11879456905) (lf 819738704393715736) (lf 130854232637544) (lf 11879456905)) (node (lf 34638307680279) (lf 16643981418) (lf 34638307680279) (lf 34638307680279)) (node (lf 14295916691) (lf 1130512367248523272) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 7305577262904345001996) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715094462601) (lf 918836587893719098) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325103) (lf 7822257256844736544822) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066955) (lf 134700241584150) (lf 122610245066955) (lf 122610245066955)) (node (lf 3252619) (lf 828747003763834900) (lf 3252619) (lf 3252619))) (node (node (lf 12013887651) (lf 1144039658134208523) (lf 12013887651) (lf 12013887651)) (node (lf 125907571875973) (lf 9371954898024021098554) (lf 125907571875973) (lf 125907571875973)) (node (lf 1843422) (lf 137999850078246) (lf 1843422) (lf 1843422)) (node (lf 3506477) (lf 101165404782618) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 286725) (lf 3260721) (lf 6272631660065350516762) (lf 286725)) (node (lf 6778298403) (lf 139647305891946) (lf 6778298403) (lf 6778298403)) (node (lf 8412670172896167502018) (lf 9372062984415078187066) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181492323) (lf 1130500274902138922) (lf 7181492323) (lf 7181492323))) (node (node (lf 1138699) (lf 3162463) (lf 909817290051633188) (lf 1138699)) (node (lf 6936768500368374268044) (lf 116560447045686) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 927853687049044106) (lf 981901274113589332) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941733) (lf 7453115184498247565320) (lf 1941733) (lf 1941733))) (node (node (lf 5570207763) (lf 1008889888475185176) (lf 909831585313407038) (lf 5570207763)) (node (lf 11437512784544503578646) (lf 7822239236948668891180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569875) (lf 137997836812296) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 666609717644263436) (lf 17114800375) (lf 17114800375))) (node (node (lf 101165338640520) (lf 981886979388424203) (lf 101165338640520) (lf 101165338640520)) (node (lf 17114325175) (lf 7822320307239519846454) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675162) (lf 1130493676758532122) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3350935) (lf 738671705165398036) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3473723) (lf 909828290133966874) (lf 1335431)) (node (lf 10847144912193109417990) (lf 7822194189957278826520) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13893181639) (lf 8412697192288196706376) (lf 13893181639) (lf 13893181639)) (node (lf 1099008066820260036) (lf 1130525564072607792) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 774698310208405636) (lf 3457383) (lf 101166210678822) (lf 774698310208405636)) (node (lf 7449600047) (lf 136351925076026) (lf 7449600047) (lf 7449600047)) (node (lf 121509793800333) (lf 1144030862041235540) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 828747002958528520) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704425491) (lf 14228217940) (lf 999910174259609674) (lf 5704425491)) (node (lf 9076653869361651925158) (lf 8265042159511796252716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653250196) (lf 1130512367516958732) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712122612) (lf 765688905285763084) (lf 16712122612) (lf 16712122612))) (node (node (lf 2214813717) (lf 1008916277022687304) (lf 2214813717) (lf 2214813717)) (node (lf 12752224432) (lf 8486457137089800208438) (lf 12752224432) (lf 12752224432)) (node (lf 14832853205) (lf 137999715434528) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 792714904183635988) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 101166478606368) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 9150503878454858579992) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729259986953) (lf 1117002666804592712) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805726941383) (lf 1130512371275055172) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187975) (lf 3424627) (lf 7453367404769078444074) (lf 1187975)) (node (lf 167129056116752) (lf 136353133035596) (lf 167129056116752) (lf 167129056116752)) (node (lf 7449731143) (lf 9371972933313251541088) (lf 7449731143) (lf 7449731143)) (node (lf 1007699) (lf 101164197412872) (lf 1007699) (lf 1007699))) (node (node (lf 10256524826167014998022) (lf 900814488306286599) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104749883086422042) (lf 8412670155297269645356) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332287332377) (lf 134702523645972) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056413) (lf 765688909446594572) (lf 2056413) (lf 2056413))) (node (node (lf 4228112411) (lf 1008922873824018516) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 1026920777712959542) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862875) (lf 138004682096672) (lf 140202833862875) (lf 140202833862875)) (node (lf 3440925) (lf 828747003898052630) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122439) (lf 3342673) (lf 6980042784) (lf 1122439)) (node (lf 59926403915789) (lf 9371981900930087698456) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490503816) (lf 8486511192379956658252) (lf 13490503816) (lf 13490503816)) (node (lf 59930564976683) (lf 138003608223824) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 2214731789) (lf 3473789) (lf 104465953390654) (lf 2214731789)) (node (lf 12282388643) (lf 126458870415456) (lf 12282388643) (lf 12282388643)) (node (lf 12396644407632368042000) (lf 1130488177992351752) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056403) (lf 74773770731528) (lf 2056403) (lf 2056403))) (node (node (lf 13745439023113) (lf 837769595577647158) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 8486529189186280128556) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 1130494776001740822) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310388959) (lf 8781559983183671934988) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1335331) (lf 1144034161448697946) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904068) (lf 9371864826031473524794) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332690018385) (lf 1130534359360454692) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326247) (lf 101165136805910) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286731) (lf 3391797) (lf 828753601236353050) (lf 286731)) (node (lf 125905692565637) (lf 109961363914776) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 8412634141893413404744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007363) (lf 1130512369530224682) (lf 15504007363) (lf 15504007363))) (node (node (lf 614411) (lf 3342687) (lf 90166933520420) (lf 614411)) (node (lf 8707709974640019669132) (lf 126456051843126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 8486511196778003169364) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 828743704423596040) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 11543085067) (lf 891820484265033796) (lf 10134659219)) (node (lf 105015777091751) (lf 819749697295401004) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972254741) (lf 1130534357481406472) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783975) (lf 675616916899020812) (lf 17114783975) (lf 17114783975))) (node (node (lf 6107160603) (lf 1035930178205564986) (lf 6107160603) (lf 6107160603)) (node (lf 105015911309471) (lf 8486403093894271664182) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810525) (lf 138001058578458) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 909808493555613716) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3244351) (lf 7453340374375221149722) (lf 1335443)) (node (lf 1035923583015338118) (lf 7379535382582227583000) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503843527) (lf 8412724213885960978504) (lf 15503843527) (lf 15503843527)) (node (lf 1099008066820014244) (lf 16845832272) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 918828891447050372) (lf 3441003) (lf 909818389563260966) (lf 918828891447050372)) (node (lf 16040468655) (lf 123158724870216) (lf 16040468655) (lf 16040468655)) (node (lf 1062970472097464460) (lf 1008926170412744794) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1144045712428351662) (lf 891787497707929608) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5704425477) (lf 15301640203) (lf 130849266532440) (lf 5704425477)) (node (lf 9076653868811560468630) (lf 9150485875051465343020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577716423) (lf 134699570495500) (lf 16577716423) (lf 16577716423)) (node (lf 1040507) (lf 76971719786508) (lf 1040507) (lf 1040507))) (node (node (lf 2214764557) (lf 1144024265844047944) (lf 2214764557) (lf 2214764557)) (node (lf 4765294659) (lf 8265123229802647207990) (lf 4765294659) (lf 4765294659)) (node (lf 14832804045) (lf 16845832224) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 101165002719252) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074084997) (lf 3195211) (lf 111063023042592) (lf 11074084997)) (node (lf 783720904639398026) (lf 8486457120597125791768) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 57730333745221) (lf 8265096220299510841420) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365720846534) (lf 1130514570432561222) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1302667) (lf 3408249) (lf 8191264189316566958122) (lf 1302667)) (node (lf 11879686289) (lf 125358553464916) (lf 11879686289) (lf 11879686289)) (node (lf 16040714443) (lf 1144037459111002208) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 882780299661443080) (lf 679987) (lf 679987))) (node (node (lf 100615582834835) (lf 954857684640038923) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015911276715) (lf 9371900847131911159852) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769417) (lf 1130512368053829652) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007229) (lf 882806691430170636) (lf 2007229) (lf 2007229))) (node (node (lf 6375858207) (lf 116555346771979) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 1116992771199942710) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321375) (lf 134702523777060) (lf 15101321375) (lf 15101321375)) (node (lf 3211553) (lf 909809593067241494) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122313) (lf 3424597) (lf 828755800930730020) (lf 1122313)) (node (lf 11068532859376786243596) (lf 112161729380396) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 58829040083011) (lf 8486529206778466173004) (lf 58829040083011) (lf 58829040083011)) (node (lf 109412288176133265261609034) (lf 134705073340504) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 3288473609) (lf 3383707) (lf 108864000032838) (lf 3288473609)) (node (lf 837769598262853778) (lf 126459138850916) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5704933395) (lf 1130494775062216712) (lf 5704933395) (lf 5704933395)) (node (lf 1728691) (lf 6051198665889813790732) (lf 1728691) (lf 1728691))) (node (node (lf 48929945346057) (lf 981884783653765174) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823216705583) (lf 9150620983040286703660) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584825608357357895706) (lf 1130507970141470742) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1148555360443678910) (lf 828744804740546580) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 11208532131) (lf 1117015861950873696) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 954865382698156090) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944728738600517712) (lf 101166210834470) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260715) (lf 891795196571336726) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548899) (lf 3522869) (lf 7010528444612839030810) (lf 548899)) (node (lf 125355399856260) (lf 123155503644696) (lf 125355399856260) (lf 125355399856260)) (node (lf 56630151028807) (lf 8043735289215570313288) (lf 56630151028807) (lf 56630151028807)) (node (lf 59930430971941) (lf 1130525563669954602) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1663115) (lf 3375461) (lf 7453277330577507614758) (lf 1663115)) (node (lf 3288719399) (lf 109963645616186) (lf 3288719399) (lf 3288719399)) (node (lf 59928551710733) (lf 8486529211176512684116) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438324303) (lf 666607517547266056) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10403111059) (lf 12482723847) (lf 107759119564868) (lf 10403111059)) (node (lf 135802102669479) (lf 7527109346167288709164) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544200348022960848916) (lf 1130485979237498892) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577781943) (lf 6493947545257412608012) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590957989897410068490) (lf 1116994971498381370) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551833759) (lf 8265060179407863906358) (lf 140200551833759) (lf 140200551833759)) (node (lf 761947) (lf 909811795379175450) (lf 761947) (lf 761947)) (node (lf 3260681) (lf 7453223277486374420500) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3547567) (lf 909811793030365210) (lf 1089541)) (node (lf 1400875) (lf 8265042148516679974936) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 9371954905720602493000) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029942616103) (lf 1130511271360757822) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647185) (lf 3342701) (lf 8781559997477323096102) (lf 647185)) (node (lf 12819226791) (lf 136352864600136) (lf 12819226791) (lf 12819226791)) (node (lf 5436465227) (lf 9150612001129799385178) (lf 5436465227) (lf 5436465227)) (node (lf 15973843120) (lf 828753600028393480) (lf 15973843120) (lf 15973843120))) (node (node (lf 83572884127876) (lf 15436177510) (lf 83572884127876) (lf 83572884127876)) (node (lf 16711622809) (lf 8265060173910305767468) (lf 16711622809) (lf 16711622809)) (node (lf 135254830104774) (lf 1103466581033435156) (lf 135254830104774) (lf 135254830104774)) (node (lf 2089211) (lf 738667310608580620) (lf 2089211) (lf 2089211))) (node (node (lf 1279072873453092876) (lf 1026932871938015243) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 6644359235) (lf 9150566945342316298294) (lf 6644359235) (lf 6644359235)) (node (lf 69825498701903) (lf 16442327072) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277079) (lf 891794097059708948) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 104460584468512) (lf 13221601413)) (node (lf 1417261) (lf 9371927857734559154200) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 9150539935839179931724) (lf 48933703852041) (lf 48933703852041)) (node (lf 1108016365720617126) (lf 1130534361642156102) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433735) (lf 3506553) (lf 909828291610361904) (lf 1433735)) (node (lf 1466419) (lf 139652204838996) (lf 1466419) (lf 1466419)) (node (lf 1071978770998051014) (lf 1117018059967381604) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007267) (lf 891787498916200456) (lf 2007267) (lf 2007267))) (node (node (lf 12282175639) (lf 1008900883859898412) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150620029098) (lf 981879283881033772) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691792317210304249880) (lf 1130525562193559572) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1126034063100707004) (lf 101164465848332) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 12819095703) (lf 1008926172627337306) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 8043681238323460374586) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 1130511269615927332) (lf 17114587355) (lf 17114587355)) (node (lf 3178789) (lf 828753600967917590) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205143287027277830) (lf 3178841) (lf 792723700276658212) (lf 9740205143287027277830)) (node (lf 95119232770189) (lf 125355869110316) (lf 95119232770189) (lf 95119232770189)) (node (lf 99739700883462732043010058) (lf 1035940071595622476) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 16845176920) (lf 1941613) (lf 1941613))) (node (node (lf 5436219409) (lf 3539327) (lf 111063023288394) (lf 5436219409)) (node (lf 20669825044) (lf 15435907174) (lf 20669825044) (lf 20669825044)) (node (lf 1745107) (lf 1130507969201946632) (lf 1745107) (lf 1745107)) (node (lf 2007253) (lf 828743704692031500) (lf 2007253) (lf 2007253))) (node (node (lf 48930482233353) (lf 1026920779927552054) (lf 48930482233353) (lf 48930482233353)) (node (lf 11732696719070564040734) (lf 9372062976718496792620) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 121510733439179) (lf 137998776270870) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 693635708623208468) (lf 3187075) (lf 3187075))) (node (node (lf 11476983971) (lf 125353654567012) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 981886980462428218) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101313244) (lf 1103492970520854566) (lf 15101313244) (lf 15101313244)) (node (lf 3391789) (lf 82470352125974) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 765696604417376282) (lf 1204357)) (node (lf 56628540203047) (lf 136349643374616) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736546106405347334) (lf 954873079279550536) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13134568224772871192612) (lf 1130507971886301232) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 5167751181) (lf 3506533) (lf 909828290939273254) (lf 5167751181)) (node (lf 4228243499) (lf 123157785346106) (lf 4228243499) (lf 4228243499)) (node (lf 100344827939109294114947084) (lf 1035944469642133588) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584176538449985582) (lf 7305586267904576503816) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14161240211) (lf 13422911560) (lf 108858631192646) (lf 14161240211)) (node (lf 100617327796375) (lf 9150422824656682041388) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364932) (lf 1130494775330652172) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1693419988264484952) (lf 7453178237092054122508) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 981871590588432522) (lf 954873077803057159) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12819308721) (lf 9150503894947532996662) (lf 12819308721) (lf 12819308721)) (node (lf 6241820749) (lf 1130525562596212762) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 7453250299084138692628) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 909817289648668704) (lf 4630585349)) (node (lf 58827831861283) (lf 9371846792941266337816) (lf 58827831861283) (lf 58827831861283)) (node (lf 57729796874311) (lf 9371972920119112007752) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214782563847118798886) (lf 138001460691006) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 647199) (lf 3342703) (lf 909828291207708714) (lf 647199)) (node (lf 1369121227842879504) (lf 123158993305676) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5302214727) (lf 1144034160576118874) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 891813890416492552) (lf 974947) (lf 974947))) (node (node (lf 116558232961156) (lf 16644137080) (lf 116558232961156) (lf 116558232961156)) (node (lf 32439015923739) (lf 9150503889449974857772) (lf 32439015923739) (lf 32439015923739)) (node (lf 135254830006422) (lf 738671711003901972) (lf 135254830006422) (lf 135254830006422)) (node (lf 1007709) (lf 7453232280287582666764) (lf 1007709) (lf 1007709))) (node (node (lf 2214846487) (lf 1117004867103031372) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 1008906379203444790) (lf 13624713411) (lf 13624713411)) (node (lf 105785658228184424664121374) (lf 134705073340448) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244315) (lf 909808495569223700) (lf 3244315) (lf 3244315)))) (node (node (node (lf 73735) (lf 3211601) (lf 111056580591648) (lf 73735)) (node (lf 24741897609229) (lf 9150593950447406153752) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 981896876067078220) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500755017) (lf 138002266128458) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695919) (lf 3375485) (lf 909823887121399856) (lf 1695919)) (node (lf 3959873587) (lf 14630600794) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 134700107522068) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 8191264170624869285896) (lf 2023651) (lf 2023651))) (node (node (lf 12282224791) (lf 94565113888779) (lf 12282224791) (lf 12282224791)) (node (lf 9224227823600260169882) (lf 8486511174787770613804) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1794139) (lf 1130488178931875862) (lf 1794139) (lf 1794139)) (node (lf 69826438225983) (lf 891789699013197836) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6509830175) (lf 119853881704459) (lf 6509830175) (lf 6509830175)) (node (lf 55530505150469) (lf 900822187169611834) (lf 55530505150469) (lf 55530505150469)) (node (lf 17114587343) (lf 137999715794980) (lf 17114587343) (lf 17114587343)) (node (lf 3211559) (lf 765694407004733462) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7379382255801213173892) (lf 3391835) (lf 7453340379872779288612) (lf 7379382255801213173892)) (node (lf 103915728511117) (lf 139649520484396) (lf 103915728511117) (lf 103915728511117)) (node (lf 113813212455107) (lf 9372062994310682837068) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315693645) (lf 134706147213416) (lf 7315693645) (lf 7315693645))) (node (node (lf 96766755176584) (lf 900803497686532120) (lf 891817186803892286) (lf 96766755176584)) (node (lf 34638307581975) (lf 17046683754) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794259) (lf 1103492968507588616) (lf 1794259) (lf 1794259)) (node (lf 8121147447) (lf 7453151215494289850380) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094446217) (lf 954865384644313146) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325087) (lf 8043618185729653817398) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066907) (lf 137998776467478) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260675) (lf 7010456383720266088468) (lf 3260675) (lf 3260675))) (node (node (lf 15235113123) (lf 1144039659006836836) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 1026922976736215098) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843420) (lf 1130525563401519142) (lf 1843420) (lf 1843420)) (node (lf 3522861) (lf 855768595756744730) (lf 3522861) (lf 3522861)))))))
set_option maxRecDepth 524288 in
private def p41055 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23bc47691d2a5bf0b6c1a1882111de233439052dd9b1619ac6cc52dba2aa339a96cc4d50bc54abe26284c1255d4b5e3258540a5ab1cdc39d81d706220e62969c0f924a94afe0f78210a3f7032406791fa9a734afc69c8d15034e346a69cc1af035234e2968c2bd259f1d1435d52cd80d2075c1888160a55b0b6c95652a1a542357c0de8d60a597090c917c0c3245e1faa3f4c8db0fd14b2607c807ca58f1ce4708918f1c1d4b16031829b0eef030c3d28777258720041625249812a0acc39d825104ae4922960c8cb0fc14afe68e8d3b035a361295ec17d00f94aee0d38d44a5731f4495bc8cb0f294ad639c8d01231e33f294fc063253d4ace0308146a5631ce426184c7255f37e48c78df4a4c7018493152ad85e2470c1a152ab91de2082954c739231e3942953c0f301de33a2952c2f12547474439052a1837e07146c2526f8fd649bc160529f807601c294ecdf90c76393a3cfc8dd0f3d4a6e17c9204a29b1ce46c48d990c76463c6ca478f8da21d0c8a688c28ecb1e3c3b252998f1e474a94bce510a62399a90bc6d1242e225a94ac2430fbe4a4e46e87eaa523018c940528f8f4a236c3ce528d80ae02aa92ac09124a94a2e26184c71c9d1e1e42480c30f0e1eba3c1c7dd0fca1ddc3c18791108e4972944c7a901851df606187a50f521ddc3be87911086497692e8074a50f030c20d87a9250b232c421528383ce0952940c1ed044549fe31d927d8766108293dc63b083549e60178254a407024c9015277a31e394a93acd95231e3662939c071000a0512938c7450d6d49be46e8802a4db013403e526b835236aa933d2670185499693280c2a4d3232c3da52678f6a232c3d452658f5645e40a2526381861ea4930c77d0f6a0532404c7831011497e0e281c91af54976004841aa4b7022c0468d8aa4b302448fd525791b61ec292ac04b014d494e335856715bd489e0309226a4a3058c03e524f80c200f4076816b249b01c48fec0c323fa1e42925c2b700d60c3c1164dd791761f02676cdd719da10ec6ec524385f2490a924c29700c64802923c1c5028949163bb87b1028d490e15f91870441490646d87dca47f019c03e523d91ba1ef291dc291247307c412a523791b620fa91ac4b900ca0724919c0c30f521df44218418a463030c3de922f91ba1e9a8f5c74923d548b6061922ba3fa1f326aecd5d0352024469952298e921cec39b8399055a0eaa8fac6e90dba01a4035832b23e9489e084922581861ea4911c77d0f6a051a910c055014d487e0bf807ca43b1edc45d87e2a437051403892198f62236c3c8521791de230a90ac73b0437025410d516f812e45ba909c7830fc948468c78540a41f012c03e520d91e222b647188aca4171f9406187830f59480e39d87392405086e15982508427084c010821aa4131cec39c920781260682902c1ed0441480e08b81a4a4030afc8ffc0c3100247f646d87a49abb069c0d48d5d1a6647ee02980a6a3f31ce426284c123ef395c8c78e60a3eb1cec39b80d501ae0e628f9d1ed1bcd47c606480cb073147be03582b723db07bc116408380ce020a8f5c0fd075547a601191e7806608423c7c8ed0f1e237e46f8742a3cb1cec39c91e3812606928f0c7450d6544f637d913ca3bf1a8c3b751dd8e320cc40ab82e70651207e37b83f50b5e147a3c6c78d103d470e8e18820a3b707e40fd86f0a3b321cc391878b8f16235a8dfc59d237d475e0ab832aa3ab06540d951d38df6471a8e8c8cf239f238c40751cd8e321c9a8e5d171006947263818764903323bc40c51c78e5e1d928e2c8ed238723bc406517385e620463a19173102147062d48756a37f078c2f848c7918e1b428dec7c710df234c43751bb8e6e1c1c3b751b980b208528dbc39f0d7121ae435887d91de21f2393c6f30e4d1e263c4881d060d46d639d835906b60bac12751b3a3561bc28d8c8d3102146be1d391ad85aa0b3407051ab805e00c430951a983fe0ad412751a7856609328d2c2b1049d468e2d7868d07fe12a28d0c4eb09e60f8400c883911b61dd22f7c5ef112323444698890a33f1bd431387510a3d467600f80310811466e0f981f1230946661ac9185232f02540f882b3049d09d60f88275049946561c08358a32714c42948120a323019c07e807ca2b30f148ac518f812e132c1e2848ca31b043c09b518ba3163b8c21f8ed6a3173b6477284431da9462616091878fba236c400435d8e760d8c1ae51858e760d72415c8db1055460e39b918186ca1d5a76cc455087a3b628bfc06d0e2a10c28bec14722f721148bcc8bb0f6d45de06980d9006945d63a1889b22e7234c472517183e607d437845398e2a14e403684cb086145be266848ca2db1c2c393516b8d661aec157916989aa03828b3c5ad095d459636f86eb0a75458e25b84e2910f236c44351618b5a12ca395c6f30e55457e03380fd0101457641f915b91b621728acc0970996121229fc53f0dc214e28abc7470bfd455668085671a11454e37f85530e4545462b5914f8e8621f48a6c8ef11bd452e15a8250a2931c8430e9147919e22664718898a28b1d0c3fd88c111cd450e37386d90d2245062d68756a27f1ccc2ca84710ae144c63259130a27b1c843b1913b919a44e647788eca26f047c0cf51358dd61b8432a864f057208b2899c6ff0e4513f627d84fd006944c60fb82b10469) (ReplayFast.packedGroup 6 0xf4676883f11b61e449a7925d00be4dec6d580ed02d601c29bec2a71c394dee676884311961ea40dd805f011a0a7c061937981da4dce0788db8a3e733b442188cb0f520be40e981bb00be4dd49bc8dd51b4e023414f80ed018538869a787450d6a192c7078e211c720a7c8f6c0ef058933b617c80db01aa47cc9b991ed01ba033c02f806f0e72376c8c7848d1bb20eb41df8ced08314de69a793751b994dce8f9934f05f249740e981bb01ba036c06a80cf0e7208b4019848d1b6a38ec708808d26e547ce9a782f924ba062c41081d30376023c8f9866b1c1636ac153937526ef493c6e6537581b603548f651f385f2036c06a805f26ea4ddc318927d23e6192c8f68dd8a3e70be406d80d523e54dde06e80db01aa1cdc11a86af03de379a9bac08f269e49740e981bb01ba036c39b93750d5e023c9a7805f0c6249f43258e391b664dcc70753759c8a371c70e9373853e493a9b2c43b0835497690181d51af64d8c0e98d6f1a76359c9a78d69053e358407681bb00be023406187ad111a22f43d488cb10861e9446d87910316208406e80db01aa033c39c925d1b0219ac6ba848d00664b9499dc631045d497606e80db00be1cdc357864b0c6235cc6bf844724b94b9e2f584e4a5cb1d7c35052a7891a00c40d14d3b9a764d92941c0db019e1cec9028221250635a269dc06f1a764b9407692a71b594b9699d92030376033c39c873b25ce0a8c90d932f02d64b929b8c0db019e1cec902822126534a0c6d5521b80be49cc44687e50442004c003921a9a774cec0ea81bb01b6033c02f873b25ce0a8c69d93291b8205ac939888d0fca4814110936fa506385a939c05f0f321ee49394d3ba5ce0a8c99d81bb01b6017c07680e51a3a4bac9ac8d3b1b56059c0819205243a0512994d2e705464cec0dd80dd01b6017c39b932911761eac3f18221044e003c31880c30d5e4dae26491f8a6534b9c99d920303a61ba436e821d065e1cdc994936b152a4cec90181d30dd21b7410e832f03aa037406d87470dca1cdc3af85b51b8e1abc6e286551b7217ec22c842b17154ca699d920303a61ba436e821d065e1ce454452e7a676074c0dd805f25ce36c4076816b265201c29b6cdb5231e36ca9b5c7b703764da602f816b02954d9e45d8830a66706ec067805f0e721cec0b5933302894cee99d9364a457030c91581e4a6cb074c3a483a7240607546bd936303a635bc1518d6101da06ec02f80db26ca030c3d288db0f224bac69a803b02e201c29b2c08d011235a49ac8d16a6c71ce426084c51aea463c6b9533b83a6017c17f92e71b6203b40b580710f22236c3d88d4aa5d34cec12a4d4b83a636c40b581bb00be4ba46a58103028d4ba606792e8a6c3387c17f8d6aa5e31cdc39d82ad25e11fc644687f0a473025491c535f855e1aba9a5c1f1269520f6465883ca6bb043c966535b906a21229acc0910e7609cc128528fa51e030a9abc1f104214d563d380c2a2b7030c272915b0f494d4e15786b2a6a303b46d4534f812a4c8a9a6c1a9264a348a9a5c73b012a09c4129532f82ce4cba925c2d1051936f60f7924a9af336f46bc53499b524d1e0d48d1ea68b06a468b5343a56e1e829a0c10902894cfe19e8240a67b01ac987533b805e068a99cc08d04814cde35291e0a66b0aa412a53238e764c8a972d2e51a754b5e96b86aea66704040d1482391c6208a998c8bb0fdd4cbe0b88d60a65b4bac69d532b906a1e8a994c79111b61ec40a5532784ae0b0a992c09101f609f4910532383ee0ac412a41a18e721cec049932303aa0682991d203260d4c863f88019111a1e0298fc2ab04594c76390931b8e86233c47188e0a6331b7437385369b7b36f46b0817719c936f60b7816d19d135e66bc8dbd02d6341a936c0c901aa49b298bc749262b05ec1d253138e8e1b543738520901f1c8c46788e3101e4c4609182f28f171e2c439530f855647b2986c6fb0e414c2e1219223a4461fb2984c5ff0bc521fe471887ea60f1b74373853aa60b49a43f653038d261ad2468c8d311a14bfe3d680c2927336449018d6e90431cec552873715fe1d243a3882106ce0db454883a506660cc457e8a1d0df60b6c49c82f3102e20dc46c87230aa617fc574493982522872410c73b12761ce449c8821260a3612410c821127224ec39c873b25fe4c0c1888d5f260b074c0d053038e762a9439b8aff0e5a2a4416f8703060e206c471882306854bfe6b692dfa406363a436c8e310d9208641092df11e2238c41192fea5bf1ce456f873715fe1d1c96f8afd23a616cc2da85f915d14b7e36a86dd0e51208639d8aa525fe208496f88ef15fa203419b8a1d02ca4b8616d82f292731cec55287490e5a36446d892031ade4c041d28939066e2bf497092df8e6e2bfc39d8aa50dca1b743968821104a20a447788d3106e233440e88f726062a4416f8703060a087496f87630c6e1a4c3288af6927324e450e816b02ca33dc6a580fd24d94c0e199833115fa287437d816d0e454c063a483a6a5ff1cec552872d25c14bf62468e3aa5f70954705529583da4a5490252f9873e363a97bc2490fd6237440182c4a5eb0b6c17852f39c76130c72252f183a60e62977c60325db196c8a4520383a2480a975c09325d31ce439d92e4a5cf024c39c873b0076352c972c11103454b8e16f836d06854b8616d834291db)) (q (ReplayFast.packedGroup 6 0x33c02f87390e7611ac2468033075a0efc12a8e0d1bd219a496343b9a6f20ee2334c63b26c90ee606780dd0e720eec0eb84c90376017c04580c30f4e23743f5884f0f5622ec41883b9091a0eb48c787a91196210c3348da91b7236cc220927a8cd30eec067873901ba075c26481bb00be022c06187a711ba1fac42787ab117620c41dc8489091e463c3d288db10ba19a43af833d06e919a671e8e390bd6110426f43b9811613240dd87390e5a1cdc39d8dad0cd237cc9538e3b0ace19ac5fb8243197e11ec23e833f0eb60ee2334c7390e5a1cdc39d875f067a2fe41bc8c050ace15942b086690cca37e4905c30105f61e3a6d6c7390e7636b46d84dd38cd62fda6d6cdb5067a19ac2b38bf68777350c6768d5f1ad635ec06780dd0e721cec06d83bb1ad20954019848d1aea159c3a38d611aee17ec2f58ad89ae3482c11143bb9a8635ac6bd93631ace4a0c6768d5f011606ec06e80db00be1cdc14e83bb1b021abc31882230fca22343d68dac8777350c6b3829d1ad635ec9b1928319da357c04581bb00be1ce439687370e7635c46ba85670cd632fc5fb875b067e358407680c30f4e23743f5884f048611ec23e83b98d060ee41dd81ab0f1d35c66768d5f011606ec06e80cf00be1ce48c7848d1ae60eb41df863b1ae210ec20d884311961ea46d6c0c301da35826b5cd4303b2359c9418ced1abe022c0ed8d6f0546358407681bb01ba036c02f87390e6e36b41118631258a1abc6b58d810c7635cc8c78d750986030c3d388dd0fd6374c6b4833d0cd60922962c749057a0e9a941c0db019e1cec0f381ed04aa35a26d6c05f1a8607640ed8d6f19da357c6b38d6101da36b415187dd11b6200494182c526c14a0e0ec8d431ac203b46768d5f0116359c0ed8d6f054606ec02f87e5111a1eb406187e1119620bc3f680dd01b61ce437286dd0e6e374c6b481ed067a0dd412486971b021abc32a8d77231e12dc6ba4dd399da07646af8d6101b64d649a24dad81160a8c0dd80dd01b6033c39c873b25061f943f0888d11961eb441780c306e60cf46b48255006612346ba84b71aed367639c84c3098e4db26a1cd431b3a36b46e98ced1b0936b66d68d431b61461e8c382c49b5b350c9ba8dc11b3a4b1414b829d1b5a36ac1689214a58b33b46c2808b0376037406d80cf00be1cdc39d8daf073e36b407792c51b8e1abc31882c5100a232c3f0822325024ca29bdc2551b554b166d684c925894dd60ed8db0a6e310c42198074918b238c46286d0a6a31f9444687b90299374e17f82a31ba54d360f6833d2667095c1204dd3821206ec02f814d0f6e22ec3f193709b3b36a46a1cd431b3a4b3c1cf8df09b3b05ac076805f1b3a1f4446587950f6a01c40b581bb00be00140a34d9d9ba6076c0b580ed037607946ce87b111b620049978e270bd63892997c297058936760dd80ed02d607940ed8ced00be4cbc6cf85e91b394cbe0dd932d8212051a922c25723f5374e0b580ed19da06ec02f839f1b1e04249968dd3248a3722996cced269a363a980d2f91b19372602f803d00e1350e0b580ed19da06ec02f8dc91a8648449808d911c3e4d043d881a911b64974692879100e64c9401e8dd4a60306ec6e48d4302d603b4151921aa5f70b441d34d439b9233b40b580ed0376036c02f8d891be64d0497d87b51a3e069c4658d43105e47ec9968de9053e4bae19e83729b9333b40b580ed0376036c02f92eb1b1237cc045810925f6347c0d38d4323f6095c9968de9053e0cf498093251b9207ac9118240a65b095c02f935904ee37ac6e48299007a0afc03892b710094bee67681a91b114bae67682ff1b22022c076814303760324067805f24ba38f496b8037007200f401f8d251baa38dc05380a9264a095c25293611c760a5c25b9200a5af33b46c8810902d603b40dd805f00e649169228790a54f036c067873b03ce07b497d525d9c7a115c71f521182d603b414b921aa3e706a46904d3b9c3a4d2c6f34ced81b6033c39c873b03aa34ec67691f31bfd33b60ea920301ba036c39b934f254e484467684c9097613148fc86af0c963942908c7390dba1b9c046808f24223842676d34f03aa074c90181bb00be33b47058dab01da4b5c92e80c2a5af4d3c06e80db0dba1cdc37382a725ae387292ed25d269e36ac0b592ea99db49749018ced265e05ac9964ceda6f233b492e81d30376037406d80d5019e017c39c873b034600bc0188101091a05143db88bb0f562114061829f054208bc71d8e450c62192c93e8e38a5d733b492e81bb00be1ea446587b502954a9e9a78ced24ba07540e981bb00be39046e08e1701da023414f92a701861ea446587b526654a9e0ea80dd019e1ce439d92e9254e3972676d25d1a7607540e981bb01ba036c06a80cf00be1ce417c8ced1bfe39046e0934f01da05ac70b808d053e4dd46f1803d249e01c43c888db107e4ba472e918f091a394c01983ad077e08d4725863108761072974c0dd01b61cdc25f84c31ca639f4957c64b0d5d33b669d80db019e1ce439d8ced23e747cc9748de8a3e734ec8f98d4b24ba36a40b581d31be64d440dd805f011a0a7c06187a511b61e44701807308b237ea8f9c03b25d6350a6a5c739255d33b606e80db019e1ce439b873b19da130426484c523f21abc32592a71c9d33b692e8ced108a22ec3db8d4b23e6) (q (ReplayFast.packedGroup 6 0x37666d981a70352353c693932523f64be46ec51f399da0ee49a7925b03764b3c6d58d6923e64c949bb536d8efa4b3c67683b9269e496c0dd80dd01b649dc6d98d731c1e38e40d4829f1a4e4c949278dd89aaf355c8f09365a59e0ee467681dd073e1df406e80db24ee38aa9b1c79500ed355e1dc877d1aae4ba606e80db0e724d8c9b58e5325d23a029b1d2771ca612ec7284d5787724d3c3be934703ae4d8414f833d19da496c0dd805f0e72030c3d287a70f56236c46e88bb10ba1fac41883bb26c6394c73e8dc1231e069c0d48e5d1aae34b433591fb04ae09129b1d361053e0cf42b391f70ebe0dd28fbc73923ed0eee3be83b901ba036c93b8e531b6639541dd8e50a6c31ce471c8e41231e159c71d5347a58e159c70b477d8efa4782999ce0b05423912996c75f0b854ca63af8378a5774aec6d552fd82ce051a6b2cd691a2e35948fd92f983d64cca96ec05f02d6051a96bc3b9269e33b4962c82125ba368a23ec66b08f947ce1dc934f1b5633b48f98d8aa55f0a7c9be4d6b85f208b23bec413259e0ee49a78ced01ba033c03787470daa1ce437287450e761df426284bf0972399c7098d9b1cd639640ed84470912123471e83bf067a11943138e4909662f6c30c93251bbd1df606e873701b61abc31883b919da4d3c92d81bb019e017c39c8d6b0efa386c735829f0882030c8be87a909c2232c24788430912106c1d98e5ea4f70a7c6d5477da4f6017c06e81bb07724d3c676925b01b61cdc35786311ad6111c6d5829f0ef949ee02f80dd03760ee49a78ced24b6036c39b86af0c6235ac223927b255e210c42288cb11761ea43db80c3053e362c70b81d91ad205ac99652af80be107a93dc05f019e03740dd83b9269e33b492d80db0e6e1abc3188d6b088e45f49738e13053e47e28bec73910c2219c465883510861ebc20d80c3075a0ecc14f848d1c2136be2f5915a9ad74b3c6768d6b25f236426b5c0dd0e6e036c3578631037635ac7218e6b03ae11046e2927b1afd35ae6b58db1259e35b61cf8dae9ad7111c06e873701b61abc31881bb00be35b42d981db1ad605ac08492af22fa106a957c00925ad35b69678d6d1c824a2e1cf8e329adb111c06e873701b61abc31881bb00be4a2c0eb8d6d24f7042493d528b81ba033c39c8e3d0bd6139443088cb1086106c1d683b325f935b69678ced03ba0e7c6b65283a56e218293dc05f02d6051c8bd841ea4ef1cdc9575275853e0cf400a8017032e11d412451f980be1df28a6c787083d0c0e12c82be85fb0c0c17e878e9d03463c72e4e1f82d64d026f3d28b1cae12fc7304d6b9c8207646b74d4b8f4a030a3adc7951196201416243b9877236a40768ced1b12022c3ad81bb00be35ac6ff8d4b01861e9446d885d1c0637ec1ddc5eb08b213921dcc75b01ba036c39b83b90d5e18c46b58ced00be0eec6cf8dc1011603b46f380dd0e6e036c35787390dca1b7432a8e67231e12dc72e4de78376030c3d488cb0fc2036c067873b1ae24a049b743bb8eb6037406d873707721abc3188ced0376033c02f87390e760eec6c280ed1bce383412a803303ce12346b8808f1b31383692d8d8b1bd707b46b84de78e721304262927487771d6c06e80db0e6e0ee435786310376017c39c808b0776379c9b98d71098213149b64de781b6033c39d81e703da4dea1ddc08b07761d6c06e80db0e6e0ee435786310376033c02f87390dca1b7439d80ed0caa104c8c78de703ce004c00381ed04aa4b1c260856701861e943d387a90f56236c46e88cb11761e443de87e1111601c40cb822706da078c2df4de79ae212ec6a1c4c11cb124e619e8bf087771d6c06e80db0e6e0ee435786310776075c6b58d430376017c49c8db1254e390404580ed1ae21ce426084c51c76463c71c475b81b60eec0eb8d430eb60a8c14b829d127236c47058e0d1c3d1d6e06d83bb03ae33b46c48da91be60a7c14c8de91bd64d649a343b98776075c1dc86698cd20a941538df28cd338141518e4487734de41dd81d71ad633b40dd80db019e017c39d83b91c0a368c6e38e451cfa47e404580c30f4a236c3c887d70cd2387412a825103ce07c412b8de7007a35c403a820b0cba3a02334cced1b46022c0dd805f23f2030c3d388dd0fd6032419e81ed0482095c6ae43b9a6f20eec0eb8d6b19da1ce41dc8dff1c82367c3348e17067a1d6c26184c71b5b49dc72e475b8cd2385c0f68ced1b3e022c0dd80dd019e017c39c80c30f4e1ea446e88cb0fd6210c124866b1cba463c2468e53075a0efc31d93651c9519a66768d9f011606ec06e80db01aa033c02f87390e76095401981e703e212346f18e5d007a130c6b880c30c6218ec3d28e5311b619a21dcc3bb03ae1d241d384c926f233b40dd80dd019e017c39c83b9104236243ad925b1b164b74061866b231e12343d4914d1b2a0eb41df88cb1b26210c9b2475b99da06ec06e80db01aa033c02f873b04aa4d6401981e71a36022401c80c31ae21e94318863b11b63654334c79126e10ee626493790776075c0dd805f0116030c3d487ab119622ec421888b077219a46d68db10eb636d26d6c4c926f206ec02f808b01861ea44658843077219a43d588bb11160eec0eb80db24f61d7c6d685671c224d640d48d28a4f7036c7058e0da6b206a46924dad8376170a3adc75f0ace170a334c0dd01b6) (ReplayFast.packedGroup 6 0x10ec0c98e6697cf4adc3f641938116017c07884b903260a4c15d8e41038e1df20c9c4b901e21cdc357863109c245742b2418f81ae39742b18569032a022c02f872d1cce03c425b818f05260abc15c82bb056a389c6ff8e411c2e07b40e380c30f4e1ea446e88cb0fd61f849008249240a0974336920a831f035c72e8e67096e064c0c78e1717ce37ae0de8dc097cf1cdc357863101ae397425b80f101160ee402f873b1bb639041cc8be70ac2394c93b8dff053a37aa2b0c4b700be0ecc2b04ddb8e6e1abc31884b701e2022c02f829f01861e9c3d488dd11961ef43f588430fc249d42b28e5324ee4a046ff456580be1586220841a831f035c73380f101160ee402f873b012a4c8c12882551bfe095c01380e105a6389c14b818f2401064e06b8e5d1cce034c06684d31ca60ecc22085651c82064c70b856124ba497a676d1872409158622080d71cba03c40ca808b00be158414a928b1c4d158625b856097cf0be472e84b701e2022c02f8843108a232c45d87a90f6e030c14e8dff0642370470f936c83271cec73380f10116017c12a81e703e2378c01e80750f22236c3ba81930031159606b84d31ca6110406680d3096e03c40ca808b00be071c1208e17053e158606187a50f4e236c46e885d0fd6138424784710922124c1228e4b1a5a095c946424180be1cec99182551bfe07c41518ced1bc5035e12082bb0526037c06885670e72035c9b08e3b1c7a12341d68dda81af090415c82af0526037c06885610aca159c0e481950116017c39c80d717ce463c244848d091e0eb41df8e231c4a394472480ef098a00fc21d877d8efa030a711c1c90116017c07884bb1bb6030c72387a5089a359646d885d09c12f9e02f872d1cb2388c6fc80f1097607b40618d710f4a1e9c3d488db11ba232c40087eb0fc20b0412482210cfa181c90540d784820ad406b856703923592120c3b90e8e1ce43a28e450482025c5f342419c8a0654120856707721d1c39d8e3b1cb24b3c91a85fb1b6a262e2f5898aa46b46b41cf91f49c8b09042b386dd0dce134c26792350a8109061dc87470e721d141208097099e2f9e244848d00524ba2120ce45053e2f9c2b381c9032a022c02f873726da396407884bb01861e943d387a911b62374465885d0fd6210c3f082410d5e18c496a8e4f24ee37e417f81ed0451090672c84bb01e2034c06c82409c8b159c0e4808b0e7239149548097099e00a42464be780d206541dc87470e721d14954829f17ce025c2678489091a4ba607083bf09664b5e07d86ba97cf159c0e4808b00be1cdc72c80f10976030c3d488cb10861f845f386af0c624b547279277250237e296ac4bb1a53017c220841e97cf022c2b38e5901e2072402f84bb01861ea446588430f4e23743f587a511b6217403480d3048303342698e4f088234a45f38240a577005420c4d2980be079c00b81ed08364cec6fc4be78e8e1d1412b8be7014e02b402b84a897cf396425d87470e6e1d1439d84af1a52027c5f385b509bd4aa62b381c9011639148f98d659aca4b1a722c73b1cb2384425d8095264609546ae81e71c89497696a8e32a46b38ec15d92d51c5947ce39d8095056a09540198739099e1232722c05f0e6e393c72c8df909a603c425d82a31c0f1abc3188d709bcf19543574d65898a159c04583b90e8e1ce43a2873b1aba025c2678489091a00cc1d683bf096635946ed8e13056a09526edc08b01e2110491a4d658e760a4c14c80e104aa03ec7034d5d80be1cec6da8e111cb203b404a9323056a09542208df903e20a8c6ed8ced818600f43bec7a9256e01d21ddd2771ca10ee69bc83b919da037406d87390efa0eec6ca918f24ee4b5a68bc33d032d0eee6b283bb03b6345c3be87390e6e1cec7228d5d1bce463c979833d17f22fdc34b93329bcf395c6f384bd255135767228d6501b603741dc877d0776076c6ab81d91a2e4b3c676934f24b606ec064805f0e72030c3d287a711b623743c887bd0fd6213c6ae8dd9231e47cc0848197067a36c471d925d02d611f40048072a3e735bc6ba927508f9376671c833d1bb139166b280db01ba0ee43be83bb03b6355c0ec934f25f247ca6b2c0db01ba0ee43be83bb03b6355c0ec934f24ee383c71c833d1ac90eee1dd91e09abb371c7228d5d067a095c0cb80130481295e39c87371c1636ac95d8e171c3a1d7c2df81e3262e295a1ddc3b90efa4ba4676934f24b606ec06e80db00be0eec9b2886703ae20d46ab87af8f5e030a9b6cd7b0ace35d26cecd81098635d26abcd57053e0a8471c92771c89355e9a78e0b1c1e49dc9574d179aae07640ca8d17018235949b68d9d1b8d4db61dc934f0efa4be40608193032a4b3c676925b0376069c0d49333097a130c9548d751aa234a499291fb1bb6095c0f5824126c71fb446587b525b94cce8fb84b71cd94be696384c31c3935963be92cf19da0ee49a7925b01ba036c02f92771caa36cc6b98e0f1ca211640b58dd90fda232c9b14d179aae07640ed83b9269e4db468b8d35a55e4cca68bcd5703b607649b681950efa4b3c67683b9269e496c0dd80c9019e017c39c80c30f4e1ea446e88cb0f7a1fac42787b523e637648c78d171b8e4dd46da92750cd611e4122848f013e095c0568d1c9a2f064c0ca81d9259e33b41dc934f24b606ec0d381a925ba34d468b93251ac9)))) (q (q (ReplayFast.packedGroup 6 0x22c0e3805f01861ea446588430f4e23743de80d709ae0cf495d819689af022c0e3805f018634ec31d91f88483022c26b8241127216fc7208df31c72072403691e107721cdc15786af265618c47218e0b08b20a746ff49398e7212ec25b8dac8b7f090426b80d7077234c433489e50e72463c04581c700be030c3d388dd109e035c39b873b0b7e115c49c8c63067a2fe46968e7898c71eac45d888b0f4e237442781c701ae022c6318d3a9273022c0e3805f01861eac45d888b0f4e23743de80d7002a065c19e8e4d1a7516fe39c918f0f4e237442780d701161cdc39d934d0b7e0cf45fc89391a5b11f469945bf8e72463c03687ab1176222c3d388dd109e071c06b808b077234ec696875f0b7e179c6d48e1493cb1ce439b873b1ca6395c3af8bf913ca0cf47078da985524caa698c0d707721ce439b873b1bce0abc357806d231e18c49958da91a62380c6f48459067a10ac5eb4d31838e035c04583b900be1ce439d82a301861e9c46e884f1bfe116472f8e1b08ee124c19e8d31131203ec0704e71a5ce37126ffc05f01861e9446d879100ea001c6b84da9838e022c02f8e711bfe380c22c8de91b520a7c061532b8e760254128929d85a603826d4c7a511b621749738da89ce3005c0e3808b00be0a8c6b8424189ae090471c84d323c134ce3af8e5c98c71d1c39c87370e8a34b43af85bf09b611dc63192c71c9212ba696ce5d1c2e11dc72484931a59090626b805f01ae4a7425a808b038e19a40618d3326561eac45d888b0482115c0e384b51c9b4cb47384d338f4e23743f587bd038e022c8fb8d3b24ea34ca120d34d048134ce3d388dd109e12d406680d301ae022c8fb8477091e12442498e4d1a66015c05442418e72463c3d588bb11161e9c46e884f01ae1cec1208d3b067a109c5eb4241838e12d406f80d301ae022c99682411cba11f470b534d8f4a236c3c88d5ca657035c39c87371ca6395c3af8ae2a53b071c25a80df01a6022c39d84cf09a6393c6fa82a301861e943d388db11ba1e743de87eb109e391c23b800924ea349e7078e4904a2349c12b80a09c8f0a8c06680d30116123c24884931c8e349c72480571c1e4d340554d5d80be002403a44d78116017c20984b90882135c6f38669253a39040e48d5ca53b104c26b8de70cd2110425c808b00be071c6aec0c30f52232c4218d1e92731d1c2fd80d70e721cec73e8dc71a7617ac49c4d1f8826106420f83ad07664e0c94e8e6089af135c7208df30392478425c80d70116017c2678e3b0766347c2b086391c85347e420884311ba232c42787a908ee030c249829d109334947248e0a89af12e4209808b00be071c424866909ae030c3d488cb10861e9c46e87bd0f4a236c42e8791038e034c22084b901ae022c02f87390832107c1d68009002a122c0398197091e0cf426f8d3b03c618ec6d44849899e071c06f80d3088212e4045805f0e764dc4061829f054635746f483b31c92094420c8d1f04ae2124249932b03254e3e2498c5aa6e3017c3d387a911ba232c3de88430832461e0e380d7011600541d98197067a357206bc73901ae1cdc1dc9371230d1f363e681e49c4747843a292771c72388c35d538d8e721cdc8c3538b9c7214c46b78e3f021207140b79224a7130ee498b5387875a0ecc9c18e58a6ff0ae49bf52a183161cdc39d81bd254236c49c2c32107314dfe25c87370d5e18c49bf4e27898e104c02f8e27075a0ecc9c1929d25d2107a9c1c7392703025c2464e27898e017c7138420a6ff4dec20f537d9bce47829bdc83f11b6217427253778882017c1d98418a6eb1cec708937385a209429b8c0d726df13548f0536589a239429acc06b0556038299dcd2b1c92384a6f3c6e50dba1cdc6f35333889a137a991c0970e7212341df802909121d1415580e101f6458293bc2b924ed4c5e37286dd0e6e0abc357925d0ca94be603b92b9a5720792710c7390e6e0ee42f185e505721abc72a8e209b03017c6c08109028e05bc73c4e5585560eec93b84e508b2395294bd2971aed360672b85311b0145760e3808b22b9381e02f87371c0d4bce26884d51cad4ba62208e589bcf0abc6f352a980be1cdc94684210c621abc736528d89aa39b2935d26b1a4149fe70785311ad204240a3816f1c2937f69a783b300be384c22084189acf017c6fa85311ace04240a3816f1bf949763a387390e6e13449844e05854e022c0e3805f01861ea446588431c2237a47028e0f0a624972702c05f24fd34ee3d488cb0fc21e9446d87911c3a02549918e0506ce19a41dc805f0e7634ec15481e91b9209541108163004e00bc17c82ff02c23602945c2ff2435497e92f8e4f24e312dc728525f897e12e472c525da2ba35a2905c7390e6e13548c3d1570bc545760848e4b85fe498a5fece4b0116071c19e92710e72463c8ae8e7d1ca6131c150805f01861e9446d87a91196210c8c3806b0f5622ec41887a711ba1fac42e82ab1cce2ff42b28631045e08cc0f382f904921a541bc4bfd812e1ce41d68bfca30f39f472984c700be37fc31d841ea2bb1ce48c78e530882399a725c0f11ccd392615493589c8b0e7c7174e278c7637ea711c39f1c552ff6245848f09c1064e01c80a0831f39643a387370e7617ec6da85eb17f9035e8f0873901ae063c04b918f099e12242468e53091e0eb41df8e4b007e) (q (ReplayFast.packedGroup 6 0x178c93b93231c9d042e08682ab07720dbc120810d05564d3c1dc87370e76042c2df839905f20c8433683bb87764782336c08b00be384c33682a101861ea446587b500be36e470f8d768b7f042c120810d05564d3c06b808b00be16fc1dd8d5701861ea446587b51c7a3574709872d1cd916fe9b285bf1c2619b471e8d430e5b1ce439b873b067a1d7c5fc466d9cda16fe2698e50821709047228241021a0aac9a780d701160ee402f87390e6e042c3368d3501861e9c3d488dd1196213c4218e3d0b7e345c5fe85e32646348c97483b31a664aa22dfc08b00be04349a782ab0482042c3368d350b7e030a336c05f0e6e1abc70986311c7a4e1c735829f088e4a1a085c241021a4d3c045805f021619b469a80c31c7a1e9c46e884f048219b4086934f01ae022c6968bfd099a4a346998e588cdb1354733410b848204349a780d700be042c69a8e3d0116017c06182410b7f035c39c87370e762ee419e8bf90ebe39b2085c08b0e721cb439b873b099e396471e8e1307660a7c19e80c317ee2fe43d386670cda1d7446e87bd109e042c0cb4241821a0aac1dc824106df071c95042418b7e0434120836706de388a69dc5eb13ad0dbe120810d0b7e0dbc8f0839f091a38ca1b7c241082604341dc873705561cec1cc83210dba1b9c2d98540848316fc08682ab0116017c1208d5701861e9446d880110ba0dbc69d91e09abb4d3c06b83b90e721cdc39d8d430bc636049918d5d067a2fdc335925d1c9d357602f927e9a871ce439d8e531c2e39f48c7833d1ba6397269dd2771c42394a1b7c08b00be16fc08682ab0482355c06187a511b621748f085bf021a49dc72a85eb1b6509062df824106de478268bc7a91196210c3d388dd109e1ef4086934f01ae022c1dc805f0e721cdc5fe85e32646106469180151a2d2ff606b808b1cfa385c5fe8d331cb90dbe2208413021a0aac9a7848d06de3902246c4410772017c39c87370bc617949bf436f81ae01bc39c873b1c2e376c19e848d1cb909068f08441021a4d3c06b808b00be09041b78db09a63124c4d9436f8b6608f46d74241821a0aac2df87370d5e18c49a785b30882104c06b808b00be01bc3a387390e7617ec698836f1b56030c19e8241091b26245eb8489091a0fa42324d318e7217ac97389d722f916fe2df839f1a6247842698e2a9a6334c48f04d33876611f2698c6e70b7e04341dc873705561cec1cc83210dba104c26a85408b7f16fc8f04d2da69e385c2668d238f52232c421934f1bfa38425dcc7ab1176222c06b932d1a7516fe086934f01ae022c02f87390e5a1cdc39d84d5099e134c4f285bf1c72383c7298e4f067a0a7c5fb8bf90186199c336875d0f4e23743de87eb109e065c93a810b821611da4f2c1c7039239022dfc08b00be279406185bf17720a7c7144bb9821a4d3c2df8e08847b1d1c2f585fb047927962df84cf08824dc471445bf89a6135408682ab00d61b7437386a504660c542a0436fa4f636c211ec7390e6e1cec5f88cb3195e08f41b78e0a84831ea446588430f4e23743de85610aca461c71d410d87721ba436e87370e7604341568399073e0cac12084b513ca47846f385310b7d279625a84b9271a24e2120c241021a0ee406b8739125248d2120d1e1021a0e7c717810d09aa2794269839f048238aa4f2c1c91bd50906086839f1be21354086839f048238ca334c29d2409090608684cf01a60ab41cf808b04820a744f28e2d076619a42b049e58e7618e416882511c3519a61cf80d70116210446e884f08ee124c7048e491a45090622083b90e6e0ab439d839905f2017c06187a50f52236c465885d10861f841208565002e08a2120c6391ce104361208e3d0482035c1dc87390dd21b7439b810d096a19a498b89e51ca2463c298832f1b3a39b495882ff17721a5c5da49e5898e39b2334c4b50e7216fc9b58e7d098e130c74089e48b7f12d439c8de7231e350c733410d838e090404583b900be04342df93170cd2030c3d488cb10861ed47368e271ace043412085bf038e022c02f83b9262e19a406187a91196210c7368e270b66457494b45bf81ae1ce437286dd0e76034c06f84d109aa133494693651bf6396432c863b197619ac9b98e04821b071c045805f048204342df866901861eac45d888b1cda399c0e380d7265916fe1dc8de7055e01b49958dfb1c260a8c0f68e06821b071c12080d70116017c39c87370e76034c06f85bf0cd2030c3d288db0f22399c736875f17f20cf4709934b04aa377c010802f1b92058c09481371aa5042e2d1810d02161e3a2dfc1c70482022c02f84cf09a639646fd8e5107660a8c06187a91196210c21084d78c7239aa120c24109ae12d425c84bd096e4e248fb44d789ae090404583b900be1ce439b936f0bc64e242f28669271611049bd85be9a4f210468fc8dd109d135e12083b909ae12d425c84bd096e4c5c8fb44d784820ee43a387390e6e135c9844c63812a0aa4070479d812e12222dfc05f0882347a26bc1c70482022c02f84d109aa133433480c30f52232c42184d71bea4ddc6fc44d78116071c02f80c30f4e237442787eb0f4a236c3ce84cd09a2037c06980d70e76135c22092f31c9e391c23d84770cd6002469344d78116071c02f80c30f4e237442787eb0f4a236c3c884d509a2133406b84d71c9e391c6ae847689af) (ReplayFast.packedGroup 6 0x39f43a385fb09ae39b20d2c1a523c1063e3af818e89af1ce439d833d0e5a2fc42f58dc6834b0abc03480d70e8e1d140d288211b32339c6cd8d8501fa16fc6f380e10a62024433685fb1b3e12bc23885eb1369069615781a500d2035c2df8de70a62135c68480fd01c2007406b8d0900d24af471944d78e8e14c42fd8413055e01a406b873b09ae4b6c9b0856701fa0cf472c8db51316038226bc7470a6217ec157806901ae1ce426b833d19ee38f46d880fd0bd6275c07044d7855e01a406b87390e7626245f880e101fa341c2f38d02891b396407a8db4877738f407a8db08773035c67480f51a05069670883b91c3a130c6f480631b16042c92d8dab034a0eea244c17900f9069670e84c31bd2018c3d488cb108612242988e0f0766069421044898f5622ec4458e1d0986385c2b38a568777030c07a8e128773384c15780d719e203f46c58e1100d21d1c39c8dab0b7e482c07085fb1c2e159c69d410b82160a7c14e8df28217345c70540d789ae042c67684d7091a135c3ee884f016602f408580d70772017c39b873b1b1236341dd8095242a0acc12a82570732079c92143bb81ae213c05980bd02160ee439b873b09120eec6c54bb989aa379a427c3b924120ee40858bb909ae213c246c7dd01ae36246c68297091a4782427c3b92412042c4278ced87722ee639b873b056e0e6418780d71b1d213e9bc884e930b4bc41cf832a909f0ee442792090216035c6c482972601213e26b87dd01ae36346cc8d89109e12dc6cd484f81ae3664047810b0772017c39b873b018649243d484891b16232c15d87e125360e623eec10b01ae0ee437486dd0e6e1cec1568399073e4b7c195478780be1e1c06147b7896a12fc93b8e388f0f017c3d488cb0f6a35ac0a2448d8e72463c06b83b900be133c8f9938300620efc8f28d931b1a36546c48d8b007e10ec07780750f22236c3ee848d2501042e08592ce8ef30ecc91944d787724822244c0d7258911d604692628217042c8f041a59c3a18ec6f4410b81ae0ee424480d70772135c085847501ae19b40d2810b0772379c03691ac8cdb1d1c39c87450126024404b8d1b095e34c46cc41a580d60ee48d6410b81ae1b7437384d509a60694085866d1b35069606b84d50eba134c25a80d901a64de415783b900be1ce439d884f1b2a023414f9203034a030c6b9810102221ea46a788cb02ce1ed40a2877905fe37d2085c0d709aa134c26786dd0dce042c6cc866da4061502085c787269e035c26a875d096a03640699379055e0ee402f87390e7619b490181a5005e0404088822f0c6215840858845053e22ec6b48d450f6e4bf2336c787269e035c26a875d096a033406993791b160a7c336848f0922124c6c98d1b00ae0b44055478781ae13543ae84cf096a034c9bc82af07721ce439d87871bf226146cc82a3011a33b23c3c0d709aa1d7425a80d3055e0ee439c873b0f0e0694017825517720a7c68bc2a31bd12ee61d9808f08824de402f92328f0f035c26a875d096a4de46c482a30216123631c8da088eb035c1dc8475091348246c8447581ae0ee426b937908ea035c1dc8489091a49dc9048d94891b1ce49bc84751bce463c2448737055e1abc3188bb9053e023406b83b900be4c5c3ae893901861e9446d885d091a37e472f84591bfd12369bc80d7104211c48b184e108b239ec2f58dc489131cdc157937908ea1abc3188bb9053e023406b805f0e72104c25c84411bce12343ae80c30f0e1e943d488db1196217442192d509c2367c72e848f0126122226bd2091b3511d606b84d50eba134c26784b501b2034c5dc829f011a0ee402f87390e76030c3d488cb0f6a11d43bc84d71b36480c0d28d770202044497e8d528ef3035c1dc805f0e721cec6ca9203034a35cc01781010222353c0b3814505f24c7a26bc0d70772017c39c873b0f0e366490181a51aea040408892fd1aa111d65dc808d053e035c26a875d096a017c06187a711ba1de426984cf01a611d468b8dfb09ae396223ac08d01ae20841dc805f0e721cec6ca8df51c9e06940f684750202044400c803b1a9d345e06b84d50eba133c25a80d307721ce439d87871b3237e4676d203034a35d40808e4a9773035c1dc8bb9269e48246c54bfda46e1e425dccbfd055e035c1dc87371772379c357806d082618c499592c71c2637a470d808f096e0a8c22c925d0eba37fa5dccbfd055e035c06984cf09aa134c5dc884f130a1d7415184d697fb0394078933a89af023c25a805f01861ea446588430f0e135c93e484f81ae0ee439c873b1b2a213c7074bb981ae0ee439c873b1b12213c6f4498581ae0ee439c873b1b323844427d27903491e1e06b882108e219b23aec1cb039e35ec9018d9e8cdb023c220805f06df030c6b287a48217017c04787870ac1035e08580ef01e2389406b810b01da35b206bc3b901ae042c07780e501e219b439c86e50dba1cdc39d8e251c7a39b499d833d0e5a2fdc5fc8e670cd61a5472c8bf5231e13341b786588cdb042c07880e501de038c06b83b90e721cec7128e3d1a564cec157833d0122261407085bf89aa134c98c43bb85760e6417c805f19d909063c88076821b0cf417f8b7e82174b3c1dc810d0556042c25a82410776090425a84bf098a0dbe39c87371cce396499185e2848312d439c8737097212f425b893923ee))) (q (ReplayFast.packedGroup 6 0x7b412d926f04911ef693987ad911a20ca1f4c2a300c6071c97583e9240919b63aa83a288470a8c0e3833d240a0de41f4c7e1119620ba1e7c2ff1fc901f601386e90dba01f4901898480fb01f401382ad0e6e1cec1cc81d703b64c1a03ec0270dd21b7433691f506561ea407e83cf012a0eec010815700f90f3e3d480270dba1ba4336832b079e03f43d643cf81fa009c36e86e9065647d492a802703ae0ab407e809101c2012c37486e50dce09f496480810402053c01a80a908460fa41e747ada3ea1eb23dbc83510a11eb62448d388f57013c8c84489809a12223d4c18f0cdb0e7c01345bf820605940a2448d8062103a1ddc73b2669063e06b8cf4804f06840c78d99004e4d3c96287e51b2a0ecc25f82b91b22362c14f925b1b36368421f8d8500ca1cdc0e080f501861e943d488db11962174421841b0c621abc26a92e71b3d063e3a4818f074d0ee60f78216842b07bc10a418f831e478211ec42b0a79063e0c7802705561cdc26a87e50d5e18c411e8e3b1b621edc71e83bb1c72390c03283b3087e106c41f88db10ba13942f68e3e847b009c1558737031e135435786310fca4d3c92d81c7047a384472c848d1c9e397c14f8065097210fc8a6423d804e1f943d5934f24b61cdc155818f09aa1abc31881c7047a0b441dc833d0cda16fc3d687bd1b7203ac68e47bd81ea039c69547ad81fa49523d5c4bf24e119b639d89168b7f0a7c07e81c700d6030c3d387a90f56237446588bb0f7a1fac421883124ea4bac17c931f004200b404093590866106c6ec43b98fca4d3c6d58e1324be386c70780f5087e01941d9841b107e236c42e84e50bda385211ec0d719e20ee46818cfd1a1a0a7c25b8065076610fc943418f804e4d3c92d89e5031e38ec720856723c239042608db1269e1f9471e83bb1c7208f42f5806509af030c3d588bb111616f20c7c027269e135c72e8e11067a21240c78e6089af009c427866d13ca4d3c92d8749074a1eb426b85bf1b8203d425b87dc89af399c26b8e128fbb1d1c2fd92af0e761f742df8e7d1c2e0cf433581eb132224e691782488b7f1d1c2fd87390e6e159c26b8e1d0b7e36aa427c02710934c643f2c4d324ed1f7639c873b1b9a378c6d3833d0ace259a3d6c06b009e4644198930e8ebb02548a5472d856a1aba2b4c067009e02022b1c5690ac61e3a36ac0950e921d1439d923b04a111ce07b84bb018506963d580c2821b05f49644027804e4b3a085c25724a9009e39d8027019e036c0dd810b1b2236646c4808f00c60a8c08692c51b464d2c72482510986361c68d8257008206943ae80eb1b3506962498d9a821b362415180631b32023c0dd80dd01b6033c39b873b0d5e366c31884b7034a392412a8d1b03ce04320d2cd991b3612dc06d80dd0e6e1abc3188de71b12035c67381bb08e603ac0d28d1a88e70a8c0318e0c821b03ac6b8410ba3c211cc71d80d719ee043401380c901b6035406787470daa1b943a2873b1c7a390c08582372696392412a88491baa18a4257802109260204560845f0c3238da085c4731c7638f425b802701b6037439b86af0c6237cc9538063011606ec08583bb1ae1069602580c901aa033c3a38745034919b606b8d0f25b63424674872d19e239240d48ce088e711cc8f044d78ace1cb426b45bf8ebe17ac6594473821a022c01381bb01ba036c06787370d5e18c42398df91cbe018c15185bf1aea4dd417f81090546018c0f6866c8b7f396420981bb03b236d42468e5d1272030c3d288db10ba4b9c22a8e5a88e7009c06d80cf0e764dcc37486dd0b7e0cbc013810d0116032406a80cf01ae1d1c3a2810b0fba262c19e847319de012c0d2c1a5015111ce06d80dd0e6e1abc06480d501ae11cc17f8ce5009610ac040447383da018c06d80dd0e6e1abc31881bb0e8e1ce43a2873b109e2e0c5bf8229095211cc3f28057111a1eb406183b908be457a4c5ce131b5637a46b484b701ea45723eec7470e8a12bc935833d109e1f7417f93488fbb4d146b045bf804e036c06480d5019e1cec2df8e4904aa00843ee807d02f234e23eec0d719c206a467445bf804e076408684130fba16fc52b833d1316032406a8155241d295e3a385fb0e721cdc39d8e131b564d1c70b85eb175e32cc1b68bf08b7f07643a380dd0e6e036c3578413019203543a284af0b7e0cf44c58155085602124c5c7470bf6035c39c873b25b634246818ce912cf17ac5f8484f8e721cec5c18b7f08e22dea3eec15f004d16fe3a385fb0e72384c6d58d21268e385c2f5938e821b009c06e937c804f478408685bf0e7602541548255004e4caa3aed28f0141043608691e1109e36440e5875d0fba357a427c1c7038a27946b787dd8a622ee2336d3510451043608691e0834b12a422f8080821b1ba436e81a5065e035c3a38745055e04344108d911b32339c6c48d5f1b36019c07e82ff0fba134c0708091109e19b2086c1a513161f74036841309a6497415786e90dba0cbc3a387390e8a043407e80e1012212bc4b38e3b26c238f46988d2492cf1ce439d833d12ce26244ca897d26da11c417f8df8821b1ba436e832f01ae1ce439d8cef19ca33dc96d810c93170abc37486dd065e035c3a387390e8a33c47058e111bd235a403380fd05fe1f7426980e1012225e44b7884f895e11c44b547dd8dba1b9c5dc854089af) (q (ReplayFast.packedGroup 6 0x8ca12ac09504a9093604a824c849f02541274251812a0942129c09504a51dce39b87728edf1cdc3b743598e760d623b6c7370ed91dc639b87708a431bdc29045878e72161a2c4c7390b11162e39c858a8b0b1ce42c2443180da10c20b0c06902c101fe033807e810b019c04240a9812202a2053c091014d02b604880ac8c4f1bd4313462f8dea18ba315c6f50c5518b637a862c8a4f1bdc29345238dee148a28fc6f70a3d149637b85248103019c04047298de61ca21afc73b06bd0d6e39d835a86af1cec1ab4cf9812644da0cfc093033d0676049819c8347024c0d1458d8e72163203ec46b00f90eee04a83ba99ef035c95a4cf582f64d72679c7090e4d33c6027915e99df035c6834ce781ae34025dcc0d719f92dee06b8cf89093035c67947eb81ae33c23d3c0d719dd11ce06b8ce6882b035c67b414781ae3432086c067096a038415d90b7097a42ba061c147018642ac817905516f6436c82a902f037a431404581a71f6204340bd90e4821b043c034816103b2441492281ed052e018c12187eb11ba1e9c23991008187051c086841501861e5667a902481870a6406190111e3e4074800808904b607b468740c38f6a2644045829900d20cf40f680c3109233b412487ed0fd6232c46e879510061fec5dc80ef1a5634b4698c25b058134b679681771ec534ae0318071006e04da5dccf8f1dfe096c5dc47fb9d6206a47434415828e105481290d72096069c7d2817b034e20c47d24415821a051c20a901d1d76071c82481a71f3e1fec692c17b217d348e2f6845725f11fee087806902c21fec403c17721991fee0ec90cf01de1fec0f285eb21951fee07782990fa622ec40382c48f9f23043fd4415821a051c20a87cf10923aac80087e11f0234860bd9026909307b4046829900d20cf406182490fd62374401884902f647b47604849853221223e7d0112086069c7ce817b213d10563e784151d5640043f08f811063043c41847e181de0a640b8875b253d10560f68063011a0a64034833d04921fac46e87a71006030c690810f02c21054077877b85320b1220ac1d9038e0a6476f84731db5030e14c808d03da0cf412487eb11ba1e9c3f688cb0fc21e543bd81c700c604140d38eb101de00ec0619281003201d425a8631075a1054219843120b1348614c808d03da0cf412487eb11ba200c424d1ed1d251f3e046829900d23ae4808904301de071c19e81a71f3a043c0b080c903b242cc3e788dd0fd621223e7c05f0f4e1f3c41680c306ea16dc0f28d1d82ee42c268bc0ef253d2dfe1b28288821b051c5bf9025021a33d67a481a92095043608690d696ff051c5bf8cf5203a412468b8d1b83523d0a68bc10d217d33d614c808d03da339467a8f1f2002096c687c2430fd623744018bb899eb33d4684cf511a0706a48274cf599da01a40be816124da33a2676c10f19d333a40d481a71dfd33a679681ad1f1d2ee614c8bb899cb3394086902699cb03e4034810d091233868278bf1834e3eaa5dcc0f3057d2dfe808904310a2295e0d48f3e90a3427c086c04b00d204320a3c14710a242ac86d902f218a3fac82a8a5716f706a47ac4a57a05e04240e2808b0216012c07c806724a2295a085c0f90215295e0f6829700c64c2a428c851204a425c85c8fe1109f022c0e3833d0212018c15181ed05fe213a428c7b1130a21444f2d01d13233d0c0d4904890a321447e48f0d03523f3a428c1ed011a0a644288f1f01d220fa428c2ff039607b4046806305320cf44284985a0221ed679f81a920851ec603380f900961f743da901d1fba494407c829912ce1ec446d8801209203cc99392548f6b26143da8fc89317012c07c806724a11ed617f81cb03da012c07c82992002262c46587b5204d262e04680f90fda042c12147b580c6019c3da85bf243e3e024c2c1ed011a0a6419e82490fda232c3da804b01f2019c928804b01f2019c4b38fe51f9e069c90f8f7092cf071c03182ff26811f763ee9010922f018491147dd809603e403392511fb2042403081c721260cf407c8299244621220a3c7dd2156436c8178ec91fd604240e2814720a9090608481c50f22236c3d892dc828f05ac07780632202051c88187b108ae236c12047e5806600c410c91a3027d1e9623984bb0bd61e9446d885d09c51f0604587c08fbb1f743f2909721263ae48088fd9067a071c0849043034e3e749b18053011a0a64124824503ce07ac12b821120d921260468091049209140f58257244241b2421c843038e017c14c93410f6a232c41792ea908705bc85847e585461f9417f8fc91fc23a847ee808b01de0cf40f692f69063014c09b47e58fca3aac8128fc90396484480047dd908620c43ee909721263ae48088f3f0532023419e80ef04b609143f588dd10060a6416147dd85fe1f747e44831908620c4421808b038e1f9484b90931d723f6479f8299067a017c084825b109209123f2c1c70116018c15187e521723f8419e81ed10a30424427c249109349843f647e58546018c04587e5067a07b412487ed11961f8490247e58546071c7ee8ebb01de1f92421d0ab21b640bc8628ec91eb20a5c04581ed01de20fe12d8833a4de090a418d011204a3c7c80e80630546022412d92948f83065c3e082488fcb486c0b790cc8f834cc43e047dd81160a8c17f8fe11d423f7478680ef067a) (ReplayFast.packedGroup 6 0x4340c681631b563e3c6b9825704b22f9c81f4db190120b126d6c0ef03da357614a80a704ae35726d5c17520bd063641980c3031a413c077905f19ea3f3c82e8109038a115c142c82d00ed0a0e02a8be70152050414282831b5316bc3ab418d9066366c81f805501de04340f68063052a02340618f8f1a2e1e4492087e90442090c12482f904ae0cec0c680a7109a032c064839920ba12f425d90630ed641826d3d1710431368e95b80749b43134c6cfc3bd086136766c982429b3703bc14a825914ad36663c2880c9b2b0ebc20d4833906603dc82e4d9384ae029a6c3c7110ed920ce08681ed011a361c796825b106536460eb8d8f821e05826c6c1c51b1704249594d8985760a2e26980e0850f0a2c3a982869b0f04340f68eb1021635c26c2c1ed1b030a5412c8d5c9af74b044304d7790ba137a6bad179256535ce0f68d71852a35726b7d1750c3d35b6334921d1a6935ae4638213005e04fc8d180ae9ad321f42b54d65a4ae34d2086d0430186043475c909f034e3e7467a8d651fb1359e92b88dc9acb05ac079824100ee42bc22c90b497cf014c0a08137015e00bc8d18218857f1e6440482be94af07ac01e824317ce01c2086d0430186295c821809101f234cc84f816301e606f414a808d02fa3f640308109021a48926b0c9170485043608681db216612ec8574d5f811a09640f588329abb49bc1214d5787860f043784d3180e2486469a4d258e2217343b64ce580e220b63c8832da4ae4aca122c8191019030e0618245065a409485c90db03da0a7c19e82f910592796026923e865b0cb44f28245052e0cb40f68ce52526200c69290011e3e039c6984d25848a030c17c81ed052e0cb467287ef26ce349469c8d5383524152692cd391eb133961218ce504b63c7a690c7e322f20532672c24904860cf412d8f58865b091406182f9065a436c81290b910a30a7c19e81ed04921fb496082208fc3043c0bd81368fbb05ac69a432d865a091406182f90fc2407475d904911b6069c7ee8f9f1a4a201c17c88db1fba0a5c428822103d21f72428c2f911b63f7407792130f3237243eec7dd20e1210e38c832e8fc3091414b832d01860be40f687e11d9240bc82a88db034e19a47f58fb10fbe4a4c121825920fe055c3ee482d9a720924949882c8fc307b414b82f90cd21f7c949824904860cf412c8eab2002402c3f088db1f023f2469087dd821e015409b47b1a4d20532196c32d209640940d38fa51a6605fc86b432d99ca091406182f90f623fac862902f0cd21f8c8bc898b1a690c9619286e30659091606182f9202242ac8499097067a0a7c3ee8f3f04b609143f793671a711f96084814c8fbb404485581c721260a7c19e909701860be404887dd1d72210c7ec806920860dcc0d3882d1f3a4a4c029810f049209140f381eb04ae00d483687e5015d1f76855909710a21f723c3c06b0f0d1e9607b87a49aa313249724d2380be348a419c29510651f9601187e49a9f018c6b847658e5e1d92278c4f123411e0e03287829a9706fc92745398a7214ea211c06308453516046933e9a8703c49994d3b89764b9a23ec08f08f923be264932c91d70a8c8ae48e9898249f2473c72f25312396397913c91c71cec8cc45bf837e16fa470c0fd241d23760df92dc91b706fc9084565897215920c9c0890325234e39a92ac91971cd497148c780b20842461c72f2391230622b8ed8917f1cec8ca40d781ae455203ac05f00e901c602f807080e7017c039407780be01da339c7310ce519d639886748ce31cc4338466f8e6219ba2b7c7330add15ae399856a8443018c11040a181120282123c08d048d090e0468242832f022c0cb441d80ca107220dc065083511e604784788833019420c442180ca108220fc065083d089603182248453018c114422380c6088a113c063044d0536030814c829301840a4414b80c2052a0a2c061028911de047847688f7023c23d4249811a09223b0c72f0ec10d0639a83408ae31ccc2b8456d8e6615b21a3c735068d0d1639a834486871cd41a147638e5e1d8a122c08d048922f6379916c891301a424448b191a6231a452c8d311492076469881c9137234c44d489591c6230a429c8e310a51fde47187f68f8b238c3e24879919621e2426c8db1a951dd646d8774906f236c4264829906e20a240bc837102d1ffe41b87fe8f9720dc3e54893912a224a442c895110921ce44a887290b3225442c47c9912a1f22455c8c11161229e46088a690af230442b484b9182212a44ec8c111391e164778784914723bc455483591de228a342c8350d0913d641a84f4917720d445f488f906a223a433c83510cd223644688bc9153223445447db911a1f6a445c8bb111521ee45d887a8fa722ec3e9483b91ba20ea3ecc8dd0fb11d0e4758742919323a43a148c391c21d0a45bc8e70e8521a647287428da32324368478591861b42342c8b70d0913d643484f480331e1400c47818f0200623bfc77f00311dd63ba80189a730cf40e3829f06e519a603186689a6b042403092469a6703e4025923e9a5b01ac98f4d0f8e6e477a686c0952351341e04a91a49a0302548d34275812a09d2242c097090902be04880ae8157024405546298dea18a267ec06b226108b6035822c890f025c243448b812e122a11ac06b046908c60358230845f01ac117423380d6))))) (q (q (q (ReplayFast.packedGroup 6 0xa7490d82ff20aa069c7d881a91eb21ed692c825704fa295c83f427f8322030c13f87b50ff535760d78f1e9a0703f46b347fb873e409a3dac7b501fa03ec3fd47b58f6a0e7c76047b58f6a340c04c8d6a8f6b1ed46ae848919d135760eb82ad053a07b403183cf209e06f46ae47b58f6a3d446b5cce91acf01346d947b5873e359c14e81ed0f6a095c12187ed24d2362c7f24d67837a07147e74d5d80ce023404892d301c2095c25a92ca84ff030c13f80fd01f61fec755427f8322030c13f902f1d5640044c28f1f1aba3f240d784891f0135764c28f1f200235740d78f809abb0bfc4c28f1f200207046ae900b0f5605fc8134d5d853a07b412f82430fda345e934814a930b400414e81ed25a6095c12187ed24d226147e483cf204d261603182ff0b7e3e044c2902684ff0644419827e99ff1644434483381320a740f681a919d23ac482a833d04921fb4934896709123f3a1e7c06702fa238213fc0c303220a740f6808d00c609fc56583cf1d923a1c19e809104921fb4949926926aa259c25a8ea100d203840ec8edf09763b6a1e7c29d03da0f3c4198f58879f2b2c14e81ed011a018c969825704864a4c9aa83cf20aa069c7d890e5130b019c67f43cf80ce024425a80e103da0a74969825704861fb4960926912ce0f3c0ec8985091212ec7de81a720c10f3e0338fcf034e3dc433483cf19ff05fc4704775838e07147f5427f83220a740f680c30eea3b247438eb1067a1ed40d3824904fe3a4c3f6835b24d228c44b38ea102f63b023bac2af053a07b40318cff0eea3d8267fc2cb25a52b2e0e381bd20a92616880905d12ce069c7f884891f7120ce674833d0912092478687ed0fb349a44b347b5a5a6029c758805310651dd60468f591ece0cf40e384bd12710a06301861e832306444c242478abe065a0c8c0c302163ae48089093208603b407d805f0116069c9928f9d20da014c0f5803d014e02a403882570f221e4c3f487d9048e082c0ca81910eea0a0413f8df91bee1d5c2d785a9094e2b2c1ea90ac821740443da80c32022410c085909e97cf0dfc07048db83b6063241fc4f7103d1e962f684de8f2b0ebc20c410b80ce23840bf81a71f39030e061810b21ad1dfe02e84088eef18c4218410b8186042c85f475b8446005c20d4241852e18dc34e418d857645a2086d21d044d042e0619027021606a40c6410b8186409c0618f51031a030c0858ec1021a06c60bb90f4821b06f407990f31a4643d2085c0f9107d030e08587950216030c08681b10482407478f81ed04b61dda120c75b0352069c77f8cf501e63c340b58f65048201dc22c8f608eb71d6c0d4877f1e1a33d477f81731ec51dfe0d4816d1ec51d6e0d48e8719d205fc50e41b1a0020634824410da0220434849410b8186042c0d890251d7a412c3bf875b21bd1dfe0b8816b1f4a33d47f0475b81da06f43ad8fe119ea36d23adc109065a1e4403b845921c11a7e8bc877e8363042c06181b11d7603bc34f8f9f2092432c67a8fdd02d640740e28d2321991a7e80e8283834e412212ed2ab11bd06c66ae80e31b8e07b408580c31b260a0c6cb8eab03623e040298cf51f9205ac6cd8d712016095c6b541b183da0a541b381711a2e1e4492087e90442090c124825d05be0d0c95581b111bd0a0e6ae8d9301c6371c0618283037a1a7c0b188db19ea1e943ad80e31a4644a23d2cff122460424892845b0f4a01da46dc163034e06f40718dd51a463eea3d2cd670f211a7e07181ed1ada33d434f816b1b023f546b9825717cd1a7e6b68d9b19fe367412b8cf500a606f407180c90196018c14a808d015e123c3d28be71faa422446d82f91b0a1d643b5869f2115367667f82571b362f9c8434d6d9baa35b40b881771f7535b66e6875b81c60a5422c875b00ed35766e381ed0216364c0798d6d1d5636747c080531ab935b66d68d9302c6371c1418d6d00a601546e94dd5834e3ee26d6cdc70216030c6c98dad1d5636747c08cf51f9205ac50e4d9d83da0a540b88d171b361e4480587e900aa36726d6cd931b8e030c1418dad003e014c02a92cd1ba605c40b58f709ba7366c0d38f969b831d4c35d4d93831a4002085cdc1009603e4085901d209248fc0bf8d92922f0a5c31b91890445042e02580f9052a371c0f68dd3200248fc0b1817f02fa3e040858fc90206090c0df89169ba701bc1414dcd834e3efa6e3c10d202137068128d3302fe412c6dac1a71f49364e0d38f9e907f063441f810c9adb364c67fc0f31ae520fe0f6804b1b261dde0798d708507063407981bd021a018c14a808d018620fc0298cf50506032c06480f91d423b6c084877702c635b476e85ed2456058c67a8ea1097612f467f8edf1dc2095c12c876b1d6a0e641b0919b04211dde02980f3037a018c14a808d0eee33d475084bb097a3b7c770876b1b0a35b40b68edc9b0b0e641b091851ac30bb409b4283818604340c6883f037a36d4141816319ea3a8408480531b2633fe0f682951ac10a0e086818d107e36d40798cff19ce36141418eb49b6b014c6d9c17f247d20fe6d9883f1b6a20ca6dcc5311d411a7e25e92ff111a1a7a6dac16303da0a54025817d1b3a06f43f69269034e362c7b84db381f220ca6b6c2f9062235b4750483f9a6620ce0d38e92831b04340f6883301de06347968295011a20fa0c6c83301de) (q (ReplayFast.packedGroup 6 0x20a41a24e3f89f2207a71ec4f90a3d38ee1e284309c731f2c0db4e37913622ba719c6870d7510463438756880f101c01184109c5f0b6440b82f09c5b1cbc715c873119138a642b84a09c4f16d42c885f09c4b169c27c85209c4719e468e4e2190da226430d86cb0a25387e27c85249c3b0ffc2924e1b8cfa385e46f88a30ce5385638c85409c271c641944e1187f2383e27b85229c1b22dc45586749c171bac314862700ba0f042044e098b56381e27b85209c0b228c3fa4e0387fe18b26fec361033937ee41291b125c137e638c8157065137de36782f29beb17146f9c5a50bf537ae1e8851e9bd31c640ab853a9bcf0fe48cf4de385ae0bca6efc60d0069376e3a986b29bb322046eac86f0a29374e37d87229b9b234428a86c10e45371e306860b006936e627c85849b6b13fc2c342cb85964a726d9c3630ead33862c98ce09b5b1aac0704dab826206da6cec7ff04d9366e45588b69b2f1c441c085d70ee1364e98d871e9b170b4435b4d8585b60d1a6c0c2b51ae307c41274d1d811e02346764d1ba6361c8a684c88111a21c8a676c6050ce93386275857097fb018c423928524264a2400782229597023c261884c94af007c10849918ea61d54254498b8b52162a4c2c05701510de619e837892cf1e749c083bf22c123a602c821691c30ecc22388518836213e5fe807490630184474917b0299201e37a82168ff700fc077845300e91fbe97f87ad06e51fb65fe80728fb3012c05447c1804a067a358c5d50b7713fc2c243cf83a2045c0ce43758afe33e2164c7110edd0a0e0bd816083c3072c17f8144832313fc2d285c50b09042e0c48160820b03ac02184990141030e0618191020a042c75d88072091042e80e904902c6019c4708d1a820b0644061810b020a078407680e51e5a413c800816305920a0c4188fce8507213c14142c99b563e3a141c39f20a90786082819102c6030c0f08eab2002019c07388e11e3d0786082819101860a0c0f08ec1020a038c1e7819083c3340c0f08eb085071fec52b41b18d621d5a082c191050604148008177206d0416141810b0322030c164810506ea33d40d8904e86eb0b243ec816b073e3f92164c105159616ec1ba81d90fde07b40318781059205dc89184bb224d0dd656583750f821fb2323c6410c8e1bc23f6c1ed053a0cf412487ed24d226147e745bb82c616ec087816105f221443f7d05502ee440a2ddc5bb0f8305dc0b58ff28b773f3c0b7905e86eb41540b58fea820b0a740f6806302090b2682e84bb20c10416164839f02090b267d58171209d04164c581631596264419e8781059209240ec87ef26ce0dd44b3810502e21f042dd906092cf259c7dc49919f6205c482a42c980d20cf43c08249096a1fbc9b38d3905f20584015801f19da03ec07082c9014d262e4c58fcf02e23dc24c5c16702d63e3a4c2c10905fe05324b3c4bb1f790a0e08580c305063ac47558ec11db6259c1cf8ec892cf06f40f680630f0212ec25c8edf1da6213c6dc493985fe34e2141c0c3050606421e7c16313c90a0e1e7816305050f3e49c90011f0205947e49027079e357249cc98b19d11fee0b1806711c233a23edc5cd0bed042e0c8810b1d72347482143c987920f1c3784781811a0a7c19e8938850703f44f2427f8fb61e020c8c27f03220a0c75d80ed20910a0e0c8828301851f661cf904e882f355c204419184fe064407880ed20b9064613f81910186105c75587d90ff640ba3ecc9851e3e03ac81a441784fe030c3ec8416906713dc28f47d9873e413c07a90f2882f030c0c8827f082e259c76080b501c620cc24487d892cf340c75880f51db5105e0c8827f016a030c0f68ce9082e0cf412487ed24d2259c4c88a57079e33823ecc1ed0fb207b47648ea1067a259c98282488fb33d44969825704861fb487287d91fc9295e74981a71d6126467e781a71ee1105e7d881a720a909fe061827f082e0e7c85f47758d521db220bc27f217e09fc0c88417203a264486282a3203a071c9458fdd2092069c7cf80530fc1105e13f80c31d760a0e85f901d1a060a0c7cf427f8322030c13f84170ff61dd452b4bf18976213252bc39f1a111fa640882f48eeb0a743ba879103da1fa41218257073e413c5f880fb24b11e4e03481d701c11dd66e4839f264a41ea20bc27f0322030c3ba902f0f26105c6b88a570f2135c678f803900e1105e13f8775018606443c9902f1e3e0a740f684172516090c7e4825f2016409c80081af1a563e0252bc29d03da49043f4866906d609223c9c0fb053a4c948058a571b92095c3c980ad014e20ec247805300ae3e048188d71207135ce1d087569ae300f430c845302620f9a6a9c7110b9a1dc23bac27f0322030c3ba80fb1aa62b2c14e81ed067a105c1244d6d88ae01cc6b5c79b10ce1392695c0590fc11ed60ec81608eeb2b2c3ba4417853a023403187ed25264adc960935500e201dc94884b5007e00e421984170c623d6c6cf8f5c8eeb030c0c8827f0eea1ed46958d539aa63d62695c29d03da0cf4676824919d21fb495b807100723d440bd8d2a8f6b0a746b59055034e1ed47d84d6b853a07b40468063067a09243f69293264a4adc96093551b9201c403b9291096a00fc21984170c6242046cf90848eeb1dd414e81ed1ad63fac19e82490fda4adc7e78dc903523f549928f0c9ad7) (ReplayFast.packedGroup 6 0x233c8e792f49e2f3c5c78dc23b12753c5e1cd80d1005a08b412b8097012202540498f151f8a403480e8f1f200e0994809839f1a32405c344901f05fe124c4b5439b8122025404983a11f1a0e6c7cb80910126097c12c8f1687370e6c0ca90251e36360a7c6c39b0742095c00e802d04223e340ca8d37204a3c6e19e8f1aa04b3f54808cf771251402e1048930a01308ec12e4fbd812e02442574f898c0a18727bdc23b1b053c9e04b80930b8e16226c1c0951ef6360c0d481ad1f11360e7bd8091012a3bcc0d38f269a6f024404a8f33035240f268cc09701261d5c36c8fbd0b1624a40488093032a346469b81af1b053ffe06880cf012e1cdc1cc80269b9b16642a288c910d221cc6e64ffb8cfa26f27f9c5471fe313ac28a4f77812e024c2d38f769fd706444b74903825204c44814fe58c0a08ec7f0c4710ce93f7628a8fd985e621d640b88749f2f3c5413290129f1b024404a80931e22401c12d90089eef13e42c54f1f803a00b41084245819e00ac0b08245128624fa12ec73504ba0d1a753c807051d25de345828c92af19f411d83470ce222ac4134943866e1caa1a2c8b7113a186a122c3451236033c0158977048a0d9c2c7875502c23ddc16d89571e3e250c1b689651d4e3dea78fc1951e3d250e39a89431f4a1d0c41483471d4f08ec79549579f3e255c0ca892892af24ec067802b0e220d9c3b885311aa605841d28ea702fa119c7bd823b12ae153c4a44f7b812202540498f151ff606bc7bd4f5b915619c21a2c34512ed3cae4bc836d140d3c7e4f38f1f1e55279e4f3836d12dd3c7e04b81910b4e3e5c1b689f30a8a2752470c4bf11c1366e30486f092ab007401682168f13366c33843458eaa1d440488095249509164bb858f0eaa246c39a802b019e05840a180d11f1a0e647cf824502f60eac1688955032a1e244bc89431f4a0d124aac73512de27844aa82df1e3d091606780d1123625dc7c68399048a3d6a7e7c19513c13d6e16d8f9f0b1e050c39a88950e86206c4148343032a3d6c4b7434584760d127cfc097012613fc2eb858c9f1f1cd444a4245923625dc3aa87510286024404a8f8f05be1bfc7cf828d048a0c1c098881b239e208c17883430682065413089550b4e25427cfc97701a2033c48d8f8d07323e3c0a1839f05be025c0488f5b1f9e1e3440d819519d2208c7b083410cce3e742d389e09f1f1d543a88091012a3e9492589429f1b00ac06781611e363dde3aa93149eb71bfc1834e8b8e6a3c7a4bbc0cf1f62246c0a180d112ee381c745896f05be3d6c1b383990fb63e7c3c6c6ff0f193d6e7d8896f1c0e3c6c1b689e71aa63e7c7538f2b8122025419e8f45035a3e8278dc0911e363d6c7c681ad1e553c6e04880931e353a2e2ff8e8a9e373c6c7ff4f5586ce3e3a745c9771c0e246c7458f97032a3a9a745c0cf0056381c0b08163028602440498fd902fa06547538f55139215240988eeb1d1609147bb803901ca01cc1b592b89eab065437f8e071eaa249a753c09101263a9c7c14f558a8a47647aa4fd9832a3f3e04880931ffa3c640d78f7c8f1b0c1c391878d11b11e2637f82df032a0d0c3c488249eab1644048809309d6151428a8ea7a00606bc7904977819e00ac7d8891b02c2050c068812302f63a9c1b383990fb63f3c7ea84f70a3e3d5439a824512e6165c0ca854f05b60d0c4b4882907ea0fe43a1896b0cfe25da7eac02b003a04fa7e7c123048a25ba753c02b019e05840bd81231f62246c39a8143003a3f54753896f05be0d944aa813f09ee147c122836d1f1e0bcc4f388171aa6275c2ce854f0e862694341868107ea0fe462e4ea79236065475381231f9d3a9e01580cf02c205e40bd891b02c63a9a7d2c67d12f13a9e0498f8f1f4a3a9c22d902c9fab00ac067931502c13f3e39a85971f930b6c8b94fbd8056007437b813e9f7716d42b64fb1812e024c7d5c4ff0b153e9604b8091012a024c7fe90271e324054753849701ce098c01c80732686064a122c6ff05be0bcc12283069f3f27142a289d69f3b27442a289ec9f2f25b42a289729f1f0254049902b21820cf4873478b8f1614527bfc36505a20eaa7b8c54509d637566ea88689ecf38ac2894f618b9a17f27aac091012640ac7aa81a920a13c6e7bf81af1e353d6e0d381a91df13cbe0d68f2e9eb30ac40fb822e9e930aac76f4f3f959e2aec1ec8aaa9e5b473c44a826705ed3c7e33e823b11be4aac1a04f0d83fa07fc3784ee1811a0a5497f4edf83de08ba76ec63b083d3b6e24393810b5236d276cc08f09822132769c2a3039e4a22764c16f02953b062f385c09d7b074c1a9819c9d731c043b1424d855209c40f8824c9d6b1c54307865091db23b44664eb1a28e1c82755c6050c3d3a8624984911df53a4e98d91328fdb1fb420c4e819e0605bc7744e7d89a61db273dc4b90882213e427841e9abf19ac6af4e7991262322738c09505660382736c2b70459399e08181091dd5398603092249cbf017401a4e5d83d6097c99c4e5b8c1e1c5c37842cf859e0d9434880a50519396626386350835395e06f80cd045e00840404e3b899638ea72ac1bf24ce052a729c3531a0139463388e4f86ce08dc1ab4e4d86f60b941ab4e4b86da44cc89d91c69c9316ac2ff4e478c061872722c5ab0a3d0506088819c8277050400f813a9c831bac31343458e86))) (q (ReplayFast.packedGroup 6 0x25c474ac8cf239e3ffa748ce9108ae116488f4e91a236116c88e46579d2a01b403386571d213a5674a844120fd3a560338e991d2944c6422928522f24a2400692b2a1eb181433c861ca18b43d486251278c1218a2891c6eb0dbe14f2862d0c500da019c8c58ee4a20b180c30d510385464a2a880c715210d43d686290f52202116c036911aa20301b488e50f5888a111c862912a9f6b473c17b46579f6e116c7da46538cae1b7c32950e58b5e381a86fc025003604fa86bd2570289104637a84109ee705ac7b94e1d89ee16bc70e50cd8df61d82862d0cd08b2115c86290d6a1b70bfc1518e54a1af01b488f50cda18a01b403390cd0bda3aba866d0c500ce01b476b50c5888210fc21e80671dcd42fe06c8029215d42e61d98476a16f071491347c181aa1f0285ac711210d42ce46790b1a39e0bc281ad0350e49188610486810c4142be34484869d3301b40338e99087e3a42428c017000e2142856c6870c4d1d962c88764a1571e4491b8418a12f04b428c509380da01a429e4d999b320bc2845d00b05e14226385908780da01a427b853ca10b3b140b68e9c9a43348411450818206398283fc4471f8141ee1b083a6a0db21d49705063802e1082830c6090ca93a9e3a78ea6a0bf1e5c422844120bb10640048072a0b30a5c6a747838f06088a82ac255049e0b94827c36306b1412e1d784370831411e0f49043854a088a6d1cda310c140fe02580f900fd40f62698430a0730adc9c25037819a032c3b586aea0530efc24250278e261dba2bfc57f23c540868ed822ca02b159c0cb5009839e0a9c99447e5838a1f927fdc501079a1bc27f5c021026d3f9602d846708153f760e5814c8d6316a424086b09fb703e40404fd584861fcc45d869c9f9f1bc47e3c4cf079a121a7e2c8b7115619ba7dec8ab110539361b08e4c9f4b11ac3374a4d825204c45264f9d919e226430d4f978e760d843ab470f8d461c3c3b64f8b8dfa1c7a7aac4f71e831c643784f2d809a020a795c6050c353c9e38c853a9e171b043618fdc9a6f1c4c1c387709a1f1bec38f4a078c12189a44fc859113d27de341809f116e215c25149e78e3214da4eac5910b6a15aa4e2c3ed07fa00d2246c01f091926f602b80ae9317424484f866b215125e6304896f885619524b5c977013525a643491b105e1026e04d891a91fb1a8c35948f98a9e167468d469fa1863d5c12d90d888db1c14303878e87370d9c1b4c70f1a1d04be1b3876e813704bc04d893e84bb19ec7f242398c061e3a097c39b0e55049e73c85f081370e6c12280971222026c12e897306d23fac4b685a11f4a23e439a8091010e025404981950e86237c3e5887d19c20dac4b5809f08da3c5478581b7036a08e409781270d3e16fa1b5c5ad1f790da67bb896f032a025404988fd20290976122839b1222026c12e8f7706d2275c2d5836b0d063ef47fd436b9eee16ac1b58fbd202d0dae39a8743102e4b8409181831f890da60688091012a00b40498597032a0b7c39a90151e323f1c131874310520d0c17f822d201d0976488809b07360da41b58969139209742d18fbd1361097611d867d05be3a2c12e836d032a275479389c492d308ec33e82df012202542d0825d1e8206a4823436b813627b44e8891107360da404b8091012616847de89bd0d06027c78c8fcf1e4e16245038f2b06d50da61cd8911013625a42d285ad12f20b7c11d867d0b1e1cd4745874304ba0d9c3ff83691f2d25e6488809b073625a42d685a5137a3f3c81349698b1e25a42d489d7032a27b416f867d201125a61cd89b5013e024404a80931e8234dc78c45f38d063fea04dc9110e6a0e6c122809501261674796809b1f4a25b43a18f770f9625bc0ca84f70be6408447ec23b12f117ce2ce85530a9e23f44b4881f12d6027c0db81230305026e79689110736091404d436b8b66239a04dc59d0e6a026c340874310520b7c37f85e506d63ddc2f98fcf06863d542a78f8a8be71cd434088df11460b7c11d86051d1609743388367032a1a4c16489e686d71cd434087430ffe237c04b809313a208ec3028e8b04ba1e141b3819509d227144c5858b13620da6336809f057a09aa04dc6ff0b3a179439a80970122021c04a809313ee232444a8893119e454c391854f1f160b7c2ce823b1d1640547ed8f41217e0dac1b4809b0352489c25b84c10be53e2e04880931f3a26ac7bb84f71f9e207c7ea8f1893ef025c04886770d0619f47fd89f713a216bc1ff84b09e5b24441cd859d0a8a3e2c43985090e6a0244015801d026204fc28a86c10e463bdc79688ce9f171cd446b88c922663e927becf8b1efa06a477b5027812e02440498f19204e124c8145035919e473c970439b873625dc4884fbd8d123ef2818c2f3205f205c46c8722a04b19ec4b0501da3620bca80bc5a30b2e26ca809c091003a02540168217051d403630e900b913a204a4bbc365012202541688976a00f0b6409482f29fff0b64179439b8736246a11ec71504793f5604f89bc9f8b240c7bb812912093c6e7c381a91ddd0e6e048809501260e6c78d8d831faa3ddc2d789291246065404f8f149e2f0db44724e399c721d0a69bc23b0b1e1cd44bc8fcf0dfe169c2d285a91f3a26f43418d1a9a33204497a439b848a095c7ff801d005a08441cd8f171e363464343900b1a6d3e5e0ca89b29f1b) (q (ReplayFast.packedGroup 6 0x1cc433c901ea04b095415a86b69bef37dc28a501f8c0a383271cc1311c71406e39786fb1a3539be98d87249cc7398c6ddcdbb0bd639ba70bc7311c2d27de2d189f69c971c0c725410b83b2042a3c0c1c70f01348e0788d22a0331a1c905501581e2475276dc4cf1db53e7632d8f9c9d4f1d2c7534ff381e2417a7edc4ff1bd13d5607b82c49da7018c7694ec189763b0273dc0f11cf520c60e6883086f30a7c1bc4f2f8cf23cba0c6c0910319010602091529e6b164c7f94f3383924052791c6f71ea93b762638edc9e3b1a2435d4d45853e351269dc0f51a751dee079877a91df073c4774f13896e465275dc1d5069109ce07d82729d5719e47554da383ae40e22dfc0610b7d064e0728192917f0d8445f457f83aa15fa13ac2b304e9256634190249297012c7ed437583aa0dd2058c0b10b46252a057c68b0d1202bc06680ac815f1a2c3448487004602ba3fac7f91b3a02aa058c0b10fea0224047868b0d0e3c4c1098f348feb1fd40588089011a1a2c343821312b23cca6cec0210046254e12787fd81be121a3fac68b1a0e1ff44a5848f12a6037c15a8487078a1fd24a9cd071296123c1278033090e133c26587f58e6219dc047808d0ca6254c49a40b18fea3c746ce80f901961a2c4a5848f0162000c047808d137a02bc010824f219e431c75d90cb209211346d18d3a9e3b252c2478d9d019a121c011868b015d36764a5848f0d1602b268ec5870dde46123fec94b0ea219dc0478089011a489c34389f5041209b43fe885909420f441ee8833139d253e045808d1b0922ce3a885f68ff3032c066824f0066121a3fac94b0ea219dc045808f011202342d988b3244e1a1c4fa820904da1fe43fa87fd236221f442c856f0942277c1e883dd139e13e491048b38b6619dc044808d0e62253c68e8f1d04061d0c6ce88b29e3b023404790711e271a1c34589589a3b253c3458d1d0196093c01081f10d0e023c0448f1312b23cd2789c94b091e02ba68ec68b129e1a1c68e82130112023c79a868712b13a9626a82b501c134764a5848f015925664978209121d253e4a5868b0e62123c3a986770162004400180bb0116023c044808d099a121c3ce803300460efc1e683c50b02253c78a9019203602ac07c901f1d4a10d403a8791246e106c4a9c6071c19253e04580891a0e094c12780cb05660ad405583591e463c7478986e30c76196449a48b392961d4433b808b011e0224345868712b234744598859110a12842b783d107ba254c71e894ea44f1a2c4af52258dc60d5a911c20904d94886292921f82460bda702c8d10e4126ee0f7822c92971a1c4a58689136d252e344868b0cee0224046894b041226ec1368e051a39486e1728326a42b0e1c8135211855608ca907c02f003e085a905c7510d12381c203520983de08c2902c0110831214646b8f8a844b2144112520382d6440a8fbd21900e547d602792bea3e70ebc20e478390a21e0a8f6c4d503b61dac2f151e58e2213fc2eb8536a3c3175c6da500380b204fa797c3dd1d55270e4e18f2f2005477e2d585209493165c524518b8e2e1824327497192e2462a460c9711dca23047734e918262306a4b8c9711d2147661ee83db155115fe08f857e831b019c07c818ca3ab115c2f684e4a39348740a551c783d20a8c11047d981f21f628d4c04d021e05e409c51a796ba0f745a251a589f2161a8d0c1d50281467e2cb91d4a3371bc46ab91998c2200d28cac3b1092211da683c1f71a0d0f8e024844b0c320f8a8c4c023026d0a0e087830d0505461e38a864ea2fb0aac117427384e620ee02b80a68087112424c804301d612e41d7904b10824a1441d886107c2151c26f516da50a106286fc67f0c353e7637e86031f3a1c82843c2d90f1d410e33f9148a05f18ec8214f698b2613ac2894f21873e1aea757c76122761c8a754c1e920b13a7e0918e089cf339e42fa43498b02067a13ac34904e93a16108862c99f716a40cf4bb9835e3da200dd0870035270e0d781a71e4125fe0df890782064aca00dd0df00351f062d484ae8caf03b40f2401b8cae01b40338ed70036150c033806d00d23a7c0b4812301aa00940c08eaf120e3aa4817853e8037019c036812301aa00948b6801b033e3aa200dc06700da048c8b687c11d0a33ec5dc80c7003602a4053917d0d2243944e181951b6625fa8bec06d00ce129c76a84491d953abe033806d034e3aba3e0c06700da1f040d68ea8a2db01b40348e250a7e171445e89c70a9e274a8b4c6eb0a49457633e8d1aa2ab16bc293515384ca02828a5c7af10ce138a8a3c81705ed44f63909101a3a20bca85ac84d1cc21e440028070a10f01b403389712316421c21e8ee492e311144b8508780da019c8c58ee692e31104223912a8caf10cc32b8971216a4404220843b088a44f48439112a27b17fc4b8513783da353a880d0b521bf01b474850c5853a4a4285ac9710cae10cc0368067218a3b5c76a8449216a3b2a862c067086643147718435216a3b3a862c067086610f421b90b51d9923b6476930ca16b17fc843c029003614742d68408a0ff13dc722502f8b8a067a393c7070e4d3fc60b681bf03c93a669518ffe99cf01f467349ef8b263fc24f4d02f25c125c674c90c5117a27bc88089e90cbe25c274cd0df0cad27c636182f292e3431445e89ef216a421c4f88719261a) (ReplayFast.packedGroup 6 0x19ec4648869203e216444d84a104be3cba6f1d24f1c5a493c2bb8de325e611ac9a2534784120f7498084a105ea215c36488b6a68b385c0988b3d2686027c9a2872f0e86232471c881710b2062c7ff84a107ba2f1c17291850eaa36d29a2c13119b208241ee930105ed4d0e70b8c7118fa082499fc72f228f451c3a14b3d9c2e04c459e8b6916ea0f74397930111923ffc4398b0f0a2e13a44f34de3a49e38b46f14b6f96ee254c5b74c798e622cfc63f8c790cfa469e45b88ab12a5378e2bb924f1bc545de39d8b6b10b70d848e148558262128442a885b10de1f2c28b8dab09d2062c2c34de39d0a04c43988743102e45dc8d387550af6378c8c251a7a34e1cc47428131267e027c71c818b06c2347299fc7311d0a22dc4558743102e11ac97c895325764cee6398cf318dd4be63988e850e86205c97c51a78e623a1445b88ab08d622d45b68b6b12a633cc5b351778e623a1446488590e86205c3e5813108d63ffc8bb87550b4a15ec1ad918506ce0b948d392bb17962e645dd88e7013e127c2f581b8a2ef3a148bb8731244e027c984d3091c71489e3a188170bee489a98ad331198d4be663a92bb84120bda913c13126620bdc1048c64a34f22d458551778bee3a148bb9331166d45de39888c910e61d0c40b813126620bcc8d393149d0b19e49a14e2f916a2db2716cdf3253e121a6f9c03300463a126aac6f51f2d254e30386950cdd22d692e8fc48aef493c235823712a645dc2bb8d550e82168c9938b3318a233b410488b50ffe1fbc1344d558b4215da6a6c6f31f2d15de2bb924f12a645dc11b8d551a0e08dc979846b1a9935565a58ca718aa326470b820926753536398901f18a22d1c93b8e1b192e1a4c32947f59c5e1d0a3f7c2bd0d7515de927895322ee367411b813f0fde1fd41b092f30e764cfc8e185772559352659e8c7d173a082466fc72f05b21fa23fac23708d61cc4098901f2686489a3f7d2f308d637cc70b81310fea341c979846b25761fbc2d2857b19be0f749808fff1a822efc5e88e2d249135061b082e506f60d6266fc71b25f24a323f7c33b1f2e1b6466f8d4d1a82355468885870e860194262808903160d4c3e58817036635247ff81c301ce0a8c3f752bb9c2e2da466c8c710e5e027c3a188c91e0a34443e588591f2e06e424f85a50bd6330a70bce170d0219fc59e4e1796d21a0c6384df3826208dc398901f268623247068e1710e61b2c30386930a2a15146f992baa68719f433d8b38a68336fc127533f96e6337463d8cd704121a0c99dc72f013e4cd68a2826c92a700bc0188952a667027c4648859094145de6ce917700663a161e683bf1d0945de24392a722ed4cc62a292f6a65b1684995c59d0b46313a994c05501514c9e2d18c54a64715149464f8b8cb63e2a98fc51507a21b3c17a82030c5d4c6637d85450e62346a98bc8c926020bcc43993158d9e145a987c67b0cf231ca985c6951f8947468e8871e9f2b04c478592da9f0b3e147ca81a91e114a3e37d928ea613062c6da53078a0e066c2c352558e760e0492a87710af622fe37188bea60b196c3905301902a205c43987430d8e145a97ec3910e261dc297ccc7b0a8a31a297bc131251949de33d92769c5738ac28c528d9e164a3272dc73b05ca396a979c3c50996121a978c46100a2119a975c4cf0d5d48969128770a5d31cc4302867925cf45d430e50b385b242ca7e2c7310c0a19e47e252e58c124b8e38a86f09b671cec6d952c78e6e4b1a94ec0cb019a4a7296fd2e105e60b645c052dd8cbe2bba96dd2750e454b568e887249cf3078c73c52cba59230bc2aa8a58a593153c2a98a38a58f1c4437852c586ca470a385c70b1286463c8e685370a7e1404281938101ba058206cc367060900a601480d8a57b140401a52bb99821c5429b86eb230d33b633c8ceca56b055c29f52b183163382957c6ff0e41036606c9380a5030f349c048c58e62181c37e88c525014ab638585369f931cd47e452a9879a0efc31352a783fe07c431452a1a7024a7e26786b2a53b095401993809a131bec2a28d0913a948be91788f2a537140c01a52998a8a152461951c59ffe47143b1529787ee281a94ac3292523074408b819ea51f151468d528d8e4637de46791cf10da37da943c72f24154a064678720a4ff337465e872f24f537664ea84eb0a8a3762702ce05115d27c644a8869119e46c44f88720a4fb38ac28b527ba29e275293cc22d0ca53fee384864e8a830f2c01886f30e761c2c2a08ffb05ca058293bc6071c1949d67da88ce93ab13ac4ea52718e221dd2937c03505da49ae28186f092e31c1c3ba48c192e22302933c6530c9e0c8437585409c2b140c0ae8e14a4c3140c090525f8b6a23b292ec6930d65496e07b836ea4ab1dc4928c6d30ead493e16886baa497133c35b52498a8a14628e1c6f30ead224644887249b0b36148e192f4a48f07c43165245902e0bca74ace952265490e66e8ccf17a21514880c2d902624404899523b8806083c316523587ee1192917c8d12619489e3a18e0d102e1b341795221916222ba905c895119e4c328eac65f198139560308e549c1b1cc470651958e5e454e44a88cf1a1d433e2a185451879432e467871ea0e3146443a82f6a0bf032c0648255005e0672824c7070ee140e6088813e9b7f0aa435d4dbb9b76179c2f68dbea03f)))) (q (q (ReplayFast.packedGroup 6 0x215610492e88aef2d4c6ec8b5c8a33168498a41b5813a06d224fcd9b25d509b66f992a0836b4a7c3ce40d98dc61bb432740af8b5a17da04ec46b0aee19dc3a587510d161a1c34492f3013a02bc38792fd0a3203645a58c99193e2ea465282090e0a4bba06cc0d918ae4d9464d40d98e621c3c9b180d90b463f14349876d0df24d745a49361160d03665998c53172a1c144ad40af813a15dc3448687015e1a2c3a987510cee11ac06c8ca718aa4c9c3978b4b013e326410488b711921f3c42b87c904da127c11b8d1d031606d42fd8c910bd6084c79c43378f9e22ac137934f0cdd036642a87310aee1a2c344809d0d0e19dc235833701b2082459c82090d121a2c33b8c571bbe2e5416c885b11664caa42dc73112d10366398868925e61a1c34587530cee11ac5a78b33169a168c44a901f1f8a216c40d82370d263fec32989d30dda0874583835705b21c0c06c43378e6232746288c9b0b4621a446f91b11146254c64b87090e52377c19b8ba5149a3ffa42ac09d0aee1cc43a886890d0e1a2c33b846b10aa22a41048b051673168c04f88b71f8a1f3c9a84b05a5e611ac62c86fb12b52966457889b1c8d256e9ae85f7265522a63458a7090ab4bcc2358c9d18a22d1c37d85a326b902762bb868925e6479404e46998d1242fc3458753012e1dcc91284cf0d561fe407045198e761c1c82489710eda121c7e383cb0b0e0d44378420785b22e7a04ec5770d124bcc235809d0d121a1c34587510cee1684103813104d60824277933f18f913be09885a1268d09ae2d08b3c840f16846388cd916d2027c397930881633f6428c409d840e02742bb868b0d1202bc05887530ea219dc13544ed9152211a135c09f0262167c398930708d622dc4648e390f9e215c3e4818b093e06e42c38d1d037a03d41e582371a0e3674243927704d609b409f84b51d523bc2103c09d0aee1a2434387510cee081c276820902621684398914689db1684398846b116e22ac4a992272675081e34486870d1604c42d092f8813b081c04e85770cee04c41ee859f0e624c5a04ec5770d161a2404e90bf0ea21d2c33b81310b421cc498388692362160c7ff8b04840f15dc3458689013a1cc43a886870cee2ce41038cf316d5081e098859f10d246c452c9304813b02c42358bc91a9a0f742cf868b0ea219dc19d846b0262215404e8e5b07ba167c3988fc5116e407c46486990d2a2274439895b1e5e145c1038e5d09da13bc9904e5b8d1629fa6efc2e51c9a0dec38683331a0e0c9a6a6c6890d162cec5a086950b423f125e4c7310d121a1c345867716722db45b3859f234d29462cf87312689160e38b873b012e350472685831b3a3c3472d803493a71a24979868b0ca6341c726481184060f448384577a4aa15dc2d48d55102123e633e88f8938f18bc31484031bbd20462bb85a90bf615dc2d48d4d1021216e5a3930b1691204692785770b52204456b8481012e216c2ce89c726e1216e2d48481012e11ac538885b14a2274c6524a518e5e16a42358bc91932324434082091f2e154c3a186d914a237a440b934917512f26397867d0e8622dc3ff889d1791216e56985a90902025c235885b13a7326c4e9901f1f8a0d8411b869326d9216e397885a979319f456782091f8a3aac34983d117921ae26e8d00b05ed366e9a986ba9a7f4d7c35d48118aee16a46aa881099bf13fc4f34bcf8e32366a5e4c4b3057a02641374a5da16644ca4fcc723119e22648e78eab0a220bda42dc6fb22b920462bb924f13f204c42d085a9102229745e4885b04121a046a68cdd19be2f3a52ec1310b4216a45e4885b04121a0452e933f19b9216e39d885b16e52f2639d885b19ad297610982f7102e1d0c6e88d3f066a04ea408c5a9179229742fb85a126621c6c0989243177e2d843978fff0d0220428d7cd07243545de09d8d3c94bb04c42d085a926624a342a685f71fb629725e4c1310b4216a494685450bee330a4fcd24f0aee16842359373116a27e439881310b4216a423591770cfa21a445b91b111563ffc5e48bcb12a633cc5e249f98b4211ac9b585a909021cec04b83611a820dec8e1819913f246ba9b9d24f0aee16842359375116a16a42fb9372a6eb1cc409885a126ea19e443491b111a221bc9bbc2f705e61b3c36185170c321c829bac5770b5229662fb8a58a6e71cc409885a1251a15145dd8b5d1ffe19f44084a5982621684998928d0a9a3f6c52c53719f2e1b642c38199235a3c729b7c5490cc246529b6cd1d033246b435b536ba03e08dc7264577a4aa15da9b2c5a30e623f14434869323621db43838bab26962d32976c2090e0a4bb29b1ce850e6231445a38c97174a168c04f8705119221649b184a0a6c31c1432d931c913f128444f861ea68f027c9a353059ffe2c2a92ac36124a938b637e93048aef15dc6f1c5a10fdf168c55d4577a49e38b49278de30aee2d2c62a809f194e326410486830e5e1d0c3ff87ef04dd15de9278e2d1bc615dc927846b25e64d94742873126c222dc4558953116a0d8439d8c9b192e470c384857b0e523c841ad53659d0a4d8437d8a7126bb1cc446488590e861ffc55d809f09424d749b1c3d1112a233c68d8721089e118460d53618e623a143a187ff18b22d3c64e809f26bb08247e2935184de4d3e349934d857a1ae29a5c20926930b64178534587ba) (q (ReplayFast.packedGroup 6 0xb9479148b38b462aea2fbc8b31f2d081e2fb80290b4e1bdc7cb868b14fa00a42fb85a7260e1bdc7cb86770d161a2427c858703321a6452c8953217e11ac10483370c0a169c27c87310dee11ac4348c7912e2160c1034971a362226c17a89710c3d29664a984f90b4e1bdc7cb86890d0e1a2c33b873108d62dac639809f0a3e22dc1e88e2892a71bdc2d38f970d1222cc45a45f78bee00a452c86f70b4e3e5c3448687217e1a2c33b84f90b0e062c983873108d622dc3a188570f9609b44a98583161a2a1419b8a68961b2c2c5a48b9892a71cc437b8f970cee09b445b88ab12a61d0c3e5885710d246c434486870d162d9c80f82371c9a2cec19b8b0c84db21a48d8826d1ffd2cee5cd934b16752d9e6378b4916cd296627c85a70b0e066437b8f970d321a24343868b0cee062c398846b14b211ac5648a7f066f1cc445b8605013e082419b4a5998ea2aec5b645f7805213e42d3858703321bdc7cb86990d121a1c85f868b0cee4c1c2fb8a58972f048c7ff45f78b4e17da52cc59d0b462964636469987021a6252cc4ef0b3a168c59b82090dee11ac52c8c670b062e5c16c82f1102622745e44a598cb629644a94c8b9a3621a4361901c98ff1a1c5034c578c1a08343144c539ba23aaa55dc8c9013e1f2442c8aba9793169c27c851f07a23aac5d0c20914e92d2604f8abb894206dc4b8c3d10246149245ac5a30b3a31aa277c59d0b463192136c1230a4102762d384f900ba01642924029813a2d2404e848b09de00a40dac6871be500a60da802918aa13bc5a58683013a321c2ca848b079a0f2c3998c99041209b465288b50fea2ea2136c029036a13bc5a58c550d0602742458c870b2a0efc399918f04d913be04e879d099e2da2136c86911a238b464f870f194e4c342308661183d00a64b8826d0d120274014918f012e13bc5d086b31b36133c9c08033079a2aea5d0c6890d66133c357938100622e824b8c57704db09b40da809d231e1e742458031099e0f347fd80df16d20d846288bc912e2037404b846b15ae31fc6298c5706ce067c8da4c7f95a21cc48d34c53990a16546294c578d2a254c9068eb898a31a1c3594bc98cf619e462848b58de61cec172870d0de109b604e88b50d0e2c142bb826c975b31fc12748a98cfa22a2582c687160922d645a809d169315dc2778029231e025c52884cf270200cc01883cd16922e861b080db06fa0ad40cf835a96931a243578abb849e393435d82d51a5a2aec371865495770d84070824f06fe0d5a528c6890d6522d627781b5013a463c235879d0916037c267803300460f341df8b69049e393445a8c891952326c62b85951f8a1a5493c8ca0916b17f42678e4d019a2da4055821916920b642678e4d01be11ac45a8b691d0a1cc45e48a511576165443491b105e22d3e1048ace96932e945d68b9517422e8c58382090b6a423484184991e7129465a38b4f14a22d225e4cc831916294464248a98b6a22a25b4c68b1b152d6e2cb859d19012c16954848a94a31bec33c865b1c0a254a4eac5ef1a1d25a6172835e91eb19e47588f2a916b1c5442d48a992a6483459e41b589de06d2385c681112913be04e838109de1dcc2bb84cf0f3913be1b083810ee6489426786ab09de4e022bbc689249d15068ba8f2a836b06d43a885fb013a06d42bb868909161e748c780dd0a8115de04e81b50d1209ac24583bf0d0e1a2c33b918f08d615dc5ad8b6917923334661936f08c230ca2bbc46b013a463c0da86770ea61a2c34386890f3a122c1df803301be093c385873104d615dc72688b511ea2c1445489d5268a31aa47acc6114a22d6245ac6050e6209ac37d88b509d623d44b493450f1e0b645cb49698c0a1cc48438b08916b09ac98c8c5b14a22d4242dc22d0cb115de42d826b116a34242bb470b88d625a438545419286150263fc60d248d2da63978b6916ae32d465e8caf0d024a3a4adc81712b52d6e70b8b69197e336466e8ccf18fa1ccc275854516b52f26684927e96d3164c2cc8cae96b70f747b34b3d8d2a1c043b04b3989d63d9a582c6790e62453a42dccb70b26216a47ac4eb0c0a1bec39889d50b6a22044418885116222ac47a82d719da393c8e9495b8d860bc245ac26b1d0a22d45ac885b14a2318245ad01b08c215242a28c248e17336c5bb8a5118fd15de80d84610a9230ba135c5930b3e166462d41b5813a493c136924f036a0274385826a89df00cc127426b826216848c7846b0aee1cbc45a80af0f3a122c70b826b01be00cc434824f23624d0c7268fff09de2f1a45ac8b5160a2dcc666868124fd22d645a8cd68aef04c42d08cbf19b215dc5ba8cdd0e6613ac057868112b6333a582c72f160a2d5c6ec8b60960b08243409146916b32d46ec8cc28aef168465f8cd918fa1ccc27581310cfe0f7493e41b5813a06d492780af0aee09b458285a108d622d445e885a960b1cc42d0846b160a19f446f88a30d661a4c7e2866f19b6181c6798cd4960b11ac7174577815e09b409887310b4211ac4b485770cfa21a446f91b110de228c7ff92bb0d661a4c70d866f046e1b2c726851513a715145dd45778262168445a857692d304c439885a112d219f443488df236221f47ff92bb179632e49588d4092d31cc45b68b5b16ca19e47b8495b8a8a3752454cb5913aa2d8a42dc731198a2dac65b867d24f5) (ReplayFast.packedGroup 6 0x1bec75745f58b36136c2fa454b8a9628f47278c92893b19ec24e4cd1938a325638c850305d21bc2625cc4b24aa3252654c71923ad2f060ab832497572f045d54c4b989632a42a18cd0a4ab15242a28c3691e7016c09e481d903a23ca924c113022a1bc2923cf8d261948be91790cca2cf173c2fe4be786fa2f9a23fd16712ce11fc8b74d998dfe3662921c7150ca1489e29e87b50a6d486e23392f1247d10061048400a41b181433751e78e2e19428e1c72f0e62329a8cdc3dd233546be2e6870e9c5f38bc46f519b87b630521c9c3930d561dba8ccc5d10ee545d68d683aa9f7b19bc7de856e836706cc30e515d8e2a1bc48a7c60f233144ee34483f509513aae33c8731041221a48d8889b1d5542fe104850aa11b05f429f508b8a9a285a844c3ef0a49421e367856ca1071a0484147d590ce1f526f5c65b1c8d366610486811b3213a410482d905e2204c44e8deb0c3d420e1048f8910d11db62d9876c9f13226c8d882f705e2048c3668f890a49369e02e8da6a0e30b6438188b0a03f10ac2304c538d1212ca5b9c6810cf22dca4fcc65b15cd14363998e928a1727e4285850d18a53aae755850f05ed4076340867916953fee43a85169ad335a444b4b0d85ca2c3490d4d9985b236627ecc20914fd3eee2cc812d228d3e261e8861e9ee34d5468f8f128ce3181433845418e6215027adc20921163e2279cc7330e6232d279ac8b70c0a3d6a742cfbd0cdd0a2e036828a9c2f3a1470b4f2f8a7614f426885e29d630ae48104e2985b238a272ec6271cb701741084c718e7631c2728c72322761d8a727c551184138f6266879c9c7314043784e2f90fa15b2714c12d1fb23cd2394c9c50c4d0cd619a87289c3701748f384089c0b341c6f9c30f06ad128612f84a09bbf2254478876098eb0e0463a4cdd8e5e1cc466e4dd9899a121a3b6c6930ed9367635486b292df1c544b74d8b8856119a6a6c2d922e535260f88c769a3b18243154d09866237e262ac687224d313e10188718d0e18a2135c26b189d215e3888bc8893b13ac238854307ae136c289849d10ae21c22f7c5ef0e452cce59986830cf62d2a599cc550cfa2cca676c157108522d67268d0706f622d2640c02100661022627cc4f0b3616446264c4f989e16546404bcf8dea2f3a66dcc090b36306240fc731103d31a62758fba966f31a433d867d166d31a6634868316c1334e568865f1555214643988508a97152c51e4c358a8a15242a68a368a97151c2a58c34992b32542a78c22997f32542a98a5497832f042a18b9299430b6437f830494bf2e8c2a48b8a947b297c51e854314a5327e2cc9248992f31e41ab4bcd8df61bfc37e8bcc99170d641ad809518f131f6049809506b531ee27b92c698f30bac176803498eb0d6c1ac80950dc631d245fc8bf179131de154824e98eb0e048da835b056a1dba638c3571a1a1bc25e4c3810ee12ebe1ff83bf090d2dd637d903096831bd439d82eb0c1a1bc259ccb390cf619f45a04b3996ea1a0c63e4abb8c0e1a547288eb894b3296433d867d167d29665b9868318f522d638c921a915313a436788a891671a3494b48a9a622149244fd1710421207e3978733197d1f2e172839106ad1f263998b38837329640dc47c79c9a0dec8d74699877e122a2fbc6fb0dfe2f422c1cc8b0d7a1b248184401a61a081e8a488cf0d9a42c20d9c6c3211500a60148baf0f3a133c5b481b2836f49d439241b3975e00a424580330f3a0f2c01880dd231e0d840cf8b9b0dc614da014c0290dee169c2fb8029036613e420081b3005213e440f8cf3115106ce0148207175e169c27c858703321bdc7cb86990d1619dc0c5846b116606cc63d8cdd16e622d43978aba8367169c27c858703321bdc7cb86990d0e1a2c33b92f303164c1c235859d0b06389428f812307a21f1c0db872f11921f2442c81b30bda12723e3cc7113ce35222c1c6f70b4e3e5c34390bf0d1619dc27c846b0b06406c0dbcb7519b2027c10481b7024614941e884a1113e215c36288b6836f06dc3e387cb23621d0c36482f48b07169c27c86f718e231f4397919504da196c5ce858318ed2dbe3458db294b31f1c3e591b10e861b2417948b3999e31a45b0872f1165254e343862e8e131a043fa434b8e76254a103c20700520d2c8c78b4909160f2c956434b805213e4103834b08034bcc956434b8052081c27c85a70b0e1bdc39d86890eae0d2c40f93070cb2100427c86f7012e422452c87092335296627c88a99c764ab232cc5a71c790cde15586b4840f00a45b38207175e1e749388207175e1e742678b69040e2ebc52c848b00621e7406e819f179206d4987803301be093c1e684cf231e11ac1b08e4d0cb222a439888b718f222ac19b8b6e8feb08243fa48a9996e336c6628b6b1152334a637c7170c221bc2636c20914f92f262ce859719612ebe5a48028961b341c1ab485b8dd61b84586465997361b8c32c885b1a0e0adc1ad4b9ba30a0d64159824e94b3081c0148a5916cf16ac2fd4a5996922c143ce84cf16d2122c01980df049e0efc1e683cb006203741b0918f033e35048c282d70dc6216c52c84cf16d22d9c5b6c7510d652d9e5a48e850e621494091917294b33a14277860514b12d2637b86890b5e3e5a59dc67d16a52c36115865894b3165c2ce8b51175e4bb4656497188aa113c221910c92a7))) (q (ReplayFast.packedGroup 6 0x1b4c37986f70e961b644928acf124e2b54330865b15562b44215853d0c9e14dc0ec84d50d4e038435d80fd08cd47fe07b91fea86b1c5c1974fbd8cf611c42ca8fbca8670b6c11d8346a8630d541ba8c708afb16848b943cb879615f49c0542fa49200d2a16d1a10b0904be349812ea19708240d94e219c42432aa15c24b06b9502ea058e06a85310ac3275427870e0da2a12c68f0c51508e2d783ff0a3d4d769ae8034a8431c442f08770a0e70754839541f8b521612a0ec0ef27bd506e02f80ef052a069215fc2bf1b91100637d8681080150661c383a8a82f13dca0ac71902ae14f2a09c6f70e72169c3ab54118b6a4332a07c5a5033d02ae02580aaa1bf4a5c1df80269bd313dc6f44d698b2613ac30283dd21be11c46b4540d9c1216aca05c05b0a3d50161b682df06813ff60ab81849e3350147fe8f18a8131a343175407822204542c35405835e3c62a01c2a3044d408e046808b204539b60f783211cd950060728074a7ff070407a87aea7fb0ad412a4f9187161dc27c1c5a111293ca67818f8303523e4278ccf29034e3c627fec1ad1ff94fee0d781ad2009227e027889e93f727ec1048962a7f3254410489cca10b00f40394fe7a10a05dc0b58fe6a7ef08cc117831723b54fd60178136a7e7492409b53f1899a160481453ef899a40a29f6c55f033d4fae0d08472a7d300e403953e1803e4f829f3c2df06854f96404877aa7c70c8418a83a8a3ff0a6c8ff8f54a7c300c420553df852a0b129eec04f042e08443478626a7b707dc158822ca7b3043c9368160a7af26ec02780cb247d4636026918ca7ab013409e53d397fa106c9e8c011002f005c6a747a5887a1e92184c06100c60c225bfc68b16fd4f3e15c8232a79b169c8f0420782ae061a0d9c2070d7e06ca103c2070e414f2e2d0928ca79312dc27052bf88561c543048c7f18aa0ff495f8654824f167409353c78c1e10b432a47618dfa1a543b043cd8dd6161c2c583cd1bb14f162668484a7871bbc371853aa7832fec1b68bbaa77f0e141d453bd8a0614f29ddc5a3250d19c6302889d115619c430e52fb86ca4bea9dcc05d1d454ede31d863721dd1df602f877ca76b0254048828712214ece24883e2a763073448353af898a412a9d6c4b920954eae25f83b308314ea60e6814ca74f143c1f051a58b4e46929d2c68b23054e8e0778074a3ef03b42df803b23ed4e862cc932296eb0b6c5ba480f901e38929cfc1311ffd4e7616d8342a737154c8de539987f242b29cbc5af0a3d4e5609f8180a7271bb436f832aa7231cd416d8784a71f473c39a82db0f0a22542c788a8a71b169c2c2478b8f161c7a338c671040608dc144538b8d262da29c4c06d00d601a438b8bab0dda0cba9c3c1db1f2e0e629c2c2b51e1a4152968c64b1c9d3fce25c8ff29eab0a6c7aa4379838e0de24bfc16512fd483633c920c8ce319e4338513b8b5e44ea5adc5a116b548ee348923a9e5719e47954e038d1a380a0c6c1db031901060748040a4cb16949684c578d1e315a602c72f180911b6398846c8ac71ccc2b14d51854e354286dc06321b544c60309264895b018489844ab895a1d442555383889a00fc039537f8fc61e5c038800704451fb60b58ff3088245e446e8015000a1fb29bec08b216d4dee2ca8868a6f316ac3ed53758d0e23f29b9c13125c145d68d6917526e31d4c35b536f80b6102294cc2db237b04a48184dad8d5236b28cfc4810b0914562cb84eb025614548de919e87170e2c1c480e09a7f34fc3594fad8b8a324694c8c1f0a9e3242762cfad1d8a059c7f3536d8b6a230a9b5ce4d06f609c41d3536580a2020a258c091012e12c29b1c15d0a7a4ac429d535f82ba0caa9aec91d24a94d4e3778e12a6a310bc3529186a68f0ae435a53458dc21b8c09040ab81f202aa9a1c60b07e6189a99fc62f0c52182c20447c98b261f22484c9090a9e154c47f4909921215544d3533b8dda1b7c194532b8c921bc266dccdb0b32167c6064bab8e2e195252fca5f17554c6698c828ca4f71c5c27e927aa643122c01352a7a54e095298cc6a704a94c5e30688709c731c6471c5311842207bc65452d18b8a36d2861d07d1eae097c8614c058e6a1cc46024be58d0619f45f250bb812602548c250779ca21ae2751c0971d4541ce0ed83589e971ce49884f459e8a42ec7a5825f20ed3d16839825904ca3d12839cf3704b641ca424d2d110914c5632f8afaa62324747a0530f855209427a0c4ff1e814c2e0da8486a613334c2a28549155d49e60f882529cbb1bb40f98e5c9ee7074408b816094af00bc52b4ea3877e00d25f5cea317b215245f54ea38a8a49e274bcea31f223dcc74b5307a56600344264fd185a20a42751ceb31d4605c47e84eb382ca059c75953059ca21ada97cc2d105120e9c1598254a52f4e0c0134a5f94be153c94b52ef82ae32a470992ed856e08ba975ce3b1bb214da95dc2bb0d5d4ac62688430a55b37642c55297970e2e2c2a28b92a51f2adc56a854315d549fe55b8aeb09b62b1a93ec71724f7247437852798a9e2f5293ac1db0a7d49c656b8f6915c549ae186853c9d7f10fc22c8ebea4ab1c6493551d7964e1514591491d85ce2472757cb2f16c6150c5a64e5181960334357491d85d200d200dc01b1239393e15c822e946b393c51a85531831393e2a68545146d324e37d8e50947b) (q (ReplayFast.packedGroup 6 0x45c75e8ef3218a1f9c43388bb09ca16e43504dff811e12dc6ff4f7b8a623ba27b6cee91d024a2a794cdfb1ded3c667aa8635087e12e44028f15a50a107a756cf0308863c1a718ce83088a3c0a709c76b2575383625c8f009bf73bb40de81c303823bac7828ef91ee6058c0be85311d063c0c77e84451bf64a1495b905c9bf720141cf82c51de9351e1cf8ef891730a9c25e84310a6218c47828f030ebe073c3508ec1111622e261ac17d1ded292e31d83af098e108251acdfb273910ee21d8ecf0882444a21dc43508763b8a4ebc73113ad152e2a58a35186a15542a78a4a939b273432582b909a6351c1cb86ae9b0715342a98c8c9adb3c647be4d5d8a5214bc8ed4d478c964f3a682d0511d5a05bc7e64ce982de05d40bb8f6c99c712ec4864a27923a384a4ffc15f1e4d27b60948131144d275e399873517ed27464e88fb9092a3c024e8c49909223bfa4e6c2b90c96134c4e4d4210d5d270e07a85ed08aa139443189c18fa63fc24dac5d922b126c6934897e9217242c7184983809a04fa4b6c6f50771254625c85ed087a139249dc023086124de0469476926306fc0a549298922247c335892790be347c23c492580b604fa491c053027d247e24893c8922b2aac2a28aae922304c4509490d81e235b2485c9251a8d2416682892519c5240e2648d4a920341cc01447f59cc212b400a84188aeb07542ba92068e1b39741094685823a067219ac70d0669199e07e835d80a20202131c44b2235064e4bb819304c60074016821118aa24da131c1930d0e0074016897704c651bc7fc4263832651744bb891112760d7432f891f28f2248c238867b0c0e098c342891a843313dc971419392ee24440c9835d1262098c4bb86670e66007404a802d0412086449d89010fea3934837891a92030cc43fac7f51229098e2af82628ccf19e4340896086bb00ac00e835d202204fa1aec929120225dc3438f7706ba51746c18903120a242c39886671d262324434887323622434098931f1c55243604a895112da08ec726898292173ddca2e92f713a124160498f7706ba51744828f8513a2151493289ec92033ddc48089058262249a480c93b1206360c7bb835d28ba199c33589270e62025c0498f83119223c44398fb11f3e13fc93285a90b1a16cc86689c113fe27cc1ee8c9e86b7025c04a809306b60d7c3aa86ef0b1515f6098857c91ff24447bd893a89631a342584685847638322c1c23b012e024404a8093013e3d0c78a8471032a265224bc9c31e510d762d085a30b3a26c41b589c88327064c049858f012e3eac131c59d0b2e405c1b589d68327517404b802b003a0d747bb81371206064c4808689096244ec485866111fd064e00e835d005604dc704812928ba0d7400e802b026e240c4828d83018a024448689ed03c6160c7768263092e26d434287a3032648fc74649b5803a00b430a8617042e3e1a486c12929065172482cf7728ba439448085531c12275c4f6847113692406482890108e22432481c0970122024c6748f811aba40021aec01d005604f4a43890328ba360c7c0928d139a52143988667112a23248b98869119e21cc16d82d923624ddc4c1896d05ee0d749fc5487a51a517400e802b027a240c7c2948593a215344864f859f02360c34380d301a2024404987310cd6199c4648f8522e621a443986cf05b60b648d882f70406315431786af07a2145c4c1896912d94a36a2e8903290a4a344e85485803a00ac09e890329073e046c186670b053e0604b8091012633a47c0481198fe204462a54818252160a4e6c90b0a9a2732258c5af07fe12c24c4c7330e6a2622a3fc553203526cea3f89b50b2226caa3fc5950b36275aa3ec5b31a6d51ee1fc88329d0b11c433d8e850ad551e604b809107ee12aaa3bc29f22613fe61b090ba9ef30e1c6a944a3813e128a78dcf1b1ef13c967928ff9035a3e1aa3ad285275551ce17290ba86bb025404982e506b951c60168977042151be10886ed0c5151b61b2828ca8d73bbc30c8efaa0df08ec8375469835a0bd24b4c09501260e444b4546781a2034c3575465a50a106aa31c96b28bf0254049945ea8c30254049836306b5517e1b0835aa8bb22f449f545b89fe16324e3c68d138d51663468626a2d316bc1ff91691c05515e398867b0b462252922cf2b11ea22843619244a8ab1cdc3ab4cb38b3a32caa29c3631916092c64b4c8b806a066c6454d87851e03ec05442dd8bae361a092c2dd024a0bcaa28c59d1129513e1c0838712d53a9e36d874f005a025400e809121763a9c04d544d884e14f2a25c67f03655126081814888c714c4231531b8972107a90bc6ff25464d225d0cba115c91b3636682f0969f2d3c37b8a70969f1bd437b8b4ea19736ec5a24925826224946e19437219617b44928e68a1971bdc5664a538262294a732d31b1c5936ee34090ca89eb13d400c4db7a42e186a2f4cdbb1b6e17a42f68e64920f072c483538381e24e0aa23c74d0b9e17e22a0c6790a81433e6d68d24998b177c3ba4c9b9936433c66254418a925102a22cc2f219e306aa21c6711645424e3a586b31b36424c36986d922d603842698536a883153c646543f8d264332647cc8f0aa6293a52dc5450a9a296a849c6d30db2424aa1ed0bb048950ee3a586b32873134c23354378e9a17fa353c6a70d69249609886f50dae) (ReplayFast.packedGroup 6 0x27347828f0703b202d477449cd898a273477e49038376036c117822d25a218c417c8efd1e0e052c22187dd8f764d6c20f47bd9e06032406d81630f0e3a0c776923f02da00847748ef70f7a3bc418a822c8f7b1e1c741816301923c0c776816d1dd2074477582a300c6022c042843303763c0407a8dae8f0f3bb41e5c1771e050a1e0788f0081df1a4c17c80c901b608b49ed823303de3bcc777808d054203bc48182871d0503be17c80db045a07ec119869301ba03bc828918683bb06ec15384c7095a395404680111de610843188f5881df3c1c05ac0ef016a3c2474180ed1df206ec06e80db00be345468881dd05f24cf4777803d279e08b49ed80710c6219243258ef3256e476c77e928b11c2131477f83cb1e09077674180ed03760774777803d26d201c20eec0b51e123a0c07687871dfa111c0ee80771e0a1e440ea9257057f1f7477540ef9d0603b477c81bb01b63bd414c80ef05f236c493940ef9d063be414c80ed13763bbc15f825704b23bcc0fb824e816b3a0c0768ef90376036c05a80ef1dd60754782875f1a963bd43de877b05f220144dd92b71b923bba6a5ce8301da03bc77581d5016a3c142648d5105f24cf47778d4b20b34f6c0468ef29aa33be4782875f09921a4c07681bb24e622346a886310ee63d244a08d4b1ddd1ef607687bd06ed1e1e06d864b1dbd077607684c50fda3c02077c0b503763a0c04580ef1dfa18d4263844723f103be0a1818b03ba34546888d5d016a3a0c1a78109011606ec06d8786816b036c74180b505420a9c14d8ef31df23bd40fb81d703a63bb47748eeb02d603bc777803d1a62348617c822c81df4cf41c7824c816701b40c980e11ce20adc1568ef31de23bd404681ed1a4203bc82c80b3291b1164780548b854a12d426884cb0d423c147808eff08b203c46ff85b909c95226078877c9207076c77689031e090a1e0fb81ef056e18440168021247e0204a448efd0852117c78387930c5651ac0c1839f050d52263088413230d27061508f09052a3bd416089c0844b111c31c8224a90f4f6c779548583964a2a4e1cee9055608bc4e180fd010248fc0b182ab045e0be47818eed1e0245342158efca29b03d4498914b92a2219c3dd49c39dd2014477b833101fa02147808eed1e0e3c0c230864b1e1212f44e1504b89722184942904a9f5b0ecc20d4ec19d823c02086c10d02953626219845308620ef477d4d21832618e431b8efd1b123c22652c33d032d22e678484bd01ee18c414980df085622e47748061039633cc77882b11de63b84446869d0d4219ac3af8eff1e0a32948c74cf38396018417f800f2512498c96080130451003e006800f1a4122e621688b8999b18c4219842b1dfa01948a64ca5885a1a5c2988ee91bb218c42c08eeb194a3bd4781808d0526123c6668f00994b0a4c15582ad1de23be40f682ff194933360e2806101ee496c8a5855126f93296114921d0fc91a5e78484c70992130c77e8f051dfe3c0c21592f3231e43942e285d719e6312c34b8fad188e33342a18ca49f0306fc0e08e7b9dd20c8477c42c18c963bf407180cd0192032c0628e7b1d064b8c7808eed1dea0a5412c82c11016219c4a88f029cf7192c77e8f0701c600f422380750f223c0473d84b9097a3bf43258f089cf73c0401e86311f0239ec77e4f819dda038c02f808d0c963c241508d4b109a3ba40e18f80a9073c0425c84bb1f023bf24e0c0fd1d063bb478080e30196520c77889c1290a08ba9b4d21926d1270607180fd1d063bb4a418ef10196521c77e89c1045d521e77680fd1d063c0407187ec9383038c07e8e831e023bb4019816b019a10c42198f03210a17b44e08796a90b345468884b909763bf46ae8f04a90705ac0df8d47a206351c77b547982c605ac0b08ee8a8ef070c776546f856e3454688802f023a51bc37892550e2a08d2a37c02f056e190c7d882349b5f12ec6d7529d80da4a72a2ecef71b7a3bba9fcceed1e0203f403d8f0302da17b450b93c98d764dde3a885fea53b0d4c26881db1ce24ddc77f858125394dde26881db1ce23c0c0718061096e023c0d287d302da17b40f2531f8c6e3c1a983c86110ba49a498352e380ce03f4070528d83820a64426528b811a0a7c9444e5f9aae397a89bcef7062a3ba2837c41b20bb18e47835051805a07bc777901703ee00840408f0703f6117c315946b050e4d647808f031dda17b48b38ae4850f3bcc7778ef5050e096453b501783ee080c07e8ef5050e07dc77982591e063c0477685ed1a2a34446ae85fd14e94046078807489db13b420d500181ee13925b7c43d1e0515ee15a84cf090e1e74019857b04aa2dbc1274fd5862a3bda331c4c7083d13b627686629f9b0a847ea4fb9899a0f2a7d8c30f1ded3df61d983b11dfa3bec22f835c9ef7023489b4ea99e323c1a729cf1510c1353e07981c304e934060c98f06922f16048c742419dda06fc7bd40b3816618dc86287e7117609043358f7d1dfd0906120834f897a3c0213ac63704ea0234045800f1de63bac48b83530566095c1284275852e018c6a78ea92402079c0f68eef04ae3bcc13a8e531a020d3c5cd4f7d9e023c6477e918f1f623df477c4fb1839e071c78285811dd53e1e44688649efb3c0478c8efd052e3df477581c503923e167748f818a623c127bec637017e160478281cd1dd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37ec1888ef899c73a0c22b85e7043e01dc25d821f1ad527462f38ce2924f12f477f89d10f2a19ac1d889269a47070c6d74d178c6e0a9411187e710ce22eca45485b85ce216c6374d13853e3bca680c1cb256e018410f928b1de61e4491b8143001a005442682a305323bc477a8d011d063d64318864b0aca3bf2680c1f713864f6a672c1cb02d627349b4821f186b02e403949cd8396018410f80030012001401e81451dde1eec9348f4926b618c42b28efd0c963c244e4c4bd054e4a224dac41b250a240e4308d3a90574d6c77d87b3275a3bf23dec4df091e0f8c8ac47b3886617b410f84e7091e4bca3cac21f1dfe274425b84de8f0f05dc69144ad89a602d41578d0125c50f8e2af85bc878f03b40bb807286ef18c420f41e1895a1062086cf07021a0f1477f83bd1df60eb478084ab13a212dc780844b043e3bb478185ed181a137c430883d07c63bbc67893c8821b134477692b10a623c0c774810d1de2192c7848f0703260bf478084bd03c10bf605a829305360bf20f0c1bf00c2087c2f68455260e1392086cf07021a3c042688eed016a064c0f08293052e0bf69718ef483c34ac431885311dd206fc0f08ef9043e3dec9be8ef3253a3baa086cf011dda14c477481bf0a524ac43188067016a345468880c1097a12dc7848eff0c8e025c0f08ef911b61dac15d810d05f20e6477b8c79117a01e419c41e185fe4724a0141d7857e3bb205ac1d71d0602d42198f0101923c0c1ae84491df5075e05a80ef9e0202e622c8f06816b3c0c05a8ef11e0202e425d8f0503b63be40ec8ee91dda075473380ef1dfa12dc77f821f0bda05b40f087bb10ce139c24789b481733c040dd8eed01723be40eb81d303b63ba47338f05057e4acc3dd80d590ce34ea05ccf01043e035405c8eed016a3bc403181bb05460bf477481d91b5e3c1217ec0b51de23c0410f82a319e50afe0b68f0281733c0410f80b51de2022c05c8eeb03a2074c7748cf31df1087e07a8eec81ab18c40778efd1e0202d477880dd01b603547418eed043e117c7838efb1e0618dc2f68f090f2a03bc77e8f01016a3bc403181bb057e0bf40d2884d1116217426f848f22b2157c2ec85bd1e090bf60778efd078a02d477882a31df2074c0ed8eda857f3c0405a8ef100c606ec06d8eff13a20ec426f886110ba20f442693b3053a0a5c7778ef31dea07c4138824e843f3bb40778efd1e0202d477880dd019210c471d8023077a0f1c77f84ab00fe023c750816302aa3ba486d8ef903a6076c775858d1e0a159c60540d5857e02d477882a3043e3be41bb83af01a90afe78187871e0e0afc00182fc8f2b022c77581d3139103be3d980ee876f10d43ca40ef9e0203bc7748eed03b23c142f58f030bfa0edc21e8155146d1ece78080ef1dd20744775808b037602d477880631dda03d40eb8ef90546076478284331b5d0ede0778ee903b23c140eb87bd1df10b1643084e481df3c0c7768f0101ea452c0b680b51de224c407782c4875f486403b437783ae3a0215fc0b51de20afc782845b00ee1e4495b92571da603bc77c42fd8f0e02d47788063037649340458eeb03a2074c17e42bf816a3bc40dd81d903b63ba415f8ef885fb3db477c42c585fe3be2123c25527020cec12342bfa4063bb20eec7510d7506ae0798eec81df06ec0eb81d305fa3ba206ac1d703a63bb415f8ee8816b02d406a8e831faa06aa06ac78701aa02d477680ed00be076478281d71df206ec03892b701de4f6c779928b02b312ec78040ef9faa02d206ac0b501b603540678d151a2200f401f8eef1df607bc117822d0e2e0c7c0ac8e5e816b3ba405a8f0903ba3a0c1db878701de3bb20eec0b51e12032478382c51dfa18d41d781dc858b06ac05a80dd01b6414411789c30e2e191477a8ef71e120a6c77682f903763454688830f06163be4378877b100220ac1bb875f0a523c120eec1ab05f23bb405a8f091dd20b144e18ef501e60774276cfb11df10b16064802105890ede77481bb1d061e1c77680ed1e063b248bc879700ee116c78340b59dd2032406d83b7045e02d496886311dfa0ebc741841d82d63bb21d7cf0702c648fc042804f00a210cc77d946b075e3c0425c84ec876f032401083b7058b0b1491f43b79dda3a0c774816b13990bf673392b2858b058c77481ab05f23bb40dd80dd03060c3c77c82fd20a202d478489c3054e3bd407982c51a2e201217ec18302c63ba40d582f91dda24c43dc87ad0a7e06ac18782f901b6075417e81f720a90bf60ea8eeb1df234e477941ab9dda06ec06e80c901b634546898d11046608b49ed89bb0c6200840f381fb03f241447798eef247e020477e816308660554774890303b6075477c8eeb1cce0d7c19e92b315021ecc3dd81ab04321764949935b15362a746a2841d09d609841db82fc9207036c11680c9004248fc06e905102aa14fa221cc35247d02d606d822f1e0e4b4477e822d05f218c40dd8f03088602d40a98ee902961eec9ad8e0d083d02d69688efd01b608bc7838f03088608b417c8631019233944818f0503b23ba477680b5126248fc3dd805126b647cc77d4903a5a23bf406d822d098a240c0af8ee899cb075c93a49cd9d0606ec0f78eef007a273477c81d703a63bb47748e6701da33924e6ceed03ee3bcc14f83671d0607bc0468eef007a017c0dd80ed249a) (q (ReplayFast.packedGroup 6 0xc3cb8c3488870d3c784864b045d106e0178d2086f30b04080802f24c6092617c8230844f0ba493041c78ff63c1a0dec7c30f5a24e20cbc2c1020200c408b8eeb011606f40e381971e120abc15d82b505723bd477c8ef31de206ac19e8063044e3bf42988f051db63bfc79984c12461089e0de81971e120ae47788227056a3bcc0f682c120ba088a113c1bd032e3c2415c8ef100c6045c77582bb1df20ad4779833d055e3bd40d581c701be022c160810100621f7c960923d0ac64a220cbc1bd044e3bd415482ab1de63bc40cb87df049218c48624249832e1f7c0de82271dea0aac77882a91de607b4124902f1df90ace1438e82849306f41138ef505563bc408b8eeb055a3be41548ef3067a04641af869323261dcc7828f070ebe18dc6014197822e3bac0de82271dea0ab477c82a91de60cf41558ef103da071c06f82c1020200c4949923d0492065c3358378844f046c08c802f1a2a34441138ef105663bf4326815d04610ace1138ef103560acc7418ef7022e3bac08c811b058200bc18a8d1304610ace0de80cb003e110a113c1c7037a045c775808b0582089c78284c9263e3bb403181ab25fe20247bd8ef305661dec77c42fb9d523c02123d063205d089e6e480630356071c0de81171dd6022c16092ff1012484c1138ef90ef63bb2113c2b31de607b48178e66838f045c3f88eea837b3bb41138f091b92045c77581bd0836071c77f802b004a02d417d80e101c61efc778806301160b040808031005e06946eb8f7b048e3bca20dc2271e121efc98f8ef0838f089c784802b004a02d417d80e101c61efc77881171dd60b0426181c71dfa18ec3c041c7838e1d641138f09098600ac01280b505f6038407187bf1de2018c08b8eeb0116046416091931e0a072420d41c7844e3c24261802b004a02d417d80e101c6071c77c87bf1de2018c08b8eeb01160464160810109c23bf40ae919307323c1419d81c924623cca270c2271e121efc778863b1495089e3bc802b004a02d417d80e101c6071c77c87bf1de2046c08c8117058200c468a8d11257618c43238efd1e0e292c77f8edd2702121c8578573091e4e1c78082f9097210fc2708d7b044d292e0158025016a0bec07080e30f7e3bc408b8eeb058212fc3c0c7810fe306f477647819d5a4f4a3bcc02b004a02d417d80e101c6071c77c87bf1de2018c08b8eeb0116046c16080310eb21dac78281c91dba3bfc260841b8ace069444585c285f7395417d8ef3022e3bac08d841b1dfa134426584d31e0a163477f92531e11106e78087bf1de2395417d8ef3096a018c08b8eeb01160b0420d8f0909aa133c7828eff03922dbc3bc441b83da12d408b8eeb058240bc31d87e71ef64d6c0e4841b1e0a0ecc2668efe85f712d40e38ef905820bec77b83111bf50bee17d84cd005e00a412a441b896a2dbc20d42fb822e3bac04582c1096a1efc7788063034a375c17d8f0925124a14080802f1dfe095419d8f331e0a134477e863b07663ab420d42fb820200bc26a84cf1e0a3bfc6d18f32838f045c7758119020200bc1b38a4b1d92375c0e384d5099e3ca478241c79d92375c5258e55022e3bac1b387bf1de2046c08c802f1a2a344417d86310c8e3bf471881c705820404018833d1ef6158e0cb84bf06f3157c180d3811dfd0bee7648dd7022e3bac0e3836702320404018802f20a20bec77f8db122de3bcc2af8ca485f700c452590511caa045c775808b0582071c3df8ef100c6046408d8ec125fe1fc476493671bae0d9c080802f1a2a34446d886af1de61d643b381ed067a0de46a286f10f02065c18082fb0c0219f42b15051822e3bac018811902363b246eb8367020200bc7828edd1e533bfc799833d1c613b769c084870b52161a760cec11e0a130476d8efe9da7383477e4ec99caa045c77581c70f7e3bc4031808b0582520c0d24ec19e0212e4733c5311df9292e5258e55843e3c02718cdb11de5292e78481171dd6071c3df8ef100c6022c1608dc9034a4a24445928502a2395477e8a4b1dba3bec21993651c61395608b8eeb038e14c47828f030ebe3b026e4c119022e13242638f0523263bf26d8c255209e093a3dfcfd50f7d1936322864d0de1368e19d82549a27344468a8d6b1e12131c318808b1e0e111c79491f8908300bc11747bf805e08b2160c7bf052600bc11687bf05823c2415384ec8d5b344c0a642c18f7e0a4c080802f0582134c26a84cf1e023bf47828eff0d5a08d417c8b6f10823ba49d48d13a2f64eaa420c02f0f7e0a4c35682351a2a344408b811b06460c8477c93851a251ab616084d31dfa133c77f83b309aa3c1478087bf01820404018801f004a00ac68a8d110c623c1c21f841b108248f4356833b18f23ccc6b5811f1dd51ab616086ad0c62133c77f84d51e0a134c77e87bf0526040401780b504aa3bcc14f8ef90732368c17c883190623ba2160c7bf05260094015802f016a03846d882551de60a7c77c822f058251726d8c02b052600943df8031003e00bc68a8d1118f2140c1178d6b8c864caa6a8d04f1a0e0d7a3dfc293004a00ac01780b51de20a5c14e8ef51de61efc165824e8f7f3bc414e8ef3052600bc12a82a51e12133c77f84d31dfa0ecc26a8f051e020a7477982a31df20304080833b06a63bac79987bf250a2dbc8374d4b873e3bd269cc0bd039e) (ReplayFast.packedGroup 6 0x18c8ad40bb9dda06fc14b806303563c1c05d8f0308aa05b49839000802312e40df816d087a078400887f483c305b421e81e08583133c15792e2857f3bb42f68f0283c306fc0f042a9897210d46ca42559dda12e426a8f0516de17ac80042479dfa3bc414b8065043e12d47548f09099e135477f8f05011e0ecc5b7824684933c242678eff09aa3c145b783b3011e019410f84b503ee3bcc14a8247a8ee48ca114cef50356134c2658f091dfe08bc0f781f71dde357c7794227839a073c73d41d7837a3c0c22b8d151a223bd42988d5d1dd23a04221879124ae08c411782f9056e052c0e58ef8837b48447768f01032f3bdc17c8315061e3ba46728ef8829b0a5c0d58007016a4adc96080770ef204360b18e8105f2058205bc1ab09c9009677481cb1ed9003e00380b502c214c417c8f050ebe402447784230676157c007401785560532007d1e31dd5001e01880071dfa003c7758017096a131425f8f051dfe16049c040179dda06f400b8f09004a39540cb8ee9058204040df80b6802f001c77e810d1de218ec72a81971dd20b042b98016837b043477880071dfa065c77482c11caa06f4784863b19e63be41568226837b043477881971dd20b0408082bb056a3be477981cb05fe11d2086ceed021a06f41588ef3011a0b041558ef50356065c7748061056e3be40e5928924d2040400f8e6111ba058c7418ccd010506f608682ab1dea06ac0cb8ee9056e3be40e582b11de602341bc410d801e3bac08f811d032e3ba41608101005e34546888e55021a3c246b58025046a0be493181cb28de3be2086cf01000e3bf40cb8ee9020200bc0868e8308822104318841f108a45e411682f91fba13b2086c0071dfa065c017822d1e0e270c78c8ef4804b003c7758031005e02340478ef3004a3bfa05bc2bf1cc10096267825503364e0200bcbfd27a21082007c0071dfa065c77480610582022c0e2800f1de2091c77a810d035618c40128f05098a1ebc9ad8017084100960038efd1c1a075c78482291df21dac01582471dea06f401280b5032e062c018801f016e0be41cc8c7924c102de04581971dd207141238ef5035602da114c24704523bd2123c1d71e12065c774808b000e3bf4160802b016a0abc72a824725c63a0c7768f0102d612e485b424783ae3c240cb8ee9038a022c0038efd00c20b0425a84cf0f5e3bfc780935b049104360eb8f09032e3ba40e2808b000e3bf403082c11dea06ac12387af26b604342678eff1e0209261d98b6f083104360cb8ee9016a075c7848ef5037a04340078ef105fe3be47098f050056009407081ab038a0b040458061048e1ebc44780311ca21d642e1855f0ace0c02123c1971dd2003c778810d05fe3be477a81bd03ae3c240038efd004a00ac05a84b5098a038481b8f04821b001c77e8e0d1dea06ac08642298356003c77881971dd223ac0038ed2837b06ac0eb8f09001e3bc40cb8ee9038a001c77e81010062037c15d82b51df23bcc17f833d037a158c086422785f63bd20ebce55000e3bf4263800f1de218ec0cb8ee9038a022c03082c125fe1ebc909935b048d003e017800f03ae06ac8be8ef483af062c00781d7005e092408641d7800e3bf40cb802f098e3c2415c8227046905367d8822c821b065c774808b038a02de08082c124c5003e0038efd1c1a065c003818b001e0ae472a8ee9038a022c03082c1034a45e420d87e4801f4d1406c864f0dd60482003c1971dd215cc05b8ef1032e3ba400382ff1df23bdc6a581971dd2003c741814d0c620b0408081ab1dda05ac6ba937e816f02dc00382f9032e3ba4030802f1a5a4f6c1168ef51de60adc0d58ef903963b8440493de801f0534215800f032e00c400f810d010203348bf85030a7502de0cb8ee904523be40eb80b68453053400381971dd20bfc778864b0d2d02de05b8e83096a05340cb8ee9004a00ac05a822901c20aec34b4229a7f20434077cf0109763c12007c197001d02de0cb8e81045202dc0778076845302fc0cb8ee9020220b20a6cf01032e3ba42b98031029a065c1148e831d02087c21884331dd2040414242298062053478184310866065c774810108be075c7768efb037e17b495987bb10ce1ecc3ca414d832e3ba41608101096a13442658f051dfe3c040e6808f043e3984007c1d71dd1001e0cb8ee90582040400384b509a2132c7828eff1e020734047821f24c5001e7808031029a10c431881971dd20b0410f800f1e0a3c0c3c08e830cd6138474084571dea1ee48bc82a924261e5c7788073000e08a23c0c10d02da3bb2335cf03032e13848bc8e8108ae1e5c221400f843e00c40a684310c62140c0cb8ee90582040468a8d11039a12ec931808b001e3bac778811d0c9905360cb8433029a45e43cb87811d0619ac77882a91dea3a0422141c7838e3bea221c1ab00ed0aa601782a90556110a335c7811d0605348bc87970f72484c21982c10ef219ac77a80b705511e060a687bb10ce10cc22f8eed1e023bec78185ed10561e52335c433058219ac03a4779a74619ae0038220829b065c774814d0ae706fc77644e1832e3ba40808e81029105360cb8ee902020532154c1971dd20184160810109c20ab41548ef91de6072c04687b11caa4a22270c1971dd20b040808025005602d407092e301c63c047418eed02d606fc0a2913122f2))) (q (ReplayFast.packedGroup 6 0x18c74181ab00be02347bd92890c624adc0ac8efb077a087c81e91ff1e11087e0318e83001e072477884330299056601f844d202103be0e581cf1f0902ce0598f06804b3c040ac8f05001e072477882970356018c74180ef004a3be40f08efd00da12f425b8f091dfe025c46d40ef83c23bf429880ee83c33c0400781c91de20a5c0318e830356110425c905d0f0507260e482b9269a003a0e4c1c91e01065e0cb8ef6839301ac00782bd00c63a0c05a8f070326116407081c904523bf478c8f090492135426782351e0a3bfc17c8227226e1ab49d5800526b61e6c03441c99e0e003c15e81c91dfa192c35c41c98c62018c741800f03563c6478484cf1dfe15844238809283a0b1c77982571a0d003e77a800f1e0d065e69c81cd1dd104360cb8eec80d31104808400f80c63a0c0078631048e003c0c980b50c6e18e47848efd055e0a2a007c00f12663bdc007839f00c63a0c0358ef100d20a1c7748007016a3be49c481cb0176440a007c10d1e12064c0318e83016a078410f8ef10ca6072463180e11de60acc15690c51df21f8c920936711161e440078063291a3a0a10fc1e1021a064c05a9359085e3bf406c8f0100c63a0c2238193000e3454688821f044a3bbc99e81ef0e2e397c77d82a9007e4d6c3cd901083c3018c74181e1048f06f47784241a3b608ba112c0631d06111c01e84b5109d07860868f090326018c74180b5054a072463180e11de60acc15690c51df21f8c920936711161e441128efd098e0782112c0631d0636240318e83001f01dc0b1800f1d01072615280631d0612d472a81e11dfa13442658f011e0a3bfc22c8dff1a2e07240e781ed1dd63be47798353049a07a477741e1888e1e0a086c19300c63a0c05a82af1e02038410f8459096a134c2678efd1dfe1584423935b24261e6c0f088e1007a3bbc7a4810d1de107860c98f0100c63a0c2678eff09a63bf42b0935b0f36211c90984d51e0a12d422c821f021a3bc4324901100c63a0c0038d151a22001401f803d1df63bbc99e81ef1cbe0be418f8830821b018c7418007016a08940868076817751e47764063816a019c783819304823c2405d81e100c63bd415786a501c1018e78081e1017618c40318efd04823c24783819300ce02d425c843f048e0ae407084cf04aa3bfc43083b328c9078605d8f0701fa3bd478080631dfa10fc25c8631057e394c80040bb80c63bf478380bb1de209d407e8ef51e020afc0f0427580c63bf478380bb1de218e41208f0903263bb403380b5048e3bd415782c11e02038477f84b9087e13541d989b51e09091e77880631e0e064c03380b504ea03841238f0084eb3c1c0318efd0c7209047848eed056a0aec7798ef905fa4312111c051247d02ee1208f091e0e064c7768067016a0ae49e78f591c9e3b7c7c08ef300423bbc05d80e1247e02040b184331dda09047848f0109aa3c142f5821f096a139443187d303c902ee04680631dfa019407180fd1dea3c0414a825909724802031c2411e1209d405d80631dde088c77890171c9d088e1208f09095a3bd41118865101206ac99740638176090478484ad1dea09d478080cb03563bb40278edf1de2018c14b822310ca202417d8ee9037e4fe471d80831dfe058c25b9306844702ec78382411e1212b477a82751e0206ac2698eed060210c421993f91a763e1205dcf0704823c242568ef51e0206ac0c98067000e18c43258ef1052e02ec402880b2582219c11181e703d23bbc027803506030ef41e28efb1dfe112c48f40bb84823c242568ef50c963bc47808eed05f63ba478185ed017509d61208f0909a63c1c0c98067016a09d407042fda58220143bd42759dda090478482bb1df2070415a8ef3011a12b477a82b91de2018c14981ab1e021dec40288012582213433484bb05fe3e12120cf070326019c00382410c6218dc31a8ef11dfa3d647798f01043e12f417e8eef009e07bc76f803501960eb41de83c504ea3bec77f843312510bf678382410c6a3bf431b8ef10c620bf40659017045d0bf678382410c6218d477e8f01097a087c31b8ef11eb23bcc15081931dda02d413a843308be3bec78185ed09ca249c43284cb10124d641818ef484eb020472b893a84833c0478182411dfa3c1c21f821f098e3bb4729895084831a4c120934f1dea3bb42688f051e0217ac13a8ae716da17ea13ac4cb1dfe3c040668f07085233c41ae946b09563a8468e8ac084833c1c0c980b504823bc49a78ef501fa4d62120cf0703260bf477682411e0a070c13a8ef906023bd40d5830f0ef50c061208f0504ea3be43af84c91e0e064c17e8067016a03f46318ef3218a1f9c45d86a084eb132478381931dda02d46a78ef5055a4b8a120c2411e0e064c17e8eed06023bd40d5830f0ef63be41a78274861f018c783819300ce001c402880125822b2c11190471dfe079c77783c5009e00d2180cf0703260bf403380b501fa318c9718ef3055a431477c87e326ce222c18082ff1dee3ba40be800e860343143f193670fbe347c07e8007016a0fa41b98eeb0676478c2af85811dfe130c7be847c85f73bb4003877b1df23bdc0be92cc83c30a5c25c843f0c724004430928525821d6a05dc0bb1dda06fc14b80631e0e06ac0c9806708aa36bc782878127f2078425e84b71e123bfc46d87b31df24f9443241e1852e) (q (ReplayFast.packedGroup 6 0x36e2396c3cf0a751b161178f490c1a18a2356c2d51c651a5e16a86ba8cd7176c3ba4669826a0fec2914653a3ba0cc48be8bc0840308ac10046498b2e0654717463b8c12380a31bc42b0e2a13dc29b412b82561e2a31ac6911b65186e052847e8c27135469f45c3912a23c4a1f86b88b83174c2e891ad0ed60ea20cbc197223516de7ce83d11c5a233c9c788cc8ae71c5429e426f813e168c8a2826e8ac7046417745618d065142276c3f72159138652b900289b314f4087922689870b6c17a43c3897a496a120c32906560adc1204283a0823f5c0b58eb682c313dc703851f00b6102c01883c3077e0ef429b853d03b205ec96681610506009c79144b586f60b946fc44ad8dfe4c7223ec381074911d62eb8fda88870db458f418582ae47a40c2891d262110a65e091dd1c9d108e34082091132473c366861c8843154c6e9441d9f1a374a20dc33119510f5e25c87ec87971bb417482e7138a42b21ccc1c70c2646ac7f543798a9e13642db89d4869f0e2ca108dac861f0fdca0443038cb61bf49524301a3a623c4411887f210e0d0a0f0c4cd03c1068e0ce81a303aa161217fc2ff15823cfc17f83d715610bfe8ec8f3e85fb04c40948a4e85f712cc2d4938109550b1e0bd8cf52842058215fc8690d8a186a15dc11525790ace39692bb06ad0aa61b2868b28250a96a168faa852f014c054428b8d0619fc5a942878a8a364a13ac04f0105096639a8d1a84ab076c1b4424da81e5152124c6892281091e33c8f34846b3504726837b022e3d6419742298d16493a113c6c5229107de56c81c983ee072469242258d821af42d08dd48443183c216864e830b01640278184839307240fb421f861608ac6de90df24aa397a0fbc6fb15c5072635181c883c30efc9c041d79a0e50d20e4c6fd195a32ec37e86ff1766173497e8bf51aa60e5c1b39379190a276c4ee86c3219e16847458b5505a61a2c35d41c7806246220deca5b191d004e0098f4d1e7609647a341ab8ea60e8a0bacec503563dbc0ba8e9c835705bc0b48e8e832f10ec2268ed680d701ac0a6410d9fce3412077c2db0cf20824a19823b28d2488a063c2d9237902e627b9422816b1a0c99940b38d06027c2d1933480eb0fd48aa40718d1e18b2031c6df0dc2379a01bc23b2809009637686df064d005e088819e8027004c85e825f20f1004e132825b20e9003e07a8bf0801b07bc7a482131cb631fa003c00705f201d477880b31dd200340078025267a3bbc4e09486800f02cc77480631d063bb40b5800d001e038c00380171dea0a5414c80131de63be477e8f07088e01dc75e87911aca3baa00bc0751de200340598ee9001e01c477c80371de6270477781ef002d00de0388ef900ea3bc40598ee900c63a0c776816b001e038c00381f71d7a3bac6988037007a3bbc138821080e3003c78080751de202cc77480631d063bb40b5800d018202f407182a7139a3c2403887911a02435a03acef7001a0a8c77c82971a95004e00682991df20a54779829b1e120a5c7788fb119f90036031800d01fe003a006c00d017e02cc774800f01c6018c7418f011dda004c0b58d471de1004e7068efd00c63a0c25d84bd1e0a3c2432581d6801b02cc77480631d0610740068013000e02340458eeb1d7a3bca009c0b31dd2003c77681bf01c6018c741805f2169003600780e300c63a0c02f80b31dd23be40e5807525124b04934800d1de20bfc05c80131fb9003600680631d0602d401e8eef03de003c05dc0cb045902d600680b31dd23be40e580631d06017c00780e300ea001c05a80bb249902e617f822080eb00340598ee91df201d477882ff122501d682c800d9df203bc77880c71e02003400182f901663ba403a879124ae3f7203ac0631d06003c07180b900e9031e0598ee90396003c07180631d06017c42687911e02043406381c71de9031e0598ee90396018c741800f01c6031c06280071a2a344477b830b062e0534777803d01721df20a6c1ef1cbd0436031810d1d0503be00780b31dd2087477c80e3000e02d438c88eb065e3bac172819c8167018c7418eed079602ca05bc5eb0b8102ce05b80b31de102de7ea802500c63a0c0598ef1037a1c5405b40b39e0202cc77e8f030a623c140318ce2816702cc91b8f0100c63a0c22084b920ba107a05bc0b3246e003c0128f010196018c7418d151a2206f431890210a5a3bf4a418d2881671e440078eed1e02038c0318e831e06115c0bb8076804b003c03180fe801f003c0d581e11dfa009410f80b309a2065c78240b381de3be410f802503c23bf403680631d0602d405b8ee9038a07347758f050126236c0598f08816f3c0401281e11dfa0724778800f00c63a0c2988f031e0a115c2f3814d10c202da077c21f03c203bc77e421f9e0200940f08efd00da003c0e48ef1052e018c74181ab016a08947798095043e3bec01f844d02b21df43cc808f10123bfc26580e1056a3d54784421f844a3bcc04a8f01004a078477e806d001e0724778829700c63a0c0d5805f016a0ef410f9289011e3bfc2658e7101c23be415a8f0911720724778931f1269087e1128ef3012a3c040f08efd00da003c05a821f044e10c473880e11df20ad445c422780c63a0c02f800f03560724778829703c23bf42658eff09a23c1476c92c2844b3c0401281e11dfa003c0e48ef1052e) (ReplayFast.packedGroup 6 0x351408185bf0f764d6c18b80c1099e1ce42424317a636432487f9119096e24da15bc0f928d90ac67ab8231835e3eba10ac717010e117c027918b1a62193c10a87510d221bac3078521081d0456219845f0212051417c80f5037e050c043804f00ce032c06f829305720adc155923f21be35140b180c1022a040c894911f21aa442c25f8936828b03d40df806103de4f6c11691ef24120a4c15c8631022a447c86a910b225e12e40468f151391045607a81bf00c217b400890c92242023425e922d1fe104260df808708be07bc7e0911d02ca040c08493db267a08b486990e305260ae404680f31cc2131c89641098866117c88e80871f8225fc3dd935b275644947358143009e019c0608d33177103060f78ea305d225b410b81830c460fdc18b86f10a0e1a62043cd4b10620ac4043802b0062045408480c1028a05fc87c41459cd6045417481ef009e48fc06583211dbd0426027896d03de019c0b1816d247e43ec73b80cb11d2231c76f83170d1e294a060c0870222352c158883108be10cc0f7804f018240cc0d48f5f01f20a5c1fb8216818304040df82f9028a1eec9ad80f5022207bc25c83771eb2408c118408780ce07bc9dc82b110620be46a5845f0866013c191923f02c6351c04980d11dbe18c4043911d224a12fc42240878182021c049804f247e058c6b382b110620be46a5845f01ea042487740c181a23b7c31880910126013c91f8163056220c417c8d4b08be10cc0608d13108b107c4229179122634d481d4d139ebe06a48194109837e12e40089131021240ea191c04f03de019c68942b1809e07bc03382b1064612240878d13818a351a191cfe31a063fa2190cbcf042d0ac641882b106423fb46de8fe88643013c4b6806706421224087831f0646390c062814c856320c4027896d00ce0d9c1588489021e0c7c19180c5019a437c0a642b19a960a640e080f31062117c027896d03de019c6bf8ff51fde12e40328fe9056223a46b38edf062e0c2c30480c524920532158c04f01960ac491f84891fbe058c689808d245520c622f81ef00ce482441891350479352e6a5817f20a5352e22f905b20ca12e46e2804f12da07bc03387ab27ae48fc699904d05f2031406580e31e623b7c0448d4702020ba40878111022a3f4c8028d6b038a41a414d92629a8f271410b4d319a6234e26a2cfb31f863f047db8fa90532004269cc04f077134c68c5845f140d301e0be831527ad294e893860914a50a763978735180d090e0f6829d04850a160b782849a53133c72790290a0e35aa693c4cf090d34868b292428d0b0254752435183a60d443424d1d9f1a1c7a68bc6f71b5134561b083569a273fdc2f68ff495972b2c8b24d118a92151459340bb81760202682c067009a50ba680c2091a3133f62d18c0e99eb01442074cf389fe14ea672d17b1b19338e04682952511335e98082f2999b2a2c5498545150d33161048302994f22e469393aa994b16b4639c6bb095e03ec41d420f8d1e083c62b89c48aff15fc8d085750a4120ee257883b09512dae6528c730d062daa652c6810cfe2cfa5b9cb7316d619f466b4c8f8d02321633f8a6e84f71d4c62a827b0d7531d63aa85fe98df080c97a4c69a8461bac701487590ea27ba28ac1e30a8e145261ac3bd24d5300e0ea920697fb048c7034bed89ee2fb25fac6ff22792fc68e892e08bbf1c441de85df08612fb628f941717da37a24c1c1570306260c0178503022608f49774bed877a4ac25d9c4f71c0e505c49383bd0a3d296e2a289ee83f713dc70388330cd20fac52d8927123a07ec6544b7f8b6a0c025bec5cf13fd2dbe0b68e88841f083c3134b558062008c09f498382ae060c4c1820694b73254791813714b62472565d2b12245296e1de941694a749243c0420f9b8e083c317472998ae1ca2180c1950b2e0c02527c13116f9292e8ce892493b741b44f740e78252294a050c0e70141275634291b3033914e627f8538939b1bb417487289387333c3cc8ca693831e6456749b5954219e455245398a7216124a8c5c5015d1cb627f85d723c21c44396493ba73e2fb249cd3e10a490a7e151829f212114e627f8db5079e14e228cc519193924ce61e8799185d24c6098893086834f9c1a08d8d243a43122efc5df1cf924c61b691c48347068c2c54927826604d401a491f98fa46d211ac2e904690b1e08782c6802303d4008491382da24c2477c0f512a1086637b821891d70234a0d48e18e5e41c245dc5a11b5522e625f90b88ef711643bd43b789720eda0e4c5e50391088638a82208583025c16048918b5e4222427c1792319211e07293e890830b445bf483182f24f62416c039280120ae38a93c6901705a49d8480586624efa3dcc68b0f7120063888cc48ff713dca0647f58dca1b74a1447f18d164be23f6c5a11f291f9e1b2936a8fcb19f47ad47df8d02488a3e1c1691d651efe39c8f408f730d947e847b38b5a17fa3d8c36118e912762c9849c8f5f164c63447ad85ce31ba3ccc5a126611e5633092dc8f0713dc9c6819e8f0301648e5477d826e04ec02d8658846308c411782f9052644c23bdc03d20211de61ce8756887716048b74197832e10ec222843d086e3b320cbc1970ef211442248ed48ef3443422b8eca832f065c88747758b360f742a28e208ebf154c44891be8eb7175c2d391e525e6)))) (q (q (ReplayFast.packedGroup 6 0x268433f8693043e48341e983df115e226c4528e470c7a18fc0f4863309e600649ad8419098a06547de46338b2a15ec3ba8e8484bb15ec2758675188e310c30286d10df21a4c319921516d22e4c59782df2442097237cc60508e216542bd8e85241a16cc4578d3717260b7c38288b08da3181427583dd0af63cac3b688970df21c4c3c282df172519d633784eb0cea1c443b6467587ba19fc2bd8c410c061bf46db806d05be30cc7bc8b908cdf196c5594321984e306c2ca8c3b0cde30e43518369242a0d9c5c682df16d20c82337c4710cf613ac61e857b0c0e1bf43378693242a2e3416f86d1115619d411d8b69165119be238867b0b2a15ec742866f0b6622bc69b88b105be2e323c5c25d165d087e238821e8dc32f6c5f08bd717aa0f742cf867f17be11c43e486e11f891dd645885b305be34dc5c3433f8c0a15ec143878f0d260cfc123476d88e20f746b4876d043d1b863498d2517d50a1e2bd82871a4a3032350c6fd263915ee397857b0e62312234ccc21233630f2322c131184115ee399857b0e6230aa2bdc5d710ae1912126cbc90da61b841c0877306c2489445f819b033216942c2824d0d1215ea32ec70f17b9191639a873117bd183e2eb853a8b7f169c5fe45058e664542263c353240d12fe11591e680cf1af4363878a8037019c00d44858d12345a063c5530dfe031a23ec12d13d110d62d38e1e883f12e420c44178cf64c72207c73326f5102e16c8bf487db0b64399917280db19fc3ba406780da019c23343b98b2e3e3a1cbc89711424aac3ff881701dd0dde1b0847c869f2adc579865d15f10c8e37e86ff151d036637686e30dd21bbc32a8eb101b10c8661d8e8b16510c5e37a873b168249ba15cc6f72492146c3c042b78e22177c29e427d8c1a07bc314427b872e5082131c34f07160b2210fcf2b1c6e483210bc04d010108560d586b483970e141d240d181a23c6a0a7c74b0d65034679281af034e3c4205dc0871c0e43943a891270815021e20684090d1a449a006c067009e07bc4b6800d010202ec06280cb019a3b7c38b80d10c8a021c1de891d043e053a0d6c43904c505a688b911f086a44aa068c067009e07bc4b6800d0176020406280cb1dbe03443218cf1259e085c04381ad0e2e1894108894b0396105c17281688397019c02781ef12da003405d8081018a032c76f80d10c8633c49678217010e0fc49ae41ad87e649ea0b4c27b26310346027800d0102032c76f81ef01a202ea0a7d1eb018105360818f87097a0a6c350414986c60d5a0a2c7190a7a448c37386ef0181046e0468089011e3d0a060ce3926b9003600681ef010e07bc0604115924e148a06fc7390de2141c06f4109847a140494d40df8a0a00d2043c04f042e18249ee400d810e013c91f80cb1dbe07bc084804f010e48fc0658edf001a019c0f7819327ae037c3d58717259e25b464a814c8213182410b40df85d2351a043c1ef010e03068be8e4f0d71021e02781ef00ce00340c980c1010e117c0688d39138a190c4b68c950dce15ca068c1ef2316085a043c45f018207bc0338086818300340c9845f03de013c03380c1045a482415c81150771030610b814f1389021e89a8572801b03040068ff5180e43e2006c04f03de085c068808701820034049809101be3dd47e581ad1e1d037e02780c5247e0ae40ab89ba801b0fb406882b9137607bc7278643001a0424060804f12da019c4e280df1cda046c013927c81bf271472786431afe3252068c04f12da07bc0338145042a08bc97680d101be437c10b862319a105160f7920908be013c10b81158c46461a084c1ef009e04240a2822d01be085c1df8114828b0efc0f7804f042a08bc06f8217022b0fdc2434109877e013c03381ef1d46025c4b682b913764b3c48e8d2907ee34e2006c04f022a4cf404381ef042e00347a482150c8609f44b680671b8a3e4c798810927f5045699e8087009e07bc3d5821707ee0fb40068f49042a18c413e845f0182045425c86a5090e051447781571fed05162198861250a3eb47df81af1ec904567f78c0721dd040e25e84e48183021c22f843303de030408193db267a08b49eb91ef24120ae40b1905b0c6201840a484b9028a107c94281691f463ea408a8fb282d3241c82b41499f8244248968907098e1f72081c08708be10cc027896d03de019c17c81031f8244ac88e8e6b02d2512410b87bb07da18941fb935b2756449404b8ea3139a34a48c587fd045d040e17c845f086607bc0278067020645f47ac822f25da393c06880cb01be48fc0b1821707da0fdc4e284870202052489090dd219243fc25e80f7039624da0a4c149097201843dd926926b64eac86890e1220e045607b9484820710cc3188115020605163dd935b2635040e17c80c1010e3e4c833810302d2052208ac0c108be416a084c3ed0126271408f927c8183021c22f84330212051417c80c11eb218c408a85bf0f764d6c15b81af1ebe09dc96942b78c624c6a08acfc31f6e12e43ee8912818310cc22f8109028a0be40a1808703de013c08a8edf0c62085406087ab02c6085c0c183ed07ee36f43528487056e3f0c8a68fb6856f03d40df8103056d030606091f4856f16fc8bd8316818310cc22f8109028a045476f82150c620be407a81bf0286021c02780671a720fb431283f7056e48fc0b181831b7a) (q (ReplayFast.packedGroup 6 0x6c61c083610e2634dc0d892148033006455b412785aa1ada024c5a70b15006600c86f700920d841c08229024e1c4c69b92151a8206c6a188e4c824f012400c8b4906c223a41c08369045206c455888810af621a44688e2d11a6049a0d8cb490dee16ac12687b1036233e40cf8017127106c61c083610e6e174c3b981b1074d049e2bd8e65171d01261a1804904a20d0c024873700320d9424283d280930d0c2bd8845009208fc17c8d3711b60a1c2ce88df116e21a495587cf2362049c17085d701de30aa170cd370bae2c92093c2f9050e16744bd8bd70bba049a143cbd9164e0b8461986030cb608241cb861c847f01244228343003215ec14384f1047e16742b78709164a169c1a3456f8af62e2458184f90b4e420a11fcc25047e2e2a278c57b17ae2de444184f90737169c136412797b228bc2a981e3024d0a1e00c82a90d162f5c2db8286868f15ec59284f904d908fe442839a80930d0c2bd8a970cd60e1c69b921506d216cc34988db032a165c46f88b70c9221f4955889d0d961b3c2b78347011e01244ab8c41041237aa024c6cb128e2cb4595823f1f7a196c88284f10092187246dc38725f519ae54b83430af619ac0ca8597120e237c95593e706ce0da49b088d38af61c24595439b85be2c9c10488db0736234a483c57b1a022c0a46dcb27198a30c2335ca9700321bdc9d2858f032a0b441b2857b11be4aac483939c86870d0c3358897965219f461d466b8e6e00641a1867706ca236a1a1cbdb135200642bd8845185e0d0c594859d11be4aac44b8913184e13e42ee85a704da2e322eec7131a6e0cc433585dd08ea5062489c195286630ea44bcc2f0b3a28e444b948086870b6c00c86f70af60aa41b282d1274a309c2c7819511be4aac1a1890786ce0e9a474c67700321cdc68b83d3003219dc39b88db9a2e303c33d8c3a917f167498e45b78c061bf42db48b187a2048c70742398ba208e2457c195184d22ae3028d98914b0f44091852691430cc41d24897987a4b24617488583164f32441c59d17b122062d1859d181921d643a8881092612447a74881a1d212647a848759ea643cc24a90ea90af0e1c04d838a908b4de400c48358ba61f241d34019803220c61c0945f06c22004a1087fd88ea0e9a3e4c2d50f911f7616a82639002098a3e4c4750c8a46621bac375033e0bb4638424d8b8e093215cc0fb0159006e00d82b88d0b006c34241458036051206fc01b01bd030600d80c0822b006c08a41098036042218bc01b062d1eae00d8bb283f7006c0fd478180361e023c7c01b124d083e00d820e8e53006c3944185803606122e0c01b0b810f2e00d83ca8577006c15d478b8036453a3bac01b22b9098e00d82628edb006c72f472d80364ee2382c01b144d1be600d94528dc3006c93e46d18036322a34cc01b1b8d19d600d8c968717006c1c5465d803645d2322c01b1b5918ce00d8ea28c37006c7a5457180362f9a2b5c01b1239150600d8c788a2b006c4e345078036271227ec01b18c513ce00d8e708597006c16544c58036236a23ac01b23590f7e00d916a81c3006c0704035803600d21eac01b09f9091e34588fc8033006412387070de61cdc1ef85a909fe175c824870f07aa163497991e487bf1cb400c43d583a6067428389d4848f006412383038b521cb2123c01b152e00642bd83031346306c6048c210cfe168c45b8c1f0e22175c40082dd1f221c3c34982d5183a1cb4123865b0ea21d5411d9442860700642d083d51266175c387857b07a621a446883030d32311c1a78540860715ec1ef8303261212b21efcf8b15650f5600c85a50e590f4e33f867918250cfe348918286433d9c3608d1a8607152c23a8a5e85c7175c69b421f8d224b12036c5a50fb500665558a970032087c8e68aad00da0b8c5578e291286283a171cb8b0a2a250c516423980360dac34485d305961adc30d8dac843f08a410f8c1717aa306c6108b23032a082416d830311a60e6c60e421f80360064344821f10020b8c2a289ad04710b8e00d806d10021a244d382398d2e098a10fc2290af60c845ad821f184e30b4592868110d223447c58c290d4648548998b88843f08a454b823904522a5c1908b5b09d60b8c128821e864301b400c4239987a2cbc322820904710b8e74889da85c330c4a138b8a843f15ec10f947d0c91087e2bd88690c9223442d98f8b0e1e2e3c6208605043d097612e80a6850f23f4614425d804645ba128c6810cf22cb2093c57b10d2049c46885b31f16197211cc875098501b62d687da80331c9c0368c09181613ac6078bd30af6006438785b3182619e43244019982a13ac2c98c0f133626642bd8c110c06196c37e8c130cf24ba42a088c911be08e4143833f00920f54442883505c60b8434980190ae218f49ad93aa80db101c370832100da1a8c3878369242a0d9c71e82511856305c5c4859f05be2da47458b2484a30da41b386a3242a16541288c1f170e0b7c1e942518b2a1c3c2d986a309d6094462384710ad6220c5b488ab0f15094627583dd0b2a0da41c4870f0b661a8c90a857b16d2094455a84710c0a15ac863888104762c0c10fc2df0dfe22c2036c321043e305c6168c290cb61bf40368f611849087e190859504ba307c6108c1d0cb61bf410f9215170e0b7c164836707a73a2c5b48b22843f307c3028471133e) (ReplayFast.packedGroup 6 0x60c09a88e90102061a0b0c6f700920cc438b819307de119435293370d66058409a81330f16194425f864f06360f243c74465832611d46e083aa87df01241988193028a11d41f5c6a51bb60e920b0c7511c0d05166e083a28093012409d81448093392402481451a820444114877d07f50126024814502761a2435986a50d760b5412e83850452064c2d7816105ff47ec25941618b5e1bdc38b805b0a360fbc86f856b1ae635ac1934049828a509c60281230452385c1f588250df601243f98723119e2344436884f0cc20bfc5728c9f159d01261f5871700920e140af84f70dee509c1148e1701ba30140a281230326071c94b857302c21d442c786b322e60b5c323416189ee502c0b08704854b13e42d382a487d70514024926d08560fac232848d0b8501260a2804902750776352842f0c9d012627b81450d4e509c0a081c703ba376444180490bc5220e0e384f71e5a064c066842f07be3f943a8851e83bb05140a084f7284e1c5c0c991a51e5e14dc0ae842f026e11d40ee940a909f336c43446a7828a0fac09d45c391e64f5423243eb885613dc6c5884f0ae509760c984750d4e03820a2c1450d12064c1148d9b0d761acc16a86a501c20fac2d685fb0b9211fc344825d19490fae0a286891b361aec16a81930d661a9407083850d260faca1387170b8620943f98a3d0b66057c9e1853f0c960cba2e1c1450d121aec16a84078856486a0ebc67914f505161148407028a0b941bd85c30b8a075a2e1c02903220fea0a2c4070452385c1f59427032630142fe85b31bc605142e585cf104a11d42e1465d8326376c0e5865c880f101c1148e1707d6509c996901f104a1fcc80d4617879e516a280cad715da04c46e6440787d6101c0a283eb080e509c30b85010856486c3fac0c9019a178a280c3eb080e1c5c2158d8b0a6e140467a461787d6101c0c98617085613fc6c585d50bb215cc67a847527c620aa30bc3eb080e10ac66f43eb87d6383a1fdc2e506f6075a1f5c2291c4a0fec0f083eb0d1216bc63943eb87f60fac1148e170b66509c412872f1c0e40642c786170d650fee1f58717032613dc29b89ff203210bc48943eb9c1e064c1f583fb0ad618dc71289151c9247b43fa8882922b0fd471293ef03260fac1fd856b004e220e21582191106448a0ebcd411c9a4a440eb491388ea1aea483c6f70de21d1c29048ed99ce2122068cba101a123a637b819308c24bc41f586e0911f0fec4478468915f1bdc1ea86e08a4f0fec234804d0a4d223e0268522910b16143a686f0910710ac0c9815d25e21e2a43ece1720350e36193832b071a1e4a147c365051d0c7e3a586ba828b064c215846708c250dc97887b319ea123491f80331056140407e8145259e0c7c3ba48458dd614a432748259572198457a46438c96190c2b9815f063e1efc96c47f3922a19842a48ace8bdf1bec2c885b50bdd1ede375852d17551ec63c085248ee70fac01a476588561c640ab823d06624ad489184ff26a647b432747278b46346a35acd3709aa4852338d325092d1996172837b252a3502324c7350e1518760ae81448c33171466f426f8d0609ba30bc8950d2623c4866422b84562eaa301c545159d15be397873119b114e63988bfe8993043c19544c3870a03821a3c42b282d04e60888138868316842d18c088257153409543018b2613ac7fd92e084b346544348e2b2362186426140c395061924061825906820d1c1808aad06da15ec0ca8b7f072e19fc33c8681181a2084593847b86ca12121a3c36d185e2dfc1808c26868315ec5ed8bd911061c2458a82a917ae0734183c5b505b21bfc9b6856f11da23c430b90b084b32a0c32480c3152e0964180c4f11c4a20345cb4259955a0db418085b316cd08769b681cd86ce4bea061c6491506030c54b81cd288a07b416f836d0dfe0d1c1a0881b119e23c418383051c5a230c3b18143043a096460e434785be0db437f85450486206c46788f1060e0c1471688c30ec6050c10e8c3104b316cc1a34243a39e4dca0e6ca97039a090c1a185a30b422544604424385be0db437f824304b2305c2d283411036233c47883051c5a230c3b1821d183a16cc3498eb50a710d067c78679183d09661b6857b06020e5c2d9867f015e3022121c57b0a9a187416f836d0dfe206c46788f1060e0c1471688c30ec616cc3498341015e2da44148c8f0e85073660d8603119620948d8939e8187192454186ff1ba6233c4668823103219c41b682df1c96324c3c68305119650140c58195039a199406181ed8b42167460c40c383da08dc10e8143099216cc37f857b04b21c2c33f867904863f343f986310f6e11ec0618e3b0a7d199641194050af6306c7c18665187507366e988cf10465014465819503160b7c46688190dfe0db41828e4b192613243c681cd0b66179435a87270b4a36d2393c6ff0af60d0c12c870b0cf2090c2de888f0fe51ad68e7939f183519c654186491ba6233c8e7939f17a919ae3d78e27034e27ba324c019157118768e7939e8c07062c93288ae8bbb1d4435a45b78cf219c223ec54d08f913c61b691392556230c2d984f127cd15be2da876489e3062c8d24397832a165c1cb43d3826244f21cbc8df2556232a1a3c6931a410d0e2d08597182d0b867868252850f0b940ec81d5049b3544197423fa5220cba00cc7270031))) (q (ReplayFast.packedGroup 6 0x1bb437286eb0d0e1bd40c9866f0eda0272186c687215a18a42028e5d14ae04dc38c84f7120d04363438515021905d602486870ca214540358327085a048438d86f50326382c2a58cef02ea1ac409d8e9725f60c6418686f10c1618349a08e4d079e16340af92eb0799163634386f50b6235cc71943cd879a16343aa85d50ff905d609082290dc2320472d81210dc23204024806b0ca20c9c0ba86871c164cb421686290dda1b7c305821506ce0dec1e786708dc3012403581210ca20c9c0ba86871c16189c37686df0c16183410a837b079e0d9c36f932d085a19c697586710b1a175469f41758d0e145409d81748d630d9c1cf93031925027602486872686064c33782291cba1bd431386e50c1a1a643c08215013a14941b3837b0d4f163c338c6710d4d194603580490d0e08a432846a9a686064c31386eb0c1a0452353c72f15522acc55a849b155919c632f846515462dfc56e466f832618bc31484050d31194619885c10c871bb4328451584ea4d943174327941e197c50d4215864e08bc72782cd04290ca61ff8e41284507d61f890ac824307d438d80490172152c03586870dea064c09d83290cde04840ae85150c860fc420186230c3619c2321c6870a2a064c313869900aa12ac24fc49f0d65048638c86870dea064c2e190ad07e2100c2b58643024119be1cf8e328653012405c868702761c6c2a586f504520ca40ae851523d2397433786230f7e19c694886711c6519be34385150326189c34c80550cbb0bec94f84aa8a2b064c31783f10a290ca638c85c30652194672e8628881333c4719432986561024194464f83264d0c1ff8e1d0c4e192e306878e83eb012403581f48c8709f419745c38c162b2a090c56b006a030428181a102411706977827d195114de15593f688cb197c573442da62a2ae20fac1f508060fc419881570d0e064c2b587051952102613e92ec83eb0cc434394090c4e07d4110c6ed25dd01ae38d804918fe315402e86090e2e1a1c37a819303ba01ac110934309ee1b8486f83851225088638b86f50812382c4158221085a190c29b406b8e2e18240ee8c7f18aa01741ff83f108ca152c035827519dd01ae0c98c7f18aa01741f8856b0dea182438b8687179e325403587b706563c84a1a4465832615ac1988df9070a11922ccc5d30ee10fbe528868907de329229cc9bd015611a224dc67b08e2469a246ca510d12127c65244298cc24752210ce3b13cd0fbe3498fa4873346ac64a431b8b4a1d5a15ac67b1a35096616586ba83f707ec32d89f90aa6286a0fdca190aa62b920e8c65b13f21514568404983a207ec024815389aa17f2024c04903a2054c0fd82e506c20ad483985fc83a3074412c81531c9a350402482291a1a0b9439d82b509aa133c2698e150e32067c27f8884856b08a472682b51a82064c23a831f03621aba12cc04902a639347ac825916d21ae435982cd05aa1d44344824f004200bc05681371c0e0c6a0e8c04902a60dec7268f5905ca35040e888428637012490a83eb0e5e2da40a98e4d1eb2096409d864f14322b945608a4d063610840038683119e126c5a3886d193d0966172837b19d907e62ff84650bfa13545b6415382a607e40248e49070e09640a981f9070a0cc423285fd09aa0e620a9c1f91c9207e4024815303260e6412c8d370b8220d41d08dc084b308a43d983eb04b2286456083ef0a9a2b3a1f7c5a30df61cbc6e98d1b119e1a0c8e78b4726e62c6a12cc65b0b862b4450d854d04b10fae1f78af482a70cc40a9439983f607e212cc65b14362b0c2d1948083f74ddc35941f987320124114838706ce10a40fd869307d607e412c864a87931cd429c4399879201240a2842903f60e6411483ea87331bdc0c987370d5209ec23a86bb0ea20e621f5c049028a20fc21483eb15ea2b0450c8ae50aa6166c43e43eb8cb627e41f785c3091a51fc50d43c983f6064c1e486a904f611d46e083a684b30fbc397825887930124114842903f207ec34981930c9e0f245268af51e3a374c16682d5119e23348e7913907d650442ce859901c21ac49918c828b331a2406e8d3e84b3196c4fc83ef0b862b445518a1b0b3204b412c464f8cb627e43cc8ad087930f246478ac10d062d1c3cc8b5c88530cc40fd8429070a119426984d52569192e6498af4885307ec02484288b87196c3408a7888530cc42144501987e197c66a41fb8a020e140c986b3029e1ae416a839f03f611d22b9d1a5099a0a920fdc049028a07ec293c427243507ee3a88745009205140c981fb0092260c0a245018a02012490a86b30d12051460287510e8a19dc0a7857307331c64703852707324fca2b9c049063514066ed88a0897f13bc246c65b0b462b0a1f7c65b15f50fae5d089f925ea2fea1e4d32d03f20c6c80d86bd0d9246f4510431ba65a07e480d850083f306f432d81619b0628620a2c7950cde1e54558404980920cc40a2838508ca1a9435987510bfe01241988145070a1194217814502c20124198838508ca1a943598689265a19dc1b394270792209447385b30e2e499a0a9cc750749051638b8049066205840a282d5059a064c18d80e102a60e9499d8329064a1d243a781f907d62d54682818687d7054c0c143c98eca012218dc04906620faa0b0c0490662058406480dd070a054c1d2865d064a4d4c99d87490c96) (q (ReplayFast.packedGroup 6 0x31e345864f0cc20c9c24e80c7155d030e12880c30b4605d455440c384a2030c0ee81070b560ca40ba81ef0af6046e434826d23621bac6279348820f05d455a817504a2220419482d903de0774061868726860ad437e857b0a1201ac44a886922e611b440d91b10246041c2748309269238942918203008a122c1e889bd10e219bc306934102360e6c1028129088e288a102c57b119221641028215094249da1cdc129088e28ca194c1750939094629080c3856a196c0ba857b03ba01ac024871b0032030c1288c3b171a140416c8b4919fa303c236849b09d20e6c61342b582ea15ec0ee806b00922e3c6208b2b0eda0b6415a8687065230442d19173024604a47128a3b18521aa423883d101690ca6024806b03ba05d46208521056b2cac5c7857b187210242c788aa82eb197c0ee806b0092064c27a868b02ea16ac2378c57268619843b283d515ee2a3c56186e10e621bfc33d85a3064e155468d417580d6051419481750cbe01242328af7151e2b0c2ce87310dfe0ad2194c68b065113d60ee806b08de144c33084f508aa113c32f8af70e62175227ac06b03ba11bc28984f50cc21bfc32f806b15ee29e456187310cfa1c9a330c68707fe3c748b0932512a5144e03584f50dfe144a30dc7230c36233a290c0b903b9144e32f846515ee29e439888f889eb197c0248a8e888f05442e141dd80d6334c223857b03ba127455a82d90f6615f433d8aa883bb111c03581dc8163168409880b088df01ac0a2444780d6334c03580490cbe15248808a8e88132e3c4698c38842b11c423784f483db0f4410a41dd99a607b49988aae80d708a40ee806a84d30a9471241ef83de2c8433d8b2c83df19f43418c1280d709a403581ef00921c6c0618b490812168c55444098af62ac43848a6c84a3094444b437f8d22345a1bac1d506e90c8675f8ec3088e43b2135c78f1c0d09a6114826903bb07bc63f840518aa064c34386090dee012438a84f71c66077499e8cf1175e397452b85210ee909a6330826908aa113c13587b305bf29dc5788ac10e6227da135c54f0cc22b92134c66104d229dc57887310cfa3a4c2d1859d15821ecc57242698cc21df210ac3210d8e144a0f7c26b18aa080c9ba86870dea0124134822903de308c5c38c1f164608549a48b86842b19f42bd880d102e4aac3a180370b1e3e5c5ea41ef84d6315463f805d0c120dfc134826b18aa31fc02e93750c1201248f48211042a07bc92186930e521c742a287b3186e2e2c4988bd884d308a413587b70f6209ac62a9375009249e41018ad708122a1c5698a7115361bec1b680370cfa08ec16f882710521fac74587cf11ee163c134876308220af434993708f6315243d847b798aa31fc02e860906ff1a1c37a8f9706c2295c9ab8e5d23d2238c68a821506fe33ea3d8c22904d6315463f86870e5201741b0873b0dea064c52b93571cba1dd48c28d1509fe1e2e0e98cf88e5309ac63f83d126ea0124394826b18aa080c52e4729980a2a44534867d0b4204c4715409d813a0a2224ec049150509ae39480190cc209ac2a4854f235e3232135c7290032198402488fd0d4646bc33b868905ba09ac79c8e93174a2f1c5dd8b99093a2ec2096c6ff05b204b42a690308eff0b642be472984521ca23bec04915191ca641286fb0e5e1ca4330806b159e2bc453b82d90cfa15f2394c06b15622aac5368ab5217e1c22035c04915061984546404980d601240c9867184f620041ca86ad01c11866281830c872b0e54355902683f30fcc0fc45c987fe51622ddc5d70b7506460c892f30c3116363478728891b188c060420f8e622bfa0fcc609080a22ba035c04900d612340c981f9041e16340248687091a281c38b8c550a2a362a2c6c6870a06057479385278b9634fa0fcc04900d612342c6867101ba149c19881f88b4b16942e446e18f1e477a246c06b0092123434386b30d7616ac16a86e10ce213542fd45c98b9217ea3b2c01f080a1d9433746e18d0e1a94370825c849b043c088824c8edb310433e8b2a8ecb4d0c37a81930c4e1bac37286df0f611c1618681368dc313dc5be461b8e622254a2b867d14dd1236114848c8bab197c53c89f715851236024806b0d0e175424686e10066186a370c0490d0e01ac2ea848d1c161acc81e8d3f0b96279a30dc02304224cfa2eacc5523d2315434386bb264a31fc02e87190c12077437a8193042a186c4b38ca48b8320cc2d385c10a750f2e0ed85e280d70f2c03585d50a4f03342934337845e393c19b46b18d0e064c31793170a0d175602485d50ce11a9e3538acd0aa6284a353c545211519c63438d3e8ca30fe435445c183b63cba1e5c0490baa01ac198868703260f2c2e045d5809201ac114858d8d0e281c1fe8c550e2e084413e89788a43339c719451588be0034830442d966e151459943cd814e4c9483b431989da1b7c37286eb061e22cc34386f504521acc69f889f09a648d2186c71926c5085634390ad0efe18a20bac54f08c904866ec8028813b4ca4146406b80d60124343865102ea0274090831125f60c3437582151a56188c291421580920574337412180920c9c2e180490d0e14546bc8193268642b4202810d8ad63c8a04ec04900d60484328832702ea0434114842d061a1bac37686df0c1a08541b3837b013a043c71286a70a410276024860d0dbe) (ReplayFast.packedGroup 6 0x82a29cc7310a71187e27c92ad2349186e712865902460f4492245e18cfa19ec51243d385b20f4a2eac6090431171e8b780288b8719ec53745738b3a39ba2b8c59b09590d7e6d8835e8a7319f4a28452197ca2c7228dc33128310e3e30485c2824f1a240934287871e0a1a1a7c715108908e61c08856828b171c11c4103828a0d3a07bc0f70205089e35e8226816f12ec05b44bf81ea12fa1ebc0ed07ad131e0e984c683eb182c0fa44fb89f62242289c3532861142e39887888a0f12dc49440b58b4602d2280c061260d0f0e14d83c289eb0d943f844e985561b12113c73d044d03ce079928c801f070c00740b7838602da267c5951d090d6e1ad86d0897f12e43d244a18e6a3462152c2a51d5d127ea3086f8893b31f433a42a5a3ae34442a78b4482830a9424380dd028215ca237c6f11aae146c9b7446d8a92155452a44678b2e2fe2232c5971965111e6028e6e884f1674584412b80d61cd435e86c70e622fbc0958a308813389c0d387ae880f165c62643f58b424c9a1eac5a728f50f362b883a4842b16745dd41fb8b462b020ccc5a3173101ae114806a81ff0fe44a940d18dfe1bf45e240c38332030c2c486ef20e5030e0cc858a81670d94345809c80eb1c4407087930bc214ea035c21501664de4035807501660854068883f0326030c0fd853904c601ee16a807b01fd030e0358075042a20fc06183d50dfe1b2440783cc87ab12fc70b8e9301850f3639987311e72196c65d439ba84219141644215816608540c983278d5a098a18cc7350e622a9217dc687061e0fdc2768f1d264a182c17d4215842a02cc0c985ff18ea1d442fe86b305bf1dac41a421580ea085470b83270b3a074406186ff1a361cc457b865b15e108560598f1d03261f720bac507215902ce03a80b30bfe1d44063c5fd0c261aca059c0c700d60344059807507d502ce063807500d6085441f80b301a34e641fc8e110c1a231c4a940b38e5e0c9c1368e17112a23c4059817507a2034432d8af105be179c59e41759c2e1cbc43491b1172e383a068c72f15de1c2453c40b39c2e05d405980d0842b01ac03a80c7042a09b40248bcd0735030e06180d0842b1a2424f913a841f1cc48e18545199d07b665185451995031e10a80c7042a083c1b0873b00ea01ac0e884110b1e0c642d883cd04061cbc024871b03da33321e6c871262e1ac4376819b17350ca65de8545174d085603a8329042a4cb40248bcd0c362bfa10ac06b0d123c7469f86b307d6133c10a4329809201d45e68329265a0e6e80d861b158a1a0c53d4329841e0d8403a86891e3a366c69f86b305aa135426784d30d2620ec2d48c9306ce247c948853e80ab01541e6420f80ea083c0e886870d4e01ac1948d3f0d66109c26a908d08cd031e0638aec865301ac107807503a20c6429c86871a7e1acc21384d508ce14fc8d483cf1ad907460e88603064d083e03a820f265a30140248bcd0e46233c44a932d16664cc459b432793f22b92107c07500922f3403586891e3a1acc69f82d50d26133c41d858f041e085618783f7264a12aa107c3eb042a083c80d42ff82aa08f2179c5a10b46316215ac5a10b3a2e8a136c5a30b3a2afa0a6c0f70299097612e8b0b0cf22c3a12ec67d0d022f1a128c0590069085608d80490e3605d4068867d199a346a107cc9306da26d2102c6cb0c3d07b69a4881714ba10b43a141dda03a2d1c33e8c9880eb01ac95f807483af16842d18b94820f1c544bc40d98cfa2b1203ac07501b216742d18a750f6629ba06cc06b01b2041c2d085970b462b3c56d8e3f1581041e035810703ae1bfc2c7873f041222ac28587ee83af168c56241078f6620fc077c5a10b3a2b3206cc06b009216842d18107107e2a1203ac0751c2e03640eb8a7681b301ac33e86810f6620fc6619331193101d603a80d10dfe01ac0248a7701de29ec43488df05b218148d8857d0f0a401c53884e9141209b43a380d881a3012453440c3818601aa03ac0d100ea03bc43487092362401c50c407580ea034403581dd01de0b64024886923620bcc091931301b31bdc0c984f7085619a411e80d902a21dd20eec1dd15e22b1456982d902620f7466b41dd8e6221a48d8939f0e122b3a077c7350e62046c552838106d1034603a806b02ea030c059c7310e8620a43ff8869113646c402480d1020e1cc45468a850412181407780b305e2187c17b8a81046e0b5c1e8812306c246141ab85230cb21e2a068c0491d562a32061c213009214e45468a850412027c79b4075818601ac78e82d5080e1a2447e811b112a23c40358a510d4a3c7416a825d0d261ecc74980d10b5e0fd417f807481a3084c2158d8b02aa08f429f92f125a6140c2d981d5027e433406880c78a8a2b5a061c1750d1223f408d806b14a21a4c02488df1146030c5a4913b08d6031a08dc72f041d030e3d980490e36041c66680c2820f012454340c382ea1cc4434886f03da05d439888df11461a240358a510d4a3c7416a825d0d26012408d80c3020d05d60248a90823712ac9698d8a820f11ac06383611201031e7e2867304762e02061c06b00921b6c21580d880d705d42bd81dd00d6030c345846f018e127455485a3156a19ec08385ab0235041e2d1849d05b21bfc557810727360c9a083c49d2686315c2bd819310d246c43549349080a080c01a84472849))))) (q (q (q (ReplayFast.packedGroup 6 0x49c2100c007008a393463b8c810ec9001e62a800683f34d9430486f5109207e410d82e70401086e38b821b1a0e094c3ae82e103fa216c296943486270b943df83fa8153128c3478365052213d401093050151001e0228007062618f41d5864f8eaa0e8a31ec313000e011431e8045100a001c31f8bed0b4e17d231fc5ab17d918f61c3866d17d917d627b871902ae3cba2f0c33105ca0dec6a0864f047e169c1d14313808a0cc400383130bc20e1c1d34313808a0cc400383130bc31d5402283a389ee381ca0583a286270e9c02285e1000e0e1418883130d0e504c27b8f2e8bc30114198850d000d170e343924b2615166629092990bc1158633e86831589143670487fb09ee0e8e0e38704815b128c05641eb86c20dec1d14007808a10d400380ada62e13d2003c045086a001c0749419262e094c34380ac81d34c5c97786ed10e1001e343804506624c5c1298007137a18ba056c0ad000f04ec0358f4513da001c7cc8fa11f4e07ac14a80e90586200c94990352671128e1bd92fa886b0d841fac37b074d0f4e19883aa865b055c0c142fd85fa0cb465143c18df6343c467886d07e90c8e2a58a4b06623ff2105c3c11869054e1c383a4808b082c0228de3008a054c599806b250e2b5c34386ad1b3a0c8a0a9c15304171ee40ebc6ad130a254a0a9c3d30a8a011410581d700d610d4356815312e6098c184443582a62cda1e9c0450416075c97b43b582620cb67858df70e3d09fe0358e6e82a7315434386bb10e21ab46cd86b304521b7c0a986af0472518c13f43238472518c1cd4309a50e2bb213fc5990f91082e03583d283d304c44f8412582621e644f88731177d011607f806b094631541918721119e03642a780450869036655494571569011606c82a91c9209b402281250a1a2af2092c04500d603642518e4904162032022cc55064601ac39088cd10320b6418488cf239e036412b86151ffe4d24022832d158604945b489210e4223544538693158a181c462863f0c7a0ed40f4827e865b0364251867b156a082e0358c5506461c8446791cf024a401c9a48fff008a0b6446b8893119a206412b86150bea077c97d836719421e340f4820b065a1f5a251ce4900d62a2c55f86ff0e42233ca2b8ae881b3392406c806b0d0e3154191826d0e42233c251854f0af6215a251cb370b86225206cc06b18aa0c8c38f88cf01b229bca2b8a7a81b301ac62a83230e3e233c06c8435950a515c54840d99c9201ac62a83230e3e233c06c91cf1ffe048c429868704da213c40687330e6a1cc421a83d10b86128c55e85611531128e26d84a28b871cd43998ad9153e15861b0941283df153c0f74435886a2b7a06ccb3701b2170c53d40d98e7a158406c4857955e29b42b08aa8909f39bc2568a8b0a9e2a0a422c69910e1210e96a939e901b15ec4408e6e8f4b15143d2403795122b7c5718a73006e2a72327cf591be502b60568e5110190fd61fa864f16663da459a867b16ad20d659c8e6e88db11b4611854d147d20ae0f78549166517862f08a2a8cc31bec397930d263a233c415870b190914862908be50cc120ae53b8683158106f60de8e6e80270254009482796c219e45ae46a191fe246a009c1930122004a0dec6a10379004e00993b4904b28643af8ae4825f08ec745812f0a15206e73783292639203e0918e1c84df09bc53e480d85721ada0bac69902e90bee3438d9d05f5177632284750bb91ffe06e819c8c9f2ccc341867d1ed2317a282c59d0c9d12ce27f92c6895313ac28242bb806a0aec087853a880f12cc02980a70952033494043f59b261c7c1fa85a1080e233a034c03d00d11ff635f92e68fe716842cb8b4286531bf437f83288fe319fc3a147ef851631723cec4ad0d89037e0118033012e037c3ce47dda88a510464d41ad8e5e377a0b4c16912e21f7488a843d222105a60b481ad222610fc88747dd889210dc88e47cf9b0e0a222f9c5f312b22532112c9630476265a033c06704490c6e39c831a8f6f165c2ce8c5a8f633dcc6c88358841f1cbc10747a58a9a29823c9c73518011e2e026915e881b103422547859b422302393c7470e721d1401390df0e4d1df63be853a8883124c653440d888210321a1c54906861e123c4c3bd22fd112e3c4844b08b6113c22a8ecc8f13112c3c4845108923b923c4ced108ae44523c2d28708d91df606e8d8e8eeb00c4206476d8ae62b9222cc51f0ea218b2229c453143e153c50b44538aaa1544575444d830640fa225c45908a6112c2268ee688a73b8c229912a8ecb1a1c306862c82df428c0b78fd68ec74ff45b44459a22e444c22c8ece8e7f0b341cf824f1a291ca602d840c8b0726ac4ce897b1292160c4d2472789661e72220c3bd118109c61388d4886430c8476390f9088243ba38ecac708e22b82384d0f1215218e487e45fb832a20821a1ca490aaa0d0a086c699021905160a285fa880f515c20346f98b42165c64146e18b2e32b2112c2251b251b4639a8868816b0f4405a4133896245a47018133026a1a62363c1231c211b164e98ba48d6319e433d8b988d5304c45a546a782622b4a352d39f15a50afe39088cf11a2226415f460f89fe1c44307468b8e6a12b233ac02909fe507a1e9c6ff07a519ce4a58eb68cdf19f473746698d16404a330c67b162d197e7bb89b28c9f165c655427f84fe) (q (ReplayFast.packedGroup 6 0x49c35b883b090211d217ec5970b3a2d42179c40914b50b9e0d38e26836701ac173812b040606cc33c921717390b9e035812b0406512a170c72f0f250afe2058bba85730f7428b40ad815a229414340ad857e1afc35e834480cf04c40334085815a02142ff875507550a1e4f886bd0d9244f20a2c5ad028909fe2d3861e84db00c430c42698e72463c013873709a2094e8ab83ca849b1cc424d424189ee170211fc735072d08d61a68512844f03d4691421b8762141a059c2d10165083e176824c836306c46a042018a6e0cba095c06b025507ee3ce8e6e83f315241da41eb8dee31ea095c2290256001c0fc81eb03f6509c70b820104da0c646dd8e6514f10806a138d37242a1c4c1b094731c9a350414382350c8a144c3fc819f0e9a16ea0fdc12b1ef207ae0f581f90256001c4188e1704da36ec535868b14d107e6095800703d607e469b85b3070e509c41286530a3507e600381eb09de04ac4188e1715421a2c54641eb9ec204aa0dec8f5119e23341e8938e825708a4095419185a24c0c2db412b825606440de80491b7629fa0ebc2270ffa4c720dec191025601242008a6f0cfe4eea0c8c00715ea04ac00380490df61cbc70b81fb263904ae035812b000e064470b81bd08021cbc53a8a6f0ae229a20c8c191037904ae0038e4903ae2b5c53f8af515922a541ee812b201618820ebcde30cc106f653f8dbb15e906465728ac10b361982095ca7f26962bd208ac7d51a7503a604980970b11031e0ae8240808b13dc08a402587a2254a009c6e50c59001e00380ff004a004c719839f008a0dec1c1806b0d0e075c16892a701d100960228013000e38cc1cf89828027001c07f8c55018e011409582e30b621cdc37a86870d5a098c0128d73002504ae063812b0322083c996806b03ae1ee421681bc8257031c99680450dea07ac0fc8609224e509433b8313025609fa0fcc1eb008a01ac0fc81d7262e0e543dc824f043507e60f580c7265a0114035887103ae4c5c01286ed0f72094c39f843483d7031c996806b0322449c73a86771cdd06460228331004b1a1c4389317066e0092063c0c7008903a609d90c301d1031e7bc80c682830b4471940c78d0e315406340e993da3eba056c3311305001e0a0804501521ad469b92150e260e1c39b80070dea1c6c3438c55015a03a416a895310e213a41ae85df0dda3434012832311820cbc72683a11ae6504c2c181d90bb903a662a8141008a02a439b800700d61c6c0f780e903d6242421a875b074604344eb858f04d103a662a854b066203a20a0c0451ef202a605482d1028106262a7823e821b13dc1f9830d02190506054868718aa0b340a080dd0d5e1aca0a0c0450322001c10081f918aa0e8c2c7874703120504602871909ee24240f7806b1e5e057408682699c1e048c4f8423f8aaa2982086c40507e604320a0c2691c4a19641df8140840307e4022819118aa0cc434382b906622fb41008755039507e60c8804503f216ac62a83a283f3315431f4191800e0114035871b105607ac0c8854a83d701140ab81ab871e21c2054c0450356315405441ab8356001c02281eb047e24240c484f703f20e8c3aa82e1075507e630481f908b10b8638c84f718aa170c1d182690eaa0e9c1c283111e5d062638c873b05ca0d840c485d50bc108fe0f58045035610d470487fb20fe143409b802b03f107ae02281ab100a39240f58201a82e17d4979826883df07bc59b41eb866207aa0d5c1ab0d1e0d94144804504024c5c3b1420186ca0fd20d5c71b008a001c100823f265a32442a582a517d60cc40ab82db071e3a2c1b381ab0c5108fe0228007105601ac11f8191832211b49438343068108fe63a83d284030b941bd8e4d1a82341c1008d090a95080638c8191047d001e62a8006810b055c196878b030d001e00382d10109062639d82e506c20dec58686df1e4502161008007008a1bd434382d5010a1cdc1c387131a6e1ad44a9887109d21014376860d004a0cbc39f8d730fc2076435085dc810b062400382d5010a1a1c100804500d61bd417082b904a6163c0c7877905cd094e129844685cf01ac0c48007008a0804170864f0749094e59c86fb04a50b8634386f5073e0e84a098b05103e009c3ab858f05c20b9c37d883485cf094c6c942e187421c642f04221866212d20c4c045000e0804198868704420cc416a835d17da14740c442b986c20dec7268d412826341c94883248403001c1688200843704ec86a908f1ed63f0c12f89ec84030114003821b05c20b9c09d820105721a1c98b82cd0c5a08bc9c983cf092d0b9e170821b008a1a1c110d317044218b2170c2010436011431586df000e0e7c37286f50dd614dc376832f079e0cc409d82b9092d086e10d800719020b9c17e919d1496080434382cd26ca08bc677930f0572011437a82f305c21de2179c04505f20c941e782f285fb0b9c5258007008a0b541ae8ffc85e7428c81590c107d2439a173c21b233a292c1008007008a0cc49b28cef0742011415c841105c316c424b819d0aea15e44ff42538ac2166210dc2531902292c1008007008a0b34117821b073a0094438421b8d0e0f44022806b0dea0e9418d838713ae0f04179832d0435094e1e88201000e0114198839f0742011403586f50d0e0c6c58289d7004e0f04208858f1ef2086e03582fd10a2) (ReplayFast.packedGroup 6 0x427c1e280bd1e7a03e407d8eb7212a0a6c28d90a910c2349c95b8159894a056484d40bda14a428425d80bd0f46219c28d40bda14a01cc02e909f078a031405e8eb701fa4254820829b052a42a48488d27091e463c02081af0b5241ac7cd940703e2094205ec05d213e02f485084bb0ac6038c26b87910f36221c43387bc89af410401c8563098d017685084bb0ac6135c430885f256e347c3cf805d212a03ec07e8f3d20823adc01c84c7878e428a02ec563214237b46f8829905360a5484c90a9212215c479e8493008241ac0f884c7213601744168eb70ae6159e2889040898f3c4c2af8567098e403a2b9c0cd018a0ef422f8035086245fc32092488ae3424485080f91d6e429c3bd906b04ee465a26bc5632142038c26f84931e7a03ec800909480e7428485284bb09ae3cf407c851b1d6e4104850856301c601cc2b6c177214501ce02f886110ba4adc007800300e5146e2b190a101c6139226bd041214a070c04490a10976158c071856d109a135c42e855f09be123c249851a8adb17f44954563a142428c2b0c455214d151e7cd85378692427a28dd159213d10fe21f90a688b7116c85343498352403c08883488a2f403c0808eba8a2706a48074511835e3e6a286d0411d6e0a0c0b88d8f1f35141e42e901489f7356c6ac875689eb01246dd41e38dca48ec34781f5284a189c1fb81e309e34c9471941e38e92078c040866701961b5414641e38e724a84013c02711da36f40c741b98252078c0dc44e98d0621a2264c6f50c5a1d1437840e7949a00dc07344b58262305a225c7850895128e01d890c88d716049e2443980424fd220ac1a91ead0eee1098de5067b31b4579407d804600cc251807d099223b40118031006611ac3198cf716f610e40a3407d8046128c0c7873b152e008c2518033096a13243d387390dca1b74967839f0776339c03e84150fd6463c67b833d0caa18e4168882104762caa264c7451a5a4d1c11644b58046051c251c7370e76252c04080cd23e21c9a24dc74312b64c72182c703060a207446144018092100224bc06b250d080636f86ed04024cea236c6872552349c628444388862c42233ca1f1a3a2832232c1f30ac5111e0768076886b043c6ab878083af01240eb442d80d6482a213d03d0d6509362ca824c85030824140440984061282201d24707d3080c1f443f58dfe4d2440b88d907e301ac39043e9861e04aa1e9c52f0a5245c21e6c4b70922350a1e5c03f00e64e0c076904487833a5c67483c10f8605cc74d43c199d22dbc74643ab803e1dd21d0c5a114250e760e381370ad613221cbcc69000d0e568b48006844b0894501426f84de2b1a063c7190ad6031c01a420d8d1e1834106862c843f1ce42d4821e86231c64188438588ea146a1b6c3f91c89009646488731f76151c84b820300490d3634393991c224d0c32540ad826202b443589ee826704cc00343458e5e1ccc65c40c18c4e18a402e80c086870fc4201856a868304c464e43378bfe17f463a93c916da0e9416a84c4810b3924042432d8b3a2baa194c13115a90c960988b4c82a70d940a9432389ee1eb43d54319841229ea189c20914110c46174935e860f071c27d42e78b461eda15ac597142909260ab9215070e47745e0935325a25052123c0db01ba1aba0f4c7a5197d07362ed919e83931b7492841bd842604aa092c5b505ce15b2056c1950f5d00de03580370366073433c81250dee16bc0e481bd0d22460c0f486ff1786167405641e9839206cc0de8691024a16bc37b9183006e073433c88f507a206cc2d780ad0cb211920dec12503662d240e481b3024a16bc0e686791b7606f437f8427015906f60e681c91b76049433c8731037a22fc58c41c9836604942d786f7039a00dc0f4869106ca460c31a831b036616bc33c80ad08ce06f42cb81c8837b181433c81bd0e4107a60929379062105161b0838118fa1cec12486d317920b7c3b74125839a19e43988145024a1bfc45f8307159904960a281cd0cf21cc438d82b5024a2e8c6668572824b19e409241458366091c0a2803715ae073418386790e622a1c2d081e8860f1bfc33c8731095a3a6428888f4848f073433c8731048e36ec18386ff05b222fc2be8b44860f2c243cc8b06848f1ecc0d941cd806e06cc1898691039a16bc37b918317a217dc5fe8e98839b0c4c01b83071386091c0e688ce848f1c943908247065107360d991cf0d4a0732183c037060e1bfc3538e98862736ec53d4311806e0c447ec9216862336ec58943079ec22f420c8c3650d2206420e6c365177e1e645d48b4905520dfc5c185fb176900de01b8b690d2607344724127906e35da01bd30d119e473c0d9803706220c4c30a812708020bf4943867904ba209c5ab836d060d0c4601b81b3261a233c8e7831106272d24189930d119e1cbc7c188950b3a432a189c61504ba4e7c80e4311a61a233c8e788cd0e5e049c20083111f06225421384f10b3a2d12188c61504ba4e7c278901c824f4c34467872f08022c7458c867928a100de0d986890b5a0dac1888693024e1adc186883b06264c3446788230c2a0c6401b83b9032a232c12e40378eb200da189c0291f2e0c4c8b786db00661cfa18cd30d119e208c3ac872f006e165c38592870cf22c72189c02906c213341e64311836648bc2d980ae861b16941b585ad0d12))) (q (ReplayFast.packedGroup 6 0xf400190a70326010441f872b052e3cf402e84250f1e01a443d8797108e3adc22f8659106641043a885ed0ca2014a034c03d1bda37c42ab85590bce04ac1e990a480bb4284001883f052e3cf407584332146142401e909d097241042f6855710f20b12029c7d922b221d46358c65009206ca020c83f00a60fe485390a100061cac90d8003130a3cf401e842b0082290c523865b1489014e85190a1007a426c32c846122b2427c2488a4100a317b482040439b1a403a01ed04102c6000c2b68eb7007a3f5c0b289e51f3500f62b68eb70006428c0b984891f35003e09b805303523cf2002c49309bd000e06280c9001e1b8c82080051e7a03e475b800302c605c42868f9b00a60e72001c0051e7a03e475b8003214a41048508563088e03543cd4005807a3e6c8208005019206a40ac403d835e4102002c005201e00f405e8f3c807b000c0078005234a403c82081a71f36044c4914005a142000c85284bb001e032408e8351033a42641aa82e5039e42440028f3d01f203ec75b9095208223ac2f587d30cae058c2864005801e0474064819d06aa4244046835121320a7c00190a5039e4284071803d1d6e41042f58005035e07947cd8163009a358201ed0a10006429425d856300725222002c003214a42842b181148007003c85080052136000c01e8eb727061e443cd923724ae219c1db909d0a62428c7eb8d8d201e047482085ed079a3aec84f403d8006001484d8563214203f407c803d212a3cf4820909d0112126429890a31fae17b403081bf035e0f0c7cd90a9009a010c3d0926910f236342ab900f0a1240e2021c00f0dc642846f681050352095c12d900f212208d48d040038006410401e909d0a62428c0b68fd6807b001484d80f900e63cf2001c163000a426c00790a11d6e00f484e84b9050604643da90a3063a010c84c80031e7900f6298816e800b428401e84b9096e427484f85311fae00140348eb702de410475b80510f22495c46e8d8d0a2d014675b8563088d0016850803d097242742988fd72146038c0288eb7000a410493485ed0fa23fc201ed0a300ba014475b803d02ee4102028c00f0dc61bbc2b190a1018a03f40289095208217b405f853d077a117c2a0856b256247c431887590ed6053485440bfa08203e479e800f0dc61bbc18e81190a62489c0bc8510807b0174007856321423adc82085ed007a3f5c18e81190a62042c84e805b1fe621ec2ab8509027d00f68509041000a1eec4339014800b41040df85632142038c46e800500790176820909900ba3adc034c0fd075101760e080031e7a158c85080e3007200f485140038ac6428407180f901f63adc84a90410382428c01e800301e500f62f6817725720f1a007d0a1001e01a479e80bf213600f46f68df1097a12e425b90a9213a427c294852f094a3f3a01ed0a300ba3adc8208177214217b448680bf2136410402e8eb7001e42840628ded1be2001401d803d1f3641ac128909d07ae3f5c299852b08690946820805d1d6e428c007856301c614c47eb81bf050903ce02f80f30a0d02fe851805d1d6e41040bb90a10bda158c1e587970f361f4c433851b017e195a034c0692081089e25b909e80d3017475b80392146003c2b190a10bda0f1c3cd88670352403c113909b04a2123c249806884a3158c85080e3019206bc26f8f9b096e14da113c05d1d6e428c01c8563078e1e6c43390a10bda003c06483cd035e151a02ed0a3001e158c85080e3019203e479e90410bda017484d8499035e06a47cd900f0692005c093d09f0abe12dc0938f1281bf14c47eb405d80ba427407e800f1bda37c41de845f256214a432386b880bb03e479e90412146003c85080df213601742478493213e0efc235851280bb428482090a3001e12fc42f8d1f01f23cf482081af1f36032402e81a90abe056600b900e81bf410407c8f3d2142126482584be80e703f435c8065214212e424c81592132158c07180df23da179403984de82b3410407e90950112158c85080e3053207041b740dfa14212642b1855f017a403c2c08ca7213d02f60d4904080e7218494283b680d34fc484f405d819206bc45c8546801f4284852800f0bd64102020c49325e6427a007d0a500ba42740078f3d2082022403290a10ac6089c03490a10976158c0398eb701fa425414c82952132424428d886110be4a143cf80412756427a020d0a1017a010483581f127fa0d4c28940bd891e126469383bf213501ce0e190a10976158c07180cd00e6218444484df091e124c24c909f21360f8c81440738072158c95b84c680d342a482080650ac642840348d3b10c2217403988870d3602da039c563250a198a034d041011242842b18226801f017484e90a5001e429484f83b32082070c07d909500ca428425d856301c601a4848916d19c501a684f80f92142032c039806904ee35c2034ceb700d241aa039c3b3214212ec2b190aa801f03ec84a90a10976158c071800f0f221e6c91b886700e6137c07b83ad091e349c854400fa14212ec2b180e3001e1392039c563214212ec20c400fa082019485084bb0ac6218442e928500e64814007407381f6425407c8eb7214203346f6829905360a5484c90a9212201cc24387f91f8e00cc1d680df04f24ff42b287690c620aca039c0f91d6e0564850405da142429425d807300ba) (q (ReplayFast.packedGroup 6 0x20240288f3d0122012c0d380a7201e095c0ea80e1055e0b0c84a403f80be00fa00ac06f2146429400a845b1d6e014c850401580fe426415381c1214601a484f808f000a3e6c00a8eb700be00ec076803fa3fa0f1a00ac015213601fc84c82a721464294002803f213a01948508069213e023c00180f50bda4ffc433805d80ba261201fc45f0a62113200ac07f21320a9c0e090a300d2427c04780051f36143c01f8eb7002a01847eb81af1e7a035405b8069213e0ec40028f9b008e0f8441c883708ee157c0d39291201d0056034909f011e428c03f909903820a9c01f8eb7000a3e6c00a807701ab10cc4a54015a14601fc84c8015017f03d4850401580d2427c04781c1054e00fc75b83b1000a3e6c2878047251220f400a83e0807f017c22880ed23fa00fa05bc48f0fb101fe85180051f3600f485085ed00fe128c75b407fa146428400190a500a23cf404884c52152014c07a85ed00fe4274034909f0766429c72c928510c223ba03fc0030122131485481db00d2427c268807f01c213cc14982ad2122425407b88650436223484d869d077a117c3bb4053a1460014219843d207e014c84e407f80d2000c0c681db09e6262a03bc1af1e7901be0288f3c80d301a480780051f36069c820406980de01dc79e90a100d2012c85185e70976025c0028f9b007a000c3ec848f094a426c023850f089201fc26f8861250a49a441e8879275e202c1f083e70aba42747eb83ad006e132c1e785350ad60e3203fd0a101ea410203bc0050acd01ce1e284cb22fe01cc75d8cf3033d01ce1e284cb22fe047c48b853a80df42942c08ebb006245ba034d0a3000a3e6c75b803b007a274485040538a62060a028c0050a21010e7198cf110e101060028f9b03aa410401cc1a7201d003e9c192830799001601c8005008641fc0078fd7021e00e484d90a323523adc22880408087003c7eb80392136428c00285e5007a1e5c43d907f23523adc228855b0072003c7eb80050086427483f8531021e400c057812a801f003c00280392082428407a909b00e60144088900f0bca0352028c0392136428c22790a6801f050c01c800500a2403c0078eb7009a41fc09f400fa08201bc0c3800e808300f4020405180a217f4002405181260184021909d0072426c00184d103aa3aec00b80e1213e157c149808f208206fc85084b701ea3dc201fc03f078d010e0028043007241fa021c0431e7a014c0288fd680a7050c20980392136001401e853f0b8a173c00b900f017e4282021d0a1214600e484d8437000a179425c807301d6412c26f4039a14200e484e90a3007a000c25c843d00a6218442e92b70086427c0348f3d108e3adc2448fd7208206fc0084069894a0a5a029c039213a428c47790408087428c21e94748073016c85180050bca00f400180b700723adc22f807f124a05e42848fd7214217f4029855710ee459c2e29257002e010a01cd0a100ee3cf401c80b7214600142f2803d00d2123c249909f22b2243425d85c5214901a601e90a308ae211c3cd886701ca00142f284df097612dc852909f1d7601a203bd0a3007a428407c8eb701e2115c03b80f281f3016c001845f010102de00285e5007a000c080810f02223f5c80781c5016e3cf414b90a1017a4acc3dd886701e60d7475b40f3a142000c14b90a3000a1794078845700b902f601e843308be3adc078805d00ef218495b8076816f0444034c0bd201d017624784a5044e137a028c10f1245005624784950fb23cf2002d0a12146014405b909b2146428402e8433007a000c820800508be122484e8fd7097206fc008885d11dd004691b9257083200549594005a142410407a8011214a02dc84d805b21460174219803d1d6e01a479e8105108e061c3cd81d910ce0d2484f84b7000901a607a803d0006024492c8297091e129484f808f096e137c430885f256e347c1e39085001241ac23c932504ee262c84a84c501e64262008d041214216cc05b909b00b601742198011007a03d407c8fd7021604e429f900f08be01a46c6410b8b66061c22f853e820b004409c851281f3428485185e700ba10cc00184891d6e34ec0e1803d10c61f4c32b40b7a146428402e8433007a000c07c90a50bce12ec82080b71fae122475b93830f36219c0398d42816f070c07a84bb0bce00f408580b70b7a157c089900f1b1a1eec4338104822700f40888073033e137c0e988610a02426493483710295042e07a888b10c6041603984de81f341041e8805d000603e47eb848908c503e685090a30bda03d402e843300e603e4807811103aa3aec093819e81f34284039805d214617b407a843301ab00f46c687bb10ce139a05fcce5076d01ce001848f09320a5c79e40699d6e00f41d7405d8246004439590a31bde01747bf82a50006138492c906b04ce3cf202ec54b01de45cc6a682d71952297a020c84712463cf2008c03d2142428c020801100a601740348187146d01a68508051214501760208003042d014e001844908ae426c75b805b0101004685190a10ac2428c8508011213a142401e8531214a179c2ab887912064102008d0a32142014c27b90a3214210f420980411fae14fc29e85b30e321c4482085ed002230dc5c5837105b20c12029c0512146428421e80410a1200f451b855702f221ec7f98eb6808310cc85190a10a12) (ReplayFast.packedGroup 6 0x2f61fc810c817741fc120407d8e7201f499040b7917a2adc05b812b040602ec54b92f523622aa455a806b0cf6491c250840f1572166c556806d155d02ee55b80bb15621bd405b812b04062aa42bd80bd15722ad4035867b017e1a3c8c1858f093502fe03583610406485c54192151b021f2a05ecab700d62adc98688cf016e036205dcab7016e04ac1018aa90c2a00dc00c804915721bec8218605156902de55b806b156e02ec55c801926ea00145598aaf0dfa1e643908aab119e23345a485af07fe473c05b40bb956e1bec98688cf119a473c05d8ab1000a2abc3cc8aab169216bc1ff80b7952e22a405b40bb956e36ec2bb8a6c816f4bd49c882030c02009a059c049261902ae035930c8153347454f40a381de07e456640858666054a02bc67b1fc1009e7018006803b00a42e3401b8b5a18d2002cdf50bfa1734002868700ae38f400e85270e2a31fc3048c550b9e015c34383df0d7603f40138d8b1c3638249a1801a803b172c2e7868704b1001602b88bd0b9a0014062809501660072002c6870d6600146c59466803b00740168211015224fa02ec5d10ba611d202bc5ad0fb602bc2d686870dea021462a805706361d5c0e486e70dca1ba40f184c903c2017202bc0af010a31542d6836500ba1a1c0518057099a029c0118df52701028e05786871bea11fa042c0af06d616b434384f1095e11fc26685a508ea3c7203fc9dd1372263c2ca84a080ef182c31640758b4613a2037d02d082a414a023c0a318a500a62d48029008e1a246aa821280a31bd4972401583e24d02001c0150005013e53482091519012e7ec8af480531a242d4804f009600a4241843b00a23e5a034c33d1b9d01861898a1880bb1a24257883b00af03ec98240518e9e1b6c8c2404f8096014402740538b420ed2028c5810051013e344804700964d040ff81fd00523ee402786890e721acc3b5876706b21d3c378404f808e012c344848300524d040ff8d0709021aec69f896f03fe07f401085a90e72176427e80fb0432021c629404b8d121f0402385a90d124b5c41d40478d1216a41b18675008e030c168804b05220a2405286850d6d012e02386890b520d8c39c8757082219d402582770f81012e16886db06c619a4344828d0292029426286b6808f19d41b186890b521ce42c0848100961d5c1b186db05a241cc827918509e60294023404b8cea120c2408581012e0d8c344802f003e0bb41ad9073230a13cc16580a5052216a439c8411241d011e1b18689051a0a44629824b0e5901061988084807f080c0eb403d80d623d2013cc7f18aa182436e80270a2a010a01dc195119500961589052801f02540488193140626fc7cf89e312d20a3c238822521a1003643886eb0d0e0c3c00388bd127e003453e800f160220046cd86bb05a601d41cd400f800a31543438759004900361878007117a2b1c07f8ad50b3e254c1fe8871127e1a6457e8c5515f21804006800f1601009635994391a7d00364a983fd10e222f41878007127e1a6407f8ad515fa1b7c3758f610019003e34a8701158e19ec12681ad0a162b842d9823b08da516c0cd8aa6801b2bac563859f0cf61cc40128a1f02a2183c29d8ae10e3a16cc2544005801a254c438845f07fa448c002869902a248fc07e8e32800b00344a9887108be448c343830f000e22f404a802b0122064c147800512c605f4861400d809e51c46288687001e0034083804f040622f437a84330d32163485684ed2732117c3568e3304c648fc01d803d066e0af413180ab048e0f7c160853f091200fc91487790b62157c020806b21f243dc87784411ead010666e826e807f0e946fe80ab1ad900f6343817d0c2614fa01dc331030900e6015802f0c3900569db8708801f08a452b40058c5e18a41fe8223018a1a62001d0410006014479e800f213600142478984800b014479e8039000a017c3394005802a428407a8069213e13040e1808f000a3e6c01d928926aa4a4c0d3900f008e003c84d90a101ea01a484f80150982070c04780051f3600f41de803f21023f5a01fc00300a23cf4007909b00ae029c12b8091022e4a441e78035093e0cec1a981e72672424201dc0511e7a003c84d80570072024400a85b3000a000c6f68df1052600ec7eb803f008e0104854829b054242541399090808f428484e843f00d2427c1d99285083e4282020c3bd1b42134c38a864101c214b437889ff02b602ec2a081f305dd00fe00a90a10bd603d4034909f10c2458a01dc0051f36005485085eb01ea01a484f84c109c626c4430400f8072014479e8015214217ac034909f007a003c3394039802a42842f580f500d2427c26080051f3610cc01c909b008e0ec424884df10c220f49d390a2807300e484e80511e7a005485085eb000602f44c240398866014479e8015214217ac07a8069213e000c1d9803b2136107c9428038807701a484f83b3002a42842f580f50982124426f8861250a107a01cc86100b90056034909f002a12dc8504015a146005422d8eb701aa01ba00ac015215201fc84c81c121464294034909f011e00147cd800300723adc01d80ed007e0a7c020868480730054854807f213242940028f9b000602fc029804b053e1a140ea803880a74294032909d00c2037a025d0a5002a42a426a807f21320704034909f011e00147cd800325fe)))) (q (q (ReplayFast.packedGroup 6 0x515c5f14025982e12d49d0401782621e6417b81f72545004633d849a8013252c7ab804d0192038c07e90f921b200440128079011e05e4053905321f617b47ab806f002e01cc2af90f7096e124c004885f22c5002668f879f08ee00240504025a0a6252c7ab8f2d046100464a590ef00223cb40124011809a43e425c905301c6252c0b190fb0bda10f401281791fd206fc00887cc814f095c132869f26ae41f2026c081009a023e4a58024811b47a452b810a8117029c4c880fb074d02262ce81df0b7217c202bc11700ae022c0358089011e4abc4ba4089822e01ac0468057006e04740598089140902360458117011a00dc4ba86ff00ae0fc2046c08d011d0226a138088811f045c02b80b30092022c4fe9427011d0236104811700ae02cc4a088db121d022e02b8117011601ac62a808e8117080c02b8117011602ac4a0408b811602344188d851231047e1858e048233080c099408f8e421bf449a40899c5a24d202bc8cf024e015c04782a9125e22b43fb8089011a388c3ef895e811f22b43e2808f1c46022c04488bb139d023e04580891176272a02bc8cf10fe045c045808f0272015c090811f006e04644ec411f9c9a0dec138907a80af233c411887f115a045c02b811f006d015e045808d13b204ec4fa8b49136e44fc3658056823f045c0358139115a208c711811f08461f9c4af4139915a21fc41181390276388c08f413b929e2632090c87f1046022c047813b129e048209dc823129e260209cc1170116023c39d83610272388c4ef812b19c212144e7413986c21cec08b808b011e276467089cb090a04aa093c1270452045c343801d027204ec00a800682771bd43438f97022e007409c806b011e02247b28687094e36fc5d64139822e01ac047808d21a100760da801c824f233c1148823129e25140028a9f0a72264a090cce1130d047e4a78992823b43d471b8e22823333844e54117917a24f2076c3310491031e1b48cc8818313d401b408786fa41ea02dc383098500d629f87890a7500c601a85412855007e02d801e8057063c8f58080803f04dc060815d0e32140c11e853b010e04ec37b83f902ba1c649de801f259e0e6200fc50302ba00c400f802b005e09a464a80c7073e0802060c08702ba00c400f802b005e1c64060872927c24ef415d826902ba1c6417486f7277a140c2d783a30c9a0cbc323801f010646dc28182e90622063c32640c18dea021c00f815d05d200c4015802f0e3204ec1ff93bd05760e3c134846e810f00c4015802f0f1e03048ce83ab010e007c015802f01da078c52b40c18a060574174801f005600bc38c853b289a045c08c831119da483c40386250c4603043df92c704a504660ae802b005e007c08482e925da342208bc331022d021e018801f010e09b208bc2e902ba00c400f802f00561e3c38c93bd25de10ac04340ed8dea0d0c24640c395c22b541808aa6812f003c338407f832601fa007c977239a0e1c00784b103261a1c08b8f1f0c521bb4684807f8a9603b2007c07f0d0e1acc35191cd001d01fe4bb85f2801f3e7c4b489890232030c04b807f0812003a03fc0c31312064c0038203263a1bf403f4119818625a40c9898f132e26544be86fd082d045e338811592ee3c7c0064113a2e60b6c5534111806e058207cc0f9038e04ec21892b109ee1df207cc0f9027504362c7851f01dd042e24381a2820f1cc424d410585ca1cfc45a4101a5c22a7a07cc4f709b103de3a18d6f01eb205c36640f3a5ea2a7a078cff721f605ec7e140ed81223dac049903b0352419a060c6270dea325438c80c1041600d2075c0490e4102fe46883f0810b19e42164047917a00fe50f803f008e286450e806b010a288437d88f507a20e8401f8659056902160238a19143e01ac50e80850c360ad401f4085807e284c077859301d500fe45e8a1f008e28640428a110cfe00dc01f812a810b011c50c80ed143e03cc5108737017e28241b28085043e0dfc5058a15142603c4399877e817f03b450f80f314421c1c07a8a0d0de6095c1c091bb06c22f241c98029017e247a07ac0471432082434084a081e71cbc0768a1f008e28640798a090d021d0c40b91cd2696282a079c72f01da287c0238a1906ca087c50a8a1d0cf2181443480f3239a282a079c23f11c22834275873b06fe284a076c047143200dc02480ed14424a1c078c679143903b60238a19006e287433c8737009221541438a0908f62442023c005117a285c50f80f1008e114c05c80b7142201ac708859b0246287c50e867b050d011e0788a1f01ea288407c88cf239e03b4023833900d60ddc0804047943e03c407a8a2101f2233c8e780ed11f601240808047040603cc50f80f101f2233c8e780f6808f0e443898007004e45a41ff85af060e18341078035008e0e6a080ca1f141a119c4f4820302460e52076c6ff0dfa282c50d8609004e0d2c07640f98e461c9437f8049141503d650f86fb01e2285c6e988cd227203d4003806b0c7645a450d8123143a1d845f885b5141a00a450a40f7a43e387207aca1f1ba6233c10191cf01e20bdc0918e1d01e72844a2b8a1c81e3287c5098799142d03b66378a0c81d701b450a40df9ba2037a00ec01d024103960b391f68073007c01c40df8d020a0206cc59f05710356308822a818b16a40e640c38cbe03ba05fc3751805) (q (ReplayFast.packedGroup 6 0xcf46d28d6302d605946758d031a7900ce0178e3500920b4437a86f3042601a2017c6f505a2084c379802f1c6a373c035833c805f0b5475382cd0dae008c9a880e10de61bdc36c8339288e0bfc05b802f00d600e4739402f8dea0b4410986f3067a00bc6ee80b708aa3782017c6f50de60eea011c6f505a2008c04a80910326255402d8de51c3234bc00c825f28ce25844b2895d0d2a39fa011c02f004603f4849402f804603f413180dd0e9634fa011c2d10dea1b6c37982d50426008c00c8263067a02547fc82251b95008e37980230dea0b4410986f7005e287c19e8ceb1b4a05c48bb402f85a2008c01986f5042601246f282d1004600cc37a804b169e008c02482f9005e380416886f500c2153437d8081245e324c0e782a3238e1f8c9b3847d06e50206349814e80671bcc37a82130dee0ce46e7833d009e018401b812d159d008e16886f50de61bdc0198213010202dc0818de5067a00dc0118ace81031d342ff80331d4e0b5413186d30db61d3c36c943b08ea06ec0aa81810a76048c2d985d920e6053c234869307a2020404d8d0b1cd239cc3c38dc281371bd437b83eb03a228f2040c6f30dee030a02dc2d10dea1bcc0c9895513f63792019c6db083600be01782ab0da61b648be80fd004200b404091910466055c8ee944d00b500be7a482ab05a21bd436986f70db208cc11782f9004200bc019809b062a14ec29e92b10866029409e83c1120a01846d28d6301ca34f2052c6f701360c549ca409b8dee242c103813c81072b349b98a9e80f724ec527406d806e03bc0fd40398a9200e2033c7f31b761be200cc2290031009e34680270b5e0e541ff8406804715240294019801e3d8441880670eb2006421980250e66008c00888db119e473c02e8591112a1e6403d81dc8047008c7b0806d00d620c401b80d1010600dc38d811101ce1c7c46791cf25bd008e0118083845201ee04b801880473d84035883100ce1d6400c8433004a1ccc07780230022236c46791cf00ba22540ee854500a501765d080f28047008c09580671ec201b400c8831006e25ac035875908660094399826300f6029402e81170ed90176077806b15ca15140ee881a8047019c7b080d300da20c44b5803701a201ac10192390426098c1678b690b624bec9d2876b004617a457240239cc602a200cc2290032008c0a281bc80470064011809b010617442e9805d0166370416f4083803202bc0de401980da008c01b808301a20064045872311a21e540538067006e2ec412e80fa814f008c01b808b242e080c095840b02461e648728ace811700dc572408380321c6c39b92cb0fba153c38884f708520324095939721ca177c15b812302860b1c0bc80a680470e1c35a804900da06f4071802301060f146cf808b0955020e0118019018a0cc418380830819038e00c806d0d6a012421880c50662038c9b2816881c7006435a806d08622302062c009064102ce23a86b880db23f434486a316d206f2033c5d71b2e038c0628d37006e02cc03680e903164694077806b0256080c90b8bc70d8a2e94358806681d31c446cb80e3018a34dc01b80b300da1dc41b3806b025613bc08e8203242e1ac45e340c58b520cfc07486d90da603142c387710716417c167411d87921d0c414806b095a4e745c040e38166038c0de411780d6097442181dc81c71a2469b8d9701c502ce37a82e31b2e0b7430785d70c2e02cc0038fc708ca12ca046c5a709f247a452b808d0ffe09fa03ec18f073e01f2085c54f0a863222084c94b0f71041e16883650d1e1bd4420812b0f72078c3ab84a7041a409207dc73319fd03ae34c862881c7026c34b826281ab34742908e6e81a70e2435582c8818f00444678049112a4a1c3998ae2812f20fc0de40398a9e2b32008c22901e2012439280eb0dfa1b0c36086bd0d7e00e41c38d37242a509c04b82e30b661a4c0698011018e154c07680eb0dfa1b0c0248a6514c608a43f28a28818f031c6608679099e1f946338b5f0dc2064445b40d3807209eca1386b501d61bf402487250a9e15544f58385142d00e60248725261a03ec06a82290072034c0718189008e154c61b403981aa03ec024872501d61bf498684330072332c2a98a67188a28041a640d581f608a4024872501d61bf498680d50a9e041c01c8b7101823352083cab101822cc206accc701822d92069c9f30a9e26ba01cc4f70dee18dc215823d01aa00e40af810701a63ddc2f1410789ee223c3b9901e81f7012439280eb0dfa4c3438d8c4b03d207b40ab842b047a035495a84ff069e4b6406792f1021103c63d980050379038e1988185072d032637b91711b4e46e429140b39b2e0c0a02bc057034902ae1f7812a814f43bc763844501e102861b0870d06ad023e12a870e804b2b8c0128079917a2b82039c67d05b604ba037c229001f00140378327001e026a037c6871b3a1ab411c945f04c50096008806f028200447b08c2500e60e5c012407380224dd461486fd0dea080c1fa8b89009206c400b406f802201ac7b082fb02560b9c101822900de27842f9810680df0c9c008cf610032004401b88db018229ca008ccab0f32320c41f806b0256080c1738c5d196a3ce4008404d995e1e6464340178e42233c8e7801705ee203c02640178e42233c8e792f5002e2fa2026c06b0e42233c8e792f517ee) (ReplayFast.packedGroup 6 0x29aa045d2f504060e5a03ac0750116023420e8203001a374c467879915a614e40838a70811b0064006879915ad020e03a8083011601ac39288cf239e0fa497a408b801a1e6454d408380ea20fc035800704061b1c0db4075801a153c2a980b7008e01d408a834c80eb00342a28a9b00d60064006854515ae153c20180b6801b003404580750022233c8e78083011a040454f812925ea0464023408d800a022a041c00d011601d400888cf239e0014041400d811601d400888cf239e0124002808d01462b3405b813105ee080c006408d80ea0b9439d808b0baa022c00280750022233c8e7808d0256080c17b8123125a1cec05e8e0e811b0094045c075006e2b9404585ad011a2a8439d836100f1023600888cf239e00dc9b992e11d3e2b3a045c03700ea021600888cf1582515c5784075845203c400c803715ca29d45458aed0dfe1cbc05f8075157e017602a8008809720fc5674037845200dc00888cf0092108c02580370022233c8e78615037a0c6497a8fb5163a2d24354404b806e004446788990092006430a90f50096030437d805d006e00444678679119a44e4456808506c20b9455d83fb14f1021637d805d002e00dc00888cf0cf20ee4535405d806e012400888cf113243d4101812b0c0a19e439888ad239e185401488bf01560172040c585002d01fe8d280168037006c114809680f71ce471e87a880f31a2401d406d8b5a016a034c20901bd008e011832280cf008c9244061804635ca02dc0231f2d014e0118f0c809f008c8b8403b80461d5a01cc0230de100d68a38d4d009d00ce99e827d27b608b410880cb06ca0272004c01b016e0014004822900d6006401c80ef00a6470c569866f14e100be2d480168013006c11486870c860024304806b0086051c2ea400980361a1c9a18229001e02dc1cb8427005e00242b48623032d002600d86870452003c1cb80152686109c0358203179a001405b85c90d760024050808d180a0b9c06a854f03de0c22004c39f001243ea017c2d52609002600d80b700120c8200dc0351bea006401b803b006a00bc01985a90036381c0918e951796097410a806b0ade454a01dc035005e00dc05b854f1c4a048c0358df5057d00be01a80b7005e37d401c402f805e00d400d803300d6045c00c803700520b8437f871f119e473c96f807b06823c5c349830d00d900be01b8ba5005e4f2a01ac037016e00ec02d8039006a01845d2802f2741018605b8019006e00ec02d8519007200d437c80170b6a0d147498a3d0cee497202dc7b3006500ee01987b3006616bc05b8e070246005c01b8019169200ec2a78a9f198e4f040ca8a3480772d24091803700323a545e58b75170100ce0de801b806e02dc00d80330256080c01d854f07ea2eea01dc12b0406006401b803b14ba2f2a01dc12b040600dc6e988cf239e1fb49a48bbb17322e9426d82a90bde005a01ac037177644045664033803200dc57a80b7006a006c019803b0552005a01dc54f1ba6233489c938b282100d600d808a806700dc57280230072006401b85190d220d943cc8ba5006a00cc00b40359ba6233489c821c80671ce48e0401b86ca00dc00c806b00362f2c16c86ff242e44f41018123068200cc095401b804601ac1b28037006a1a4400d91430636005c02d930d0816233c8e788230076048c8ef807a80b7008c1b280350d220c6c00b85ad2302006c01b806b170206549f592470406042201ac037003215bc035812b0406485c5e381990d62126a004c0b700d6001401c83970ad209d4066801909ee00240be817f1c4a383c3fa8034809b0fcc202856a807b154405b40278cfe1cbc6b780f50fe10096114801d2345005e00b8ad9000a0134114805b15c2006457186fb004a012401380c700ce41fc1e8803d00c22d4a026c22900b62b84012801915c60014026406188022b6a026cb57080232d200dc0230035005e2f2805b15c200645718025009a031c07782e704522d2417e801708021412026c05b15c2006457180250022233c3a08061009a08a400b802717ee2d5c3248cb4804f1d0439780851675005e02d8ae100322b8c37d80250092005c1018027025501362f2805b15c2013433e82290f322d0a030c0250e320b941bd8d4106c21994948832f0452381202dd1cd004900ce8a191de804b016c45e806100662edc65b8c8905b201a4658807905b20094397857d0cf232f203cc10b07b602c2034c8bd176e0b64644813104522d64340820905ea204c40a889d10e601a43d98c6080d30f7410280d88067018402d8019006e0d145d88c8305b21e642be8cab0f6608a4019406180b601e401b8bb100fe32ac035801915c6485c98680690406233c095884110462d2411b806080ff01e402d8037176201ac90b82030f6604aa034cb5300322b8c37d8345242e4c3445f88cf006609844118b4900c350145f9405b80f20064571822900d64c3402d88ce80ab1a1c18788b307ee07d402a865c80b729cc56f80050a722b62019c7ef05161a0459a402380460c7a017c1311749008e01780330da6016c0af815700461d3436b86f30dee25bc32a842f0a6217e403f847480b700cc01780230da61b6c195839f286900ce017803306620c5402d8dc31afa011c3a6874f0e9605ac0b28d0b1a0613ea02dc02f00660c5419886f50de6012450f82d10426))) (q (ReplayFast.packedGroup 6 0x21cc4f780ab00aa0232003c73b0e320b941b08d411c9a1f1c1bd811f065e05740af93ed017e014c00f4003800e003c2d788bd0006000427b808f0026022c84182290021004e5a48007917a00540018229000e000405080ca800f006400040038006383c00a80031c12381c45e8e1d01821ccc1e882290045000e71988bd002a02e400d88330026189402d862300860164003803307e601f401080610146109c02f80028027004c00a81aa8027001c0098027026a0094087801b117a002400e860d0d32024c00b401d8036001c009802710660fcc0aa8135021e13dc0148093062e14cc00e8782805322f4004801b000e004c013883307e604d40bc808f004a1cec0878123002a13dc00b802d05d62d0401881eb00a214cc29a89bd0106028c03f80c5005200ac398806a805711c404f8f631d0e02dc7ae4029917a011c1268064802f1cc441983f3117a13dc1358633012a01d400b8471016a00e434783650f9d009e0878f731b22363c06d8439026e10141af86ed0c5a01c43a9891e804b0094009c0130ea6001c122810f01d6004c3a984050c5d008e04e80c88027004c0038245021e101442240138d0e006c009803a8037005400384f70ea21d5428e801b0046116403b86ed0dbe18343048027048a1e3c07c4027800e1ec485d80448047006c087851d0eaa1d4400380590c4e1bb4a1e8698803700541c7801a8043001c27b87150baa019c014401b8a3a1d443134015917a001c27b883f0452003c010836d07f23844a3d939901fe1a1c08681230eaa018c376860b0c1a080c02c80150106021401180bb093a006a011c10f287a05d2010c8bd001e001c41f822901120004050808f00ba1cbc07b88b10069001e45e80211bd2505c2688331008203b400388330eaa03040e580c6800f00840768007008237a4a0b84d1044215fc198815701720fe420283f30306376428e8023019e02c2010c00700420fe41ff83f326ca015c01380b3034211cc06280d700f62122013c00709ee01345e780bc8043001c34384f704521c640038021004e18b43048e0f0042001c09b80ff04d9004e3a28012804f295c1088137009e1d1c2924021800e009c0038405045200844638e0e804f10144a94007917a001a00fce4d020a021c12740078452028400385af0452022400080c10e66163c8a388b101ed001e703800710660cd400f40238056008a003ce07000e003c045808f0452000427b9083011e048c01b808d1f91001e0008e07045213dc0038601011e009c83f83d1003e37a406187330f66022403740278452023c0008e070246003c01e883f10660f4400f8347014601a402380650122009a01ec00f0452023c39d8e0700e600e4024804700461cbc01f801f007a034c73c8099015e29ba069c67700b502660dc809918a501ce007808f000213dc34082091f12034a00dc01b0fd10066039801881a7021443440d19d3e22f405440cd811e451a065c0090c0a19e4007805d0e5e023c6b740c9803227dc00840078e32001a05bc445016d031e2af85e2818b157c24540178b16005a061c5c5002d03062d38016817f13fc00b40b38e72005a02ac00f00a90076114801c81633eac2f1402380462fb204dc229010501ae6a6806a811f026c6fa8597002d01ce1ec80b680df02846b7400f9062003a02fc44b016d00a602782ee801f22f4007401b85b60b64014400f8452023c05180090c0e017c00d883f001e040c00080a1011a4034058401b811e028c3038f6101de1c4400d80730021017e00c806f00be08a4050405f800219fc7b080b12362017c00d859b0da102c697a801a811f1a8c35c8369289e023c4008474815f136c05b400180022bca055c001251d02a60008328814f000408940a58002110a051c00115f10286000833c813b000493f409b80020cb204bc001064902460008c6c811b00045b9408b80020a72044c00116d502160008cdc8107000452c4075800226fa035c001173d01960008b3e80bf0004575405d80022c0202bc001127d012e0008b4c809300045b1404780022dda01cc00112c500de0008b1e805300045c2401b80022a9a00cc001158d00460008a7c801b0004549400b80022b52004c00115f9001e39d82e50071000600c8229001a01ac000811b15fe29fc33e8539117e233c37f80111529000611486fb009600342ce80750002001c101800b016e00242a78011119e235c8e7887f11261e6496d82f116661b3c2df8125002d002e025800100ea002c00d83d51665006e3cc800c801701ac00680170b6a01d400085f30cee012c00d85e50ebe011c1a685b100b500063ac804b0002015405b400180961d64024930d11ae224c466913911aa212c467887f10da123c006859d00360cec01b854f06f2022402e802905f2005c2f7925f282213741538373105e4d9c41e80570cd6017c000800b00ca0f9422e40498092017203ac00d0b3a125a025c06b006e01d4546801915ea012c095820321664c3203ac037010a012e01b804b00322bd2025c04b00ea374a025c00d006e153c2a2804b016d01d600d800d006e2d2430188d71126233c43f886d0036003401b80291692005c1798ace8037003401b8075138201d404180110035020e01b80751542233c8e792f525c2080c09190e5025501d600680750106002400888cf239e022c1148aa50a72) (q (ReplayFast.packedGroup 3 0x8a40048007000a03bc00080a6800b002c00780d1000a08a4050808b00020332005c229000d0026003808a8003026c00580010cf20022005c229000a1d0402a80070016003401780090cfa012c01b8097054a090c47880111022028a008c6950c6202fc0038b3d1d7216cc052842101010036003800d002600da006c00b00aa0014009804b00920a94056400b801e004c02340078016001c344806c80170044003c09b0006003c003800d001602143bf40118006001c006801106c21cec03c802f0152023c1f640118006004400980968023000c008804b002719f400440118e760d8403c802f000e00347ff8003102a) (ReplayFast.packedGroup 0 0x22f400180a9001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41055 : (runProg 6 (evenMask 217) (s41055,get4 s41055 0) p41055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h64 h78 h80 h84 h90 h96 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s41055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R Z7301 u80 80),(R u1 Z3 1)⟩,⟨Z859,Z4708,Z859,Z859⟩,⟨Z1756,Z5576,Z1756,Z1756⟩,⟨Z2507,(R Z6442 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R Z190 u84 84),Z3737,Z7540,(R Z190 u84 84)⟩,⟨Z1118,(R (R Z5088 u20 20) u84 84),Z1118,Z1118⟩,⟨Z1899,Z5761,Z1899,Z1899⟩,⟨(R u62 Z2790 62),(R Z6712 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z387,Z4008,(R Z7782 u104 104),Z387⟩,⟨Z1359,(R (R Z5192 u20 20) u84 84),Z1359,Z1359⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6008,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3029 57),(R Z6896 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4383,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u96 Z1583 96),Z5425,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2336,Z6232,Z2336,Z2336⟩,⟨Z3325,Z7062,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3589,(R Z7339 u108 108),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R (R Z4767 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1791 u43 43),Z5670,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2586 u58 58),Z6508,(R Z2586 u58 58),(R Z2586 u58 58)⟩⟩,⟨⟨Z270,Z3783,(R (R Z7592 u28 28) u104 104),Z270⟩,⟨(R u7 Z1145 7),(R (R Z5109 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1949,Z5781,Z1949,Z1949⟩,⟨(R Z2850 u56 56),Z6758,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z436,(R (R Z4147 u20 20) u84 84),(R Z7832 u116 116),Z436⟩,⟨Z1384,Z5247,Z1384,Z1384⟩,⟨(R Z2185 u108 108),Z6056,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6928 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z649 u78 78),Z4475,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u96 Z1643 96),Z5465,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6288 u116 116),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3375,(R Z7114 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R (R Z7413 u28 28) u80 80),(R u1 Z41 1)⟩,⟨Z1044,Z4852,Z1044,Z1044⟩,⟨Z1825,(R Z5698 u117 117),Z1825,Z1825⟩,⟨Z2651,Z6592,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z316 7),Z3830,(R (R Z7648 u28 28) u108 108),(R u7 Z316 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5142 u20 20) u84 84),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1992 7),Z5838,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R Z6842 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4187 u20 20) u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1469 u30 30),Z5267,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2241 107),Z6118,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 Z3191 62),(R Z6972 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z713 7),Z4552,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),Z5492,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2426 u43 43),(R Z6340 u80 80),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3446,(R (R Z7165 u104 104) u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3691,(R Z7476 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1083,Z4888,Z1083,Z1083⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5730,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2680,Z6672,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z333 71),Z3874,(R Z7721 u116 116),(R u71 Z333 71)⟩,⟨(R u57 Z1253 57),(R (R Z5170 u20 20) u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2053 u56 56),Z5956,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2956 121),Z6873,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z540,(R Z4240 u117 117),Z540,Z540⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5294 u117 117),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2299,(R Z6176 u80 80),Z2299,Z2299⟩,⟨(R Z3232 u64 64),(R Z7022 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u14 Z769 14),(R Z4636 u117 117),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨Z1734,Z5530,Z1734,Z1734⟩,⟨(R u107 Z2446 107),(R Z6386 u108 108),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3501,Z7242,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3550,Z7309,(R u1 Z7 1)⟩,⟨(R u26 Z882 26),(R (R Z4751 u20 20) u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1760,Z5653,Z1760,Z1760⟩,⟨(R u121 Z2535 121),(R Z6456 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3753,Z7554,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,(R (R Z5094 u20 20) u84 84),Z1124,Z1124⟩,⟨(R Z1921 u117 117),Z5766,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6731,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4024,(R (R Z7789 u104 104) u116 116),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),Z5215,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2136,Z6020,Z2136,Z2136⟩,⟨(R u121 Z3046 121),Z6900,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4392,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u96 Z1588 96),Z5446,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2345,Z6244,Z2345,Z2345⟩,⟨Z3333,(R Z7070 u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,(R (R Z7357 u28 28) u104 104),(R u65 Z27 65)⟩,⟨Z943,Z4779,Z943,Z943⟩,⟨Z1797,Z5682,Z1797,Z1797⟩,⟨(R Z2608 u116 116),(R Z6536 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R Z295 u78 78),Z3799,(R Z7596 u28 28),(R Z295 u78 78)⟩,⟨(R u71 Z1158 71),(R (R Z5127 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1971 u104 104),Z5788,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 Z2859 120),Z6772,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R Z4160 u20 20) u84 84),(R (R Z7838 u108 108) u116 116),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1390,Z5252,Z1390,Z1390⟩,⟨(R u107 Z2226 107),Z6080,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R Z6936 u28 28) u80 80),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u14 Z654 14),Z4492,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5469 u117 117),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u126 Z2382 126),(R Z6300 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3385,(R Z7126 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R Z7428 u80 80),(R u1 Z45 1)⟩,⟨Z1049,Z4860,Z1049,Z1049⟩,⟨Z1829,(R Z5704 u117 117),Z1829,Z1829⟩,⟨Z2657,(R Z6612 u104 104),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z320 71),Z3839,(R Z7671 u116 116),(R u71 Z320 71)⟩,⟨(R u96 Z1210 96),(R (R Z5147 u20 20) u84 84),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u7 Z1997 7),(R Z5843 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2944 57),Z6850,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z517 u43 43),Z4208,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1475,Z5272,Z1475,Z1475⟩,⟨Z2256,Z6134,Z2256,Z2256⟩,⟨(R u126 Z3199 126),Z6986,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4564,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z5497,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2431,Z6352,Z2431,Z2431⟩,⟨Z3456,Z7182,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3706,(R (R Z7488 u80 80) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z5058 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z5734 u117 117),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2732,(R (R Z6682 u104 104) u116 116),Z2732,Z2732⟩⟩,⟨⟨(R u7 Z337 7),Z3878,(R Z7742 u28 28),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,(R Z5972 u80 80),Z2083,Z2083⟩,⟨(R u121 Z2960 121),Z6884,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z550,Z4324,Z550,Z550⟩,⟨Z1564,(R Z5299 u117 117),Z1564,Z1564⟩,⟨Z2313,Z6188,Z2313,Z2313⟩,⟨Z3255,(R (R Z7029 u104 104) u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u1 Z814 1),Z4654,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1739,Z5543,Z1739,Z1739⟩,⟨Z2461,Z6404,Z2461,Z2461⟩,⟨Z3517,(R (R Z7255 u28 28) u116 116),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3566,Z7326,(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4757 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1764,Z5658,Z1764,Z1764⟩,⟨(R u121 Z2548 121),Z6472,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3760,(R Z7568 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1128,Z1128⟩,⟨Z1925,(R Z5770 u117 117),Z1925,Z1925⟩,⟨(R u126 Z2818 126),Z6741,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4124 u20 20) u84 84),(R Z7801 u116 116),(R u65 Z418 65)⟩,⟨Z1373,Z5220,Z1373,Z1373⟩,⟨Z2154,Z6030,Z2154,Z2154⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6918,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4405 u117 117),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1592,(R Z5450 u117 117),Z1592,Z1592⟩,⟨(R u62 Z2351 62),Z6260,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3351,(R (R Z7078 u80 80) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3610,Z7371,(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R Z4822 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1814,Z5688,Z1814,Z1814⟩,⟨Z2613,(R (R Z6554 u28 28) u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z302 7),Z3806,(R Z7619 u108 108),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R (R Z5132 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1975,Z5821,Z1975,Z1975⟩,⟨(R u120 Z2908 120),(R Z6787 u80 80),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R (R Z4168 u20 20) u84 84),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R u96 Z1426 96),Z5257,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u107 Z2233 107),(R Z6096 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6944 u80 80) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u14 Z665 14),Z4516,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u1 Z1666 1),Z5482,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2396 u78 78),(R Z6316 u80 80),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3422,Z7139,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R (R (R Z7449 u28 28) u80 80) u108 108),(R u65 Z65 65)⟩,⟨(R Z1073 u117 117),(R Z4864 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1833,Z5711,Z1833,Z1833⟩,⟨(R Z2661 u116 116),(R Z6636 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3860,(R Z7676 u116 116),(R u71 Z325 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R (R Z5152 u20 20) u84 84),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u71 Z2021 71),Z5852,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6861 u116 116),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u107 Z523 107),Z4216,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1485,Z5285,Z1485,Z1485⟩,⟨Z2260,Z6148,Z2260,Z2260⟩,⟨(R u126 Z3207 126),(R Z6995 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4576 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,(R Z5505 u117 117),Z1712,Z1712⟩,⟨Z2435,(R Z6363 u28 28),Z2435,Z2435⟩,⟨Z3471,(R (R Z7198 u80 80) u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3712,Z7506,(R Z162 u20 20)⟩,⟨Z1103,(R (R Z5063 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1879,(R Z5739 u117 117),Z1879,Z1879⟩,⟨Z2741,(R Z6692 u108 108),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z341 7),Z3882,(R Z7753 u28 28),(R u7 Z341 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2100 57),Z5984,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2964 121),Z6888,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z557,Z4342,Z557,Z557⟩,⟨Z1571,Z5306,Z1571,Z1571⟩,⟨Z2320,Z6204,Z2320,Z2320⟩,⟨(R Z3260 u128 128),Z7047,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4670,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,Z5559,Z1744,Z1744⟩,⟨(R Z2477 u64 64),(R Z6412 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3524,(R Z7278 u104 104),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,Z7335,(R u1 Z18 1)⟩,⟨(R Z915 u90 90),(R (R Z4762 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1787 u43 43),Z5665,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2576,(R Z6486 u116 116),Z2576,Z2576⟩⟩,⟨⟨Z247,Z3776,(R Z7588 u28 28),Z247⟩,⟨(R u7 Z1137 7),(R (R Z5104 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1937,(R Z5775 u117 117),Z1937,Z1937⟩,⟨Z2840,(R Z6746 u116 116),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4135 u20 20) u84 84),(R Z7821 u116 116),(R u65 Z427 65)⟩,⟨Z1377,Z5228,Z1377,Z1377⟩,⟨(R Z2162 u58 58),Z6038,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6922 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z641,Z4469,Z641,Z641⟩,⟨Z1605,Z5458,Z1605,Z1605⟩,⟨(R u62 Z2360 62),Z6272,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3357,(R Z7091 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R Z7386 u116 116),(R u1 Z36 1)⟩,⟨Z1028,Z4843,Z1028,Z1028⟩,⟨Z1821,Z5693,Z1821,Z1821⟩,⟨Z2623,Z6576,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z309 7),Z3822,Z7637,(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),(R (R Z5137 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1984 7),Z5827,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z6812,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5262,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6108,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6956,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4536,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u1 Z1677 1),Z5487,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2411,(R (R Z6332 u80 80) u104 104),Z2411,Z2411⟩,⟨Z3428,(R Z7158 u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,(R Z7468 u80 80),(R u65 Z69 65)⟩,⟨Z1077,Z4883,Z1077,Z1077⟩,⟨Z1837,Z5716,Z1837,Z1837⟩,⟨Z2665,(R Z6656 u104 104),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z329 71),Z3864,(R (R Z7695 u28 28) u116 116),(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5165 u20 20) u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2035,(R Z5859 u117 117),Z2035,Z2035⟩,⟨(R u121 Z2952 121),(R Z6867 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z531,Z4231,Z531,Z531⟩,⟨Z1496,Z5290,Z1496,Z1496⟩,⟨(R Z2266 u43 43),(R Z6162 u116 116),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3211,Z7003,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z749 71),Z4627,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,Z5525,Z1724,Z1724⟩,⟨(R u107 Z2440 107),Z6376,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3489,Z7221,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z178,Z3727,(R Z7520 u116 116),Z178⟩,⟨Z1110,(R (R Z5068 u20 20) u84 84),Z1110,Z1110⟩,⟨Z1894,Z5745,Z1894,Z1894⟩,⟨(R u62 Z2777 62),(R Z6700 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z361 71),Z3914,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u71 Z361 71)⟩,⟨Z1341,(R (R Z5185 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u121 Z2115 121),Z6000,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z6892,Z3018,Z3018⟩⟩,⟨⟨Z574,(R Z4356 u117 117),Z574,Z574⟩,⟨Z1579,Z5419,Z1579,Z1579⟩,⟨Z2328,(R Z6220 u108 108),Z2328,Z2328⟩,⟨Z3319,Z7054,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z851 65),Z4686,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1752,Z5565,Z1752,Z1752⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6428,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3530,(R Z7293 u80 80),Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,(R (R Z7303 u80 80) u108 108),(R u1 Z4 1)⟩,⟨Z864,(R Z4716 u117 117),Z864,Z864⟩,⟨Z1757,Z5580,Z1757,Z1757⟩,⟨(R u57 Z2509 57),(R Z6444 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z191 u84 84),Z3738,Z7543,(R Z191 u84 84)⟩,⟨Z1119,(R (R Z5090 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1902,Z5762,Z1902,Z1902⟩,⟨(R u62 Z2792 62),Z6713,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4012,(R Z7783 u108 108),(R u1 Z389 1)⟩,⟨Z1360,Z5210,Z1360,Z1360⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6012 u104 104),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3031 57),(R Z6897 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4384,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u96 Z1584 96),(R Z5427 u117 117),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2339,(R Z6234 u80 80),Z2339,Z2339⟩,⟨Z3326,(R Z7064 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3591,(R Z7341 u116 116),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),Z4772,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1792,Z5671,Z1792,Z1792⟩,⟨Z2596,Z6512,Z2596,Z2596⟩⟩,⟨⟨Z286,Z3784,(R (R Z7593 u28 28) u108 108),Z286⟩,⟨(R u7 Z1146 7),(R (R Z5110 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1950,Z5782,Z1950,Z1950⟩,⟨(R u120 Z2856 120),(R Z6760 u108 108),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z440,(R (R Z4148 u20 20) u84 84),(R (R Z7833 u104 104) u108 108),Z440⟩,⟨Z1387,Z5248,Z1387,Z1387⟩,⟨(R Z2186 u108 108),(R Z6064 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6931,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z650 u78 78),Z4476,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5466,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6292,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3380,(R Z7116 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R Z7417 u80 80),(R u1 Z42 1)⟩,⟨Z1046,Z4853,Z1046,Z1046⟩,⟨Z1826,Z5700,Z1826,Z1826⟩,⟨Z2652,(R Z6596 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z317 7),Z3833,(R (R Z7650 u28 28) u116 116),(R u7 Z317 7)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5143 u20 20) u84 84),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u7 Z1993 7),(R Z5839 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R (R Z6843 u28 28) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z493,Z4196,Z493,Z493⟩,⟨(R Z1470 u30 30),Z5269,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2253,Z6120,Z2253,Z2253⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6976,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4558,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),Z5493,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2427 u43 43),(R (R Z6342 u80 80) u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3447,(R (R Z7168 u108 108) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3692,(R Z7478 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1086,Z4889,Z1086,Z1086⟩,⟨(R (R Z1866 u104 104) u108 108),Z5731,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R Z2689 u20 20) u56 56),(R (R Z6674 u104 104) u108 108),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z334,Z3875,(R (R Z7725 u104 104) u116 116),Z334⟩,⟨(R u57 Z1254 57),(R (R Z5171 u20 20) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2054 u56 56),Z5958,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2957 121),(R (R Z6874 u104 104) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z546,Z4248,Z546,Z546⟩,⟨(R u126 Z1535 126),Z5296,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2304,Z6178,Z2304,Z2304⟩,⟨(R Z3233 u64 64),(R Z7023 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z771 14),Z4644,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1735,Z5534,Z1735,Z1735⟩,⟨Z2451,Z6392,Z2451,Z2451⟩,⟨Z3503,(R Z7246 u116 116),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3551,Z7314,(R u1 Z11 1)⟩,⟨(R Z887 u20 20),(R (R Z4753 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1761,Z5655,Z1761,Z1761⟩,⟨(R u121 Z2541 121),Z6460,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3754,Z7556,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R (R Z5095 u20 20) u84 84),Z1125,Z1125⟩,⟨(R Z1922 u117 117),Z5767,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6732,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4028,(R (R Z7792 u108 108) u116 116),(R u1 Z404 1)⟩,⟨Z1369,Z5216,Z1369,Z1369⟩,⟨Z2147,(R Z6022 u116 116),Z2147,Z2147⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6901,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z599,Z4396,Z599,Z599⟩,⟨(R u96 Z1589 96),Z5447,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2346,Z6248,Z2346,Z2346⟩,⟨Z3337,(R (R Z7072 u28 28) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3606,(R (R Z7358 u28 28) u108 108),(R u65 Z28 65)⟩,⟨Z958,(R Z4780 u117 117),Z958,Z958⟩,⟨(R u107 Z1799 107),(R Z5683 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2610 u116 116),(R Z6544 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z296,Z3801,Z7599,Z296⟩,⟨(R u71 Z1161 71),(R (R Z5128 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1972 u104 104),Z5817,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 Z2860 120),Z6773,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4161 u20 20) u84 84),(R (R (R Z7844 u104 104) u108 108) u116 116),(R u14 Z453 14)⟩,⟨Z1391,Z5253,Z1391,Z1391⟩,⟨(R u107 Z2228 107),(R Z6084 u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z6937 u80 80),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4500 u117 117),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5471,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u126 Z2386 126),(R Z6304 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,(R Z7131 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R Z7438 u80 80),(R u65 Z62 65)⟩,⟨Z1054,Z4861,Z1054,Z1054⟩,⟨Z1830,Z5707,Z1830,Z1830⟩,⟨Z2658,Z6620,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z321 71),Z3854,(R Z7673 u104 104),(R u71 Z321 71)⟩,⟨(R u120 Z1212 120),(R (R Z5149 u20 20) u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2016 71),Z5846,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),Z6856,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z518 u43 43),Z4211,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1479,(R Z5273 u117 117),Z1479,Z1479⟩,⟨Z2257,Z6136,Z2257,Z2257⟩,⟨(R u126 Z3204 126),(R Z6988 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4567,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z5498,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2432 107),Z6354,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3458,(R Z7186 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3707,(R Z7491 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z5059 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1871,Z5736,Z1871,Z1871⟩,⟨Z2735,(R (R Z6684 u104 104) u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z338 7),Z3879,(R (R Z7743 u28 28) u104 104),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),(R (R Z5176 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),Z5974,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z6885,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z551,Z4328,Z551,Z551⟩,⟨Z1565,Z5301,Z1565,Z1565⟩,⟨Z2316,Z6192,Z2316,Z2316⟩,⟨Z3257,(R (R Z7032 u108 108) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u1 Z817 1),Z4656,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1740,Z5544,Z1740,Z1740⟩,⟨Z2463,Z6408,Z2463,Z2463⟩,⟨Z3519,Z7259,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,Z7332,(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4758 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1765,(R Z5659 u117 117),Z1765,Z1765⟩,⟨(R Z2556 u117 117),(R Z6476 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3762,Z7572,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R (R Z5100 u20 20) u84 84),Z1129,Z1129⟩,⟨Z1928,Z5772,Z1928,Z1928⟩,⟨Z2825,Z6742,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4131 u20 20) u84 84),(R (R Z7808 u104 104) u108 108),(R u65 Z421 65)⟩,⟨Z1374,Z5221,Z1374,Z1374⟩,⟨(R Z2157 u58 58),Z6031,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z3057 121),Z6919,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u14 Z606 14),(R Z4407 u117 117),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1594,Z5452,Z1594,Z1594⟩,⟨(R u62 Z2354 62),Z6264,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3352,(R (R Z7080 u80 80) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3611,(R Z7381 u116 116),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),Z4838,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1818,(R Z5689 u117 117),Z1818,Z1818⟩,⟨Z2618,(R Z6560 u28 28),Z2618,Z2618⟩⟩,⟨⟨(R u7 Z304 7),Z3808,Z7620,(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R (R Z5133 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1976 u104 104),Z5822,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R Z6789 u80 80) u108 108),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z470,(R (R Z4170 u20 20) u84 84),Z470,Z470⟩,⟨(R u96 Z1427 96),Z5258,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u107 Z2234 107),Z6100,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6947,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4524,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R u1 Z1672 1),Z5483,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,(R Z6324 u80 80),Z2401,Z2401⟩,⟨Z3424,(R Z7143 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,(R (R (R Z7451 u28 28) u80 80) u116 116),(R u65 Z66 65)⟩,⟨(R Z1074 u117 117),Z4866,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1834,Z5712,Z1834,Z1834⟩,⟨(R Z2662 u116 116),Z6644,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3861,(R (R Z7680 u104 104) u116 116),(R u71 Z326 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u71 Z2022 71),Z5855,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2949 121),Z6863,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z525,Z4223,Z525,Z525⟩,⟨Z1487,Z5286,Z1487,Z1487⟩,⟨Z2261,(R Z6152 u104 104),Z2261,Z2261⟩,⟨(R u126 Z3208 126),(R (R Z6996 u28 28) u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4582,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1718,Z5521,Z1718,Z1718⟩,⟨Z2437,(R Z6364 u28 28),Z2437,Z2437⟩,⟨Z3472,(R (R Z7200 u80 80) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z163,Z3713,(R Z7508 u108 108),Z163⟩,⟨Z1105,(R (R Z5065 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1885,Z5741,Z1885,Z1885⟩,⟨Z2743,(R (R Z6694 u108 108) u116 116),Z2743,Z2743⟩⟩,⟨⟨(R u7 Z342 7),Z3883,(R (R Z7754 u28 28) u104 104),(R u7 Z342 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5181 u20 20) u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2102 57),Z5988,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6889,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z559,Z4344,Z559,Z559⟩,⟨(R Z1574 u32 32),(R Z5308 u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2323,Z6208,Z2323,Z2323⟩,⟨(R Z3261 u128 128),(R Z7049 u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4672,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1746,Z5560,Z1746,Z1746⟩,⟨(R Z2478 u64 64),Z6416,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3525,(R Z7279 u108 108),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,Z7336,(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4763 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1788,Z5666,Z1788,Z1788⟩,⟨(R Z2581 u58 58),(R Z6488 u116 116),(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u14 Z261 14),Z3778,(R Z7589 u28 28),(R u14 Z261 14)⟩,⟨(R u7 Z1139 7),(R (R Z5105 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1943,Z5777,Z1943,Z1943⟩,⟨Z2843,(R Z6749 u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4136 u20 20) u84 84),(R (R Z7823 u104 104) u108 108),(R u65 Z428 65)⟩,⟨Z1378,Z5229,Z1378,Z1378⟩,⟨Z2171,Z6040,Z2171,Z2171⟩,⟨Z3071,Z6923,Z3071,Z3071⟩⟩,⟨⟨Z644,Z4471,Z644,Z644⟩,⟨(R u96 Z1633 96),Z5459,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u62 Z2362 62),(R Z6276 u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3359,(R Z7097 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R (R Z7393 u108 108) u116 116),(R u1 Z37 1)⟩,⟨Z1032,Z4844,Z1032,Z1032⟩,⟨Z1822,(R Z5694 u117 117),Z1822,Z1822⟩,⟨Z2632,Z6580,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z310 7),Z3823,(R Z7639 u108 108),(R u7 Z310 7)⟩,⟨(R u71 Z1175 71),(R (R Z5138 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1986 7),(R Z5828 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6823,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R (R Z4176 u20 20) u84 84) u117 117),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1447,Z5263,Z1447,Z1447⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6112 u80 80),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6957 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z705,(R Z4539 u117 117),Z705,Z705⟩,⟨(R u1 Z1678 1),Z5488,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2415,(R (R Z6334 u80 80) u108 108),Z2415,Z2415⟩,⟨Z3430,(R Z7159 u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3679,(R (R Z7472 u80 80) u116 116),(R u65 Z70 65)⟩,⟨Z1079,Z4884,Z1079,Z1079⟩,⟨Z1838,Z5725,Z1838,Z1838⟩,⟨Z2668,(R Z6660 u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z330 71),Z3866,Z7699,(R u71 Z330 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5166 u20 20) u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2041,Z5862,Z2041,Z2041⟩,⟨(R u121 Z2953 121),(R Z6869 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u107 Z532 107),Z4233,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1497,Z5291,Z1497,Z1497⟩,⟨(R Z2267 u43 43),(R Z6164 u116 116),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3228,Z7010,Z3228,Z3228⟩⟩,⟨⟨(R u71 Z751 71),Z4630,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,Z5526,Z1726,Z1726⟩,⟨Z2441,Z6380,Z2441,Z2441⟩,⟨Z3495,(R Z7228 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z185,Z3729,(R Z7525 u28 28),Z185⟩,⟨Z1113,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1113,Z1113⟩,⟨Z1895,(R Z5748 u117 117),Z1895,Z1895⟩,⟨(R u62 Z2780 62),(R Z6704 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z3980 u20 20) u84 84),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u71 Z363 71)⟩,⟨Z1352,(R (R Z5186 u20 20) u84 84),Z1352,Z1352⟩,⟨(R u121 Z2117 121),Z6002,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z6893,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z575,Z4376,Z575,Z575⟩,⟨(R u96 Z1580 96),Z5420,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2330,Z6224,Z2330,Z2330⟩,⟨Z3321,Z7056,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z853 65),Z4688,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1753,Z5566,Z1753,Z1753⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6432 u104 104),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3531,(R Z7295 u80 80),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R (R Z7305 u80 80) u116 116),(R u1 Z5 1)⟩,⟨(R u26 Z869 26),(R Z4719 u117 117),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1758,(R Z5583 u117 117),Z1758,Z1758⟩,⟨(R u57 Z2512 57),Z6448,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z192 u84 84),Z3739,Z7546,(R Z192 u84 84)⟩,⟨Z1121,(R (R Z5091 u20 20) u84 84),Z1121,Z1121⟩,⟨Z1919,Z5763,Z1919,Z1919⟩,⟨(R Z2795 u56 56),Z6724,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4020,Z7784,(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),Z5211,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2126 121),(R Z6014 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z6898,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z596 u108 108),Z4390,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u96 Z1585 96),Z5429,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2342,(R Z6236 u80 80),Z2342,Z2342⟩,⟨Z3327,Z7067,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,Z7347,(R u65 Z25 65)⟩,⟨(R Z941 u20 20),Z4773,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u107 Z1793 107),Z5680,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2605,(R Z6516 u104 104),Z2605,Z2605⟩⟩,⟨⟨Z289,Z3787,(R Z7594 u28 28),Z289⟩,⟨(R u7 Z1148 7),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,(R Z5784 u117 117),Z1957,Z1957⟩,⟨(R u120 Z2857 120),Z6767,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R (R Z4150 u20 20) u84 84),(R (R Z7835 u104 104) u116 116),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1388,Z5250,Z1388,Z1388⟩,⟨Z2187,Z6068,Z2187,Z2187⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6932 u80 80),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z651,Z4484,Z651,Z651⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5467,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R u126 Z2377 126),(R Z6294 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,Z7122,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,(R (R Z7418 u80 80) u104 104),(R u1 Z43 1)⟩,⟨Z1047,Z4854,Z1047,Z1047⟩,⟨Z1827,Z5701,Z1827,Z1827⟩,⟨Z2655,Z6600,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z318 71),Z3835,Z7654,(R u71 Z318 71)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z5144 u20 20) u84 84) u117 117),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R u7 Z1995 7),Z5841,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2942 57),(R (R Z6844 u28 28) u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z514,Z4199,Z514,Z514⟩,⟨(R Z1471 u30 30),Z5270,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2254,Z6124,Z2254,Z2254⟩,⟨(R u126 Z3197 126),(R Z6978 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4560,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z5494,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2428 107),(R (R Z6344 u80 80) u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3452,Z7176,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3694,(R (R (R Z7481 u80 80) u104 104) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R Z4894 u117 117),Z1088,Z1088⟩,⟨(R (R Z1867 u104 104) u116 116),Z5732,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2723,(R Z6678 u104 104),Z2723,Z2723⟩⟩,⟨⟨(R u7 Z335 7),Z3876,(R Z7735 u28 28),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R (R Z5172 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2055 u56 56),Z5964,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2958 121),(R (R Z6876 u104 104) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z547,Z4252,Z547,Z547⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5297,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2308,Z6180,Z2308,Z2308⟩,⟨(R Z3234 u64 64),(R Z7025 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z783 u32 32),Z4646,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1737,(R Z5538 u117 117),Z1737,Z1737⟩,⟨Z2454,(R Z6394 u116 116),Z2454,Z2454⟩,⟨Z3505,(R Z7251 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3563,Z7320,(R u1 Z12 1)⟩,⟨Z897,(R (R Z4754 u20 20) u84 84),Z897,Z897⟩,⟨Z1762,Z5656,Z1762,Z1762⟩,⟨(R u121 Z2542 121),Z6464,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3756,(R Z7558 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,(R (R Z5096 u20 20) u84 84),Z1126,Z1126⟩,⟨(R Z1923 u117 117),Z5768,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z2815 126),(R Z6733 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4036 u117 117),(R Z7798 u104 104),(R u1 Z405 1)⟩,⟨Z1370,Z5217,Z1370,Z1370⟩,⟨Z2149,(R Z6024 u116 116),Z2149,Z2149⟩,⟨(R u121 Z3048 121),Z6911,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u14 Z602 14),Z4399,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1590,Z5448,Z1590,Z1590⟩,⟨Z2347,Z6252,Z2347,Z2347⟩,⟨Z3339,(R Z7073 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3608,(R (R Z7360 u28 28) u116 116),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),Z4801,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u107 Z1805 107),Z5685,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2611,(R Z6548 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R Z297 u78 78),Z3803,Z7606,(R Z297 u78 78)⟩,⟨(R u71 Z1163 71),(R (R Z5130 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1973 u104 104),Z5818,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2868,(R (R Z6783 u28 28) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4164 u20 20) u84 84),(R (R Z7848 u104 104) u116 116),(R u26 Z456 26)⟩,⟨Z1392,(R Z5254 u117 117),Z1392,Z1392⟩,⟨(R u107 Z2230 107),Z6092,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3124,(R Z6940 u80 80),Z3124,Z3124⟩⟩,⟨⟨(R u14 Z657 14),Z4508,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1659,Z5472,Z1659,Z1659⟩,⟨(R u126 Z2388 126),(R Z6308 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3388,(R (R Z7133 u28 28) u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R (R Z7442 u80 80) u116 116),(R u65 Z63 65)⟩,⟨Z1070,Z4862,Z1070,Z1070⟩,⟨Z1831,Z5709,Z1831,Z1831⟩,⟨Z2659,Z6628,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z322 71),Z3858,(R Z7674 u108 108),(R u71 Z322 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R Z5150 u20 20) u84 84),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u71 Z2018 71),(R Z5848 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),(R Z6858 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4212,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1481,Z5275,Z1481,Z1481⟩,⟨Z2258,Z6142,Z2258,Z2258⟩,⟨(R u126 Z3205 126),(R Z6990 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4568,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z5502,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2433 107),Z6356,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3469,(R (R Z7192 u28 28) u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3708,Z7495,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z5061 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1876,Z5737,Z1876,Z1876⟩,⟨Z2738,(R Z6688 u104 104),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z339 7),Z3880,(R (R Z7749 u28 28) u104 104),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),(R (R Z5177 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2091 57),Z5976,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2962 121),(R Z6886 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z553,Z4332,Z553,Z553⟩,⟨Z1566,Z5302,Z1566,Z1566⟩,⟨Z2318,(R Z6196 u28 28),Z2318,Z2318⟩,⟨(R Z3258 u128 128),(R Z7038 u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4660 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1741,Z5545,Z1741,Z1741⟩,⟨Z2472,(R Z6410 u28 28),Z2472,Z2472⟩,⟨Z3521,(R Z7263 u116 116),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3569,(R Z7333 u28 28),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),(R (R Z4760 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1768,Z5661,Z1768,Z1768⟩,⟨Z2560,(R Z6480 u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3763,(R Z7578 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5101 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1931,Z5773,Z1931,Z1931⟩,⟨Z2836,(R Z6743 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4132 u20 20) u84 84),(R (R Z7810 u104 104) u116 116),(R u65 Z422 65)⟩,⟨Z1375,Z5223,Z1375,Z1375⟩,⟨(R Z2159 u58 58),Z6032,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6920,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4408 u117 117),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1597,Z5454,Z1597,Z1597⟩,⟨(R u62 Z2356 62),Z6268,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3353,(R Z7081 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R Z7383 u104 104),(R u65 Z34 65)⟩,⟨Z969,Z4839,Z969,Z969⟩,⟨Z1819,Z5691,Z1819,Z1819⟩,⟨Z2619,(R (R Z6562 u28 28) u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z305 7),Z3809,(R Z7621 u116 116),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,(R Z5824 u117 117),Z1977,Z1977⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6800,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨Z481,(R (R Z4171 u20 20) u84 84),Z481,Z481⟩,⟨Z1430,Z5260,Z1430,Z1430⟩,⟨(R u107 Z2235 107),Z6104,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6953,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4528,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u1 Z1674 1),(R Z5484 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2404,(R Z6328 u80 80),Z2404,Z2404⟩,⟨Z3425,(R Z7154 u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3674,(R Z7455 u80 80),(R u65 Z67 65)⟩,⟨(R Z1075 u117 117),Z4867,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1835,(R Z5713 u117 117),Z1835,Z1835⟩,⟨(R Z2663 u116 116),(R Z6648 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3862,(R (R Z7683 u108 108) u116 116),(R u71 Z327 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z5155 u20 20) u84 84),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u71 Z2023 71),Z5856,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2950 121),(R Z6864 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u107 Z526 107),Z4224,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1490,Z5287,Z1490,Z1490⟩,⟨Z2262,Z6158,Z2262,Z2262⟩,⟨(R u126 Z3209 126),(R (R Z6997 u28 28) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4588,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1720,Z5522,Z1720,Z1720⟩,⟨(R u107 Z2438 107),Z6368,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3475,Z7209,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3715,(R Z7510 u116 116),(R Z164 u20 20)⟩,⟨Z1107,(R (R Z5066 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1888,Z5742,Z1888,Z1888⟩,⟨Z2744,(R (R Z6695 u108 108) u116 116),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z343 7),Z3885,(R (R Z7755 u28 28) u108 108),(R u7 Z343 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5182 u20 20) u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2105 u43 43),(R Z5992 u28 28),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6890,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z561,Z4347,Z561,Z561⟩,⟨(R Z1577 u32 32),(R Z5309 u117 117),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2325,Z6212,Z2325,Z2325⟩,⟨Z3317,(R Z7051 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z847 65),(R Z4679 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1749,Z5561,Z1749,Z1749⟩,⟨(R Z2480 u64 64),Z6424,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3527,(R (R Z7285 u104 104) u116 116),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,Z7337,(R u65 Z20 65)⟩,⟨Z917,(R (R (R Z4764 u20 20) u84 84) u117 117),Z917,Z917⟩,⟨(R Z1789 u43 43),Z5667,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2582 u58 58),Z6492,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u14 Z265 14),Z3780,(R Z7590 u28 28),(R u14 Z265 14)⟩,⟨(R u7 Z1141 7),(R (R Z5107 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1945,Z5778,Z1945,Z1945⟩,⟨(R Z2848 u56 56),(R Z6754 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4142 u20 20) u84 84),(R (R Z7825 u104 104) u116 116),(R u65 Z430 65)⟩,⟨Z1379,(R Z5231 u117 117),Z1379,Z1379⟩,⟨Z2180,(R Z6044 u80 80),Z2180,Z2180⟩,⟨Z3079,Z6925,Z3079,Z3079⟩⟩,⟨⟨(R Z646 u78 78),Z4472,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u96 Z1634 96),(R Z5460 u117 117),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6280 u108 108),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3372,Z7101,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R Z7399 u80 80),(R u1 Z38 1)⟩,⟨Z1038,Z4847,Z1038,Z1038⟩,⟨Z1823,Z5696,Z1823,Z1823⟩,⟨Z2634,(R Z6584 u104 104),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z314 7),Z3824,(R Z7641 u116 116),(R u7 Z314 7)⟩,⟨Z1182,(R (R Z5140 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u7 Z1987 7),(R Z5833 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2938 57),Z6833,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4183 u20 20) u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1461,(R Z5264 u117 117),Z1461,Z1461⟩,⟨(R (R u107 Z2239 107) u108 108),Z6114,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R u62 Z3181 62),(R Z6961 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4540 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),Z5489,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2423 u43 43),(R (R Z6336 u80 80) u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3443,Z7160,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,(R (R Z7474 u80 80) u104 104),(R u65 Z71 65)⟩,⟨Z1080,(R Z4885 u117 117),Z1080,Z1080⟩,⟨Z1842,Z5726,Z1842,Z1842⟩,⟨Z2669,Z6664,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z331 71),Z3868,(R Z7716 u116 116),(R u71 Z331 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5167 u20 20) u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2048,(R Z5871 u117 117),Z2048,Z2048⟩,⟨(R u121 Z2954 121),(R Z6870 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4236,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1498,Z5292,Z1498,Z1498⟩,⟨Z2268,Z6168,Z2268,Z2268⟩,⟨Z3230,Z7016,Z3230,Z3230⟩⟩,⟨⟨(R Z754 u80 80),Z4632,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1729,Z5527,Z1729,Z1729⟩,⟨Z2443,(R Z6382 u104 104),Z2443,Z2443⟩,⟨Z3498,Z7232,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3733,(R (R Z7529 u28 28) u116 116),(R Z188 u84 84)⟩,⟨Z1114,(R (R Z5071 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1897,(R Z5749 u117 117),Z1897,Z1897⟩,⟨(R u62 Z2781 62),Z6708,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z366 71),Z3992,(R (R Z7768 u28 28) u116 116),(R u71 Z366 71)⟩,⟨Z1353,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1353,Z1353⟩,⟨(R u121 Z2119 121),Z6004,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6894,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z580,Z4380,Z580,Z580⟩,⟨(R u96 Z1581 96),Z5421,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2332,(R Z6226 u116 116),Z2332,Z2332⟩,⟨Z3322,(R Z7058 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z854 65),Z4691,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1754,Z5571,Z1754,Z1754⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),(R Z6436 u108 108),(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128)⟩,⟨Z3533,(R (R Z7297 u28 28) u80 80),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3548,Z7308,(R u1 Z6 1)⟩,⟨(R u26 Z873 26),(R Z4720 u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1759,Z5586,Z1759,Z1759⟩,⟨(R u57 Z2518 57),Z6452,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z194,Z3750,(R Z7552 u104 104),Z194⟩,⟨Z1123,(R (R Z5092 u20 20) u84 84),Z1123,Z1123⟩,⟨(R Z1920 u117 117),(R Z5764 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6725,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4022,(R Z7785 u116 116),(R u1 Z396 1)⟩,⟨(R Z1364 u28 28),Z5212,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2128 121),(R Z6016 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),(R Z6899 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4391,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u96 Z1586 96),Z5444,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2344,Z6240,Z2344,Z2344⟩,⟨Z3328,(R Z7068 u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,(R Z7356 u28 28),(R u65 Z26 65)⟩,⟨(R Z942 u20 20),Z4774,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u107 Z1796 107),Z5681,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2607 u116 116),Z6524,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R Z294 u78 78),Z3789,(R (R Z7595 u28 28) u116 116),(R Z294 u78 78)⟩,⟨(R u7 Z1149 7),(R (R Z5113 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1968,(R Z5785 u117 117),Z1968,Z1968⟩,⟨(R u120 Z2858 120),(R Z6769 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z4152 u20 20) u84 84),(R Z7837 u108 108),(R u14 Z447 14)⟩,⟨Z1389,Z5251,Z1389,Z1389⟩,⟨(R Z2188 u108 108),Z6076,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z6934 u80 80),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u14 Z653 14),Z4488,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5468,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R u126 Z2380 126),(R Z6296 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,(R Z7124 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R (R Z7424 u28 28) u80 80),(R u1 Z44 1)⟩,⟨Z1048,Z4857,Z1048,Z1048⟩,⟨Z1828,(R Z5703 u117 117),Z1828,Z1828⟩,⟨Z2656,Z6604,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z319 71),Z3837,Z7661,(R u71 Z319 71)⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R Z5146 u20 20) u84 84),(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨(R u7 Z1996 7),Z5842,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2943 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z515 u43 43),Z4205,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1472 u30 30),Z5271,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2255,(R Z6130 u28 28),Z2255,Z2255⟩,⟨(R u126 Z3198 126),(R Z6980 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4562,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R Z5495 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2430,(R Z6348 u80 80),Z2430,Z2430⟩,⟨Z3454,(R Z7178 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3696,(R (R (R Z7484 u80 80) u108 108) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1095,Z4897,Z1095,Z1095⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5733,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2729,(R Z6680 u104 104),Z2729,Z2729⟩⟩,⟨⟨(R u7 Z336 7),Z3877,(R (R Z7737 u28 28) u108 108),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R (R Z5173 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2056 u56 56),Z5968,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2959 121),(R (R Z6879 u108 108) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z548,Z4316,Z548,Z548⟩,⟨Z1553,Z5298,Z1553,Z1553⟩,⟨Z2310,Z6184,Z2310,Z2310⟩,⟨Z3254,Z7026,Z3254,Z3254⟩⟩,⟨⟨Z811,Z4648,Z811,Z811⟩,⟨Z1738,Z5541,Z1738,Z1738⟩,⟨Z2459,Z6400,Z2459,Z2459⟩,⟨Z3506,(R (R Z7253 u28 28) u108 108),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3564,(R Z7322 u28 28),(R u1 Z13 1)⟩,⟨Z909,(R (R Z4756 u20 20) u84 84),Z909,Z909⟩,⟨Z1763,Z5657,Z1763,Z1763⟩,⟨(R u121 Z2547 121),Z6468,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3757,(R (R Z7562 u108 108) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R (R Z5097 u20 20) u84 84),Z1127,Z1127⟩,⟨Z1924,Z5769,Z1924,Z1924⟩,⟨(R u126 Z2816 126),(R Z6738 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4123 u20 20) u84 84),(R Z7799 u108 108),(R u65 Z415 65)⟩,⟨Z1372,(R Z5218 u117 117),Z1372,Z1372⟩,⟨Z2151,Z6028,Z2151,Z2151⟩,⟨(R u121 Z3055 121),(R Z6915 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u14 Z603 14),Z4404,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1591,Z5449,Z1591,Z1591⟩,⟨Z2348,(R Z6256 u28 28),Z2348,Z2348⟩,⟨Z3341,(R Z7076 u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3609,Z7364,(R u65 Z31 65)⟩,⟨(R Z966 u84 84),Z4814,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u107 Z1808 107),Z5687,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2612 u116 116),(R (R Z6552 u28 28) u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R Z298 u78 78),Z3805,(R Z7618 u104 104),(R Z298 u78 78)⟩,⟨(R u71 Z1165 71),(R (R Z5131 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1974 u104 104),(R Z5819 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2877 u117 117),(R Z6786 u80 80),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u14 Z458 14),(R (R Z4167 u20 20) u84 84),(R (R Z7851 u108 108) u116 116),(R u14 Z458 14)⟩,⟨Z1393,Z5256,Z1393,Z1393⟩,⟨(R u107 Z2232 107),(R Z6094 u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6942 u80 80) u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u14 Z663 14),Z4512,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u1 Z1663 1),Z5481,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2391 126),(R (R Z6312 u28 28) u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3390,(R (R Z7135 u28 28) u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R (R Z7447 u28 28) u80 80),(R u65 Z64 65)⟩,⟨(R Z1072 u117 117),Z4863,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1832,Z5710,Z1832,Z1832⟩,⟨(R Z2660 u116 116),Z6632,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3859,Z7675,(R u71 Z324 71)⟩,⟨(R u96 Z1222 96),(R (R Z5151 u20 20) u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u71 Z2019 71),(R Z5849 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),(R Z6859 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z522,Z4215,Z522,Z522⟩,⟨Z1484,Z5276,Z1484,Z1484⟩,⟨Z2259,Z6144,Z2259,Z2259⟩,⟨(R u126 Z3206 126),(R Z6993 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4575 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,(R Z5504 u117 117),Z1706,Z1706⟩,⟨(R u107 Z2434 107),(R Z6362 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3470,(R Z7196 u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z141,Z3710,(R Z7502 u28 28),Z141⟩,⟨(R Z1102 u30 30),(R (R Z5062 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1877,Z5738,Z1877,Z1877⟩,⟨Z2740,(R Z6690 u108 108),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z340 7),Z3881,(R (R Z7752 u28 28) u116 116),(R u7 Z340 7)⟩,⟨(R Z1282 u90 90),(R (R Z5178 u20 20) u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2093 57),Z5980,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2963 121),Z6887,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z555,Z4340,Z555,Z555⟩,⟨Z1568,Z5305,Z1568,Z1568⟩,⟨Z2319,Z6200,Z2319,Z2319⟩,⟨(R Z3259 u128 128),(R Z7043 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4666,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,(R Z5547 u117 117),Z1743,Z1743⟩,⟨(R Z2475 u64 64),(R Z6411 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3522,(R Z7276 u116 116),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,Z7334,(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4761 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1771,Z5664,Z1771,Z1771⟩,⟨Z2573,Z6484,Z2573,Z2573⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3775,Z7582,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5103 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1934,Z5774,Z1934,Z1934⟩,⟨Z2839,(R Z6744 u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4133 u20 20) u84 84),(R (R Z7813 u108 108) u116 116),(R u65 Z424 65)⟩,⟨Z1376,Z5224,Z1376,Z1376⟩,⟨(R Z2161 u58 58),Z6036,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z3059 121),Z6921,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z625,Z4416,Z625,Z625⟩,⟨Z1598,Z5457,Z1598,Z1598⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6271,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3355,Z7089,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R Z7384 u108 108),Z35⟩,⟨Z1023,Z4842,Z1023,Z1023⟩,⟨Z1820,Z5692,Z1820,Z1820⟩,⟨Z2620,Z6572,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z306 7),Z3817,Z7622,(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R (R Z5136 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1981 7),Z5826,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6808 u28 28),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4172 u20 20) u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 Z1439 96),Z5261,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6106,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6955 u108 108),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4531,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u1 Z1675 1),Z5486,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2409,(R (R Z6330 u80 80) u104 104),Z2409,Z2409⟩,⟨Z3427,(R Z7156 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R (R Z7459 u80 80) u116 116),(R u65 Z68 65)⟩,⟨Z1076,Z4882,Z1076,Z1076⟩,⟨Z1836,Z5715,Z1836,Z1836⟩,⟨(R Z2664 u116 116),Z6652,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3863,(R Z7691 u28 28),(R u71 Z328 71)⟩,⟨Z1235,(R (R Z5156 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2024 u104 104),(R Z5858 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2951 121),(R Z6865 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u107 Z529 107),Z4228,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1495,(R Z5288 u117 117),Z1495,Z1495⟩,⟨(R Z2264 u43 43),Z6160,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R Z6999 u28 28) u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),Z4624,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1723,Z5524,Z1723,Z1723⟩,⟨(R u107 Z2439 107),Z6372,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3488,(R Z7217 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3725,(R Z7518 u108 108),(R Z166 u20 20)⟩,⟨Z1108,(R (R Z5067 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1893,(R Z5743 u117 117),Z1893,Z1893⟩,⟨Z2772,(R (R Z6696 u108 108) u116 116),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z344 7),Z3886,(R (R Z7757 u28 28) u116 116),(R u7 Z344 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5996,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z564,Z4348,Z564,Z564⟩,⟨(R Z1578 u32 32),Z5312,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2326,(R Z6216 u104 104),Z2326,Z2326⟩,⟨Z3318,(R Z7053 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z849 65),(R Z4680 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,(R Z5562 u117 117),Z1750,Z1750⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z6426,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3528,(R (R Z7288 u108 108) u116 116),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R Z7338 u104 104),(R u65 Z21 65)⟩,⟨Z935,(R (R Z4766 u20 20) u84 84),Z935,Z935⟩,⟨(R Z1790 u43 43),(R Z5668 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2585 u58 58),Z6500,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u14 Z267 14),Z3782,(R Z7591 u28 28),(R u14 Z267 14)⟩,⟨(R u7 Z1143 7),(R (R Z5108 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1948,(R Z5779 u117 117),Z1948,Z1948⟩,⟨(R Z2849 u56 56),Z6757,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4144 u20 20) u84 84),(R (R Z7828 u108 108) u116 116),(R u65 Z431 65)⟩,⟨Z1381,Z5233,Z1381,Z1381⟩,⟨(R Z2183 u108 108),Z6052,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6926,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z647 u78 78),Z4473,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u96 Z1637 96),Z5462,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u62 Z2365 62),Z6284,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3373,Z7112,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R Z7405 u80 80),(R u1 Z39 1)⟩,⟨Z1041,Z4848,Z1041,Z1041⟩,⟨Z1824,Z5697,Z1824,Z1824⟩,⟨Z2635,(R Z6588 u108 108),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z315 7),Z3825,(R Z7646 u28 28),(R u7 Z315 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5141 u20 20) u84 84),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u7 Z1990 7),(R Z5834 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),(R Z6841 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4184 u20 20) u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1464,Z5266,Z1464,Z1464⟩,⟨(R (R u107 Z2240 107) u108 108),Z6115,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R u62 Z3182 62),Z6965,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z710 7),Z4548,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R Z5490 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2425,(R Z6338 u80 80),Z2425,Z2425⟩,⟨Z3445,(R Z7161 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3690,(R (R Z7475 u80 80) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,Z4887,Z1082,Z1082⟩,⟨Z1848,(R Z5728 u117 117),Z1848,Z1848⟩,⟨Z2674,(R Z6668 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z332 71),Z3873,(R Z7718 u104 104),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,Z5883,Z2052,Z2052⟩,⟨(R u121 Z2955 121),Z6871,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4239 u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1499,Z5293,Z1499,Z1499⟩,⟨Z2295,Z6172,Z2295,Z2295⟩,⟨Z3231,(R Z7020 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u14 Z762 14),(R Z4635 u117 117),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1731,(R Z5528 u117 117),Z1731,Z1731⟩,⟨(R u107 Z2444 107),(R Z6384 u104 104),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3500,(R Z7236 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z189,Z3735,Z7533,Z189⟩,⟨Z1116,(R (R Z5072 u20 20) u84 84),Z1116,Z1116⟩,⟨Z1898,Z5752,Z1898,Z1898⟩,⟨(R u62 Z2789 62),(R Z6710 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4004,(R Z7780 u116 116),(R (R Z386 u80 80) u104 104)⟩,⟨Z1358,(R (R (R Z5189 u20 20) u84 84) u117 117),Z1358,Z1358⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6006,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3022 57),Z6895,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z586,Z4382,Z586,Z586⟩,⟨(R u96 Z1582 96),Z5423,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2334,(R Z6228 u116 116),Z2334,Z2334⟩,⟨Z3323,Z7059,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z856 65),Z4692,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,(R Z5573 u117 117),Z1755,Z1755⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),Z6440,(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128)⟩,⟨Z3534,(R Z7298 u80 80),Z3534,Z3534⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41055 ok41055)
