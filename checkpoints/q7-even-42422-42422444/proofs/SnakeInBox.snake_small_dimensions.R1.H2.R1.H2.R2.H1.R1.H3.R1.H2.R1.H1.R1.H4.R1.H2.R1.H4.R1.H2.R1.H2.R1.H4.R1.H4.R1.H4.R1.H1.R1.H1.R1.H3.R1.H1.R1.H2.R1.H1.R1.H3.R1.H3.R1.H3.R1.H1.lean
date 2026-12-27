import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s45384 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 140204243271902) (lf 90117) (lf 90117)) (node (lf 18143888236557) (lf 7084387488397454164012) (lf 18143888236557) (lf 18143888236557)) (node (lf 100617327796375) (lf 6125039685380314759180) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 7969930278730879074340) (lf 1744981) (lf 1744981))) (node (node (lf 10268778629) (lf 3260721) (lf 10268778629) (lf 10268778629)) (node (lf 3422871587) (lf 9371972912422530613306) (lf 3422871587) (lf 3422871587)) (node (lf 5570650179) (lf 7305631310497920057364) (lf 5570650179) (lf 5570650179)) (node (lf 1794261) (lf 114361557975102) (lf 1794261) (lf 1794261))) (node (node (lf 3288604689) (lf 981883683873701940) (lf 3288604689) (lf 3288604689)) (node (lf 1515685) (lf 139653681234026) (lf 1515685) (lf 1515685)) (node (lf 48933703852103) (lf 8781397859094644441110) (lf 48933703852103) (lf 48933703852103)) (lf 56631493189671)) (node (node (lf 84022336846697872777953286) (lf 7379472332187444281368) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446957) (lf 828759097586614280) (lf 62126769446957) (lf 62126769446957)) (node (lf 13758980293) (lf 7674755346455666966554) (lf 13758980293) (lf 13758980293)) (lf 140203907735783))) (node (node (node (lf 1204359) (lf 3244301) (lf 1204359) (lf 1204359)) (node (lf 10537312397) (lf 102266661453876) (lf 10537312397) (lf 10537312397)) (node (lf 12416622745) (lf 7231871351402665394188) (lf 12416622745) (lf 12416622745)) (node (lf 14564368533) (lf 936839987327385638) (lf 14564368533) (lf 14564368533))) (node (node (lf 1155085) (lf 3293511) (lf 1155085) (lf 1155085)) (node (lf 10773132750418740527108) (lf 128655746220096) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042021443) (lf 936849887495585812) (lf 55531042021443) (lf 55531042021443)) (node (lf 8523604059) (lf 972888582535184458) (lf 8523604059) (lf 8523604059))) (node (node (lf 1812111379) (lf 1144016569262653498) (lf 1812111379) (lf 1812111379)) (node (lf 129205167038635) (lf 5903624711100845686792) (lf 129205167038635) (lf 129205167038635)) (node (lf 14564270279) (lf 1071957876451164182) (lf 14564270279) (lf 14564270279)) (lf 9076870067985174806694)) (node (node (lf 48930482233365) (lf 7822320290746845429784) (lf 48930482233365) (lf 48930482233365)) (node (lf 132504104607917) (lf 999873890375680008) (lf 132504104607917) (lf 132504104607917)) (node (lf 6375989319) (lf 7969759139746015428640) (lf 6375989319) (lf 6375989319)) (lf 9372022478413690945710))) (node (node (node (lf 4630618117) (lf 3162391) (lf 4630618117) (lf 4630618117)) (node (lf 10671579287) (lf 7379562420672666271798) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244527) (lf 999900281742016524) (lf 35738356244527) (lf 35738356244527)) (node (lf 1777753) (lf 882806693443436586) (lf 1777753) (lf 1777753))) (node (node (lf 7527046286980976582794) (lf 3285391) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 125906229502117) (lf 131954818023496) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 7674755343157132083220) (lf 125907840344261) (lf 125907840344261)) (node (lf 6308888608) (lf 972888576092618814) (lf 6308888608) (lf 6308888608))) (node (node (lf 1220629) (lf 13691347020) (lf 1220629) (lf 1220629)) (node (lf 24741830492172) (lf 7453160220494521352200) (lf 24741830492172) (lf 24741830492172)) (node (lf 58829174317131) (lf 8781559988681230073878) (lf 58829174317131) (lf 58829174317131)) (lf 60480320978986)) (node (node (lf 119307817394325) (lf 6863008536317934354460) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550840499) (lf 5682263784414951669772) (lf 12550840499) (lf 12550840499)) (node (lf 7583965263) (lf 7305793446681575456800) (lf 7583965263) (lf 7583965263)) (lf 811059))) (node (node (node (lf 188423) (lf 3227941) (lf 188423) (lf 188423)) (node (lf 106113677910173) (lf 9371999931821271629878) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 828744804740546580) (lf 1581121) (lf 1581121)) (node (lf 14564262040) (lf 936849889374634032) (lf 14564262040) (lf 14564262040))) (node (node (lf 1695883) (lf 10201653272) (lf 1695883) (lf 1695883)) (node (lf 127005875298467) (lf 128657088397396) (lf 127005875298467) (lf 127005875298467)) (node (lf 6912811079) (lf 7969714098252183502870) (lf 6912811079) (lf 6912811079)) (node (lf 15772475619) (lf 8191327257303536304202) (lf 15772475619) (lf 15772475619))) (node (node (lf 117108525703317) (lf 15435874315) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 7674566185375712411656) (lf 3154468903) (lf 3154468903)) (node (lf 8634004080183119200394) (lf 7305703371390492999706) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129856897103)) (node (node (lf 85232590831888008332066826) (lf 109961632350236) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 99517816152213) (lf 6051207673089068548108) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080978823360086160) (lf 792723698531827748) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 974903)))) (node (node (node (node (lf 155655) (lf 3227907) (lf 155655) (lf 155655)) (node (lf 17594132414476) (lf 9371810775139363586092) (lf 17594132414476) (lf 17594132414476)) (node (lf 1107986675685277846) (lf 7231844329804901122060) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 48933972254741) (lf 828759099599880230) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 110511187435657) (lf 3277119) (lf 110511187435657) (lf 110511187435657)) (node (lf 11476983971) (lf 131953878499386) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 828753600833699860) (lf 14161584323) (lf 14161584323)) (node (lf 1745053) (lf 891820490707484740) (lf 1745053) (lf 1745053))) (node (node (lf 10805715085) (lf 12080734260) (lf 10805715085) (lf 10805715085)) (node (lf 1450121) (lf 5903588682303826657288) (lf 1450121) (lf 1450121)) (node (lf 44535120437257) (lf 7231916392896497319958) (lf 44535120437257) (lf 44535120437257)) (lf 15504007367)) (node (node (lf 711652314142883974) (lf 98966247473176) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 91882494649641645491191824) (lf 101164197068808) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 114912724033677) (lf 828752502127362080) (lf 114912724033677) (lf 114912724033677)) (lf 140203773485287))) (node (node (node (lf 1335435) (lf 3162383) (lf 1335435) (lf 1335435)) (node (lf 2214846487) (lf 116560312827956) (lf 2214846487) (lf 2214846487)) (node (lf 34638576115739) (lf 7674611223571009454092) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973368903) (lf 7305793449980110340134) (lf 5973368903) (lf 5973368903))) (node (node (lf 80999653353768227677749252) (lf 3244363) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611185315) (lf 112163608428616) (lf 11611185315) (lf 11611185315)) (node (lf 55531042054213) (lf 1071938082557116436) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610177917086) (lf 1071971072872398928) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 5570224147) (lf 12886040640) (lf 5570224147) (lf 5570224147)) (node (lf 6862972516324592599178) (lf 7305577260705321746440) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399365) (lf 1071939182068744214) (lf 14027399365) (lf 14027399365)) (lf 16175128777)) (node (node (lf 88520954929301) (lf 112160387203096) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607889) (lf 7674728314962298044424) (lf 132504104607889) (lf 132504104607889)) (node (lf 14027448519) (lf 7969786161343779700768) (lf 14027448519) (lf 14027448519)) (lf 7584202800))) (node (node (node (lf 9463472261) (lf 3293463) (lf 9463472261) (lf 9463472261)) (node (lf 1318945) (lf 109963377180726) (lf 1318945) (lf 1318945)) (node (lf 35738356211743) (lf 972854491232059404) (lf 35738356211743) (lf 35738356211743)) (node (lf 729161) (lf 909820588183765034) (lf 729161) (lf 729161))) (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (node (lf 30239724199971) (lf 119860458373196) (lf 30239724199971) (lf 30239724199971)) (node (lf 125908377247941) (lf 828747003898052630) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181475939) (lf 999917870841004094) (lf 7181475939) (lf 7181475939))) (node (node (lf 46731190542357) (lf 14227767307) (lf 46731190542357) (lf 46731190542357)) (node (lf 95119232770189) (lf 8781325793804024987656) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829979607107) (lf 8191327228716233981974) (lf 58829979607107) (lf 58829979607107)) (lf 131407411962027)) (node (node (lf 119309428072601) (lf 7084387479601361141788) (lf 119309428072601) (lf 119309428072601)) (node (lf 12282388643) (lf 6272559594774731063308) (lf 12282388643) (lf 12282388643)) (node (lf 5436448785) (lf 7969885240535582031904) (lf 5436448785) (lf 5436448785)) (lf 2023635))) (node (node (node (lf 1237127) (lf 3227943) (lf 1237127) (lf 1237127)) (node (lf 106113677893777) (lf 7379562422871689527354) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362469408) (lf 7674521155976508391444) (lf 4362469408) (lf 4362469408)) (node (lf 50033349713947) (lf 999895880608235568) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1433759) (lf 819740903148535836) (lf 1433759) (lf 1433759)) (node (lf 11208532105) (lf 126458467762266) (lf 11208532105) (lf 11208532105)) (node (lf 113812943986883) (lf 828752501456273430) (lf 113812943986883) (lf 113812943986883)) (lf 15772442787)) (node (node (lf 117110136348821) (lf 16107233392) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 6272631650169745866760) (lf 7449468967) (lf 7449468967)) (node (lf 1679437) (lf 891813891624452122) (lf 1679437) (lf 1679437)) (lf 69826438324327)) (node (node (lf 102815008792731) (lf 125354795368476) (lf 102815008792731) (lf 102815008792731)) (node (lf 99517749035156) (lf 7231799293808627335180) (lf 99517749035156) (lf 99517749035156)) (node (lf 6107603027) (lf 101166076117028) (lf 6107603027) (lf 6107603027)) (lf 139654554501302)))) (node (node (node (node (lf 548883) (lf 3178761) (lf 548883) (lf 548883)) (node (lf 88521223397517) (lf 116559775957036) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288719541) (lf 7969714092754625363980) (lf 106115288719541) (lf 106115288719541)) (node (lf 46734747664404) (lf 882806693175001126) (lf 46734747664404) (lf 46734747664404))) (node (node (lf 106507) (lf 3195205) (lf 106507) (lf 106507)) (node (lf 8338730055520019054755) (lf 9371846814931498893376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 7231889370199221420052) (lf 15235342531) (lf 15235342531)) (node (lf 778331) (lf 999906881764573252) (lf 778331) (lf 778331))) (node (node (lf 11879456905) (lf 12214919222) (lf 11879456905) (lf 11879456905)) (node (lf 58827831877675) (lf 6493884492663606050824) (lf 58827831877675) (lf 58827831877675)) (node (lf 396360752573218824) (lf 8781442895090918227990) (lf 396360752573218824) (lf 396360752573218824)) (lf 15503777959)) (node (node (lf 1253401) (lf 9371765728147973521432) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 936849886690279432) (lf 132503030849709) (lf 132503030849709)) (node (lf 1695823) (lf 7969732118148251156512) (lf 1695823) (lf 1695823)) (lf 140203773485231))) (node (node (node (lf 1597603) (lf 3293455) (lf 1597603) (lf 1597603)) (node (lf 4228112411) (lf 126455917625396) (lf 4228112411) (lf 4228112411)) (node (lf 32438948806682) (lf 7231916387398939181068) (lf 32438948806682) (lf 32438948806682)) (node (lf 6376022039) (lf 7453376409769309945894) (lf 6376022039) (lf 6376022039))) (node (node (lf 95118293082253) (lf 3178833) (lf 95118293082253) (lf 95118293082253)) (node (lf 125905692565667) (lf 8634031099575349706824) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681079912863791333380) (lf 7969876226739257507860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1144036915530023070) (lf 891820483057057854) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 12013707411) (lf 13422362631) (lf 12013707411) (lf 12013707411)) (node (lf 8633913991695749628042) (lf 5682272789415183171592) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13490495625) (lf 7969876227838769135638) (lf 13490495625) (lf 13490495625)) (lf 1974501)) (node (node (lf 88520954929289) (lf 125354526933016) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959857203) (lf 7969885227341442498568) (lf 3959857203) (lf 3959857203)) (node (lf 14966972619) (lf 972878685319921696) (lf 14966972619) (lf 14966972619)) (lf 16175194289))) (node (node (node (lf 10000375941) (lf 3277083) (lf 10000375941) (lf 10000375941)) (node (lf 2214830105) (lf 116560447045686) (lf 2214830105) (lf 2214830105)) (node (lf 34638576148527) (lf 7969876222341210996748) (lf 34638576148527) (lf 34638576148527)) (node (lf 5973385241) (lf 1071950177185021994) (lf 5973385241) (lf 5973385241))) (node (node (lf 81605370723245044590002182) (lf 109960223064075) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10847144907794593103878) (lf 128656551526476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7822338331541218279556) (lf 8781343815899115896854) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913024067) (lf 7969885260326791331908) (lf 6913024067) (lf 6913024067))) (node (node (lf 46732801122309) (lf 14630469643) (lf 46732801122309) (lf 46732801122309)) (node (lf 96768634470540) (lf 8191047997842755108872) (lf 96768634470540) (lf 96768634470540)) (node (lf 129206509478091) (lf 7305631313796454940698) (lf 129206509478091) (lf 129206509478091)) (lf 130857656139946)) (node (node (lf 7969822186296669536392) (lf 8412580074508629049372) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 6863008549520194945170) (lf 7231790286609372577804) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912858317001) (lf 7969930276531855818784) (lf 114912858317001) (lf 114912858317001)) (lf 1728691))) (node (node (node (lf 40133852209157) (lf 3162411) (lf 40133852209157) (lf 40133852209157)) (node (lf 864779649745649816) (lf 7822320309438543102010) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953518240) (lf 6272586620770541846548) (lf 12953518240) (lf 12953518240)) (node (lf 50033282596890) (lf 7969876242132420296752) (lf 50033282596890) (lf 50033282596890))) (node (node (lf 1187857) (lf 10470088732) (lf 1187857) (lf 1187857)) (node (lf 1450151) (lf 126459138850916) (lf 1450151) (lf 1450151)) (node (lf 8486430125394151096454) (lf 8781388851895389683734) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 6778798148)) (node (node (lf 7822230220957885309074) (lf 17046790270) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040468655) (lf 828753600028393480) (lf 16040468655) (lf 16040468655)) (node (lf 44535388872717) (lf 972862187813453850) (lf 44535388872717) (lf 44535388872717)) (lf 110620845065368920025317422)) (node (node (lf 120409073868947) (lf 139648446742556) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638307581975) (lf 7969669056758351577100) (lf 34638307581975) (lf 34638307581975)) (node (lf 680003) (lf 891802890870964260) (lf 680003) (lf 680003)) (lf 69826908110910)))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 1138821) (lf 1138821)) (node (lf 10537361549) (lf 128654404042796) (lf 10537361549) (lf 10537361549)) (node (lf 106115288719513) (lf 7453223273088327909388) (lf 106115288719513) (lf 106115288719513)) (node (lf 14295916741) (lf 972878685722574886) (lf 14295916741) (lf 14295916741))) (node (node (lf 1155211) (lf 3342661) (lf 1155211) (lf 1155211)) (node (lf 55528894275619) (lf 125357211287616) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 7453277320681902964756) (lf 1613893) (lf 1613893)) (node (lf 778271) (lf 972886383511928902) (lf 778271) (lf 778271))) (node (node (lf 14027202705) (lf 1053944576715079738) (lf 14027202705) (lf 14027202705)) (node (lf 102816082665643) (lf 7674476113383164837896) (lf 102816082665643) (lf 102816082665643)) (node (lf 110514274869385) (lf 909828289865531414) (lf 110514274869385) (lf 110514274869385)) (lf 135805726941383)) (node (node (lf 18143619768329) (lf 8412580072309605793816) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953460909) (lf 882780298319216648) (lf 12953460909) (lf 12953460909)) (node (lf 7449747535) (lf 7674593220167616217120) (lf 7449747535) (lf 7449747535)) (lf 9372026984762366017710))) (node (node (node (lf 2483101701) (lf 3227925) (lf 2483101701) (lf 2483101701)) (node (lf 6375858207) (lf 7379535399074901999670) (lf 6375858207) (lf 6375858207)) (node (lf 12550750362) (lf 891813890684928012) (lf 12550750362) (lf 12550750362)) (node (lf 531476438982475846) (lf 7969930279830390702118) (lf 531476438982475846) (lf 531476438982475846))) (node (node (lf 112711552966797) (lf 3342673) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148056197) (lf 9371927884122838220872) (lf 12148056197) (lf 12148056197)) (node (lf 125907571876035) (lf 7674737328758622568468) (lf 125907571876035) (lf 125907571876035)) (node (lf 5973352481) (lf 1071964470836232254) (lf 5973352481) (lf 5973352481))) (node (node (lf 14161207443) (lf 1080976069815566412) (lf 14161207443) (lf 14161207443)) (node (lf 24741897609229) (lf 828744803935240200) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270217) (lf 7969885235038023893014) (lf 14564270217) (lf 14564270217)) (lf 1925227)) (node (node (lf 119307280507017) (lf 139648178307096) (lf 119307280507017) (lf 119307280507017)) (node (lf 3691405347) (lf 8191291192222633558024) (lf 3691405347) (lf 3691405347)) (node (lf 16040845519) (lf 891800691847708704) (lf 16040845519) (lf 16040845519)) (lf 974947))) (node (node (node (lf 13221666949) (lf 3244321) (lf 13221666949) (lf 13221666949)) (node (lf 4362346521) (lf 9371972910223507357750) (lf 4362346521) (lf 4362346521)) (node (lf 96111964126363120197550110) (lf 7969930265536739541004) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14564360392) (lf 7969930282029413957674) (lf 14564360392) (lf 14564360392))) (node (node (lf 1433745) (lf 837753102903230488) (lf 1433745) (lf 1433745)) (node (lf 15503515811) (lf 119860995244116) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172896167501956) (lf 828750302432985110) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504023779) (lf 7674755370644922777670) (lf 15504023779) (lf 15504023779))) (node (node (lf 99516071190675) (lf 15301927012) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 720650711330979848) (lf 3288719403) (lf 3288719403)) (node (lf 129206509461699) (lf 828752501724708890) (lf 129206509461699) (lf 129206509461699)) (lf 1957999)) (node (node (lf 50031738724379) (lf 105563585773596) (lf 50031738724379) (lf 50031738724379)) (node (lf 29140413874196) (lf 7969660049559096819724) (lf 29140413874196) (lf 29140413874196)) (node (lf 1080978823360118984) (lf 7305658340891777351716) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1040503))) (node (node (node (lf 9740205138888510980100) (lf 3309867) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1335331) (lf 8412670162993851039802) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 7231817312605183361044) (lf 4765294659) (lf 4765294659)) (node (lf 122610245066907) (lf 7969930285327948841008) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 5435957261) (lf 11543830572) (lf 5435957261) (lf 5435957261)) (node (lf 12416589989) (lf 128658296356966) (lf 12416589989) (lf 12416589989)) (node (lf 1646665) (lf 7305658333195195957270) (lf 1646665) (lf 1646665)) (lf 15369543845)) (node (node (lf 1237015) (lf 85772107743256) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 7969741112153366380552) (lf 1450033) (lf 1450033)) (node (lf 43985633050636) (lf 7453376403172240179226) (lf 43985633050636) (lf 43985633050636)) (lf 132507192090855)) (node (node (lf 8043618171440365453450) (lf 7084369473998944649260) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 531454995955236886) (lf 828747003226963980) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 14295916691) (lf 1071946878650138660) (lf 14295916691) (lf 14295916691)) (lf 140204243271902))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 155653) (lf 155653)) (node (lf 15944730714125) (lf 102266124582956) (lf 15944730714125) (lf 15944730714125)) (node (lf 135801968320663) (lf 6493974566855176880140) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972369477) (lf 8191327236412815376420) (lf 48933972369477) (lf 48933972369477))) (node (node (lf 110511187370117) (lf 3309873) (lf 110511187370117) (lf 110511187370117)) (node (lf 11476967587) (lf 126456320278586) (lf 11476967587) (lf 11476967587)) (node (lf 6644392003) (lf 7969714097152671875092) (lf 6644392003) (lf 6644392003)) (node (lf 1794253) (lf 118759604551742) (lf 1794253) (lf 1794253))) (node (node (lf 5436088337) (lf 12080021511) (lf 5436088337) (lf 5436088337)) (node (lf 1351817) (lf 139654083887216) (lf 1351817) (lf 1351817)) (node (lf 44535120453641) (lf 6494019608349008805910) (lf 44535120453641) (lf 44535120453641)) (lf 61029808136231)) (node (node (lf 100615582834835) (lf 8043555118842196099096) (lf 100615582834835) (lf 100615582834835)) (node (lf 62126769446929) (lf 7231916385199915925512) (lf 62126769446929) (lf 62126769446929)) (node (lf 112713566560397) (lf 8191291202118238208026) (lf 112713566560397) (lf 112713566560397)) (lf 132507192058031))) (node (node (node (lf 1335431) (lf 3260685) (lf 1335431) (lf 1335431)) (node (lf 720662262378037388) (lf 105565196386356) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953526425) (lf 7305658327697637818380) (lf 12953526425) (lf 12953526425)) (node (lf 119311307415701) (lf 972868784883220518) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 42334217707533) (lf 3342663) (lf 42334217707533) (lf 42334217707533)) (node (lf 10773348927599370608674) (lf 131954281152576) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 46734412161093) (lf 972878684514615316) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202699612367) (lf 999910180299456586) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 5570207763) (lf 900825483422728203) (lf 5570207763) (lf 5570207763)) (node (lf 129204361715875) (lf 6493920521460625080328) (lf 129204361715875) (lf 129204361715875)) (node (lf 119310502125705) (lf 891795194289569814) (lf 119310502125705) (lf 119310502125705)) (lf 16175128805)) (node (node (lf 48929945329673) (lf 109961363914776) (lf 48929945329673) (lf 48929945329673)) (node (lf 132503030833297) (lf 1071931485487349768) (lf 132503030833297) (lf 132503030833297)) (node (lf 7449731143) (lf 828759099197227040) (lf 7449731143) (lf 7449731143)) (lf 1974385))) (node (node (node (lf 2483200005) (lf 3211543) (lf 2483200005) (lf 2483200005)) (node (lf 14966579355) (lf 8412580088802280210486) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244511) (lf 882782497342472204) (lf 35738356244511) (lf 35738356244511)) (node (lf 729173) (lf 936849888971980842) (lf 729173) (lf 729173))) (node (node (lf 7527046286980775231620) (lf 3309935) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 125905692565637) (lf 139651399532616) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377215173) (lf 7969903248337021779988) (lf 125908377215173) (lf 125908377215173)) (node (lf 5906235424) (lf 972891874627551294) (lf 5906235424) (lf 5906235424))) (node (node (lf 29139004465171) (lf 981901273039798279) (lf 29139004465171) (lf 29139004465171)) (node (lf 26391299260428) (lf 7674521149379438624776) (lf 26391299260428) (lf 26391299260428)) (node (lf 50032947060803) (lf 7969930271034297679894) (lf 50032947060803) (lf 50032947060803)) (lf 60480320782378)) (node (node (lf 119307280490633) (lf 7084369465202851627036) (lf 119307280490633) (lf 119307280490633)) (node (lf 12148170915) (lf 5903624713299868942348) (lf 12148170915) (lf 12148170915)) (node (lf 5436448841) (lf 7674728328156437577760) (lf 5436448841) (lf 5436448841)) (lf 679987))) (node (node (node (lf 319495) (lf 3309861) (lf 319495) (lf 319495)) (node (lf 106113677910169) (lf 131953610063926) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356162593) (lf 675621312126959636) (lf 35738356162593) (lf 35738356162593)) (node (lf 119311240331416) (lf 972878686393663536) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 1302663) (lf 10200743947) (lf 1302663) (lf 1302663)) (node (lf 8486322024707295297670) (lf 131955623329876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6912794691) (lf 8191075027137100775446) (lf 6912794691) (lf 6912794691)) (node (lf 15504007363) (lf 8191327260602071187536) (lf 15504007363) (lf 15504007363))) (node (node (lf 99516071190661) (lf 15436177510) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228243499) (lf 7969714090555602108424) (lf 4228243499) (lf 4228243499)) (node (lf 8634058124478226456714) (lf 7674638252865355120666) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 62129856897071)) (node (node (lf 85232590957989897477251082) (lf 112160655638556) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 101167217918116) (lf 6272568601973985820684) (lf 101167217918116) (lf 101167217918116)) (node (lf 1080978823225868432) (lf 7305703376888051138596) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 17114783975)))) (node (node (node (node (lf 286731) (lf 3260675) (lf 286731) (lf 286731)) (node (lf 15944663597068) (lf 109962706092076) (lf 15944663597068) (lf 15944663597068)) (node (lf 9076626847213796245654) (lf 7305631306099873546252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48384216547396) (lf 7231916401692590342182) (lf 48384216547396) (lf 48384216547396))) (node (node (lf 13490069641) (lf 3309887) (lf 13490069641) (lf 13490069641)) (node (lf 12013854883) (lf 139650460008506) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 7231871355800711905300) (lf 15235326147) (lf 15235326147)) (node (lf 1679517) (lf 909834889216999492) (lf 1679517) (lf 1679517))) (node (node (lf 11879456909) (lf 864791193073483830) (lf 11879456909) (lf 11879456909)) (node (lf 1515657) (lf 6051162634893771505672) (lf 1515657) (lf 1515657)) (node (lf 48933166948361) (lf 7305703369191469744150) (lf 48933166948361) (lf 48933166948361)) (lf 16040911047)) (node (node (lf 819738705199775878) (lf 6863008534118911098904) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11216124835161333678096) (lf 882806691161735176) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14027432077) (lf 738678303980027936) (lf 14027432077) (lf 14027432077)) (lf 131407411994831))) (node (node (node (lf 1597579) (lf 3211535) (lf 1597579) (lf 1597579)) (node (lf 4228128799) (lf 119858847760436) (lf 4228128799) (lf 4228128799)) (node (lf 34638576050203) (lf 7969759128750899150860) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376071239) (lf 7674728331454972461094) (lf 6376071239) (lf 6376071239))) (node (node (lf 81000833945388945089052676) (lf 3260747) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148056227) (lf 8043735289215570313288) (lf 12148056227) (lf 12148056227)) (node (lf 55531042086981) (lf 7305793440084505690132) (lf 55531042086981) (lf 55531042086981)) (node (lf 139652943790238) (lf 999917876880851032) (lf 139652943790238) (lf 139652943790238))) (node (node (lf 3025491222364862709779) (lf 1144019867797536832) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 8633859947400709554314) (lf 7674512142180183867400) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 7305793441184017317910) (lf 114912455598217) (lf 114912455598217)) (lf 1974503)) (node (node (lf 84122774184073) (lf 116558433779736) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855301943827497320592) (lf 7969876220142187741192) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14966989007) (lf 101165807681568) (lf 14966989007) (lf 14966989007)) (lf 62129789599792))) (node (node (node (lf 10000343173) (lf 3162395) (lf 10000343173) (lf 10000343173)) (node (lf 35736342749213) (lf 9371846809433940754486) (lf 35736342749213) (lf 35736342749213)) (node (lf 69823350956087) (lf 999876089398935564) (lf 69823350956087) (lf 69823350956087)) (node (lf 729113) (lf 936842186350641194) (lf 729113) (lf 729113))) (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 56628540137507) (lf 125358016593996) (lf 56628540137507) (lf 56628540137507)) (node (lf 125907840311429) (lf 7231817313704694988822) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778806339) (lf 1071975465952673854) (lf 6778806339) (lf 6778806339))) (node (node (lf 46732801155093) (lf 14228217940) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318390243469) (lf 828747002958528520) (lf 97318390243469) (lf 97318390243469)) (node (lf 99739700883462732043010058) (lf 8781623039076013375510) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407411765419)) (node (node (lf 6789122479188201341064) (lf 102265050841116) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12282388627) (lf 6493920523659648335884) (lf 12282388627) (lf 12282388627)) (node (lf 7583965257) (lf 8191246169420499304480) (lf 7583965257) (lf 7583965257)) (lf 2023603))) (node (node (node (lf 1368199) (lf 3260711) (lf 1368199) (lf 1368199)) (node (lf 106113677861009) (lf 8412580091001303466042) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115288670369) (lf 7969669061156398088212) (lf 106115288670369) (lf 106115288670369)) (node (lf 51683154083914) (lf 1071953475719905328) (lf 51683154083914) (lf 51683154083914))) (node (node (lf 1695903) (lf 954848891969896476) (lf 1695903) (lf 1695903)) (node (lf 1368229) (lf 128657491050586) (lf 1368229) (lf 1368229)) (node (lf 127007083520195) (lf 7305649325995941199894) (lf 127007083520195) (lf 127007083520195)) (lf 8634112179769926238370)) (node (node (lf 117110136283269) (lf 16107266160) (lf 117110136283269) (lf 117110136283269)) (node (lf 7449600047) (lf 6493992579054663139336) (lf 7449600047) (lf 7449600047)) (node (lf 44535388921925) (lf 936849887898239002) (lf 44535388921925) (lf 44535388921925)) (lf 69826438324303)) (node (node (lf 102814874558611) (lf 126454307012636) (lf 102814874558611) (lf 102814874558611)) (node (lf 101167217803412) (lf 7305586270103599759372) (lf 101167217803412) (lf 101167217803412)) (node (lf 5704933443) (lf 936849888569327652) (lf 5704933443) (lf 5704933443)) (lf 2089087)))) (node (node (node (node (lf 548899) (lf 3211529) (lf 548899) (lf 548899)) (node (lf 10805813403) (lf 119858310889516) (lf 10805813403) (lf 10805813403)) (node (lf 12416639157) (lf 8191075021639542636556) (lf 12416639157) (lf 12416639157)) (node (lf 48384216432660) (lf 891813892429758502) (lf 48384216432660) (lf 48384216432660))) (node (node (lf 221195) (lf 3227973) (lf 221195) (lf 221195)) (node (lf 1351717) (lf 112163071557696) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 7453250299084138692628) (lf 14161633475) (lf 14161633475)) (node (lf 8523604059) (lf 1071964475802632260) (lf 8523604059) (lf 8523604059))) (node (node (lf 14026940553) (lf 12214951990) (lf 14026940553) (lf 14026940553)) (node (lf 90067113590792198824411146) (lf 828739306377019400) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614661) (lf 101165136592918) (lf 114912455614661) (lf 114912455614661)) (lf 131407143526599)) (node (node (lf 18143619768341) (lf 7084387477402337886232) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460911) (lf 972878683709308936) (lf 12953460911) (lf 12953460911)) (node (lf 5436465227) (lf 6494001599448057430048) (lf 5436465227) (lf 5436465227)) (lf 140203773452495))) (node (node (node (lf 7158066364012550996100) (lf 3326223) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6375596059) (lf 128654940913716) (lf 6375596059) (lf 6375596059)) (node (lf 102816351084699) (lf 7305703363693911605260) (lf 102816351084699) (lf 102816351084699)) (node (lf 5570617367) (lf 7674737338654227218470) (lf 5570617367) (lf 5570617367))) (node (node (lf 112710479126669) (lf 3211601) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148121765) (lf 8855392028460266979400) (lf 12148121765) (lf 12148121765)) (node (lf 97926681115943859833552900) (lf 8191237155624174780436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6376071249) (lf 936856480001851454) (lf 6376071249) (lf 6376071249))) (node (node (lf 14161191059) (lf 13422878792) (lf 14161191059) (lf 14161191059)) (node (lf 1417261) (lf 5903633718300100444168) (lf 1417261) (lf 1417261)) (node (lf 14564335817) (lf 8781532967083465801750) (lf 14564335817) (lf 14564335817)) (lf 1876169)) (node (node (lf 101715631349911) (lf 126454038577176) (lf 101715631349911) (lf 101715631349911)) (node (lf 3557187619) (lf 8191246156226359771144) (lf 3557187619) (lf 3557187619)) (node (lf 16040714443) (lf 999900283084193824) (lf 16040714443) (lf 16040714443)) (lf 132507191877809))) (node (node (node (lf 11074117765) (lf 3293467) (lf 11074117765) (lf 11074117765)) (node (lf 35736342732817) (lf 9371900852629469298742) (lf 35736342732817) (lf 35736342732817)) (node (lf 69823216705591) (lf 7674737324360576057356) (lf 69823216705591) (lf 69823216705591)) (node (lf 48933972287513) (lf 7969876238833885413418) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 1187979) (lf 1105931) (lf 1187979) (lf 1187979)) (node (lf 10847144912193109417990) (lf 131955086458956) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8412634141899923931268) (lf 6051252714582900473878) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913024035) (lf 8191246189211708604484) (lf 6913024035) (lf 6913024035))) (node (node (lf 83417800140907063963435012) (lf 14630871130) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 95119165653132) (lf 6125039683181291503624) (lf 95119165653132) (lf 95119165653132)) (node (lf 120410282221763) (lf 7969714100451206758426) (lf 120410282221763) (lf 120410282221763)) (lf 130857655943338)) (node (node (lf 7969822190145161576584) (lf 8486367050803601473564) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1482805) (lf 7305577262904345001996) (lf 1482805) (lf 1482805)) (node (lf 132505178595533) (lf 8191327234213792120864) (lf 132505178595533) (lf 132505178595533)) (lf 135255098540210))) (node (node (node (lf 40133852274697) (lf 3195179) (lf 40133852274697) (lf 40133852274697)) (node (lf 864779649745649808) (lf 109963645616186) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12953452704) (lf 6493947549655459119124) (lf 12953452704) (lf 12953452704)) (node (lf 14967070923) (lf 7674737344151785357360) (lf 14967070923) (lf 14967070923))) (node (node (lf 1140957193) (lf 10469212171) (lf 1140957193) (lf 1140957193)) (node (lf 12416508041) (lf 128658162139236) (lf 12416508041) (lf 12416508041)) (node (lf 1035937878814244998) (lf 828753600967917590) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 6778798116)) (node (node (lf 7822230218758660702340) (lf 8412417942723020161048) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11745452199) (lf 7231871349203642138632) (lf 11745452199) (lf 11745452199)) (node (lf 43985633099844) (lf 999883785980330010) (lf 43985633099844) (lf 43985633099844)) (lf 110621361578709332567638062)) (node (node (lf 6862900449933387776138) (lf 7379508371979579588652) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 65425170161703) (lf 6051225687487578062860) (lf 65425170161703) (lf 65425170161703)) (node (lf 679955) (lf 936838887815757860) (lf 679955) (lf 679955)) (lf 69826907979838)))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1204357) (lf 1204357)) (node (lf 88521223348365) (lf 131952938975276) (lf 88521223348365) (lf 88521223348365)) (node (lf 12416639129) (lf 7674584201973245181964) (lf 12416639129) (lf 12416639129)) (node (lf 14295916693) (lf 999900283486847014) (lf 14295916693) (lf 14295916693))) (node (node (lf 1269899) (lf 3162439) (lf 1269899) (lf 1269899)) (node (lf 55528894341157) (lf 9371972915721065496640) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336097181763) (lf 7969786154746709934100) (lf 42336097181763) (lf 42336097181763)) (node (lf 8523604047) (lf 999907981276201030) (lf 8523604047) (lf 8523604047))) (node (node (lf 7674638256168252833928) (lf 12482723847) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 129204361732267) (lf 7969624018563054534664) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311039013063) (lf 936849887629803542) (lf 119311039013063) (lf 119311039013063)) (lf 135805726941351)) (node (node (lf 48930482233367) (lf 8633941001194523066392) (lf 48930482233367) (lf 48930482233367)) (node (lf 11879686289) (lf 891787497708175368) (lf 11879686289) (lf 11879686289)) (node (lf 5302214727) (lf 7969741125347505913888) (lf 5302214727) (lf 5302214727)) (lf 8855513644349823500462))) (node (node (node (lf 4630585349) (lf 3277077) (lf 4630585349) (lf 4630585349)) (node (lf 10805829787) (lf 8412553067204515938358) (lf 10805829787) (lf 10805829787)) (node (lf 102816283967642) (lf 909828289194442764) (lf 102816283967642) (lf 102816283967642)) (node (lf 531476438982475798) (lf 8191291208715307974694) (lf 531476438982475798) (lf 531476438982475798))) (node (node (lf 6346382602072256233604) (lf 3318163) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15369412773) (lf 125357748158536) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311491) (lf 7969885233938512265236) (lf 125907840311491) (lf 125907840311491)) (node (lf 6308954192) (lf 936857579513495614) (lf 6308954192) (lf 6308954192))) (node (node (lf 12013756563) (lf 13690830855) (lf 12013756563) (lf 12013756563)) (node (lf 26941055082509) (lf 675614715057192968) (lf 26941055082509) (lf 26941055082509)) (node (lf 7969930299079227113608) (lf 8191246163922941165590) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 61030076801099)) (node (node (lf 119309428007063) (lf 7379472334386467536924) (lf 119309428007063) (lf 119309428007063)) (node (lf 3959840803) (lf 8191327221019652587528) (lf 3959840803) (lf 3959840803)) (node (lf 1712209) (lf 936836688792502304) (lf 1712209) (lf 1712209)) (lf 974931))) (node (node (node (lf 13221798021) (lf 3277089) (lf 13221798021) (lf 13221798021)) (node (lf 4362346513) (lf 126456051843126) (lf 4362346513) (lf 4362346513)) (node (lf 96114251527134608856825886) (lf 8191291194421656813580) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 119311240331416) (lf 8191291210914331230250) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 1695889) (lf 900803497418096664) (lf 1695889) (lf 1695889)) (node (lf 12282355879) (lf 125358553464916) (lf 12282355879) (lf 12282355879)) (node (lf 1630279) (lf 7231844335302459260950) (lf 1630279) (lf 1630279)) (node (lf 15772459235) (lf 7969930297422576746566) (lf 15772459235) (lf 15772459235))) (node (node (lf 99516339626131) (lf 15301959780) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 7231844327605877866504) (lf 3288719399) (lf 3288719399)) (node (lf 129207314800843) (lf 828753601236353050) (lf 129207314800843) (lf 129207314800843)) (lf 62129856929895)) (node (node (lf 50031738740763) (lf 9371810766343270563868) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557064724) (lf 8191020978444014092300) (lf 3557064724) (lf 3557064724)) (node (lf 941365585509941392) (lf 828755800930730020) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523800631))) (node (node (node (lf 9740205143286557491204) (lf 3178801) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 2617548835) (lf 116560715481146) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 6493974571253223391252) (lf 5033730115) (lf 5033730115)) (node (lf 122610245001371) (lf 8191327243009885143088) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 2214731785) (lf 11543863340) (lf 2214731785) (lf 2214731785)) (node (lf 11879620745) (lf 131956831289446) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453701) (lf 7674593214670058078230) (lf 44535120453701) (lf 44535120453701)) (lf 125909249589412)) (node (node (lf 2080579607) (lf 9371648634557661675544) (lf 2080579607) (lf 2080579607)) (node (lf 35737416622125) (lf 6494019600652427411464) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082885) (lf 7674737332057157451802) (lf 114912724082885) (lf 114912724082885)) (lf 140203907735787)) (node (node (lf 8043618172539877081226) (lf 7379517379178834346028) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 101717107957911) (lf 693631312589963276) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569923) (lf 7969876235535350530084) (lf 14698569923) (lf 14698569923)) (lf 17114775790))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 18143888187405) (lf 9371783753541599313964) (lf 18143888187405) (lf 18143888187405)) (node (lf 828762948696850582) (lf 828750301761896460) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 48933972369429) (lf 828755801064947750) (lf 48933972369429) (lf 48933972369429))) (node (node (lf 13490004101) (lf 3162431) (lf 13490004101) (lf 13490004101)) (node (lf 12013838499) (lf 9371981919621785370682) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 8191075026037589147668) (lf 13356277955) (lf 13356277955)) (node (lf 1794205) (lf 122058139484222) (lf 1794205) (lf 1794205))) (node (node (lf 5436219409) (lf 12080701492) (lf 5436219409) (lf 5436219409)) (node (lf 12416589961) (lf 5460866824533992112136) (lf 12416589961) (lf 12416589961)) (node (lf 48933166964745) (lf 7305676347593705472022) (lf 48933166964745) (lf 48933166964745)) (lf 531485236082262086)) (node (node (lf 100615985504407) (lf 94568200896536) (lf 100615985504407) (lf 100615985504407)) (node (lf 11215908654132681342992) (lf 7674638242969750470664) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13758980237) (lf 6125057710773940551712) (lf 13758980237) (lf 13758980237)) (lf 140203907735759))) (node (node (node (lf 1597575) (lf 3293453) (lf 1597575) (lf 1597575)) (node (lf 1302559) (lf 109963242962996) (lf 1302559) (lf 1302559)) (node (lf 864792845495992472) (lf 7674593209172499939340) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14295802005) (lf 999890383050096678) (lf 14295802005) (lf 14295802005))) (node (node (lf 42333143932933) (lf 3162443) (lf 42333143932933) (lf 42333143932933)) (node (lf 10773348923200854310916) (lf 139650862661696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530505183301) (lf 972858889278570516) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202699612319) (lf 972891881070067792) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1812127763) (lf 918839882200645639) (lf 1812127763) (lf 1812127763)) (node (lf 129205167055019) (lf 828743704423596040) (lf 129205167055019) (lf 129205167055019)) (node (lf 13490512009) (lf 972859988790198294) (lf 13490512009) (lf 13490512009)) (lf 15504023753)) (node (node (lf 48930482233353) (lf 7822338305145354944536) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953460881) (lf 7305793433487435923464) (lf 12953460881) (lf 12953460881)) (node (lf 7449862223) (lf 7305703374689027883040) (lf 7449862223) (lf 7449862223)) (lf 62129856716849))) (node (node (node (lf 4630683653) (lf 3227927) (lf 4630683653) (lf 4630683653)) (node (lf 14966579351) (lf 8486367065097252634678) (lf 14966579351) (lf 14966579351)) (node (lf 69823350956091) (lf 891789696731430924) (lf 69823350956091) (lf 69823350956091)) (node (lf 5973385289) (lf 972878685991010346) (lf 5973385289) (lf 5973385289))) (node (node (lf 139275) (lf 3342703) (lf 139275) (lf 139275)) (node (lf 8412526040113556504708) (lf 8855392030659290234956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 7969930269934786052116) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859683) (lf 999913472794427454) (lf 1859683) (lf 1859683))) (node (node (lf 46732801122323) (lf 14227767303) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318390292645) (lf 7969669054559328321544) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979623499) (lf 8191291199919214952470) (lf 58829979623499) (lf 58829979623499)) (lf 58830449360938)) (node (node (lf 119309428007061) (lf 100066027552796) (lf 119309428007061) (lf 119309428007061)) (node (lf 12148170899) (lf 6051198665889813790732) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 7969876233336327274528) (lf 62127843418185) (lf 62127843418185)) (lf 64877763379250))) (node (node (node (lf 581639) (lf 3162407) (lf 581639) (lf 581639)) (node (lf 88521223381137) (lf 9372026953419035902006) (lf 88521223381137) (lf 88521223381137)) (node (lf 4362584112) (lf 7231799298206673846292) (lf 4362584112) (lf 4362584112)) (node (lf 1794139) (lf 891809487940730928) (lf 1794139) (lf 1794139))) (node (node (lf 1433735) (lf 10201686040) (lf 1433735) (lf 1433735)) (node (lf 11879637157) (lf 139652204838996) (lf 11879637157) (lf 11879637157)) (node (lf 6912860231) (lf 6272631657866327261206) (lf 6912860231) (lf 6912860231)) (node (lf 15504007331) (lf 8781650092559614853200) (lf 15504007331) (lf 15504007331))) (node (node (lf 117110136316053) (lf 15704342535) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 8191075019440519381000) (lf 7449468971) (lf 7449468971)) (node (lf 8634058123378647646346) (lf 7969786158045244817434) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 69826572574799)) (node (node (lf 85232590957988797898440714) (lf 116558702215196) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 101167217918100) (lf 6493929530858903093260) (lf 101167217918100) (lf 101167217918100)) (node (lf 1728595) (lf 7674638258362913259556) (lf 1728595) (lf 1728595)) (lf 17114783927)))) (node (node (node (node (lf 548875) (lf 3293443) (lf 548875) (lf 548875)) (node (lf 17594132365324) (lf 112161729380396) (lf 17594132365324) (lf 17594132365324)) (node (lf 1107986675685179542) (lf 7453205258689818394636) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 48384216547348) (lf 7305703377987562766374) (lf 48384216547348) (lf 48384216547348))) (node (node (lf 13490135177) (lf 3350935) (lf 13490135177) (lf 13490135177)) (node (lf 12013887651) (lf 7527172407557188288576) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 7305658332095684329492) (lf 13624729795) (lf 13624729795)) (node (lf 119860996178076) (lf 936856486981271620) (lf 119860996178076) (lf 119860996178076))) (node (node (lf 14026940557) (lf 864791193341919286) (lf 14026940557) (lf 14026940557)) (node (lf 828759099600830600) (lf 6124949611188743929864) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933703852041) (lf 7674638250666331865110) (lf 48933703852041) (lf 48933703852041)) (lf 16040911015)) (node (node (lf 819742003801809030) (lf 7084369463003828371480) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11879702701) (lf 891813890416492552) (lf 11879702701) (lf 11879702701)) (node (lf 13758931085) (lf 7231862355198526914592) (lf 13758931085) (lf 13758931085)) (lf 131407411994799))) (node (node (node (lf 1335443) (lf 3244303) (lf 1335443) (lf 1335443)) (node (lf 6375612447) (lf 9371927873127721943092) (lf 6375612447) (lf 6375612447)) (node (lf 34088820293674) (lf 828759097855049740) (lf 34088820293674) (lf 34088820293674)) (node (lf 6376071191) (lf 7969876236634862157862) (lf 6376071191) (lf 6376071191))) (node (node (lf 81000834017446539126980612) (lf 3293515) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15369281699) (lf 8412670170690432434248) (lf 15369281699) (lf 15369281699)) (node (lf 55531042021381) (lf 7453367392674450538516) (lf 55531042021381) (lf 55531042021381)) (node (lf 1144036915530023070) (lf 1071975470918910040) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 10134659219) (lf 954873077803057159) (lf 10134659219) (lf 10134659219)) (node (lf 8633913991695816810634) (lf 7969660047360073564168) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14564270277) (lf 7453367393773962166294) (lf 14564270277) (lf 14564270277)) (lf 1892553)) (node (node (lf 101715094462613) (lf 119856968712216) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466419) (lf 8191237149027105013768) (lf 1466419) (lf 1466419)) (node (lf 16040730831) (lf 891813892027105312) (lf 16040730831) (lf 16040730831)) (lf 7583957040))) (node (node (node (lf 11074084997) (lf 3195163) (lf 11074084997) (lf 11074084997)) (node (lf 4362346527) (lf 112162400469046) (lf 4362346527) (lf 4362346527)) (node (lf 69823350956079) (lf 1071933684510605324) (lf 69823350956079) (lf 69823350956079)) (node (lf 5973286937) (lf 972870983906476074) (lf 5973286937) (lf 5973286937))) (node (node (lf 647199) (lf 83571943604235) (lf 647199) (lf 647199)) (node (lf 56628540203047) (lf 8634112166567665778764) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182341) (lf 7305604289999667413014) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778806307) (lf 1071978764487606334) (lf 6778806307) (lf 6778806307))) (node (node (lf 29139004465157) (lf 14630469639) (lf 29139004465157) (lf 29139004465157)) (node (lf 792728653582860428) (lf 7674539163777948139528) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99740291179273090748661770) (lf 828750302701420570) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 129207851638955)) (node (node (lf 7969714099905612644488) (lf 9371783744745506291740) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550824099) (lf 828743704692031500) (lf 12550824099) (lf 12550824099)) (node (lf 7583965201) (lf 7674755349754201849888) (lf 7583965201) (lf 7583965201)) (lf 1859795))) (node (node (node (lf 1630343) (lf 3309863) (lf 1630343) (lf 1630343)) (node (lf 7084274890716363292816) (lf 8486367067296275890234) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115221553312) (lf 8191029990041315360788) (lf 106115221553312) (lf 106115221553312)) (node (lf 51683154083866) (lf 7305793455477668479024) (lf 51683154083866) (lf 51683154083866))) (node (node (lf 1695919) (lf 1026906486007955484) (lf 1695919) (lf 1695919)) (node (lf 12416589991) (lf 131956025983066) (lf 12416589991) (lf 12416589991)) (node (lf 127007486173379) (lf 7674584207470803320854) (lf 127007486173379) (lf 127007486173379)) (lf 1876069)) (node (node (lf 6641530511650192507012) (lf 17046683655) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702699) (lf 828752500516749320) (lf 11879702699) (lf 11879702699)) (node (lf 44535388921869) (lf 972878684917268506) (lf 44535388921869) (lf 44535388921869)) (lf 69826438324271)) (node (node (lf 120409073885339) (lf 128653330300956) (lf 120409073885339) (lf 120409073885339)) (node (lf 1499191) (lf 7453160222693544607756) (lf 1499191) (lf 1499191)) (node (lf 5704933395) (lf 972878685588357156) (lf 5704933395) (lf 5704933395)) (lf 69826438225983)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 86322065875085) (lf 125355869110316) (lf 86322065875085) (lf 86322065875085)) (node (lf 101717107974297) (lf 6272631652368769122316) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311307530437) (lf 909828290939273254) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 352267) (lf 3260741) (lf 352267) (lf 352267)) (node (lf 29140078338083) (lf 116561118134336) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235375299) (lf 7231916391796985692180) (lf 15235375299) (lf 15235375299)) (node (lf 6376087583) (lf 909835988728627270) (lf 6376087583) (lf 6376087583))) (node (node (lf 11879587985) (lf 1144014370239397942) (lf 11879587985) (lf 11879587985)) (node (lf 90068884478223274941366282) (lf 7231754255613330292744) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125765) (lf 882806692101259286) (lf 119310502125765) (lf 119310502125765)) (lf 131407143526567)) (node (node (lf 13745439023113) (lf 102264782405656) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174686383) (lf 999900281473581064) (lf 16174686383) (lf 16174686383)) (node (lf 5436465223) (lf 828753601639006240) (lf 5436465223) (lf 5436465223)) (lf 140203773452463))) (node (node (node (lf 872488965) (lf 3178773) (lf 872488965) (lf 872488965)) (node (lf 4228112407) (lf 131953475846196) (lf 4228112407) (lf 4228112407)) (node (lf 12550815914) (lf 7969786150348663422988) (lf 12550815914) (lf 12550815914)) (node (lf 6375923735) (lf 7969885243834116915238) (lf 6375923735) (lf 6375923735))) (node (node (lf 95118293049477) (lf 3244369) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611185285) (lf 116561655005256) (lf 11611185285) (lf 11611185285)) (node (lf 112713432342723) (lf 8781532965983954173972) (lf 112713432342723) (lf 112713432342723)) (node (lf 6376071201) (lf 972885277557686334) (lf 6376071201) (lf 6376071201))) (node (node (lf 10403111059) (lf 13422362635) (lf 10403111059) (lf 10403111059)) (node (lf 26941055131685) (lf 6124994647185017716744) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013001) (lf 7453376400973216923670) (lf 119311039013001) (lf 119311039013001)) (lf 1974473)) (node (node (lf 119307817394327) (lf 128653061865496) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557187603) (lf 7674755336560062316552) (lf 3557187603) (lf 3557187603)) (node (lf 14966972615) (lf 1071957877122252832) (lf 14966972615) (lf 14966972615)) (lf 16174948529))) (node (node (node (lf 13221601413) (lf 3178785) (lf 13221601413) (lf 13221601413)) (node (lf 2214830097) (lf 119858981978166) (lf 2214830097) (lf 2214830097)) (node (lf 69823216705567) (lf 7969885229540465754124) (lf 69823216705567) (lf 69823216705567)) (node (lf 5973286937) (lf 7674737340853250474026) (lf 5973286937) (lf 5973286937))) (node (node (lf 1187975) (lf 702645114081869848) (lf 1187975) (lf 1187975)) (node (lf 88859811120685952352403462) (lf 139651667968076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 6125039690877872898070) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181459523) (lf 7969930296323065118788) (lf 7181459523) (lf 7181459523))) (node (node (lf 83418980732527781374738436) (lf 1144034161180262490) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 96768634421388) (lf 6493974564656153624584) (lf 96768634421388) (lf 96768634421388)) (node (lf 129206375243971) (lf 6272631660065350516762) (lf 129206375243971) (lf 129206375243971)) (lf 129207784521898)) (node (node (lf 7969822190145161560200) (lf 8633941003393546321948) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3557179428) (lf 7453151215494289850380) (lf 3557179428) (lf 3557179428)) (node (lf 114912724066449) (lf 8781623044573571514400) (lf 114912724066449) (lf 114912724066449)) (lf 2023543))) (node (node (node (lf 9739988966106397196292) (lf 3244331) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 864779649745617040) (lf 9371846811632964010042) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115221553312) (lf 828747003763834900) (lf 106115221553312) (lf 106115221553312)) (node (lf 14967070875) (lf 7969885249331675054128) (lf 14967070875) (lf 14967070875))) (node (node (lf 2214731789) (lf 10470121500) (lf 2214731789) (lf 2214731789)) (node (lf 1515687) (lf 131956697071716) (lf 1515687) (lf 1515687)) (node (lf 1035941177416278150) (lf 747680005676646422) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 55531914428452)) (node (node (lf 7822230220957683957892) (lf 8486204919017992585240) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 7305658325498614562824) (lf 16040452267) (lf 16040452267)) (node (lf 43985633099788) (lf 7305793443383040573466) (lf 43985633099788) (lf 43985633099788)) (lf 110621361578709332299202606)) (node (node (lf 8043492070650799079562) (lf 98967589650476) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 531458844581576742) (lf 6125012663782550487052) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14698586323) (lf 972867685371592740) (lf 14698586323) (lf 14698586323)) (lf 69826371108926)))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 1335429) (lf 1335429)) (node (lf 10805813397) (lf 139649520484396) (lf 10805813397) (lf 10805813397)) (node (lf 12953526453) (lf 7969732107153134878732) (lf 12953526453) (lf 12953526453)) (node (lf 117112149942421) (lf 1071957877524906022) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 1400971) (lf 3211591) (lf 1400971) (lf 1400971)) (node (lf 55528357404677) (lf 126456722931776) (lf 55528357404677) (lf 55528357404677)) (node (lf 46734412128323) (lf 101165002375188) (lf 46734412128323) (lf 46734412128323)) (node (lf 8523603999) (lf 1071965575314260038) (lf 8523603999) (lf 8523603999))) (node (node (lf 1204243) (lf 12483354682) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 8190984947447971807240) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027399367) (lf 972878684648833046) (lf 14027399367) (lf 14027399367)) (lf 131407143297191)) (node (node (lf 48929945346057) (lf 105563317338136) (lf 48929945346057) (lf 48929945346057)) (node (lf 16174686381) (lf 936823494652968968) (lf 16174686381) (lf 16174686381)) (node (lf 6375989323) (lf 8191102054232423186464) (lf 6375989323) (lf 6375989323)) (lf 9372026984762365821102))) (node (node (node (lf 1409392645) (lf 3293461) (lf 1409392645) (lf 1409392645)) (node (lf 10805829783) (lf 8486340043499488362550) (lf 10805829783) (lf 10805829783)) (node (lf 102816283967642) (lf 936849886958714892) (lf 102816283967642) (lf 102816283967642)) (node (lf 531473140044840982) (lf 8191327237512327004198) (lf 531473140044840982) (lf 531473140044840982))) (node (node (lf 7526974222789667537028) (lf 3162479) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15369281669) (lf 126457259802696) (lf 15369281669) (lf 15369281669)) (node (lf 125908377182403) (lf 8191246162823429537812) (lf 125908377182403) (lf 125908377182403)) (node (lf 51682952740896) (lf 972886377069330494) (lf 51682952740896) (lf 51682952740896))) (node (node (lf 14161240211) (lf 13691314252) (lf 14161240211) (lf 14161240211)) (node (lf 26391299309604) (lf 7231799291609604079624) (lf 26391299309604) (lf 26391299309604)) (node (lf 1663051) (lf 8781541974282720559126) (lf 1663051) (lf 1663051)) (lf 61030076604459)) (node (node (lf 88520954912905) (lf 94568469331996) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840787) (lf 8781623031379431981064) (lf 3959840787) (lf 3959840787)) (node (lf 5436465229) (lf 972865486348337184) (lf 5436465229) (lf 5436465229)) (lf 974899))) (node (node (node (lf 1105927) (lf 3178789) (lf 1105927) (lf 1105927)) (node (lf 87045020344130017658339344) (lf 9371981917422762115126) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 96114251527134608588390430) (lf 5903633724897170210836) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14564360344) (lf 882806693846089776) (lf 14564360344) (lf 14564360344))) (node (node (lf 1302667) (lf 981868290979348504) (lf 1302667) (lf 1302667)) (node (lf 15503581351) (lf 8634112170965712289876) (lf 15503581351) (lf 15503581351)) (node (lf 4899528771) (lf 7305631311597431685142) (lf 4899528771) (lf 4899528771)) (node (lf 15369789635) (lf 8191327255104513048646) (lf 15369789635) (lf 15369789635))) (node (node (lf 117110136283283) (lf 15435874311) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 7305631303900850290696) (lf 4228259887) (lf 4228259887)) (node (lf 129207314768067) (lf 7305658335394219212826) (lf 129207314768067) (lf 129207314768067)) (lf 69826572574827)) (node (node (lf 50031738707987) (lf 7527172387765978988572) (lf 50031738707987) (lf 50031738707987)) (node (lf 101716973740197) (lf 8781316788803793485836) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855378520966094717072) (lf 7453250307880231714852) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 974951))) (node (node (node (lf 9740205143287027277830) (lf 3211569) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 2885984291) (lf 119859250413626) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 828750302298767380) (lf 5033746499) (lf 5033746499)) (node (lf 120410684874907) (lf 108863999754302) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 3288473609) (lf 819754097288069172) (lf 3288473609) (lf 3288473609)) (node (lf 1450149) (lf 139653412798566) (lf 1450149) (lf 1450149)) (node (lf 48933166964805) (lf 7969741119849947774998) (lf 48933166964805) (lf 48933166964805)) (lf 1892455)) (node (node (lf 3691192343) (lf 6715389545532692463640) (lf 3691192343) (lf 3691192343)) (node (lf 62126769446959) (lf 828755799051681800) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027432139) (lf 7969885237237047148570) (lf 14027432139) (lf 14027432139)) (lf 132507192090831)) (node (node (lf 1286173) (lf 100067101294636) (lf 1286173) (lf 1286173)) (node (lf 101717107859607) (lf 7305604284502109274124) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569875) (lf 7674737337554715590692) (lf 14698569875) (lf 14698569875)) (lf 17114775774))))) (node (node (node (node (node (lf 548869) (lf 3195139) (lf 548869) (lf 548869)) (node (lf 17594132414484) (lf 105564659515436) (lf 17594132414484) (lf 17594132414484)) (node (lf 1107986675685277862) (lf 720652910354235404) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 46734814781461) (lf 7453250308979743342630) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 10268844169) (lf 3244351) (lf 10268844169) (lf 10268844169)) (node (lf 15235063971) (lf 128655343566906) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 7453223277486374420500) (lf 13624713411) (lf 13624713411)) (node (lf 1745101) (lf 130854232637502) (lf 1745101) (lf 1745101))) (node (node (lf 9731940489) (lf 12080021515) (lf 9731940489) (lf 9731940489)) (node (lf 1515697) (lf 5534653800828964536328) (lf 1515697) (lf 1515697)) (node (lf 48933703852101) (lf 7453250300183650320406) (lf 48933703852101) (lf 48933703852101)) (lf 531485236082262054)) (node (node (lf 6715326495144419672198) (lf 9371720692151699734552) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11216124826914795126800) (lf 7969786148149640167432) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027432133) (lf 6493992592248802672672) (lf 14027432133) (lf 14027432133)) (lf 140203907735727))) (node (node (node (lf 1204363) (lf 3326221) (lf 1204363) (lf 1204363)) (node (lf 2214846491) (lf 112162266251316) (lf 2214846491) (lf 2214846491)) (node (lf 1531963) (lf 7453250294686092181516) (lf 1531963) (lf 1531963)) (node (lf 972894631594852500) (lf 1071947978161766438) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 42334217805837) (lf 3195211) (lf 42334217805837) (lf 42334217805837)) (node (lf 10773348927599370608644) (lf 8855355999663247949896) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 42336097181701) (lf 999880487445446676) (lf 42336097181701) (lf 42336097181701)) (node (lf 139652943790286) (lf 999913478834339920) (lf 139652943790286) (lf 139652943790286))) (node (node (lf 3422740499) (lf 12886007872) (lf 3422740499) (lf 3422740499)) (node (lf 129205167022243) (lf 666607515802435592) (lf 129205167022243) (lf 129205167022243)) (node (lf 119311039013061) (lf 999881586957074454) (lf 119311039013061) (lf 119311039013061)) (lf 1892581)) (node (node (lf 396334361072549908) (lf 8855355973274968883224) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 16174817457) (lf 7453367386077380771848) (lf 16174817457) (lf 16174817457)) (node (lf 14027448523) (lf 7674638256163890004000) (lf 14027448523) (lf 14027448523)) (lf 7584202832))) (node (node (node (lf 4630814725) (lf 3277079) (lf 4630814725) (lf 4630814725)) (node (lf 999887088878043286) (lf 105565330604086) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 35738356211759) (lf 936825693676224524) (lf 35738356211759) (lf 35738356211759)) (node (lf 5973385241) (lf 882798990016888874) (lf 5973385241) (lf 5973385241))) (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (node (lf 1368103) (lf 116561923440716) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 8191327227616722354196) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913040483) (lf 1071971067906097214) (lf 6913040483) (lf 6913040483))) (node (node (lf 29139004497941) (lf 14228185172) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390292621) (lf 8191029983444245594120) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829174300739) (lf 8781587010278994346006) (lf 58829174300739) (lf 58829174300739)) (lf 131407411962059)) (node (node (lf 119307817394313) (lf 9371765730346996776988) (lf 119307817394313) (lf 119307817394313)) (node (lf 12550856883) (lf 6124985642184786214924) (lf 12550856883) (lf 12550856883)) (node (lf 7583965261) (lf 7674737335355692335136) (lf 7583965261) (lf 7583965261)) (lf 2023651))) (node (node (node (lf 1122439) (lf 3211559) (lf 1122439) (lf 1122439)) (node (lf 106113677893785) (lf 139650191573046) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362584096) (lf 7305586274501646270484) (lf 4362584096) (lf 4362584096)) (node (lf 52232909840411) (lf 972874282441359408) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1695879) (lf 1143997877564981272) (lf 1695879) (lf 1695879)) (node (lf 12416508069) (lf 125358956118106) (lf 12416508069) (lf 12416508069)) (node (lf 98531217785703672605851654) (lf 6493992586751244533782) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442819) (lf 8781650096957661364312) (lf 15772442819) (lf 15772442819))) (node (node (lf 99516339626117) (lf 15704612970) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228243495) (lf 8781370829800298774536) (lf 4228243495) (lf 4228243495)) (node (lf 8634058124478159274122) (lf 101165405028378) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 69826572574767)) (node (node (lf 85232590957989897410068490) (lf 119857237147676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 828761849185206420) (lf 828744804203675660) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 696403) (lf 7969786163542802956324) (lf 696403) (lf 696403)) (lf 16577781943)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 88521223397525) (lf 8412670155297269645356) (lf 88521223397525) (lf 88521223397525)) (node (lf 1107986125593821334) (lf 7674566187574735667212) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 396363501956268052) (lf 101166210334758) (lf 396363501956268052) (lf 396363501956268052))) (node (node (lf 7379382255801213173892) (lf 3178821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15235113123) (lf 109964048269376) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 8191102047635353419796) (lf 14161600707) (lf 14161600707)) (node (lf 1826911) (lf 972885284000301124) (lf 1826911) (lf 1826911))) (node (node (lf 10805715081) (lf 954863185621057590) (lf 10805715081) (lf 10805715081)) (node (lf 1400875) (lf 6272523563778688778248) (lf 1400875) (lf 1400875)) (node (lf 396360752573235268) (lf 7969786155846221561878) (lf 396360752573235268) (lf 396360752573235268)) (lf 16577781959)) (node (node (lf 819742003734659206) (lf 100065759117336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106114751783085) (lf 909828288926007304) (lf 106114751783085) (lf 106114751783085)) (node (lf 936861435992506508) (lf 7674584212968361459744) (lf 936861435992506508) (lf 936861435992506508)) (lf 140203773485263))) (node (node (node (lf 1597587) (lf 3260687) (lf 1597587) (lf 1597587)) (node (lf 2080595991) (lf 125356405981236) (lf 2080595991) (lf 2080595991)) (node (lf 34088820293658) (lf 792710504392294412) (lf 34088820293658) (lf 34088820293658)) (node (lf 5973270551) (lf 8781532975879558823974) (lf 5973270551) (lf 5973270551))) (node (node (lf 95117487743109) (lf 3342667) (lf 95117487743109) (lf 95117487743109)) (node (lf 99517413499043) (lf 8486457146985404858440) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926090784102505085681668) (lf 7674728321559367811092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 139652943691934) (lf 1071978769453793374) (lf 139652943691934) (lf 139652943691934))) (node (node (lf 10403094675) (lf 1035937874518523976) (lf 10403094675) (lf 10403094675)) (node (lf 8633913990596238000266) (lf 8191020976244990836744) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119310502109321) (lf 7674728322658879438870) (lf 119310502109321) (lf 119310502109321)) (lf 16175112393)) (node (node (lf 119307280507029) (lf 9371927857734559154200) (lf 119307280507029) (lf 119307280507029)) (node (lf 3691421747) (lf 7674737322161552801800) (lf 3691421747) (lf 3691421747)) (node (lf 13893198023) (lf 936849888300892192) (lf 13893198023) (lf 13893198023)) (lf 16175194321))) (node (node (node (lf 13221568645) (lf 3244315) (lf 13221568645) (lf 13221568645)) (node (lf 35736342732825) (lf 8043735279319965663286) (lf 35736342732825) (lf 35736342732825)) (node (lf 69823350956063) (lf 7305793435686459179020) (lf 69823350956063) (lf 69823350956063)) (node (lf 5973385289) (lf 999892582073352234) (lf 5973385289) (lf 5973385289))) (node (node (lf 647215) (lf 100064618266635) (lf 647215) (lf 647215)) (node (lf 10846928735012479320070) (lf 126457528238156) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670172896167502018) (lf 7674539171474529533974) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181492323) (lf 7674737355146901635140) (lf 7181492323) (lf 7181492323))) (node (node (lf 46732801187861) (lf 14630838362) (lf 46732801187861) (lf 46732801187861)) (node (lf 96768634470564) (lf 7969687068957837836296) (lf 96768634470564) (lf 96768634470564)) (node (lf 99740291233317385788735498) (lf 720660606935629850) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 130857656139978)) (node (node (lf 7969822190145161576596) (lf 7379562406379015110684) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550824083) (lf 666609714825691148) (lf 12550824083) (lf 12550824083)) (node (lf 101553901283135817486237712) (lf 7969903254934091546656) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1859763))) (node (node (node (lf 1122313) (lf 3326247) (lf 1122313) (lf 1122313)) (node (lf 725166411895472272) (lf 105565599039546) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 12953518256) (lf 6051225691885624573972) (lf 12953518256) (lf 12953518256)) (node (lf 51683154018330) (lf 7674728336952530599984) (lf 51683154018330) (lf 51683154018330))) (node (node (lf 7600842271574581133446) (lf 10469212167) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879637129) (lf 139652607492186) (lf 11879637129) (lf 11879637129)) (node (lf 927851487757353094) (lf 7969732112650693017622) (lf 927851487757353094) (lf 927851487757353094)) (lf 55531981545509)) (node (node (lf 7822122132367603810436) (lf 17046757502) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 7969732104954111623176) (lf 11879702695) (lf 11879702695)) (node (lf 42336231399437) (lf 936833390257618970) (lf 42336231399437) (lf 42336231399437)) (lf 69826438291503)) (node (node (lf 120409073901723) (lf 131951865233436) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638307680295) (lf 7674521151578461880332) (lf 34638307680295) (lf 34638307680295)) (node (lf 745555) (lf 882795691482005540) (lf 745555) (lf 745555)) (lf 69826908110942)))) (node (node (node (node (lf 1106053) (lf 3260681) (lf 1106053) (lf 1106053)) (node (lf 10537361557) (lf 126455380754476) (lf 10537361557) (lf 10537361557)) (node (lf 12953526455) (lf 738667308863750156) (lf 12953526455) (lf 12953526455)) (node (lf 119311307530389) (lf 936849888703545382) (lf 119311307530389) (lf 119311307530389))) (node (node (lf 614411) (lf 3293509) (lf 614411) (lf 614411)) (node (lf 55528357404707) (lf 119859653066816) (lf 55528357404707) (lf 55528357404707)) (node (lf 8338874188302428700867) (lf 7305703368091958116372) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1040479) (lf 936857586492899398) (lf 1040479) (lf 1040479))) (node (node (lf 14027071633) (lf 981886982677020730) (lf 14027071633) (lf 14027071633)) (node (lf 90068884532267569981440010) (lf 7453115184498247565320) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490512069) (lf 891813891356016662) (lf 13490512069) (lf 13490512069)) (lf 127008828350631)) (node (node (lf 48929945346069) (lf 9371783742546483036184) (lf 48929945346069) (lf 48929945346069)) (node (lf 132504104607919) (lf 1071957875511640072) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376005711) (lf 7305658338692754096160) (lf 6376005711) (lf 6376005711)) (lf 9372026984762366017742))) (node (node (node (lf 1409359877) (lf 3195157) (lf 1409359877) (lf 1409359877)) (node (lf 6375596055) (lf 139650057355316) (lf 6375596055) (lf 6375596055)) (node (lf 12550815898) (lf 882806691430170636) (lf 12550815898) (lf 12550815898)) (node (lf 7986536471) (lf 7674755353052736733222) (lf 7986536471) (lf 7986536471))) (node (node (lf 112711552835717) (lf 3293521) (lf 112711552835717) (lf 112711552835717)) (node (lf 15369347237) (lf 119860189937736) (lf 15369347237) (lf 15369347237)) (node (lf 117111478853827) (lf 7453376399873705295892) (lf 117111478853827) (lf 117111478853827)) (node (lf 6376005665) (lf 999906875724562494) (lf 6376005665) (lf 6376005665))) (node (node (lf 12013723795) (lf 13422911560) (lf 12013723795) (lf 12013723795)) (node (lf 26941055131661) (lf 6493929528659879837704) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399305) (lf 7674737329858134196246) (lf 14027399305) (lf 14027399305)) (lf 131956832239816)) (node (node (lf 101715094462601) (lf 131951596797976) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959873587) (lf 7969930263337716285448) (lf 3959873587) (lf 3959873587)) (node (lf 16040714439) (lf 882793492458749984) (lf 16040714439) (lf 16040714439)) (lf 132507124760752))) (node (node (node (lf 11074183301) (lf 3211553) (lf 11074183301) (lf 11074183301)) (node (lf 4362346525) (lf 125356540198966) (lf 4362346525) (lf 4362346525)) (node (lf 69823216672815) (lf 7674755338759085572108) (lf 69823216672815) (lf 69823216672815)) (node (lf 119311307448473) (lf 7674755355251759988778) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 1302673) (lf 819738704393715736) (lf 1302673) (lf 1302673)) (node (lf 12282290339) (lf 8486484175180238897236) (lf 12282290339) (lf 12282290339)) (node (lf 8412670172895966150788) (lf 6493974572352735019030) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181459491) (lf 8191291225207982391364) (lf 7181459491) (lf 7181459491))) (node (node (lf 83418980840614172431630340) (lf 15301640199) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1433647) (lf 828750301493461000) (lf 1433647) (lf 1433647)) (node (lf 129207314784459) (lf 6493992588950267789338) (lf 129207314784459) (lf 129207314784459)) (lf 1071985919098699946)) (node (node (lf 1269787) (lf 8855301932278463594524) (lf 1269787) (lf 1269787)) (node (lf 3557179412) (lf 7674512144379207122956) (lf 3557179412) (lf 3557179412)) (node (lf 132505178579089) (lf 828753601907441700) (lf 132505178579089) (lf 132505178579089)) (lf 8523800679))) (node (node (node (lf 79791760533807327459983364) (lf 3260715) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 864779649611399312) (lf 112162668904506) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1597507) (lf 693635710636474388) (lf 1597507) (lf 1597507)) (node (lf 14698504347) (lf 7674755358550294872112) (lf 14698504347) (lf 14698504347))) (node (node (lf 3288473613) (lf 11543085063) (lf 3288473613) (lf 3288473613)) (node (lf 1368201) (lf 139653278580836) (lf 1368201) (lf 1368201)) (node (lf 1035941177349128326) (lf 7231871356900223533078) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 6778552356)) (node (node (lf 7822230220957885309060) (lf 8633778871607937433624) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452263) (lf 7674593206973476683784) (lf 16040452263) (lf 16040452263)) (node (lf 42336164282380) (lf 7969876230037792391194) (lf 42336164282380) (lf 42336164282380)) (lf 110621361574202983892762670)) (node (node (lf 8043618172539944263818) (lf 6863008545114027376684) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 531458844581576726) (lf 6272586616372495335436) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14295916739) (lf 999889283538468900) (lf 14295916739) (lf 14295916739)) (lf 140204310388959)))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 1597573) (lf 1597573)) (node (lf 10805813389) (lf 100067638165556) (lf 10805813389) (lf 10805813389)) (node (lf 106115288703129) (lf 828753600296828940) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564368581) (lf 891803990382592038) (lf 14564368581) (lf 14564368581))) (node (node (lf 1663115) (lf 3227975) (lf 1663115) (lf 1663115)) (node (lf 55528894275589) (lf 9371981922920320254016) (lf 55528894275589) (lf 55528894275589)) (node (lf 55530505150531) (lf 891813891221798932) (lf 55530505150531) (lf 55530505150531)) (node (lf 6376087631) (lf 936859785516154954) (lf 6376087631) (lf 6376087631))) (node (node (lf 1543675923) (lf 12483387450) (lf 1543675923) (lf 1543675923)) (node (lf 129204227498147) (lf 5534689829625983565832) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912455614601) (lf 999900282413105174) (lf 114912455614601) (lf 114912455614601)) (lf 135805189808295)) (node (node (lf 18143619751945) (lf 9371810764144247308312) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751766673) (lf 972852292208803848) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449731147) (lf 765699901744300064) (lf 7449731147) (lf 7449731147)) (lf 9372026984762097385646))) (node (node (node (lf 2483134469) (lf 3326229) (lf 2483134469) (lf 2483134469)) (node (lf 14966595743) (lf 102266795671606) (lf 14966595743) (lf 14966595743)) (node (lf 35738356244535) (lf 972878683977744396) (lf 35738356244535) (lf 35738356244535)) (node (lf 531476438579724310) (lf 7969786166841337839658) (lf 531476438579724310) (lf 531476438579724310))) (node (node (lf 7527046280383705464964) (lf 3260783) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 99517413499013) (lf 128656283091016) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 8781541973183208931348) (lf 117111747322053) (lf 117111747322053)) (node (lf 6308954144) (lf 999907975236206654) (lf 6308954144) (lf 6308954144))) (node (node (lf 7748434236364146507923) (lf 13690830859) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26391299309580) (lf 7305586267904576503816) (lf 26391299309580) (lf 26391299309580)) (node (lf 50033081294923) (lf 7674755344256643710998) (lf 50033081294923) (lf 50033081294923)) (lf 60480320979018)) (node (node (lf 101715631349909) (lf 98966515908636) (lf 101715631349909) (lf 101715631349909)) (node (lf 12282405043) (lf 5534689831825006821388) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434569) (lf 999887084515213344) (lf 62127843434569) (lf 62127843434569)) (lf 811091))) (node (node (node (lf 73735) (lf 3195173) (lf 73735) (lf 73735)) (node (lf 88521357631641) (lf 128655075131446) (lf 88521357631641) (lf 88521357631641)) (node (lf 96114251522628260181950494) (lf 6493929535256949604372) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 119311240331416) (lf 891813893100847152) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 1433739) (lf 10200743943) (lf 1433739) (lf 1433739)) (node (lf 15503646887) (lf 126458065109076) (lf 15503646887) (lf 15503646887)) (node (lf 5302198343) (lf 7674566193072293806102) (lf 5302198343) (lf 5302198343)) (node (lf 15369789603) (lf 8191291228506517274698) (lf 15369789603) (lf 15369789603))) (node (node (lf 99516339658901) (lf 15436144742) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 7453205256490795139080) (lf 7449485359) (lf 7449485359)) (node (lf 8043708269824413548682) (lf 6494019610548032061466) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 69826572574823)) (node (node (lf 85231410240267290920763402) (lf 7822320292945868685340) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 101716973740181) (lf 5682272791614206427148) (lf 101716973740181) (lf 101716973740181)) (node (lf 1080978823360118928) (lf 7969759141945038684196) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 7986798647))) (node (node (node (lf 9731907717) (lf 3244337) (lf 9731907717) (lf 9731907717)) (node (lf 2886000675) (lf 125356808634426) (lf 2886000675) (lf 2886000675)) (node (lf 6644359235) (lf 720657308400746516) (lf 6644359235) (lf 6644359235)) (node (lf 999919527894007962) (lf 111063023042622) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 5435957257) (lf 918833289358835764) (lf 5435957257) (lf 5435957257)) (node (lf 12416491657) (lf 131957099724906) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 8191102048734865047574) (lf 40136939708425) (lf 40136939708425)) (lf 61029808365607)) (node (node (lf 3691175955) (lf 6862963498122637312024) (lf 3691175955) (lf 3691175955)) (node (lf 35737416605713) (lf 7969759126551875895304) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724082829) (lf 8191246166121964421146) (lf 114912724082829) (lf 114912724082829)) (lf 132507192090799)) (node (node (lf 18143888236565) (lf 9371765739143089799212) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802102669463) (lf 6051252709085342334988) (lf 135802102669463) (lf 135802102669463)) (node (lf 981901281160872082) (lf 7969885242734605287460) (lf 981901281160872082) (lf 981901281160872082)) (lf 17114710238))))))
set_option maxRecDepth 524288 in
private def p45384 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x118c1c24851812a08c4215885103bd21ce7de8872a0eb1ebc2f044f780da13da428c851062d41ce27c8660a05f08fc357501f9e6e1aba808c77b0ffd21468088850911722ec4454f8d86ce018c118902f10d23e32436d01f10d921a643488c7110d346670a83f11a3122be44688ae909723244255071812203dc19d803f015141be08f8193030141b611e80eea0d700c426b4fe59fca0c5a77ec09d1df93c1e0278f06a0d30dd43d04fc98fb21fc2334c6690f890b4603182d0905f019c7e440d1905e0342833c06307e23ee2532c75b14c9419608c85a901dd418e2f78efea0c3046482fc5ab01dd27267d980ac9383270422589c8a0bb0e4c077505b860e11c241dc8c11075416628190578f4a173a82ac46304b9414e44d8810a0a3106c203503788fa40da7dccfb901a1413e1b08f8c8e031c043e248a79196229a826c09d06da03ba2b1c09f0ac520a602f80d1105223244088079000a3e3a825c3a301dd412608a826e8acf027c2b3504780d60dbc07749cf88c6273a7cfc3f11f3d411639d87c4a0871f843e25041806a02b281fc81510e940ee2c9805f08fa40ea81ec05f2077140c27348b19162173a7cacf9501a120ce41980d0a073034441488c9102201e281bc73d0a9d40d621f825ca06720a40685031874e11ca7c7cf8f05a1402e805886ca053017c814502f88561162816c81510fd40ae07d807d80be01f2814c03900e9409e0cc80fb06b63e7a812c05f1f593f0e231838a9f3f017c7e188bb10da0b3c00780051f3d3f0e02f881910923f0a7dccfb905a5222646088889f4700540688fa3100d21e645d8878a04704b4810c069048a0622449c8c71125228e44688a2a03f22ec4294fb39f660342415c82b01a13e9621580d11f4a077a80ecfdf04b9406e02f80f3015201dc80cc81510410c4e2158312a02f17bc348866ca02b02541895013888a1192808c8c110ed403e45c888d104d403643c900b917620927eac09902160d2c7ea483190620342804c3b107ad401e1808354a00b105c237500385ca101a800c7d91fff1a5c3f94ffd85fa11ba7fdc2f5081d3fe67d884749fef0edc229842e9f6304247d84837906e232c4094ff5876210ba7f9c5e90f893fc63508a129fdf16b40774fed8b721ab2407c107101d3e1606b80dd1f093fae087826c9fd30ec41ea4fe7862a3f960688fa310e521c646488709fc709fc38182d49fc3231c4344fdf90b2205646388149fbb07fc12e4fd780c63f5a7edc19904b93f66180834e9e6b012c79a4fd7806e01d240fc8cb103d3e267c483869fab014c05d4fd3919621ca7dccfb910d13f2e0318fca9fa3089c10080d101563ece41488c91039219607b833b070d203e04c804901752016432886d100a203c40888a11f6520b641680d09f673ecc03c4fcf81a2139c416889f918e227a7e6c86d117622827e5c27f05a13f2629b808e9f8f03bc01381889f8b04947db4fc380ea000c0c04fb59f6a03427e0c0a9070a3efe40f8fbd919621f27ddc09f0b4e03ba7dbcfb701a1211646388449f73231c4164fb7905e3ccc0c04fb590620e24441c80f11053ece00384e69f63026410d8f84908323244204faf80c200e407d81991f5b01d47c3c0d11f0e20427d5c8c110a13e6e7cd88649f5308bc0c04fa791922192426c8cb1099226e464889a9f4b21347d1c8cb10553e567ca883083ef026c0fb4fa1825a061a423c847118221aa7cfc18100ea3e764208f9b919220427ccc25d02a6215c7cbc8cb106d3c9e04f8f269f2b0b3c7c9c80f10d93e46364873e9f1f21b4068880f106107ee04d81fa9f1b09fc16741fb826a07ea7c5c3851f13034443d8f87919220a27c2c05101753e0e3eb87f09f030aec7a04f7f813607ea7bec7810ff53dee1358f79874a11d27bbc2510d7d3dd60ec82069ee7045c1394f718bce18327b7c7dd09c218e27b6c3bf07c93dae14380329ed31f6c3f94f6784b2119a7b2c5ef0cd93d8e12b84669ec310847afc3c102ca0f927aec43708720f3419543a99eb61f4a1cbc3a9072e03ba7adc02d005e1baa7acc28f06ea0caa7abc7e10c963d560be863a8bc70dcc19545d98bb2036c2f14f538fb6112c1fa4f518c8a3d3e2f3860a9e9b006c01784d09e97314419d8e709e9316d478e4f4788de09c27a2c3e1026205b2784c48d1e113d0e04f85af091a159a7a0c41d07c53cfe096816c9e7b035c06d86a89e7716d479cc2450d51221646488849e6f036c075826e89df01b42774f3580ce043c0de808e9e6723044234f3189e23cbe384870f0fa53cb61e083e29e5703840738032850f0a1414387d29e5301b42d784ee9e4f16c42b34f258392198a791c067022e071c29a808e9e4304cc2ff4f1f8b563c7265eccc718da18bc65e4f1d847e1aa278dc6930d813c66087823d036209ba78bc10f00ce071c297808e9e2b06a4789c12d02dd09de06a80e304e509c613b80d704e13c462d585e09e1f04541d54f0d8fc61cda785c3710f3d3c2604f85af0abd3c1611f826e8d57027c2438f048d4f1aac07586a69e0316a47804f0780ce044c295808e9e0b15ec2d3855e9e0716a428f84ee9e03147c2f04eff8a8a19aa77ec37506593bee14483289df315143384ef7827a07d277ac5f70bf200ca779c3810f593bc61db843f08593bbe144837305c53bb63488eeb8bde19aa774c3810679) (q (ReplayFast.packedGroup 6 0x6c0b851af891a13c28d6c5e70c2113663278612899f133c00f84d8a357172c3d651a9821a02fa8d3c0550b06469624384d0a3471f3c37d51a18d261afa8cfc4990aed46761e0843aa3370b041f4519987820fa28cbc41f07d5465615d83e6a3270aec1f55191875e112c1fb518f877e0f9a8c6c4c90df5462e190843aa3131b6c3a7466f8d2619ba8c3c3a708e9461612c86c28dbb1b7c36e8032a0970e4482551838f0e03ba8c0c16907d145fe1c0833ea2fb053c105517b86421d428bcc321086945de1d087b6a2eb0ec4218517385060caa8b8c097012245b28b7c39908dd45b62e38574a2d7095c1045169849211c28b3c6c90e8945962f48670a2c720b400582d0a2c3025c2cf88bca2bf026408480eea2bb121428a84eea1e3097487880a8a2b7015405e51598856117a829c4e720a601e233cc5b5047619e4354505f847e045c82f5157840a02a28aac35d08c611628a9c6e10e9d45461ae84631062222c22c514f807613fc273905300ed39b68a78e750a1639b28a7c4ff0a0a39c28a6c049017941de09a9076a297090409a81f29def19e477b514982760f040f9514788c608ac80e51458836063a8a1c23507e206028a0c6f90d02135a89fc12f0476083c0f9513d81f201042b880ac9f2b024c031836704623e5283fc6e920fd44ee33286a8a27316ac35747138e261c643e951378fd61aba31ec5ef0c7944d610e826c869711ac08a8fb1043601441a580bd0d0e43f2899c491091e1f4a898c23d04e93e9604a83631f493f9604a836308563f92897c863002944b67cd82d0a19f162c10f80bc9cff0144867484787e2047c82788470301346668c8e7ea257122c268512980360622893c889211544963c287f8a24717a433551218376408288fc27b205244767cd82cea2370efc1f151198402097288bc0350a1215c403b9115a03202aa889c245030d44460d9826ca21f1ed42ef510d8ef61d4a836c06920d9442e2b480aaa2131b1c37a510781e600d403a510586ca20b2881c0ed0bb54406215823103bd43fe1e3843aa1fb05bc0bb813107c543ee3cf879d21f31b843aa50f78efa03ba87ac12d031d43ce0c4802f09dd43c640f8856a1df122c26a50ed806a080480e50eb8b6a13da874c5b509e9439e36d8754a1cb20e441050e38a56176a870c48521bf16d427750dd90960782851c339214543268648152a143205441c90a100ed436e2d490cca1b315c405550d78366063286ac5a909dd434e2d485daa1a30ec421650cf821a08842c580bca19b121427750cb876e10ba864c841106922c645e88b0a18f18240aa477391221dca862c83b1015430e24284f6a1830ccc05f50bf82fa0b3a85ec6fd09ed42ee21381de850f0a1c16250b9902a01e285bc5b7090a13c284dc0fd0a1a426a85ac47909cd42ce0968186a163121428b84d4a15f00b40c450ad805a04dc1f282c4a1571be426a50a9902a01d2853c22703fe00dc80e50a5821a162405f50a3807e09f4054900d062942863228154a13f045c137448b891612243e9509d80ea3e747d4509b8f4a16642e75099875e0f5284bc16d212b1a240b9509381ee00fc19d8fc0a123045c2ed508f8b8a15ca846c12d031141be2f484a30c15419629084f4a0b306647d45041882e09d2206c0bf0d1602ea202c4050f9610327e6cfcd09cd40f60fe82709f8302447e049c9812227227c7c0631f1d3ee60318fb89fa303d47e84f3180da3cc281bc10520b1201603288049f5f08a47d7485186c62142189c09506253f0e1ae8fc2a067025c81b4fe380ca3f8a80dc09120353d1e3458f46a04f1a247a348cb845241ba464c06d20c9231e1149026918b165481e48c38122410203cc05f00f101d602f807480f7017c03d407780be01da0efc09303bd0b3e03182ce815b02440564315812a0c520f0c09303c1079e04981e689cf019427340a9812202a22a6c0970a99078e04981e285ab018c16a42d380c60b4a0c0c0610301152e04b854a8157024405548c18b8e15ca18bc095062d153e04b854e83cb024c0f24809918e2022430c8c710c120e64638838917b232481948039192200a45dc8c91179229646488a4911b223446248b9911a22e244cc88d1131224645d88c290c722ec431485b9182216a403c8cb100d217e4658890901b232c42f4015901a0052405c80b002920264048014900f201c00a48039006005280ec0fb00be4072845c42b04620d8c22c508980be089c07e819f006e07fc80e504f80c6413a7d4c12500c23ea2840c22721013d6604e8f588bc702742f14f4580ae3d12781c06d1e053c060898f00a10f045c788455f813e157a061c099018502fe04c80be8ac3027c2b04565813e1592171c06b05c50cc604e833086530274194432b813a0caa196c09d06593bee04e8efa865f027419744f180da13c20c3c069030d063e034818e811f019c04740bd813202f205dc0990175030604c80c0831301a40c44ef781363bda0fac09b03e907ce04d81f283f3026c0fc44f380da13ca27ac06d09e93ca62468f289e2f013c78b4eef80d63bba842c7df0f8906b60d6907ca10701a411e81b3030d407680e80749f4308f403481a91f414206049812103fe077a83fc6e7006541f6096818b80d2062a83dc69b0fdd3f5e07e8fd6a0f308f40c6c069031941de034823d0362061a7dec35d0202) (ReplayFast.packedGroup 6 0x1a40338b4716ca064c59752e988963da2973c155106f20dc03a52e58d121a2c26852e380d601a41e3840ea5c301b403480671a2e2e340cc8daca5bf0b0496ed1a307c51af612486bca5b71f748dd52d98bce3dba96bc0e701aa41d296ac06b00d21012969c14b237945561159154a5a30d6c7c74805900a0b42967c7cd0fa20a42966c3c7086d4b2e12092c983720622963c27b258b0da416850b9a17222d2961c049020e023a960c01f004a00ac0188ef50c4d4afe2c9856b0a9612bc95ec89311514aee79584f0a57316dc27852b78dc21d5a95ac5832567121c2af52b18242080c0f052af8fca1fea806c35f01ee20b2189c54d0ee22244456400388560cdc18981df0006003c806431390a63eac43c88230626001405452ad8cce079a806c35920194aae03082371061125624a87d2a55306a40c452a78cf63c2216ac36105a94a9609c818ea5470c3c29e8756a543105c2384fc780d23f1a94fc1d90cd94a76053820ca5371e0494cc7e30ff14a5e25492958d921bc2949c4151ed94a463f287fca51f1294378528da5061efc39f528b8f7e181c37a52898d8e1bc2943c0a70af14a161e2815d07d14a0e349866aa5031d6c367873ea4ff02e41a8527d8896119a93dc055018543e604f809d21f13a4e7498b9709fe3a7293ccb711c2213fc7095275a4ea494a93bc099013a0b041a95275813202741cc927185660d32937c2b307d5494e929891ea25b44b403c526b8d1e1b0292fc1491aa9494e5f992530d0e1a044a988fb24be1a2447a525f9282026404d80a703b22fe2929c8fb12260edc5f9894b24be49bc929927112ce0c44936897124e6258c3f187fb0eb21d04364895b12d60384069926b0e4a1782935c09f013202742c7926b0982172c49b52738fbe1b3c3e25271813e02743aa86c50dc21f143ef89629efb1f8c7be526f8bd21a0c4a9526d876e114c914525f97e60384069925f24da1cd42ef526d97e623ec92f926d0e6a25aa936c9411296027c0158019013a171c935896721ce256c26b84ab1d1949ae1888e42a4bf25044a580e101a600ac00c925f126d49a62e287a6a4cf499c5f7856b17d1499e2b6856f1a5d43b611390eca4cb11f47d152638b961e9a930c5c70d75497e2ed84d10b86128c746525d8d1e1d643ff525b89561bc292cc4ab0c15495e2a28eeca4ab1aa43ff525397e649461d3846e98eb31f463a82011799493e0ec9016a49b052c1eb524b875e491a924c3af07ad491e0a383d6a48b1dd444888309bc30a6c7f44bfb8a7e150c7d14bf597be2fd41f88bfa985f0ce419a8c2e982f305c19b8de0a12b19449174d558bce191c3064bf3923e244c5f98d5511ea07644a98681129649141db8e49829e0f5a703c7e102fa191c31d4d07862215147248d0707e2381a6aac423083a23946aa89089abf1b241888d578a8a1d126aac6890d0a252c4a98c6f8bd219440a5860c97e702640138019013631bc47a8423083a24249238c7111f62fcc235909504452fce04f8099013a026c5f9829b12b6439c4b3831117ee0cec6af4bf38132027404d8bf31aaa0cdc6ab5247883a2424921c2931fd131ce04c809d06a131c604c809d06a531be9218c7303fa02640138019013a026c211841d11ca05b44848147178231bc19c8c7098e707f404c80270032027404d842305f21074472816d1212051c5e08c73066e31c2921c8fb0132027492188fb0132027417c8350a48b1074484524387320d32495c5bb0f4d245623781b308e524364958915088a2432495c43f08a624aa915c09d013248aa91ec3b72479490604f809d221948ae1cc83509a9f1b243794c7785660d4a603cc0718ed31fe2f486931dfd301e9158c7f0406301a63bcc771a9d48fe13f8802a47b0764217523b8d2619b291cc03500ee4064461523784ce11c291ac43f08cd48ce01380dd031d48c61bc87aaa45f17a4306522d8ef61eda63bcc77040a2fea915c1ff04022f3a48bc693122d3e767ce8180a4530c442165227851a0a3c3e952258d5e035c2ef52238232177a910c06304f6200a90fc0970b3a22f290ec367047220b290dc0f702022c2290cc27b0541485e20f921582c60faa909c10b068e02fa908c7390655483e08a920d847e03ba905ce8f0a123a92904c5b709e9481e1b68345240b0a0c1945203805e474c77a816ea403013404751ff89521bda8fec5e90cd947ee36486f4a3f315b42b58bd0a3ef0e0423251f597b206745df51f3832a068c68751f1822e04245eb5015866a40528f7c03523db15b4055500d866e40328f5c50d0a1234c2806c0a9201a40528f4c71d05c5479e7d588230155473601f91cca3cb17a477f50a9a15220828f1d0190151442e07980351ee6176c0fe910aa18f011486351e181fa01d28eec50b0c12477403b51df823e04945e051dd906e05528edc21f04e547664038812a07f40fc80a51d784fa0ce480a51d5821e071c04751d38dc647463f387d290d30d8c13f83f105aa21a422e487386b20e144399014a39f0d6413e8335062947362b6833b015a3efc1c351cb8f4a0e2a8e4c241026a063a8d7c5af235d471e3a0830f086947163dc87eea387087423851c1878e10d28dfc4531ed146f62f386430c1946ee36387c4a3731b1c37951b7873211d28dac15f07c946ce15983e2a363059420f83e482ef04bc0f9417182ee))) (q (ReplayFast.packedGroup 6 0x3545948bb111b64cf42ed48db80ce01b45d78b8d11b601a459f8b29176207245ae86b700da019c0348b3f17662ca63168c9091b7019c03684f911b619845d8431389f201b40338c9116560c4c63c8c8d26562ca2646c4f900d2019c995935698f30c4c63c8c9096b701b40338b5b16c213ec5ae4b8589f62dda5c1cb8309f62e1263cc06700da2e34034863516712c7e1ad8b1e98cf01a40338b3d09f62d0a58fc36116f50c4e65c8313165613e458f8c6700da31e49958c8098f307243304c6786262cac27c806d193e36b40e092ea963f039c65c80d509f217843d185db163e00ec1898b2b192201b41248c6725c24b5c3da8e951d39319e11680fb01ce03542ed806d00d201749958c670332323496b8cbf0b4a01d4408921f117a32dc0488c7899732c7c2848313165613e40368e97265632e2463c3f1118d3a26408807499570cec0564b1f86262c7c59584f900da3a249958caaa6870d6c7e84e6f860e39ba189c4f916562c7c27f850306264d0c310865ea6bf0fb47dc534389f22cac58f84ff0a060c4c0e284ff163e324403486351a290c4e1898cae9afb187c2684b1f9afa2cac27c8b1f0c46071432f4b1fa6be019c9a184f9093232440348635163e0c4c634535f99224d0c03480670a064d5e31a8b1ea68735f427c8b2b192201b499b934319721adc6408c978c3e3c92646c06b00da32341ad8307192d4d0e6be8b2b09f2009400b9342a6970c4477853458ebe1c1299dc75f08963e0a99bc4f9266b039c06a92ef8b0e176a6bec4f9165632440368025002e187c268858725de35f464f8e97268a070435b8daca5df019c01280170c3e13442c38b91164a4d140e086b716ad35f627c8025002e2cac30f84d10b0e324403485030c6a346a595c4f901ce03540128017165635f497793370b0e4cd299bc06d00ce4cdc5c6850b1d114cde28284fd17154bbe6be8b2b09f201b40338ca317263a649a584ff1d1d35f659584f901ce03542ed85870d0e35f49ab806d00ce2cb465d84ff196135f627c8b2b01ce03542ed92ef2646162c34385870ad232440348067266e4cec0c893571afa18d45a284ff1a614cfe12b86c29afb01b40338bb11b9231546be80fb267d2cae648806d26a22cac99b936126be4da476d86b71b914da603680690a1a18b469b53618c5601a49b085030c6a350a99bc0e301aa4cda595c06d16564da465d850d19714da628293658a063312595c06d00ce2cac594535180da4d449b2850526cf140c75253659d324d8e2868e96a6c301a4033863516894d7e036806900ce2ec43168b3ea6bb09fc7c7535b85360f6a9acc3611f954cd699a85dca6af19144a35355867642a44615353846a3e7a9a2c025002e4d129a8c06d00ce2e345c98501172121f6406887ca69f0cec7c4534d8bba009400b9334a697009400b85870c4a13429a4cbb50ade2c629a3c1ed25994b8e804891c9b871f949714dc19b82140c6e15345a67613429a1c62309a2071499d4b7580da01ac71a8b751c654d066ff850d1bf94cfe1008ed296572cb42808b2aa67b1a1c32c533b8042005c345816ea67323c412b8926a6530c1c5c2530381263f4265ac8a710cd32561b38f9e992324e4645c6490d7531e62bf8bd298cb038c06a93028627039c06a85db0bc21ed496b8587196a325407e83130afa32b2189c06b19161c0c1b485a300d2319407380d50bb615a42f087a301ca038c02e80210046025c23e83130e721cf4648832b06663e24977822f0d1607d463c4e958ad201b4035806900ba13fc01d8e131a2e36b472f836901f608a403a8811102620648b0881f11063a541c5857f04ae02ac61c530b9d2e4c1e27f8e8ca157009400b90aaa1cb055430086589da700d4605d0a9015524e627c85cb0b862eb499489390cb214240368c0b0c3e3b4a6a8c20521c9302e99484f90b96170c5d689390cb2039c071930a97fb2ff46a8820318152ff610281ff17f924e6284850d09f2039c071806d260e3b4449c86a8a66f06fc10e826e92731a0c012801712724cd639884d2a6671f0c3de8638a66301b40348cdd032a3202997c68326454cb62ab874ea65319245d6806700da2ece5d984f901ce038c5d8930b0cb12eb62e58bad12d14b4613d92d0a607072413a4bad89f6140c07380e300ce4c0c5d6930b26514cae0e28660a653019c27d85030a022eac993c4f90cb14c9623e854aa647038c010868b03e94c862f4860aa607009400b84f926061cc426a53038a02039c071861f26164c1a922c06b00ce2de402e8bbd26060da4922531f91f2241414d8958a63b0a6c37b50e5815643940aa531b86d20d6c5cb87b117014c669848b8ca0a7004c0029052a62f0ebc9395315807601dc989c4b110be204a307c4a90bce183a988c5091a554c3e12486bea61b1f643f9530b8d021aa2984c5030a123a22983c06d00ce2eec2818edca60b05f4670514f88f2453a5bac06d00d6019c280850d16e94c0e0368067177a1c0c5d85301a05a0e1a97fccef16de06646c848db8c96192446d52fd90be12ba97dc06d00d2019c5dd8b470c5e2eca97cc44b1c494bde3eb92f58ebe1fba979c06900da3aac74d862f1a3d4bc65c9819b167131f60c98b3898c331f40cc819f18c131f663e819519b14bbe07380d50d06176a976c1991b654bae06a80e70bc2176c3da8f4696cb) (q (ReplayFast.packedGroup 6 0xd26189806706922ca45a58195032e2e4a5a5cb2900e601a40338b390a0a3472594c349032241ca589c4f90c3d0d26039806900ce0d2459c86350692019c0398b13175a2e42589c4f901ce03542ed80670692162c589857d00e6019c1a48b8f0b36025c2b48313266e2e2c022847900d22ce408f806b16e213e407380d500ba2ca42f0931b0f6a4cbc5c08b4b01ee08bc4154b29812201ac0338b7101ca017401188a7103e201c65b854d04f62df439c8b6d06560ccc1a280ad01ee2e02475c03d0122047c1148c9f01ea208440e8845101222f4164818091b7039c06a85da90c3039c06a858926990d261a480fb01fa03cc039850311b6398461688611b45236e27c80e701aa236c3da85e091b70d2407980730a0613e403693512616187c61e48bb81aa009400b84d3017e308c3768333107a1dc643182a48c3f009400b858d1af90d26189803700ea0d243b8861f26a213e401280170b0235f230fc31300e6140c0348d1b023e01ac70b9351102200dc27c8e9f012e11f49108deb0c3e42aa3b8d337069301cc27f806b1c22140c74688191106204445d8fa709f2039c07280d500da019c01185e125ae1e8c3da8e931cba168c381835f070e3f2c3b8833324223902039c8db00e601b427c8313006e0d240348d17032a23ac74b80ff023e2ca474d82370b2e2dd25f5c6590c024b9a5bac06900da345c0358e1300ba101473e836707e2233c7db4b2980e601b427c88db062600dc1a480691a2e06544758e970d1e24e2475c06d01ce038c06a88610bc24b5c61c87a30f6a3a7407980751cbe0d7c4098819103e220c1c58461221501ce1a488db062601b4034830700e623ac8f98e750a1a39cc0368861186603cc03680691a1601ac70683011bc62ff488f83f11cc923ae03984f911d60d2418988db006e2fac0ca811f165221845ba8fd710263e5c2c68c2381aa009400b80bd09a207f46114cbf8af61aac34084d096532fac0ca80fd006e13e4036933516ea3f5c40888131082207c406830126822ca4629850d18a92ca613d8025002e2ca419d8569054a1bb42694b2999562ca25f5c0fd006e01b427c80691a7214340d18d3700ea204c40c881f110621845f58cbf0ad202b419d830119d532fe034806d00d633e41ad80e701aa009400b85dd09a61e8c37c8387067633aa430c0d5002e433a039c4f911d60c4c46d8349060e01b403481c9189e0c0465f819500e634dc6858ceb1a4621845f58d611a0a08440908ccc90c301a4036806b032a33e40e4803701aa0174048833b1a6a07f40a38f05243234ec4308597243934d619d827b06b6424c6ae8461104221847f09219059e0f4c1f684249a0b01a4036806b19f20d6c27c8c4f1a6e072406a805d002e35841088d05199a214c7d580930462220c06885bf0b260e1c69a83330b0602fa6b0c0e301aa09ba682c06900da01ac67c835b01ce039402e802303fa08446668093046244040f081df1a0a199421392b5065234d419985931f1611846324d5d867602a265fc34903922382594c06d00d233ac6f8811f228523ae46d806d06260d2459488eb039232fc0ca88e09a570e042344cbf80da01a49888d3696530c1c5944c4f81ce038c06a81c9188b32341374b2980da13e407380e301aa01ac03485db0d161a1c1378f25032239b407e8c450a1634ac7148b291d61311607e806d00d601a469c8e351d7a2ca61ad935286c313e407380d506c2176a475c8eb0a1a142c76748eb9da2142476d436181c603543458272869301b41a48dad06c20c1c6d24361862601b4034834919ba047c0358d970282236c9988fd7102221048a18db8869323ac1a4836111b60c4c0cf803709f201b40358069197238cc69b8e73023e3f5c4098f9702aa2ca430086591db5308e300815486c332e41b048ed845240721b0c8eb00da0c1c74b434991d6236c189819f01f6038c06a806d00d601a4010801703fa08140ff83491c6634dc6298d7b045202ec0f98333084e23b47ea83471bfa3954814827b06c240fa476c06900da34dc0358e3317fa3e7c75d4349862608140fe88db033e03ec03680d500d601a402e80170a120d2468b8cf917d634ac05e80bb0b060ccc1838d351a162ff404b85931fae204440c88bd1106092c1c2434983fa0c4c46d8509040a01b406a806b002e23b47098c231c5202f405d83070b06383471880970b2631141a48dd91c3e0d747d74c45860e3f62476c229062607f446d850911da08140cf80fb00da313c61c830717fa3e7c6224c4f81c600840fa80d5002e1a0c05e4bfd80da0d6c1b38e6491db07fc0fe819f01f601b406a806b00d2017400b8bfd1aba35a46668d75017a08a42c18d79060e025c2c98d611fae0d6c7c348eb91b60c4c0cf803709f2039c07180d500da00842ed85e10ad232fc74a86870d161a0c2c381f517fa23ac62784a90e6223b2627c06d00d2313c6958c9f023e2084758884522853a5607380d509f235462c585da997f039c06a84f90bb6236c036831300d632fc2c58c22997f01a4036806b19f2047c07380d50bb615a40cf80fb006e081464f8d511042180485086591c6932e635b8938993f081464f434981aa005c1a480ba996f025413f8806993f03d40554c8d8d16176a63cc03d040605525d9c839109d2cfe01e8b2b81ea354246dc06700da01a459f84f901ce) (ReplayFast.packedGroup 6 0xdc8f0461f8f2e03b43cc436186420d3a1a4c80d10cd0c4e0278531011d0b261d787c4804b039c06a806d00ce009400b87330e6a135c2ef853a83931c0c962407381ce0354035806909f20c4c0398349059207241b08505006e13fc2818cfd1a62350c430830717e2343c07985db25ae15a46a58703060233bc655900b258d0d860348067168a18ac64841c980d2019c164834900e613e430f81c91666313c64b8360839313e407380d5004a005c47584f909fe140c07180d500d21a2c35e8cdf039209ba35ec069189e161c66d461f85920d24039831311b600dc27f850311fa187c2b4806900d6017434193230d7a161c2be8cf717d2332c69683070122166c9a18d088d7b1a1c2b484f900d601a41b08cfb17de333c2c090ab0122327c0908d3f0d7a33b230fc8fd09f2187c2c5836091fb13e40cf80fb0a0600dc03480e701aa01ac01280170bb60d8467d84d30dda1be41838ced1a1a09ec8148813103e203446782a521822fba46dc2c900e613e407380d5004a005c46d88eb8bb635f41b048db86260b24034806711b62c1c102803d012201ac59a834900e6039402e80230ad2327c40e884b114a32e45a185870d0615f459e9323168211e4598859b0a9a04841138fd103be1ce41838b1f084e0cc246dc067059201a474a8cb91685233e1028d5c86c301a463384ff0a0634ba164c2c920e60d8245dc867059d1af640e847d24410b26039831306920d8435e88bb16520b2431a8938859313e40e4819100ce009400b82c909a615a446d88eb11fa2ed45b088cf02024ca2467c067265208a423e859b012e039c071806700ba0d6c4678635114e2d2c5dc48fd89f206440e482c9004a005c46d88eb09a615a407380e300ce01744308b17163a2c22475c06b00ce2ddc4308b0c91b7005c27c802509a615a426a8601023e01ac033803d11b62cac5a948db8142005c27c802509a615a407380d500ce01744758b6116be17842cd88db060e2d5490d8b4f046a2d6246dc35b06d22d543d98b66859307240c8811f09f201ac033805d004a005c5898091007a236c5da8b7716c2166c23e8229040a03d4475856909a218040aa88fd106a210440182c91195236e27c88db09924c9a5a7c05d11d6024408f80671f6e0fc45ac48eb807a024411480f511d6327a589c1c909f2039c071806b00ce0174589886111b62c5c5848b0d0ad22c7604b859b08fa08a41838b1102020d6c4678635114e2c745a5d13b0a952c4e0338b1316312ca645d836109f2009400b8b291af923ae40f88cf019e13744754b298b0222ea487c67b03e922ee45d84f901ce03542ed8687264e0d82467c4df105522ee03986bd00ce233c5c18361069207245ad8313165232e445d81c916b604041148191023e038c0338021121e450c1f88849108a222c42c915504ba109c0fe81ff03e62d32594c0670d7a233c0398b8306c20d240e48b5b197207245ad8463121f019c5ce48fd823e22f441a90e491d3081407a90f0917701ac0338b8516e51af627c86bd1176039c06a8d50917723a435e8313006e0d841a481c9032213e403588bb18020c0446d80f31b0a15a418393551b2522ee1a4830711d21af41b08349039201cc18988fd117603cc07e8c02917713e446d857b039206444878037023e017460188bb0602361a487c037023e3f5c408890f181a0c0404b847d24422ffa487c11f1fae20444209143006e017445d83011b1523f6474807309fe0c4c01b8361069207240c8811f00ba302407988bb06023632474c6bd00e613fc1898037032213e407380d500ba03ec11485db0bc215a42c3858b11d223f43da8c31040a3b4a474c0e701aa176c2b485e100d6017461092d70f6a024464f8e2f1c1620742d1835f11791af60398313006e0d841a481c903221af407d88e9121e01d428184ff00d638ac01b811f09f2039c0718811102622947cb8635184638ec26e84df0ad2160c3548e370cca152a487c0fb09fe140c01b805d11fa0c0403a8e6f00ba23f427c8503006e047c40888131f2e308c26e8583060e39dc6f28097244123f611480fb1fae0d6c40888151f4e138426f916291d30c0408f88e901f6140c0358c25183640a440888412286311a474c0fb09f200dc08f820517d522ee04888ba8d7b13e427f8503006e047c036806b00ba37046cc86bd181e024407983011b1e22ee13d902909ba476235ec6bd0602363a35ec06b1b3200dc02e827b1176160c1838dcd1b4e025c23e91d91fad17fe2ff87d286c301cc31a807306c2141418981950a060504034806711c21af40e648cd883624421b0c0730c5e01cc26f8b2900ce0c4c0a0806906c207344668b63069201cc27c88e900ce2d8c65c8bb691d308a403380e701c603541838b87020218d497d85e125ae1abc3d187eb2489233e183834886c30d2403983610626047c5948067176e16545cf806701c60354467827311d201ac5bc805d06ce0fc411a8fb7020a0c1c5c348e98122024c58d8211169d233e035806716f201742358b87173e0d6c08283f1046a3edc4668419119d0d86033806b16f20d2418984f901ce03542ed8361173e2d2c1f88419083e099c343890f11d2053c47e4b2980ce01cc18984f90322064c5b18b29175613ec5db8b4b81ce038c06a8c449653019c189819316c6064427c80e301aa009400b92e504dd)))) (q (q (ReplayFast.packedGroup 6 0x4dec0f481889b7736ec76286b91b7d36ee35a86b31b754f566de8ec30d6e3b229e9c3cd079e00ca7aec439086e02743e58f5ca7a347cc3fe53cf803a02fa9e6ca55149a4d0c52f4f5d9eba10e49e5c3750ff54dee1e387e526f6103a9e4c0ed0d514f1e21a8b850fa54f162a293aaa787151464f4fc580c23f129e0c6552309471e3678769238d2d3e34b8b4ea77f0bf437d53bd8b8e1e9a99bc30f266d4eee2e18ede9d233a8c748856f18814ee61348472a76f1d6c3d350518fce41429dac3c7081e2d4c20c8188a7671a845a753b183ae0c3c5bb53afa6a20f529d6c75f0f4d4eae337928303ae1efc9bb53a98d421fba9d3c5ef25054e963ae8fc8a7471d7439f87b90fe14e8618791c0a73f0e04910539d8b8e4e6e0538574a7330e043d4539787024e562e387aca6234c448e053938d2e3dda9c8c33b07b54e3e3eb875f26554e3684c8a5e9afb35f45af538b841e07d29c4d2cb14bd0e561ca830c9daf129476b538794264b2c52a53858d9e2bc29c1ca55152e112c57753818fce4dfe37287d2a6fb014408580baa6f7178c21a53798b861aea9bbc439061e1d129bac7cf08694dce0a3820aa6e3029c8b5536f88364afa9b6d21d08c92c1e3f38b06a6d7112c2324ed78b863b5a9b4c4a90c154d8602d84d4a6af1da49aac7d70fdd4d4e251864f26414afe16f92bea6a30eb421a534d8bd2190c92c53458bd24d0e3488efea68312ac308533783ae10e299ac32b08694cc66e6873ea65f0a6c6d1532b8d2e1fba994c73514494c9e2348343040a0f6a720c7d91c813ffe3ed844b1ffd39062f386971c814c8e3f3840a8cfb19f43e9531b81d209b2988c5e316a54c2e1d387b6a0a30b7c82852eba4922932973d24914ad4b9602980c2a5af0a6c6a752cb853642622bbc4ab22ce15dc19c8b2a892b124c24a52c58d9e1da439f52bf8fce2d4a956c68513d14aa60538340a51b029c2bb52458df61cbc268523180a602f2912c3af2415488612b8468a43b0de41a7521b8d92496a90cc1d722f9484608680bc9b4b369437d520b85260f5270fc5a71c3d47ce3e58436a3d302841aa51e39aba18428d6c14f235947860a791db895646b28e5c4ab0c2546fe12b91638b861b0a8acc6432299455e2f39258a2ab0f1c8e9514d8d2e1afa8a0c2b7069d445e2438d9696bf2d7c3fe510b8bde1f12878c7350cb14396050916aa1b302dc1a850cf936a193455f50c18e421cda856c2571d2942ae3ec90a78d421fca842c2510d8541ce39a8660933326644e8497784ae25da829c417080940fe0398932a06f00bc00f8172a06700b47bf501b8bce1f122eac5d501dd403605c8d8aa0170e741aa4fe58fb6112c3f84fe384be03ba7ecc6a1237d3f5e0ec91749fa3053c8044fc38b660dd47e14b7796ee1d127e5c7e30e413f0e19880310acd3f061d68e729f4b10247acc241026a07d2792c7c30c193bee1498ef789321bea769c1170bc13a760eb8d849d2b1a4435f4e938d8e0b2273bc4990c2139ce0eb84369cdf053c736c257041939962f486109b170e646c54e5f8d8e39761d790849cab17a49414e418c1618e427d86ba9c6f3c843e94e338d424ba2718c69315d538be12b86be916304144584e2ba4162e4a714c3a1060211ba70fc5b30f6d2cf659e81d29c1b111453f4e0b89523d42703c39906a937f628e84ee9be3053c8de4deb94ae27a46f2c14f2491378e0a7860c9bb3132c161c2c30df537363e083d69b8327bc0a78ae29b731d7c7c14da7847603ba6d2c6c50e89368e0a783da9b2f0adc37d4d938c9e2aea6c7c4a923f5363618483549b170adc1aa499984a226626c3c2570b961b0a6c2c257040d0a261448373066135f63ff87fd0fc62cc26bcc14f04ae320a6bac12f02e935a612b8aa29ac31cd45984d5d8f860f5a6a8c3750f3934be1db85e724e5000e1ae80029a1b016c8a04d0984623e92682c2311fc933e609690ac99ef03dc7e048cf8202233a676c7d7268930be23d92be982f30bc60b4ceb8122403266dc4a52511333608291ca90d308d44344ccb8b56489265cc36322b1211e11a8846996f166481b479784761e5a63cc12118f132ae01f8caa993f1d749464c9784664ab2648c0392431319e07c90d8988b08fc8ed4c398bce381a619c03d22ad30c607c9116985b067c8534c2582023f0a611c59b206530861b28fe2983700d480d48fd8b2623f2430c24310c1303e121890e981b00f464f4c09847a4aa2601c1352595300607e921a97ff0ddc8f44bfd847e3dca5f5c41d23252fa608490ce9197018446548c381e6230a5dac3c108692eb60af9292971f090c77b4b858e923d625c1c3731df52e060da8f3696fb1c0c4024b778f7e19c25bac0310ac12dce2dc837501dd2d9e2da915c96bf1f2c21a4b5b8ffe11cc3ac923096b30a6c1a04b53878e101a5a7c7d90fdd2d2e0cc8c949687067c01b914696830f0421b4b3d831a43d40ea4b35866a3ef2598c5b306ea1d2c3cd4805a0a6201216ac27f05a92cae25591fa96531f743ec8afc959b46e437986c915992c7e3509062963b2b7c2558ace91b700d446d4b1384f60d9c1674b0d820e4532584c0f90b322722583c7d3091624e6372803291fb11ec2b5854a91d71c2c95c482f822620ba2f1c2890bc5236e07991e300e921862d8867b0d591e6637385550e9d1e5e109826e8d7b) (q (ReplayFast.packedGroup 6 0x118c6d85495888a10b24cbc43f132d32765c48c9d033e36aaa49c195173d4f9632193e4935f1a444d754918fd21f4aa47c44b088a28faa46c245080904ce09881330fa5522e06d80eb04e952261e584069fc709947f1548784fe3412a42c4451b71520e2e287aca903170c251864f1da9445e342868b06421b6c3aa87510b66445c2af547f83d210e2a3ec0b1073e0d4282dd05b08e551ee5718647136d51e6323899c8ca726e43298ac2a8ef45cc5da54759422191c4c254738676236aa38ca17053628c2a37c48509e53d563508f54a30f10748c3546d82fa3472a35c57707c53d562f78f54a89712aca25546994360a6c51a4f4b9e9637eaa33ca1d154a47dc581546581b61ac2a2ac44b23ed512e2548aa8a89346e454e53cb8eb64f329e2d3cb08694eae3678740a7131a1c565534d84ce4d3249cc6e312714e069c08032a70f075c3e1866ca6f7105c98851c5882e4942822c7e52621028e34480a29f8309640be8cd88aef0aac15c803281474dec051857715ee2b6c5798fc1075a0f1c52b87db0d0a2b9c2f493ab208a47127e0c57701464dec57b8adb15e6516457393ab1f8247129a6c423230d15de9bd86850aee287450c944b142515de3429449269a4e1c1e393890d1615da9c3d37b28921a149c38b0115d639cc9f95387a6f651249a6868528ca4e1c34592d7144d4e1e9e28b2b053628aa2bbd3870aee5152a32d2d7146d515e34589a8a69b51249a683c128ae10741f254638ca209648a6545b83ae4fcaa24d37b15ca51245148a1125ae2b82a24cae10d92516ca248ad8a6f74dec0518f5d03ae07b480b8ae6a8c350a4966545f9dfe2b2aa2ece73202d516e1e0945983da10daa2bc14123794e269c48a32a70f4e1c5155455944e50ee9658a4ca83715349ebc8a510394f366a787a9066a50b29dac68f21894e3608287a506be3e229bdd38d26f64ed47ae81ed03ae4f349eb85e728361b2480b8aeaa837410c80b8a54a7af405c51553cda6f63d740f481ed07822ed4a0d82831e814e369eb8f5ca6f750ec9a686850c8651549bd9387279a4c8436486ef27194f369c385e920861a2c9e6545593ea28ac51985770d16289a9bdc7e526f6106c988543ba69a2844514829b27ae4b3484c8a50a7af075c0f6901715b14d3634283c10d1650ec9a6815f07d20a4c21b81d7202e2bac5958ac8a69b51549eb934d0ca2096474a534da69a26a29ebd3d722ae2b22a1dc6850782504c54a89ab28762b62a2aca97269a2a4aa29c5c723092a9e25584a9154d48ee2f7923aa8a3194c9904fc18e763f02a27c5ef20870ebc821501b875e1f8480d544d8c86455aa25c6c928934eac7e0c7d9202e3f0433445778a8a15daa1cc691287150ee348943aa88f1eec33654458b8e4cdaa21c5c70d8551063289420a66f192c35d51c58d26471499b4f259e4a0f5aa1fc29307c54cde9f993370e8150f60a583daa8770964a1cc64b0d7d50de3ec93dca86b1d74a1654338cda1f0c1ea5431853650be1ea87c10de550b636487408bab16c435445d18ba21752a15c29b07a950a60eb9016a84f129494a54258a8a15caa11d13309ed50862559320a83f190430653e58c92192c4d04e778bd20fa437d81411ced028e9f280a2a83b03ac2ed53e5878210dc10b93e4a8372ed4195941981da0dd492a54178b721aa2a0ac6512309504e21091b4a823169c2b1540f842e10daa06c3810f553d5e2f786911ead4f062e193c0a817171c3d554098eba3f92a03c3ad241550162a29280a8071d6c9cc540181b61aba9fec75d27f31f6c3f753dd8eba1fba051c68501454ec62d88560a18b1d643fc40a38e66028a837c803111e12c25bbc56d0f5524d621181d48d2b096423440a38d16028c34493ef144e2894514906f1455126e33593dd0ce1028e9d8868b01450a5621192368147028c24d829527f919569fd8ac8852b1a240fe865527d217a4213860d264205140a884a3093a292449a893114162afc77f8ef90d2a077c4278809052a426232ac5e915a22aa4526864f075e49cc56787230fc62b4c2f6c5cb0d76129e34787fc89371a245288ad9156a2b844a28a1112922b1c1d785c30a8a15cc2ba84a7093617b432a83d707aa0a5419c8b770242431463c45ed95b22b1c57085450aea028452883af0d86092484c83d7067205045bb85eb83ae088a051c68928024fe455b8a5515d625344a88a1315922bbc32784a30b860ebc30586130af21aec2b987bf0bd617b40a880a30b3a1a741ea8295067220243a0876d10594fe69fc940326a62b0c63f8abea8072b4456a8a4d27561f6c34983af0cd21cec3f7540195b22b8456393c515c94ed696681e903d64ed29d8c68b27614ffe0a589a2a7631a249d893ff259a075c948868f23fa2b2455b85c30c9e1aea9ffc68927620f1c21b81d727f24ff65648ab727f7128c7a853f9a7e6459456a854516014ec656c8ae1158e151496693b123814fde00e803109a14ed68e085e30fca4ed29fac54516ed474636c91d0a7e717a491d53f189761bea9f7ca250c9e28a29f4c64327d14fb69e98434a7d7190c32589aaa7d3192455a53e78dbe0ab437d53e585760fa29eec1d727b94f8e36793e18eb61d029ddc545277528b634b869114594f7e3258984a7bb1a3c9e853db8136027421c53d98b723c729ebc64b13594dee96681eb259a) (ReplayFast.packedGroup 6 0x9403680e701c61abc3808b2f07f2319474d4701965e00941fc80e701c61abc49380d500d640fc3808c810cae238413a82591b3932060128b2f124e039c07186af0e0232043f3895f09ca0fb4035806919fe0fe44b7890511a6251c678819120021134227840518ca07146ce8c8f04b605147db4c8192de01ac97c89108e0300944b78b2f124e1c0497489108e031f543f3895f0e061fba1fcc0e701c61abc659896e804b2cbc49380e301aa01a4a9987e5122200944708275084a3f02012d5330fca2414597903f0fc6257c348894f0faa01a43808c810c6a138c1fc80250d124ce413b8ce087f3064448883af207e195c63281c5128e0fe481f84f91222234c034806700ba0b2c6a38b3318ba05140a891d900f5351e342933899032cbc81f8c811a8301b432b8689267209dc6e44c81965e24140108017128e1a1413b817500da4ce4478814f19011c06488903f0d22253c0368d410cae251c3808685267209dc6d647018bce0ebc03580690c6a1c046794d4180da01a474c86351a3934f632e94c89a73047c2f9863a9a67347c9768b949a53168c13d8fcc9a2314f43a74d0b8e961582680c29b237133ee39c879a9693179c31c4b2f920a2d2459787e51222340467d89469a0354644a380690042005c47081730cba05f40a58c6a99f7108c8de806900ce05040a781cb04ce23c267ac0fb04ba3f7c03b40258d060092659c06d00d601a46594cf1aa66039c07186af2a32251c010801711c205cc32e814b198d2cbe5a4896f2a66039c07186af2a3201b40358069165e32ce71e8d491dba1f543f987ef07e21c0c48887e712bd2cbe5a4896f2a66039c07186af128e546446984610faa019c02e8021002e197432c81910a5a1fcc3f7836b0d761afc2cc81030456034445e885b102209740fe814f02ea2cbca8b8cb292ab1a5c4aa4b4980e624cc39a8b4899a3238407180d500d2008400b88f102da09bc128814718b92d26a9b84171222108c470817d0c9601cc49988d30c02118407380e300d601a402e89692a761f8c4af95412a7e54f4354866519ea342c2728cfb1a9634041668b490cf614cc3998301060e33446a3895919e2344411885cd05363e2a67dc06b00d21c0c67e85330d0633ec2e3893c9a1701b40348d391a7a14cc1838d370f4a342a5a4c06900ce1c0c6a58b491a8214cc2968d471a6600ec6174cf580da01ac0348d2919ea1c0c691554192d2105c488842311c205f432587f72a7a54fe3488681129d54f60348d490a6635142e38687127954ee03989332a731cb43f4553780e624cc07380e501c601b4034873512d254dc357896f2a663a6c68f862f1d56195c470817d12221f9c4af879f0ebe3abaa9bc6870fca24444b480e701aa01ac034893d0bbe171c70b8d1b07e23a02a9ac5c70e6a25a2a99c69712dd54c621181d2aa5f053c309552d80da01aca95ce132a5318d470d552787621f12a92c3b7087e0fd2a91d42d05260c3c1a75521817a0d52a8fc32117695476339874eaa3745ec1909374aa33190c4a348cf807a233a666c35f199932e61188cb89f871d2c7e14cab81ee32aa622c109188930ce07a8c32981304b460452038062480a69ac0f31a692fee04b8bfaa143065c8504fb780c23eda8a8c22b22a13f363818fcd0391545e284803b00ed4e469c88468873f0e7c1c780eeaa2b01647a6816eaa27012c04755118fc61e543fd550f8eb21e9aa86c05909a1542e0c79509878a0f92a83c56b1ba1541608b8feeaa071fec1ba93c5087204ec0fa51838f0a460aa80c5e929ff052430654fd86e2483aa7dcca31726065468e54f9a3820d14239479d81b2036c3ce54f781d203ac3ce54f58ea22e0c39054f388120b9c20754f18c6a3a62a77c107017d53b691981d2800703dc00154eb833e064c59b54e98f9e1f1c20454e78dbe0ab416b8290a9cb213440954e3844647240e5471b8e361f4a4c5c445131553862d385daa9bf1de43c18330a9bb01640b954db87963dfaa60d4c11549491636f924487230d4c1aa83910661532e34b86ba98fb0efc8e94c6186220cf2592cc6116ae31f459252c58a8a4b12819c33508c917ae12485ea9c7f1de43a84de78136027421d4ddfa0660ca261ace451cc60cdc61f4c2b813e532a60ecc1d1c7e30d419c8de6983b307419a833b1855307660e83371bbd27de225844513ed53661b683710ea1535e1b68328a83b035ca0e54d584820622a69d32115dd319e0208c66a9a30a0c19754cf87820f92a66c241026a061aa65c4870065491600e8031248953268448c83165a066463554c787420d52844d089168a067c6705089832606545b14d779b8a2eac7388cb1211235daa62d4b513e9519639e83148927124c2af4d6581ae51926a9cd6508c6354aa61c5b509e152cea598a1ca3231f6c8c854c1951610fc53354bf888a119aa5eceab0fda3ab2a5dc5ef0bce2b62a51c44514ed524ea498ca4a91f523ca514a39888a28e2a5cc1390fa552dea538406a96b28841888a32a9672c041888a8aa9631d543bf8328a95f056c01954ad87860f1401954a78792529a852c055214952ae505864f142152a612281d2a94f0f2c01954a58b56176aa51ca6f08a6291aa50d28507d20f0c019549f8b8615e2a4ec16907d525563488954a937057c1f55499951e193c54a5493a9263492a4bce831cc6))) (q (q (ReplayFast.packedGroup 6 0x55fe33d8f1c850309ec14083d4aafb1f041ea557ba2ee028a2eec57f021a169c2ee557986424702abbc39308dd55d61ad82d0aae7207c6065571829e289aab7c2e3061955b607f9516aad71cd49f44d939b262b6aab4cd931559559e4c4829b136155964f2814b137d24d61338934aac726cc0a58a30935f1a5c4d755618fce103aaafc7db08a61fc2aaec6e10ea1556e20e9250aab308fc11d93d0a78f10cc5c793c6aaaf1b843c48750aaab10fc77884652aa70c3c90e555181620d52aa7d1b1081d553621f8464aa9714f48a9554986f233faaa3c7590ff5551607e9028aa87014406155418f124abaa9fc10f04dd53f62dc94fcaa7b16e42d89152aa77090c21b4b07a94e2c1a43ec3b307ad0e1607e835904fa00e419a838510fa0a82849c46306ba424a816d02d205136b66d692af08da09ac8c152bd88f6153495e84b0a9df0124a77553788a60edc21655338eba1d0233ec67d087553ae1908439086a1f3c09d8c0f0ea938fe3708e3e9a9b54cc6a694ea8f631ec459846cb8676004c0038867103e203465582a50d96127c378511b8826446aa9ac77922a5541604e83752a0954ce10294ea953f26cc3238ade94db0d9c1694a45953e29b42298a4496fb168c5be5313807611ec2b793132a5b03cc03c55258c3e1e6c2dc87fcaa470dd419854fb8b5213d2a23c693288e1fbaa75cc0503fe2fe26a6c2031a994bc697881a50332347259bcb37034a06646874b37966e066c5c354d5806a02a29eac12503c14c060c88188a5f7489c19452f98b624aca979c66503e940b68168384a1b7144c86d52ed88fa166c27352e3806a01da970c0d701d6177296ac0a71309476600d91d8964709140c64901920253ac591487384fa0cd443951dd82fa29328ecc02f09a539f670983f11cf9274e44c882692eb25d412c89d2a263043c8984dbb9b764f528d8c13529a93cfe0258f3ea12f012c0b950898b5e123427b497b92f6267c12889da92f7096412b897aa0f716942cc86baa0d716943bb5057884645ba820d2c3061940e62f888089fbf108c9284fcd8eca41ea7e0c16507d53e2e07e930100f13d5602d906b05893c562c985ce9d3752b4019815907c9387e20a87e5077e46d46a38d4b2362015c2048f1508e1372e2d8855e9b87387c3be874e9b5b098c2364d9d87320d826a8c2bb1a8d115e11c84571a81352e2088f6c9a8f104488d4d41820a165c7c54cff8d92548c3794cf1874211ca671c05b185533463338d5a997b08ec0f94cb3820a415a647c47b008e202a642c05f2071320638890c298db00dc09081ff01f60784a72807698cb02741b980ee98bf144c8704b958242089c0f04b65865a0ca4147874e969304d46074b2f806e47724b7c535022652924aac74b1aa1242e08685a70afe02f400f855e9203067c0cc8c5e884b1b6c3a841c58b8e1b02073c77b0ea1009601281c501ce05f4470440d9c320fc474141c58c962382073c0e7004a0fb403980d500d601a40338017168a33f468e842508c20c041838cef1a1e00e41ad80fd00f22064441838506660cec2068bf081cf238432e81c501ce038c06a86810d121884354890104de1a445a4470181fa01e20e2c0250cba05f43448cd0804b238407181c50d1e009438080d504ea242c49382590c821afa485c8e100d2019c32590891216370c97189049217109448582591b611c06488841725a90fe62208464838b0094948891080bb1b848bd4025920a0714012819100ba19044b783f919e100964aa81c501ce038c357802500d254cc4888b2f0e022d9420b8d1e96cb019c0ca841717291c0603580690e02103a5a4c06916ca2d24642819918d92d260ca819f19c52cbe0c880e301aa01a413a892716ca0964642819519c525560108017038a064484b4701878e4b8a1fcc7d90d023d544a741c580ba039c07186af00d601a44708701038a54cc1fc88cd880a24421fcc1c50c820fe44b7900112aa0fc4a96470191c21c044b795330846249c97488cc92ab179c3ec863a8e03238402e864100d2019c0e582492a661afa1fccc81128d06fe32594fa80bb25bc02e806900ce06fc34b864b11c240fc0e682490d82190c4a3806d00ce16ec29d84bf2a6a24f20dfc96f00ba039c07186af00da01a4033869725f6352465e819511c24c3c0e6405d80ba25ba0bfc16104ee074a02ec0e701c61abc03580690042005c02e817303221a5c97d95191c7a352475581bf1ba603ec1148c95200101763408955120a039c07186af25f6035403492f300ba23843258d4902fa066448890411ba5017607380e30d5e4bcc0a081610e02039c07186af037e106499c83f91ba500960128b2f02fe017499c417f920a2cbc012864100d2019c0bf82770c9623840e6814107f21f94380d24912210fe607380e300da01a4a9986af19c618bc6e5417f804a01763449518804b2cbc012890507f21c043ea89270fc6257c3f289111692251c2f384e309ca234c02e86bf2672093412d8c8f0c7605fc6324c8f8fca24443ea87cb2a4a24743428437129e075c8fe4c65859a0b2c7d1860b008e42625a4c68926721afa380cb2f07f21f9481f80e301aa1c046a088e104ea10949704701804a1f545a443f9804a1f5438083f916932d244a343f98e022cbc01283f901ce038c357892700da31946e5825911c2320632b903e98cb) (ReplayFast.packedGroup 6 0xfc41b396272c2a2f0c07d88c7223e5892b14c2fd1789589e4248f931c1a2f1c1f88225192a2c4c07e9625978a0bf45e556238f661782b0fd5d31c1a2f1c03182251f5a024c5e082412c3d58869138330969738345e38225048a08fc5df8b4b179d587e7cf8bce96972d2c5e1561da1122f52b0dc0fd2c1d585611e823b177e3ea45e0560f94d62c12832d0652ba72f648fa81a5047a2f0a832d61b00be41945e1823d047608fc5df8bc117b62f3c5e69615060e583cb0e5065979a419417a8bc6a0cb03ac0c8961b03322efcb0f8bd301f6089402f8bcf06d609045e08093105a227c832866109f214b4ae984e6ac3f148433050658dfa1c0c8328bd2ac3b0dac3f68093044a03ac419888d0c6a1dd45e986fd20c9586e2d2961917b609148fa56198b4616642cf8bd317ae2f54b0bc51b1e51585607580d70f460c1c5e587a517ae584e29985e0ac2357dc582560f81fa2f2ab06c0fd2bf1582e8148bc4ac130bb45e6560797b245745e8560581fe3212b01c71d2c0316dc27b55ff8072579aafec35d06d62f2c5ee81190b5a411aafdc59308f61532afcc2f1179557de1798bccabeb2f2caf9c307179957c621581e691631e9445854b9826e52e2af7cbd521122f4aaf6c1910332061c5df55d58c6a5752af5c4f901e22f5c8f881130a362f0c5828bd9034a01f2af4c7a5070d579e5e682e71789579639c8330ab6f56dc5e255e380ce044407755e197b618ac52e8bd8abbf109c0fe81f2966308ac1ae88bc8f632cc43d887af02353e6e04a83631059020e0418a5d1f3652de0d98bcc94bb06ec5e64083837206c40418a5d17ad020e0db80690b2a164c2cc8bd317aa2f7404f848d21123ca43f3871d010652da7cdc1d507fa3e6c5e355dba3e216542c9859917a62f545ee870b21113e6e582819107da032c2c88bd903aa0ffc1fd8bcf14ba2f5c2ca850d17a601f4a1188110dfa576a52ec183030a2974089914494bb0614034819107da2f6452e8b0503aa0ff41ff83fb178e3e6c5e991332bbb147486a55db9f4e29b27cdc0cb019e1644282859b0b462f545ee809f01de0dd45e4827f059e3e6c03e55cf891a3c0a83bcbcd07fa2f1a450c135031120be13d835b020a16e42d98bdb17aa20bc35b8bc2905f025c2ca80652b9e20bc450889f1f2620b4167823704660fb45df9077178156c6ae78bcb020a00e42c890d717ba16e42d98bdb17aa025c31a862b177e2f640da91b117822f3c11895b0abb30cd45e455d7821e47c458295cf00725742aeac18f177d574e23c8bd0905f11f42cd84e7105e2f7438182f7178d20beae995d5177e08f441755d5821e18bc31a8bd917b6071c29c8f051f2b1a2432d482f821e06c40c491b1031a3f1c00d8bc107da0dc41ba8377105e2f2c5e78bc9178e2f5c082827f1f29574e07585b917b618ac31a8bd9177e071c29c818900364752ae8c0ff00f1573e281850109f62c145ec8f1717a1573619a8386ab970ff45e655c9830a1022ae3cf2917a5571603188331f1e22bc009854ea6bb02549ae55c384562f3a744c2d31f723e9c0008e88ab8356f4adc55bf8e06168c44f8fe109ce004c0e455bd820a0da42818b7cab7719ec7a155b9960a56de17f8bcca25b0004005912c9f3f2efc8fa8f9eab6b2f041188bce950b2a145e654c185ce2f3286bcbcb06be04142818b7d1fb72f1c706c2f5179935360c68c75979a2a6e0db81bb160a14145ec4a85844a2a1486b8bc2950b089c8e48bc0950307245e94a6b86162f3252ec1b71799296628b88ea948b1f943fd877b2621290e5218bab0a063b52521c4fb09fe2eda51ec3b7245128ee1ce958a9413353463a4a059c1a2a62500ca45150a10fc52e49ff94b22a6c21f8a8093ef27dc521845314d527de22584451475267e522844b088a28f24cbc99713f228042298a08932f27dc4ff843f140926464c58997133d262e4c5899096af36c45ab819d19b1339ea4794c098bb06740d181a518b92f9607d8fda97c32f8419c833517c92f865f0833719cd56ce54a89d9029e288a657d1f9195d3306ad98cc10ade2f5aad9c5710ad62f52ad8c35d190942e607f90b91e2956be11e8188ab5b2c7457855ab823e3edaad4c5a5117948e60799238ab4f01440ba4f158ad63c52ad2c22f1f561a440f0500fa01e173aad1c1ef1681262e4c5898cab4304342c594a4ab3f0a4c1b055138226544a51cc44b147140d60928821103a208c422884b10b63ea481a81de8b03160433992f8a28b07548a281cca2ff029c188917e98ef15148b34919862224625fbc099013a31da48cc09f0132027404d80a7184e2fdc2a281d912315676340802700321a140b7509591ca03740698099013609d41118689028242544a5559b8d221aea93acb6924e94ade04f809d256d4996149834c9a2743ec3a94b6b9b5606646894b118b364992587c09d013643fa585cb0f16d62c2c19a8b1096d70cdc19c8b6aa33b2dec8ce559988a61fcaacbc09f013a1d52929c62309a946769ed916f24a52dee04e809b082e10e45f94b69813a026c8ce4b0f961e2da419d8b7a87a300c401783d0ab2b0acca4d537f8fc64dfaac9c09d013e439a161c4cd0585564619083612b1f0d4c08580bcab1b10cc3e9558b85660d3aac4c3b502860f5aac3c72d1e5156162e389a8ab0356045145583821e4802ac0c4ab144d)) (q (ReplayFast.packedGroup 6 0x199c64b847d2bc906de38f8bc700c604d45e08093026e587c08e802d046206dc3bb88ab1f560fbc2c885b70b7216cc4198bd317b62f544578667192e11f421588770a9d0fbe4558fab036e1ddc09a8bc104621c7c5e38093027204dcb0f802d16960fbc37e871317a619a45e495f707e61ce43a58bdb17aa168433395c48cd308c4b0f811d005e09fc215935d26b2079c2cd88670cca2f547e985670e720c5a1f9d5f70f121aba1f7c02700422d2c07788ab1f5606dc3bb8135178208c438f8bc7027204dc08e802f005a22fc83583ef17aa3d0cafb8f2717921994af843ef805e06dc835960117a61ddc09a8bc10126587c118871f178e018c09b8139004e00845a580ef117e20cc45788ab11123eac08e802d08fa2e04afb87a117921fac3fb842b19721f4c0f383f307de1b143344b8180c62d2c39c854f0cca4d7c3e9874917014d7e3fb86b0a0d706dc3bb81351782024cb0f82310e3e2f1c031802f026e04e40138021169603bc45f8833115e22ac7d5811d005a2f6c8358bd50cce325c2158bc92bee1ce42a7847d164541ae5e08f430ace1a0c2b04f4380c61ce43a58b81a90e2f2245fc8bf17b61684591d60117a522fe5a5960117a616545eb88bf0b362f5245fcb230bae4ec43bd86ae915706dc3bb8135178208c438f8bc700c6024c09c81372c3e034445585950b262f4c5ea8713211122ae0178137027206dc40b8135178208c4049961f0e3e2f1c031877701a2009c0108b4b0b2203bc45f8bdb110221ac0168bd723e241845e18bcb08c60e2c3d188ab17a6166c5ea8b230dfa4d645e4874b2bed2c8e3cd879f0e8e1fdc3e948bf8b2e16845e988ab8e2657ac95c47778042009c5a580f12c5a03bc2d68bd6836f04d45e082310e3e2f1c09b961f023a0084013802d16962f740db80f12c5a03bc5eb85a90b56169c5e98bdb17aa1c0c3f686670c562f643bb88bf115641ac61188778e7257dc5e44777ac5a2f5c2d58bdb0b4e2f543338fab03c207f412a8b81178506de5ee8777026a2f04049961f04621c7c5e380631e8620cc4578831112200bc0db8bdb10ee1c0c5e9908909e657745ea851717ae199c47e8bd090ef1fb4b0f906b0e7221da0dbcf43005e43ac5e98bcd0e3e2f1c3818063026a2f04049961f046220b440a889f26be2c8c0c881b7153658ac582535f8e3e2f1c38181351782024cb0f823126bd3d0e2d1859f2bdd1dde5ee871f178e018c09a8b4b0dfa3d0c3f188770eee16442d296068eef1ce437e8bdd178208c4049961f106222443bb87ed17b654f4b06cb4b0d5d21de09a8bc104621c7c5e38063026e587c01688769e871bf45ee8135178208c438f8bc700c604e409b961f005a1f4c3708877abee2f2413f842b10ee0c5c39e8bd526ba00bc0108027169616442cc85a30ac22f5c5e985d121a921de049961f023a21dc7e98fab1056079c2d1859f0cca2f4c7a18bd4abef10dc198471fab961c7a86bc2f721ae2c1238fc139026e00b417195f717a61c5e38b871f0fa557de09c8137005a0b8c38a8bdd026a2f04b0f961d2bee2c14b06961504662f6c2d58bd721af0bc486b55e58a9e109caf256158e2a57dc5828bdd0b46019404996152c4d5876b08802700422d2c07780f1027204dc01682e30e2a2f742d18065026a2f04049961f2c2a5874b13d5ff1f5958760138021169603bc119822717b62f0c8f8920f21ad58565a581910319582e5a586352c0f1abc5ed5603805e580a38dc5032c1d1c5638a871aabfb1fe43e3874ea8cb15a478451df846e08cc1168bbf17822f0c09a8b4b296e0622464c5990b46167c5eb8bd317aa027c464445d8fd62f0c11483ed01e2034c5e58b4b00de066408d8bcd179e57f4231845d110e2054173960aa0cf16641b5882c9fdf0dc47f7506581f6069403b436586ca51925a5d60f169641945eb91df17a603ac28685092c0d2d2e8328bd72c5a419c2cb8bdb2c2a2d2c5825615a0ca2f5c833859317aa477c5e9961517b2148c7945615a0ca2f5c833859717b608fc35c8bc2a0cf2f3c8328bd72c5a5874b0a8b052c5e2f0c8339627177d419e7068bc720ca2f5cb169631044a0d9c8335631a3be2f4c075809701262f545e0848d0482090c5df8bdb0c5a13bc2918bd8ac2b58bc5e1906517ae58b45a59614ac5f41945eb962d2c3a38345e3822514d608ec5828bc1179e024c1b38828ac5b03fcb07561d8dfa477c5e9961d160a14948ef8bd301d613d2b0ec6fd23be2f4c11280eb2c3e587427891af090a2f545e880972c59587e7068bc706ce2f3ab0ec6fd23be2f4c075961d2c3e430c5e8561f8076587ab0ed1df17a6089428a8bd10076321404b961cac5b00ec642562b80ee001c27351dfa0ca2f5c8ef8bbf047a2f0cb13c2452c2b1adc5ed51dfa0ca2f5c2ca8e0d178e018c112862f17b2589c5e181030c6a2f6c1218bcf1782477c1b383f1012620b47db8fe10322066458285391c1a2f1c06b92012c29589e11f96258c6a2f6aad4c5a12b522f4ab0acb1317894196b079065179d56a62d2859d17ba56a45ea55d38c6a2efa832d0652be956a624688eaa0cb41945df823d178603ec1208bc1012609145ed80eb01ae56a435a85e10a662f62ad4ce0d178e0d9c03182250f461ebc6128bdd2b5221ea83ac7a71849419607580d72c2a4194ae98bdd0a6641d2b0ace0d178e) (ReplayFast.packedGroup 6 0x2f221b7c67917a6587c38182d282f7079c5ed817b06e62f241bb8bdd012a587c1b78bcb2c3606dc5df8061179e08d441988af05e603b45a586a885e7077c5e0867917a6199433d8c2317a905ee38b867917a605ec86b8bdc82f706dc5df871f02f61c5c2dd81e717b60fbc0ef8bc1027a04ec33c8bd300c2587c0108027005a2d2c38a81f10b720b8c45e80ef1022582c3f294f308122f1417682f32bae046a38fd6110cf22f4c0db8bbf0e2e079c5ed83ef2c3e047401687770e3e213611a8bce905316c4abf477783ce2f6c0ef8bc11696025c5ea85b10cf61aa238fc0611f6e20cc81283ed1146001c17186fd11891c5e0f38bdb07de077c5e0867917a606dc5df80612c3e00bc010802716962f5c82f85ab178603bc1148113160a066435486650cf62f5404b847d10564094453803b0072152c5e88bc50ad234321f7c021004e2d2c078962d01de16ac5eb41f183be2f04017802d012a025c5e481f117a90be63a5952283e316cc3a5833103e2159a0efc1df05f22f747068bc7036e2efc11780930cf22f4cb0f811d0042009c5a583710eee0fbc07795e3022a04645828bc317ae06642ca886d1f6d0fbe17c8bdd036e2efc33c8bd30b7258920f3c67917a606dcae941df836e2efc0ef8e0d10da2f1a0efcbcb179e079cb0d82f917ba38345e381b7177e08bc049867917a60184b0f802d16961c7c415871703be213445386351792109c5ed83ef06621ce43a58bd508fa44ec2a7471f8cf22f4c0db8bbf0042009c5a585910b2a03bc5eb811323e22c144638bc283cf586c17c8bdd1c1a2f1c0db8bbf045e19e45e9961f023a00bc5a580ed06ea2f3c5e483f108561c7c38b81e70b42166c3328bdb17aa159c3c886b085f338345e381b7177e0be45e5961b10da222a17cc2f901da19e45e98e0d178e06dc5df822f023a2d2c1b68bc9179e10ac1f8863518422f6c433884d2276079a17cc8730cf22f4c2d18e0d178e06dc5df822f01260184b0f88311f26222c17c8bcb1052072458288ab800a05f47d642f9836e2efc7068bc7179a19e45e985a3045e587c049806110623e4c38182f9258e2f12445c67917a6168c0db8bbf045e587c0498e0d178e1c0c7dc48738cf22f4c0db8bbf0042009c5a580f12c5a03bc5eb85ab2c4911662d586a883bf06dc5df8093045e0474b0f8fb703220184418888b105621348a8845903be2f0c230903c8e2f06dc5df8093045e0474b0f8fb703220184418888b10562134880842b211607f48a8846104e22f0a33cc7170cf21c445e34679836e2efc33c886d87e22f3a424c1b7177e009c5a588488e2f00bc38b84f6909304645e7904707e22f1a38bc5a917ae58b40db8bbf00c216442da8bdb046e587c2d78bd5012e22f44088679005e05f431684f317b214542918bd12a2e2c1233cc1b7177e00bc33c85b517b618b45ec87170a4213ca38bc6790b6a2f6c0db8bbf0b2208dc2d48bd72c5a587c2d78bd5012e01844188f930dfa1c441698bc68cf300bc27781b709f219e4799881714d62c144248bc70e2e2f2c439961b00f91c5e5a5871706de2324436484994d62c1433c8f33102e21247c984f92c3e21dc4558bcb01961c5a455c4f92c3e1c4e389807890ef1c04389c005059d19e60db8bbf10ee033411b822f17b62f0409d813d0cf22f1c389851d17ad1c4e38b8bcb2c3e00bc5a584f70dfa1c4c1698bdd10de1e9444691370ee921de0db8bbf023a06045358b0510e714848fa47a1a25a3ee238bc1b7177e0184b0f802f0e2e0dbc1b68bc7179e2f2411a80950f4220b4b168dfd17ad1c5e0db8bbf2c3e04740178021004e2d2c07795e301e204545828bc3033208a40c08fb71e66024c0008817178201dc09d813d09f23cc233cc1b7177e00bc11b8229045e2f6c5e18bc10cf204ec38b486dac062f7238bc71709ed1e867f090bd05a91c7e4278fe104fe19a61f882ce836f00bc3d08bdd0cd22c8c0db87a117ba0dc45e58377178e018c09a8bc1179e0dd45e4842b04fe586c38f80932c3e04745e6830b160a21b40c88a9b036601f45e188111032118c4388885109622f4441838b08b60c5c0f3859b193d21b60db87a117ba0ddc5e3886d06ea2f2482783ed16960632436c1b70f422f741bb8bc700c604d45e08bcf06ea2f24215827f06e22f2cb0d871f01da024cb0f811d005e219c7f08fd3109a20b418b81e70b361ce44394669836e1e845ee8377178e0dd45e4827f06e22f2cb0d8bcf01da04d45e08139026e587c37e871317a619a443682d08f4306dc3d08bcb06da0dbc5e48bc710ee219c45586fd26b122ae43b8867036e1e845e5836f178e0db45e4827f150206dc076802f09ed21de09a8bc1036e1e845e58bcf06da2f24215836f178e09fc38f80ed2c3e04740178fd3109a0c5c0f387390e7a21ce332856717a91e864398bd30f422f1c0db80ed005e0b7427b48738f422f1c5358b0500be04d45e081b7179e0dcc5e4842b2c36036408e8b4b0b4634240fe887308c2118c5e19111179921ceb0d88732bcd20a6b0d870325a256da3d0c02f0f4216642d18bd72bba2f4a3d0d61b2c1e1c7c03181351782024cb0f882d036e03b40178b4b0f422f4c38195bf1f720fb46a647a189ee13bc37e84f910511c7e09a95b487e72f5437e9088836f06dc5e743ef8b22047401685b70b7216cc5e98bdb17aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4401d8509190a44b404b83f28e2b07c40db8bd32bea38345e3835b14d62c14b0d805f090a1c54416809717aa222c37e912d111b13e4794488b836e2f4c04b8bd50b5e430a38ac1b717a6222c277888b036e2f4c2d78bd5012e13cc37e8714911729ac58295f51c1a2f1c4248bd7102a21b45e881b717a613e428a83ee90db00ec28495d0909306dc5e9888b10da21245ea8097111a1c5638a8bce911b06dc5e9888b0dfa53ea38ac1f12bea38345e3835b14d62c14b0d805f027a2d2c7c78fb9000a0fb41f88fad0e2a2efa436cbcf0b522d2c11c822b17b62f0c874886d210d222e0db851d17a521260db878397a60dbe28e8f2883e357d47068bc706b6586c5358b0503e20dbc1798bce86df16440db8bd300da2d2cb0c8bdd06de2f6c2cb859d17ae2f5428d8fbb235e1e0c2f0436fac322f740db8bd316ce2f441b78bd70eeb146c1b9c70b24110dbe5358b05007603340db8bd32bea38345e385930a1257445ea881106de42220f8c13d169607c20dbc13d169606dc066837303e30624041818e836f222c0db8849179d06de7068bc703e22f5c4398a6b160a57d41ad82d310de2234445961b036e2f74402850517b213e409e8b4b2b862f0c4488bbf046e2f6c2d59087205e1e8c3f58774912306d40c4488b9c1a2f1c0f88bd710e657d41ad8a6b160a586c09e8b4b06e6063c0c483ed03223a22439c70310e50dce0f88bd706e621ce0db8bdc86e70dcc5358b052bea38345e38bbf03e22f5c1ad961b16962df427c863517b616ac788886d9efa1aba1b9cbbf2bea38345e3835b14d62c14b0d805f06e62f7438185a312c23e3c4558fb886e707c40db8bd683e3136cafa8e0d178e0d6c5358b052c362d2cade81f10a0616545ee88050dfa0dcc5e4809d06ea03bc0348bbf109a218c04b88d11ac22f52431c05f117a20b464288111fc2001485f807c86e70dcc5e748618cea07d21b9ce0d178e09fc04a859514d62c1428195f506b6586c02f813d1696218445e882d10223f8403e82cf03220fc41b9486194d62c1428195f51c1a2f1c1ad961b027a2d2c11a8bbf10920b3c7d38811260201f2424c235177e0fb4542438786660e1a417c3592b991ec644887748eef140cae8474d8b76142466090b908f657443ad8811114a15323a3d5ed17851c7e13d80392ba20a9438dc86310311c560c881868e2707cc5e0445d8b2a13ec85a41f197a62f1c0f88bc508ba2f74ade960e83e30d6c032962d0b2204f45a595c117ba16cc2dc8bd517b6025c38d81f1106222f47c988112baa0fb438995b883e308b411b8bc303e22efa22ec35b06f216cc5ea85b917b61c6c04b962d0b2220bc58280392b6232141168bc283bf58242da8bcb09ee12145e8803b091a2f5422e8bd90a1a16d4b16807921721e945ee837703bd117629090e885170a2c20082e287df0d6cb0d813d169620547f0807d10ee06448fa83ed030d0dbe1ad961b00be1bf489688bd0b321c2c5ee42f3977e08d47cf41df903622e440888a50b26430c5e891f9007642e423d8cb30a9a1e8c67d8bdc83771b6c37d41b78b761d642d695f31796586c5e681df17860dbc0898b0505ea2f1c18081b717b206941f782f300f906de0898b05178a00e41ad80d903be2f0cb0d87af0b5a04f45a58533036e1c5c5e9845d0e2a1bf403c879b10221ce443881bb239e2efc5e48faf0f62025c5ea47178e16430c475873709221bea38ac4e108bb09ec1ad961b027a2d2c1688fa7102240a40c8819906e706245df41b7827a06dc5ed80cb22422efa1b7d5f317962f340ef8bc32c361d642dd830b06022c145e2845d17b2069481482f39032220c17941bb83760622179d075179d077e33c8bd9022e586c3d785ad06de077c5e4881110e20dcc5e3837705e519e608b845d8f5e16b4b0941df94d62c142d6813d169619041f781df00f90fbe285850517a22f4c38590c286e704f47d3904f07da420c4368bbe86df045c2d68b4b013a0dd4a82906d00da2efc5e9836f0c5e2f621b7c533189d0bce5a5806b0e1a3194175879b17922f1439c91ce85ab121452c41f1827a2d2c3158189036a2f620f3c22d243d077e0c8818923e906de2d08bd30a3a56a2067c1191fdd032e5e18b050332033c5e780cb019a01ac0bdcc95178d033e0bd8b4b019e0dc4830417b827a00a400c802b013e2f542cd8bd30e16147495d40cf97862c145e581b70b222d2c077817b178e033c22e85912c19033e5e78463160a066406580cf29822f14386902d1dde57620dbc377178e05ee4638bce827b00bc33c8bd303be2f0409d813d02f616442d185a10b362f745ed8bd50cf6159c3a387d30fee21820bdc17b178e079c5ed867917a62d2c0db962d2c360fbc5eb8bcb01da21241b8836d0d522f745e4870305aa32d417941b7836e2efc4268bcf0cf22f4c0db8bbf02f62f1c030961f07e20dbc1b98bdd03e220b440a8fe10e2a138458987132b722f1238ad61f02f63ee45e3437386de05ec5e3867917a6587c3818fb90cf22f4c0bd8bc70e061d640f38bdb03be2f040178021004e2d2c04a809712c22f245ea85b10cf6159c0778d650e9a3f2a1b7c17b178e079c5ed81df178219e45e9802f169603b41b78095012e2f245ea83750cf6159c5ee86b10e9a1c0c7e5896086df05ec5e381b7177e0184b0f882d1fc20dbc5ee8375209e) (q (ReplayFast.packedGroup 6 0x2c025b5cb6b171140a62d696228d9709ec031833b007e024443386cb103e203440390712b120a82805c0ef0d461e3cafe5003814e0d0a7f7c78922a53f9e3f284069fb71d543a783750f3d31d604a8fe697c701649294be198ea2f845f14fb98836104c0b84fad87a244ca0d3c17d034d3e7e19382909f273654679819916e13d0e702842b1c1d3cc621f8f669d13093c7ba4e0d8d8e496a6fec1ff0d7d377e64a87fc9acb190c5084d61a67627f26a6c7590f4a49ac4004d2d8b2a173a4e9c041095e274c0554d0d8ed24eaa681d07f0ea92b166eb8de907e233a2553caa7156612945624cfb8a661762672c19903362c6a476c19911d932e60d090c698db067c6364cb58c92566a64ac47108de53f43fd4ba7975215b45d34c81a4ce34b263ec059206e135263ac0a117c2339419d8d0298cb44cc2774c4f803a00b40b74c2381b24c6a610c05921dd2f9608480c097bb106491b4bdb8ef64aba5ecc41f07c52f5e20f94ce97ab1f8c3fe4a91887e114c5484bd38b4e157a5e8c56b0d752cbe0908b2e979f03ac06b910e9623025c5884bcd81a603741394bcb86224f8a5e4d06908692f1e1df8c7d27012f1609781f4978701449084bc1825e08ec0fa4bbf82122ec602880bc96971a1c5a58ad4834f051c0d34b81a26613ca5abc6910bde3dba5a5cb010d02495c5774b2385820bce1798b13a3460fa2582c97b04e236c254dc75506a616cc95a4a85959e2b5499d8a4c950300c4194832f06ea1e62535c04101ea08048f381e094bb1084a4d4a599efa1a9a4c9c32106a5264615a900a9317059c8cc48d18ef61fea464c77900b922fe3bf90f6915752b41f4488b9a8e015c6a54415877e10540b183e690ef093c233487380ae01340e848638566446a426c3bf1a8e1044801846e909300bc00f816c900b286c2e38a0c8f43169c2bf85628f07027c2d8920c8e9b27bc0a38a348e8f346c65081951721175612185d48e3b0f1ca6d471585e211b2389c3a108dd1c065dd8bbd0fda2e7a1ffca430a122ec21fed2510e6d0fee37086db0e6d0fce0488359066e3e221f7d2f116ad0bce25e84cd0c4a5282176c3c502b6466a169c75908490b3e41c815484cb0c843aa41f18aae1d520efc2bf02d60fa20dbc23b1bbe533c097938a83671f3c3e3840682f7165c11c88bc827b262c4c8844b08a6264a065c3710f660eaa041c055185501f630f879f0b661d52005d3eb194500067ed8bcd00020d6c1838bca800306dc00095db000229ac06581b70236002c5ea80830f05002e03e8bbf14d6167c2ce800a81970004066807d177e06dc0788a6b160a046408a8bd71786032c0cc8bc7192a2f3a065c08317a629ac58285970b322f6c5ee871d03bd020e03e8bbf036e29ac2ca85a30b422f5c8f8800b97ba032c5ed400180fa2efc0db80f114d62c145e7823500022f2c08a8bc3033205ecafc8001836e03c45358b0500be01f45df8bcf046a00044168fe1108a22f442a88110366036c0058bd101062f1c1f88c951f7221dc13286fd00e21ddc8618bd2810729ac58295ff036601f45df8bcf046a29ac582805f036e03c400088bd1022002c5e8813d16963eb4af68bc3179a0b9c0f88bc4801729ac582803b059d00060d98bcf00fa2efc0db80d5027a025404b800100162f245ea8083178a0a0c6718bd1059e20447d3866929822f1a167c1b701e229ac582813d169621b403a91f10e8d020e04b8bd500fa2efc5e78235036e03c45358b05059e2f0c8f88e0d178e0fc458982f301063e9c5e888110a5a575cae342cf94d62c140498bc1012e2f54000807d177e08d40db80f1027a2d2c0cc8463228e40a40fe881103e6303c442842717b61a5c22d41b383663f6a0f8c1b701b607c2132c07d177e08d40db80f114d62c1402f813d16962f5c8f8811917862f2c82c846322a22f04aef8be483e3575c6408bd2836701f45df8bcf046a06dc0788a6b160a32541f6807d177e2f3c11a81b701e2036c5358b0523ea06645e191f1022a2f2c0418bd122ba2f4c28188630002002c88e8700810700ec4368509190a20440058fa7059d01f609e8b4b031e41dc1698bcb03e22f4c09e8b4b031e0624041819107da06dc07880db14d62c1402f82c706b60bb44398bd70236140c4488265036601f41f788111f4e578416786af00161f944168bcf16a608c438942ed85a62f2c1ad8a6b160a07c45e9813d1696063c0c48083036e03c463a880485a72f3c0db813d1696063c0c4819107da03c45358b0505a62f1c1b3911f2c510b4e09e8b4b2b96063a0f8c13d1696062452e813d1696063c0c4808303220fb40db80f101b629ac58281f117ae47c408c8bc303aa2f2c1fe83ff07f62f1c5e7942306b608ac37e8e8883e32f6409e8b4b031e062404183ed036e03c406d8a6b160a14340f88bcb022a2f0c0ea82ed07fe0fec5e38bcf28460d9c11586fd0f4107c653585bb027a2d2c0c481b706f252dc08d41b7836e2f4c1f981f10b6a477c5ed41f187e607c44268bbe83e321245eb81f1036e2f4c03695f51c1a2f1c1ad8a6b160a04f45a5818f03120fb40c8871510223e9c82782cf05a62f2400286fd013a422486180ef17aa2f441ba874d17b91c564248bd7036e2f4c5358b052bea586c436807d17a213e486643f390922f5c0f881b717a657d47068bc706b629ac582961b0e2a) (ReplayFast.packedGroup 6 0x390c8a182031ad632f409d83e49fd706447f58746a2870cdc07b8ca1007a346c08f80a9104220e40a981910e8e065cac185391d493e660628053247e02ea6d7cca11a3636bc06294cf07a60fac7cc8c3d00a648fc15980ba9f3308a40c9811f007a081407a81531f32450c41c882101520ccc9af846483f707ec11151438456047c0a98f99106a118c4208e6122860b9470b523f818a04246d78ca1020e2e440cf80370216398407894cf07a64d7468d914b1ad604840ff8227247d4d760848daf1942041c5c8819f006e042c73080f101ae08a4650811f07a60f948a48d6b03fe48fe7cc84631d0120de01b80fb033e01d2062c3eb06060f941e283eb03fa533c65083d31722017c01b88371a361d1c08f8153106a20ec40b807500f61af406280f300e6398461e920705ca02647218e17247e15da41bcf6d23920f941e28f6d194220dc0c8935c906f3db4a67923300d232846b58121012600dc02f83e5078a0fac14281fd07a6054c41a883701e603f461e8e6100a60b9490380331c2e390c91fc477247d20de65083d3006e07f46b58121106e054a0fdc68503f54d7e08f80f7007a054c41a88391082208405483371c862e0c70b91431d014d760cf8187047a36ba9acc09506b220b29a7c1190bc1325632589a2800f3ab46f68ea51d32001c70c4b89a05a2e22208d29108223252992c32108494c6e2098f6ca63318ac3168d22a603021c18652e398ca1c825abc64916ad4b1e80489caa5771f5c853526b828e09447ba52658b964eda929c6512a0147360ec91cca49b090c0fb52378bd207648fe860d0d6a3dd290fc0a124c93efe6558fbf10c929d651c8a74a42316b42f0520d8a7a3fba77bc6c51ded47c636c86faa1cb03e48f84ff7a1ca0d32260c4c10375318e0ec8ff6964f2c9c0ce8c62a40702641a64c5d961a0d32590c24f18ba2c828fcc02f003e05d28fac78d22a542c602d86f9216127064e389c093b70aa415a8032938f271c4ed8453138547c62b685931391479e8f395650292051c51451e7935625e40a78988a3bf40dc572474d8e9a26da8e6c43f2195271e222843f138d466e25185c30c9e184c36182050af145461d8924ca28f12a4a97514186ce0d8c7024d699ad227ba89bcb0d06190dde77782e306ee1092892c1ff297d27fe12b94be93ef27dc4ff5121888a3fd276fc7cb0fa2588276bc56d2471396e09d81f89697195c79488eb16960a3427983c90c82136c3938e5b1dae3b7c5244ed78cae3ca486a88eb09e613bc2da8b4b051a0f243e7801d0eae136c32087271cb61a1c2698ed72242293476fc7e11dbd448634893ba9daf2b4457986911dad396e3e787570d02195c5758ab715ce1a1ca138ac89697195c79488eb0f9e1d3c72d9121169518e62f786910fb218e25a5c5ef0c82136c34886390fb22d2a772c7d90fc2299a76fc5ef0d2218e272dd1210cae1a0455b86571e5213bc2da868121aa23ac89284f315de44dca9a868101da2bac3ec8ee50d0e2b242e187f31dbe1cf472d833106560f1c8bb93829dcb3b942e18687159144de79484ef0b6a1a0447590d522622bac57685cb0eba3b92898c7cf0e9d44b634b8aeea24b195c4758f290f9e1d3c89086971695448632b84ef0b6a13cc4759298960f060c5834e418c8a3902636c22718d919a61b386689967166465950a181d25062001c231000540ee2cd93248bab146c2ea50298ad657ea7f0c1192051032e08c80ca912308f44484f6b8842565279fc1ab1e7d3c9e20b916e99f303cc9714ccd87420d3a5e0c0352a592efe0d8913092ab16cc4aa4b9583fe2e525d4c7eb16512e9610d8bbe9573083c5e041fb848207ea462c02b2405228e08f90a090df16649c6477781ee47322eec01b19f117562d490908a271a5c55c44038212456a200c51321a50e1e33d85d4858f015c7b541c9805e062c2008403226500fe19b94d4801b018411a8830800f09ec0e48fa7102221bc45187030b461174747803f187e003427c84e7000e1ddc2988b92807f09ec0e48fa7102200fc3bb8b930d960c24731400d84f6072443788a30e0611747478fe110fe0da414982c7001a3a842c18ba51cc60c3408287a5070e53ba006c27b039221bc4518703001a3f8443f886706d2168c032847d207623145c98e63258604146668ba91f1e09346d8400d84f6072443788a30e06024404b800d12c230fc7508d290e4e1cac27c85dd1d4a11747478055090e160c2694ba99e6a06c46518d1d0086047c4034ba58e064b1c7d38811118a001c3bb8ba4918b1c0c963886f114623145d2c3091725218607b934e842f090c097821710c1290e33d8f2693ab0dd43a5917287ff0ffc52185050a0213f45d443ff87fe27542858507175d2756767850d17490ffe1ff8ed093374c6474b497792ee094412c89d492ef25dc4cd4bd18bd24c845e8866aa23f31d4218511d86fa1d8c3d4511189463d3a887c149190543de3d393b50d75436620b8ddea1af05f46a150bf886643649e950bd8d2e566285cc6a32249407e11f901ea16b114c8004c8b8b96322a845c2e105213e963f292cd078e3e92841c2df20a541de22290aaa0eb179ca7f506b899e32c2830c6c70e09413e0a4929ca08f05f45f343ff87fe3b6a81ec399228140de0a78206a05b40b457d876915fd40b63ae875f15f12e2657e8b030eb6))) (q (q (ReplayFast.packedGroup 6 0x1ea25b6c5b518c901ce886807301cd2ab65568aa8956715147c84aad956a2ab43958cd2955f1f1c4684aad955a2aa2208c0170fca1042556cb6d19ba2aac5588aad0a8a2acc55787e31f221d643fc868f1dd52ace9408ab299bb2db455d84ab252a2afa66acf3508e9334e55d84ab25122af2664c17d19912e9e3ac93bc96db1cdc599c7e30f121fea58ad3e90c152b162f392da93770c849ba826492b3030c93d8053037524f6a6c810b075524462108f2c920b16e435748f9956a512c55d48f18fa6238600b907e897f056410742d38f120172107c01728d5039600b82ab0aee1b9c7cc40e3870e1d3a039c6e71b9501b618782d280d7005c1cb877b11a211cc3db87c7265a4242034c379084611b2033c01702ce52ba012d4b90311008e5d38b14802f2564183895900e6009403682fd01c6005c4ac839908c20394035806900ce008c1f58f2d19d2375c5b683290332376c6c4820f1bd22b147c68d58804b009425f89050cb912fe039829300da019c00b83eb00d2035610e83ee80e740fc399895905fa038c1cc931f00d201ac2028ac5122101b648288e0804b1a2400bc905004a2564071841d002e0bf41f5401781c6256400b82fd1a8d00861b489ba802f2414010801702de1804071841d01aa25641cc80bb00da01a4033807311c223e44788911207e05f468b8b3917ce00d45e080a7102624f442f84bf1a2a257e23c84ae928f11e4694490592be251c2f3806700d2256418380e3120a099c0e58141283e2cca4afccd31666257c81f490599a62564183806b00d210144824cd3966619044ac82fd060e0fac7e081411ee2251a599c95905fa0c1c8f6814116663f044a395191ee12cce0348959060e01ac071840512220bf41cc903f158a1ccc98f4b2185820d524afc6570049256681f80e316422564211802492b301ac033830d0e661cb414989592372257a590c7330e5a25644af80e3083a01ac0338e7d061924ce93093b52779249e20f94cf038211c2482c911120a251c6f288f091a717247d142cd8d1219720bfc6650abd038e071868902fd0736180919882ff249c0e6865c81c724cc4af8927207e073401280e301aa09b4320817f00e601b4035806900ce104c48888e111a64ce40be8cd51666337416684e5060214cc6698cdf0d7e00e434c960492d302fc111493380e624ca497c2b32301249e039892712d224cc4974969924e1cb44af49338e5a24ca493c1cd02fe40fc4708735060e25a4493903311f1249e49381cd11c209640bf8301060e51944ac8b21290e24f4363925b284d521e06a80172a412c860e688e102fe249c07180d500d2008400b894f04da23c4590816d082624440be864b19c12c8603480670d0e53244a3814916415196399903ea067249c034806707022cdc695491d887e40cc77841cd82fe106c0e648cd8eb628ca0e6c073039a24ca13bc7592731073613b891d1222251c0bf842100d2019c32b81cd0282233213bc277123a509e3448946a83335349de494f81720d5248ec17f084224442f387e1120a0ebc396895f0e6646ec4ac4275852646620bfc27511c2247481f806900ce251c32b817f23d92476493894f120a09d4470891d00d2019ca13815f2832072aa13c927129e241413a88e1123a4ce4233491d80d601a42028911087e2474a678b410282057c0eb8d8511e150661248466a77705047b8494fa37a01a403381412776074432081cb04921afc07180d504e61a44342894ea7770f4c01248cda4922412206c40d1a3909d60c880e301aa09d4493806b00d2096466c817d11994e363e883e49cfb0a4c8dc4d239cfa348a9c5c6e10f123f2a9c0c7d308664bea9afd3db1bbd4d763409267a49e2b9a91fc5c31969481e4f08681249e2ada7bdc4231ef547b6033806903a1465e0b29197083e3ff2860c2eb2181450e3a7875506ea4bea880c75b07e21e9a864c56d1185369e04d8da69db31a4c5734ecf814e0002629cc531db215bc7674fc581263f127f5c4ab0af13f3e23c8fb580ca168c7e74f998fa617ee2fe85fb00653a065318aa3087e2a22640d26719022fb42b88d3e8d631fec3584e6188c63ed2721c41f08d936be01e820323d9365e36d91f51fb535ae2c6915a9a3709942d9917a9a170de4acf4cbd8db6365a650c64315c52dce5ca94e5106d27ee374831f0ea127ce1908350939b2e0c20349c78b66342a4e0c09d16e526ee0798b7c9163035c07585e0908f27044e389cc87e315ac39f41a7930227ec4f981a713750b966dc8a1684ff166445840c5847a063a001cca1018a533c1f8914b1ad601a47b683eb07ca48cc1e280031cc23f5490382e5187a390c70b803d040609fc031884708ee15da423c1210126202442791011d01000e74083e5078a0fac7b68ca1018a533c1f8914b1ad6048404983d306ba08c49378f99187a00f410180f70006390c5c192051c2e03a41ba8063030e3aa40c88153106a20e442588bd22c220840f085a31d3e02ac33294651d2d0fc61f883eb05663e623a3c7fb29fa1ff21f8c3eb0566328468d94cf07e2398490382e51c86385c3a388471d01102e3f2840a8e8f0bec3a343f1994230f401e8daf1a360314a6783d306f232f45c192051c2e03a474083f1228635ac10190c908de3faa864c11f21923ea28a1c0c522920f9265ecc3d194236bc06294cf07a6) (ReplayFast.packedGroup 6 0x36407685dea4231e7490855a38832567e0c28404ab3726bc755497584ae25d27b9d41d1ee5566691883508baf175c2e980eeab2b036c07582729eb73d6c099557b873a0d82ab2c5fb0cfd55865b28752aa933bd43e9540181ae50022fac5f50fa5231600f88c4aa2f05aca8b553da3b207d2a96c12f03f1546694885b9255d545e0ae8032aa0f105c7bc55058bde1a8494f54ff88fa3ed2a7ec08d02c2195c49a47958f2a1e4c07754f5a3625582a79c417257d05ee1ae817aa9431f94a508fa4a9cb179c6f1441585721052a6dc2b929ab10dca6794c1825e05baa5cc4990b8e4a1aa5bc3c1083a46caa57c24f24f951ae55f926d1415509e0358ac314e642d452453c79c922ad2548c681156929d61248cf094d315743a74a4b883a49ba520c75d1f211e363c5878d01dd28e651c8a4114722a4453449479d963ad47118df5128e3af251cca75087e28e4525507fa0fe454a9d0d227065d481e1e3953aa08f46c45a0434584ae4a720d3c6a90ff901ae1a2806b034e481c3438aa92742282c34489e1014e038c7ae81d7208e28949b98fdf134542e63f2929121724aba823d207034e411c03540e38ef6234480887cb0f8e038c21b53a1868a069c035920715761a041d0868919e24e84aac8abf1a9e0a4c1aa810920ae09ba9d0ccf10ef6404478f9176a1734f1c8e050478d12465ca134dad814e411a1cbc7e52522106485c86a5072e36b27b0c10908e51dde2a285ef03b219c20d3c77715760d1403581a7144a3d8450592cb14921f9495788d10eb22afc9d0942c9ec31a043438ab7155247b4786c69120c62afa0d3c777034e3d844d1477795760d140358f0d0eed49767f48a728eef28943448a8f14e6278412b87a328d648847f48f630fca110439588d1255e1ff455e8abf0eb21a3c3638f910e821b04215877722d53c360d389a300d61a240b2929328d5069e0d38a8f049e06440358c951d2a52da1a2c06b24ba3c348cb8abb295e292451283af07aa415c1a254b78d022adaa57c937295b1f9420c8dde9e1b2aec92e81a71e1a268c512814724960f6c5248f2706893c3692e841d24ba24dc78654a7aa4a1fea92eca8f1582069c03582570d0e2aa42e393bd24ba1b027b0cf6100d5069e0d389e0a40f069c035920714e552860729310a8d72a3c4f093491ec54f661c6839b01dd4d265398a8f087e2922136c0db01d609b274fc0170ff53a2e0f4839e9b9f09a41308f1d002e07b421c4c3b873211ca61bcdc52a0e373a58bce9f162e15b42b58c36962f3a2c2b88c3a8047008c9a4856b0ae22c5a74fcc3d1d3e15bc74652e38ffa4f643fd52cf8d221b0259bc69124c1277e59b8da885b30b64967425f83aa074412f818e868b0d1451249c182d24c6a439c7cd0fa24b8a1a2c29b1415069e344806b956a27044398fdf13be2704439806b2ab240c2035c9df138221cca3593db074e11cc79b826f0212045c06c94a71e3a01ac4ef89c110e60e9c239824924a24f6c68a83450cb24fa4a358301298e069c7ae8c1d070e0cac00e803109aa163ca5054a793be2704439946b074e11cc13780d9021209249ed8d1524a20d1480893d116be0e9c32c93e90602531c0d3832b003a00b401881f509aa1a0ca50c8f91e950d1632c946b068a509aa43cc4f07d151ae1d393b98d0a4f6c23993b904c2460ca3292550ffe1f1c2d58dc32af521ce9f489df13824f6c78689c1084621caa32c7fd282e1fea493c927068921ce439868b134641d44f0500b88464d7a439c65915590d169ed83c108222ed45a0841f17b247242378471299e0d14439828306da098c1358159157200cc195855d2015509e20e942708de11c4ad183a504dd41761d2905c9e1b3c346ef542796822ed41e0841d08de11c48d98393036d27064e08ab4a83f042c0604ce9814e30424e0cce9151d005e00b89c09b4f005c6d34f99802e3e622fdc0170bf54d7e00b935e858f005c1634747802e1d1a4edc01713b52c1e00b8b06a017005c8054ddf802e377a85fc017217d340e00b8d029647005c59148ab802e22aa3c1c0170f0524e600b893885e7005c1794bc7802e2f1a45fc017117d3eee00b8fba8107005c0414ce3802e338a067c017019d1b7600b86dca0bb005c82e4dad802e36b29f6c01727d90e7e00b839e9d37005c74d5183802e460a9e9c01729f93f8e00b8fe29857005c61553b5802e52b299cc017294d174600b85d08aef005c2bb532d802e4f4a826c0172099231600b88c4a41f005c907504b802e412a8afc01722bd417e00b905e872f005c1cb40ef802e03ba019c01700653bd600b8ef480e71dec1908072a3db1dec8bd83210f9e1f1c886843b070e1fe2674cce90d061a2c9f491eca63f0bf43db407380e61fe296dc75b19a549ee1e084212365496e470917aa3db27848568ab6a303095ca214aad8bb2133c5608aa911f22ab286cd1f714152abe3bd8aaf265941fe7948720a067190c35d49df93be1a0c819503f84ae278268ac7e51a2940ce55a8ce9957651345544aad8b8e3b524efcaad19d2277a6f4c7cb11a1376e1d0877b0f6e15f4557874e9557548c3fd4a718dc253d24efcaab14e217bc348929f13bd3626187875093bf1a2c4ef4d599fde1e2479494f49a2b005c86c4ce9955a29cc55b868b13c2076466fc69123f921363f2884c99bb02e41a94cd3aa92)) (q (ReplayFast.packedGroup 6 0xefc3f384069da701ac8a68ac29d43284494b8a149c830fac0b18f2d2c262c841a780bd01b2588267ec70f22663cac63245138d22144a000c037006a000266ac4f507fd1046208890497232b9c3508af6971b1a845814ab1a402023c0b583ea93370c2466a83ea918b266c46293071721104632484108e7b1cf45c8850117191cf628293628823104420e91970cc2569437e91970e7a3a645588b9325860c0c17b8309187e37b470c8e63149709ec36595748e7b465c5258f290e161c3c7508ead0e7a391404e8e41041e1f4c1e093a09563140c5588ea4882310742084beb8bb20ffa558c6870bb110468cb8661082211bc5f58ab11a5d2fae8cb873717d635447c09275074a05ac34395cd011e33f2720c7cf0dc61b9466cd51707c924164828cd89c3f05f4528450f936626a427085c50946143a53cd0cf1d1d283e53c8311141d336620e8cd89b6b278455a925f134533669f28b8b19b211c432d93e51e6e3b4c697c5cb1d49347e4dc825113e133664db89ef24be2b8a5c5c9e1156a41d44d14411936e25ac2088cef28da298a493c3111421241620f93e90cb2249c5c58cd91a3e2b0c3ae86971d5a3aaca7b89049a3f336432c93e90b963a949088ead0eba1c9c572929715ed33665608b031c822b8a5c5c65927d2107c3f18ab11d4a107c5c585cb126e377a558d5f115612e2e20f896b1bbd2d962e18ad2924f107c32c93e90e6e56944938e1f16ca3a945c585cb14e62ad455e8d2f14912d9620f85d91562584c07685a70b5a2d947508ead0e7a39125c5cafb14c62b8c6978a8895634d3c7698474918b4c2427d8b8a911728cc170caa105c22ac230bc3e307ca015c78942e1a34626d432591a31116185c66c841d12ce5694b118d4b077e1f9c462951705c2101a66cd1a32c49222e8d18617083a222a5e3c3710f35222e4da89670822297c0be8cef0c96347230bc41d234627b44da89670c2e222c1288bc708222c045c4861f0d2e36d480f8eae978f26d452f8cef02fa2f1c5c4861f1a412f1e4f695e7150e493c3408aea9117468cb1646178c82259c66c8d4b1116347c30b815d178d347e6a581411a3d33668d189ed136a297c677817d2c562c04128869719b158b64da89ed24be2b82b15c9670fc6377a8d1d197234658a63218ae0ab4b2e24ad251a38e662bcc20f91a302820fac14991b90e5a2be28d1d1971a3f3dc45704ab19542347c8cb91a3232e19243218ab0a34758a457085e70c16183424c8141234558a65798ae11c17382c55f56279d1e38ac18194fb219f2e4c27f8e989a3f433c68f562593da26d483a8ae0ac4726d452f8cef28d9347e55f8aff0b9627b484289b499b3336480f8d1eac3f3cdc76942c1a5be0b04a5bd4b707d5587625491258c161efc3784edfa242449480443919dbe02f41c85547aa8e4e628d1c2bb23464652b09d3f124ee0b0496f83e302c6584a952c1d50c4e074411e92a4ac37130c37d87cd0c4d234e24f88d2a7e30b041f4961b0f9e4fc2b0dc2c124ee0fa445587cf1bb12c4e91793210282126458955e5a2925792aa8c3c32c2931c6638904b2aa203ba8cac4212329244615d8910ac331f3c1e283c30df612ec2658032ac2b1f2c55544c78bde397225cc2c124ee4b7c1f184b9098e4ed2b09c4bb2769584618795369333093c4cc560f897a4ed276fc0d907463b7c1a7560d923a46e27adcf5b02dd569630f8eac93af0e744eb50419dde0c324b4c18d239241f406b823d12d1275e1a783551dde41024ccc25913ad25ce4b98257133112fe1e084be9b5f03e46d7403f81e600fa81cc1c1043a18840b84129825240e254dca9b0ea134d601a8d349623019458843f381ee0fca38bc5b70e2d540e09295a484ff0d7c13f5035846240d29f6c0e92a05228e01b88a2965f068c5974b3182022cc25bec36916f9323e04b8c8e964749dc59149d1a7b64fb24b9c9d104b225caa84c5c51de552de02c90fc99df41f4a84818a949752dc52548738f9221ca525c399149610740b58ceea4e30d541a98d0f871a0cc2677c2b3069e0a246774cfd8bb238aa677d1b305660c34961808f24e2036476f43499a4a33bc6878cfd168a0d7413d83491921582e245960980b2135a1a4c34905a155263f19548ac0f1f4c245861d2a1921860488860aa9324e4aa4560385be101aaffc1651ed957e62f0858eabe70ae402c83ea8aef545c2bb83eaa9b7536c79645f988424ed4af9420f883a1f442fc85f7041d57dea5b80a2abeb1d745a755f39d3600b410744bf884212fca6755f18b5616b494c52178572485a16cc2d91de957be3479062abdb03a435442d9863a0b62099c7e9026557ae12287fcaacb3bbc1a74b738cce2dcaa90c2bf015e0d52500c1ef2ac90aa600e82a92a41267e4cf8a00abcf11c423795592091576e21095daabcb05dc1f244c5898a12dc9da55e1abbe0ae415595dcabbf0f8c1f581672769577603393b507c9576e04681650cae07540e8823d04e557661e08f2d2baf45cc21a54878786521aae3c0a72b8d57560eb9372a7730e849dc5599ab320d3aae9c4bd0065297615d8a5cab9b12f41e19516ab97043491855c782920002ae2c171000151de0749476a79303a49e455c3884a439cae0c78f0abd56fe099816e8f0f1e1c95755b98d0a452aadbc2bb223556d61e391c6ab630af41568032ab53) (ReplayFast.packedGroup 6 0x1e9f5865d07260e6439682e3074a1f3c3e888690c3e1d1c24b8529000d1d1e243868b0e8d21a61948e748e8f1f3c3e8853b092e2f3c7dd470194362bfc5448a6324da2c0a010c41d1e5a0f8c1e1839307320ca406a87cb1a8e49d439987cf07d64df4715874712fe01f401090890a2e14742c78b1717122b445068acb279a2b4a010c0d5083a0f8c3e58e2b04923cb41f58d4724ea1d1c1c98f37241e25fc78587d10f9e0e641e183291f4201f44c182e3078a00849f58577098a1a043438497282214ea010c399083a0fac9be8f2d07c60f0c1c9832901aa351c27c8461081a1c04010898e8e032ef4380886914ca29824c1c41d01aa0f8c6a3927507860f143e787d107d6190432e86230a4215dc34084970a7a45347768aee92ff1cb406a497d92fa25fc4c18fd9130d39e650e8a131caa284273ac7cf00f938ae20e847099cb1a4489642bfa402023c02583ea855f577c15782bf2bb9330604c809f01a60384afc4c6393d22b9c53f8c6314ad32be91e8a5e98b33ab452f4c5598aa3162656c15b02ce0f7c36e87d297333b0c2848eb485bb2e6416e84ff0a123aea5ccceb31732140c758441f998232bc656420fab064d3a06ac41f083a035410783eb05f611d41339582883f107406a820f02be059c79a8f79011d0356107841f1f2a03525a2cd4323d62d124d0c5d9213d0356107868b01a923b67508a1881ab083c7fc841d134e38acaf98ed30bb23f5434486f91e9a13446a383eb031612140a080d511da3dc44d048ed83fa11845b78711176e350c01c88ed043a374206ace2b041e1a247fc8d471e9a062c06a83ea970f2e1c73c85031ce92fc65f88ce51821427e4d18a491fe2435a715ce2b083a0aec96e4ff982be24d2715c20f0d163b4c10785d90d12107c9f58ff9083a38aa7fcc20f0bb21a1403585130d4e3b8c7f8cac10b8e2aa27eac6890d16133a769ced3041e1a243458731099d3b4e107841f0d12196c769441f84ce107a769c7311da6083c344934d27ca10748c3872b043a3db4a679627284d3b4e107841d07d608748c3420f883a083a5cec17d17c12e6e3e885f72a2e0fa216ecb9b09f62e72107c2dd232e083c55883a5021e11d2107d55b041d2f9eaf9809f090e222a4cdd2cd07f746c4202420f85ba266c107862507d50b863538711135e3b8a107c2dd05c2266c1fd95f305660aec1558be724ea222c10784871da6533c1f287cb22853b4e4cd862505b93156286850318a91cf639e936693370b8416e899b1a8e3cb40dd94270e6e345c34385d92645266e16e919705760ae415582fd17ce1cdc93a888b005e266c208868707c217644d38cfd08ea0ffc1248ed29e273ca490491889d5b2c044f68a8718c62baa700d4e116e134867f88a1c992b3f547fc4be78e6e0bac78942e185ba0b841f5862505c23cb46a383e3192a34843e782dd0df6509c343919717ce269c7154d2185ba345e31083ea992b0b7417083eb0c4a325266cca131406493c4de4c9585c2266c16e9197134e0f8c34385d90f9e1bec7968d471c010b86aad82e097cf1ed4a0e909f08e90b865f382bb05ba465c4cd89a705d63c4c67782e100d6268c56192f12299269e3248c9493370b748cb866091174ed466c47118b86172c4d34411a71a189a170c46108220b8216ec2dd083a266c18182dc8e1b027c2aa85f885bb556c16e841d11161c3438894b703761cda5f3c2bb0e6d0676353946c8043390c756819d1a2e2f9c0108d209d5b30fc74c80211d59390e70c819d19e51c4615d87370e1b390c16e841d111648441f18f2d07d60c343e590fd0e221c340288e0714e1484616e93eb11161c9c20e82b905560accaf392111715579e37084d5090e1d5401791f5065205bca675211a4220b7432f888b26470ffc794870b22a5484616e8e43083a587c23a4e43883a0b7444583a707320bf46a39487296e0f8c79683eb03761f3ca6b90fd003e390c9088736990b581464280f3187948461c983a5074e197ca138bd907fd390e79488eb0ead2f664588fe11f76454a16ec41d24a2485c9088d4724ea2f649da83c3083a222c991830d1c8609ac13182dd06ee1cda991c88b242e48445ec87cf078a0f0c20e8f2d0732535cadf95751a8e49d49da94270e6e196499183ff1e521c2c3ab55bf837630ac873557598561d52908d55b24210b763c682dd22a6156407753238bb23f843cc521185560aec90b841d11160bac17e87370cb24fa4aba8475049209ac1318e3907c23024908932324ea17e43c68799099e0ffc7695575883a0bf415d8737242e222c2ec88b108ea43e413585f90f1a1e62a40c5cb15a65204571550b8aba1a32a7bd3f108062c829b3ce9926ce2e4a38dc71b1921538670985031c2d01f603e8750a8db144c755536386ea0ca273dc7510ea6027c47048c79cf638f46e98d49118e2eea9a7cf3507d5380671594269bff0164adf4b6f96de38042818dfea60f016426a488b883a222a20fc41f08e115f62be94e0911749444454e399eda4c1a71acdd7183e0ce47024b7996f238d42818e38a613482424b490595c2128c568488b88c20f4c482888aa60f542c0e8523d93da2a1c91e8aeaa4230f840ac8cfca34700bc00f816e98cb43f41f54b7f8e1e3192434cb7f16f22d145cf870110d1433e06c80e904dd3e6625d92dc9f032da41e08f989e27)))) (q (q (ReplayFast.packedGroup 6 0xf9220ec84d0566001c1e082e9078a062c1f082710a72339c592841c980f2c346c64bd984ae2672426c2e91a2e0fac426800704e23cb429b86810d4e339c6dd484d800e09c47968681162e2132356c6810d592ac634b8afc92fb0f04a6a4921a98210da48bc17d14c524365478a4908962b0a473cae1245229ea46ecce717123a1a46ccbd913c5235e7618b9f0a063af246ac75523ea0ca220ec9b7133a47dc4c242e9800e09c417480d316d20afc20e959d0d5b48cc07080dd04e21ab446a8b6b1a66243448b892091ab235c47388d91fb2237220ed2330132026c592813d180e2352174c00705d246cc1e0841d12fa196c20ec2e923660acc61a923d078649bc00382712a2e1a0434385d924a50ba6174841d0782536a20ec2e9083a001c4bed3eb1d06523c582441d8cb60ba6003841d04e20ba41e094cf086e57640a08df703ae0364558866107de25e46c2899c85d3001c20e82710cc225f41f583e505720eb41e2868721fa030c0c589a705d125f63308007083a09c40ae816b12fa203c05d8f8501b2061c19683ef027a26144bc8995133a26d418882571b3d25f60ae8661083a001c138897d2a261a1c889941d030e0fba4bec15d000e198420e827112fa444c0c58d4692fb198420e83e312fa1f443e582bf02224e843408ffca22726544c783b721f925f60ae8141000e09c41f183ad0d0e43f44be83ef222636ea87ec13d130a265491489b497b329dc5648e8915252c5e83e83ee932f1f3cae686fa92fb265ca478b16883b001c20e91b3056649bc1e08c35247a485c87e94b70582007c028835306aa0c6c1cd865b20fa509c13883ef027a2f6427988c527ca25f434185d897b32f649f58b9997322e7a91ec2b30e56275a90bc41d23660f0434082b3186a001c1e28271242d30d615f92c302220d5251cca391d05222e18183fe89e313c495c91af01da558220ec41d0576222c003922f27d6198c138830307de0bf4175898c85d30f943e587d1299e2c9415f82fb05d20364a4b840d25f630d44fc522f8bba062a445c41d060648f420e82b90556222c3738ef5245e0f043e9872b0fd148be20e82ab0572222c0178007245d485e0c59216a4eb52c43a7523d883a0aac15c888b005e001c91e83c124ea0afc978c0d725771a048cb52758d0249d24c6d497081a263293ac02f04e2465c4589253805e062c4d3866107de268c34382e0a47b001c181802f245f062c1388681242f269c33083ef027a25f2908c0e901ae0eaa8cbc1f5086d37dea668436883b001c13883eb07c63cb43e887cb0f9e107487e94b7009606ec8a194270cc64fac83e8f2907de04f475a8b9f09fe3af24bec6a7135e3b22434c3ab2add10761f183eb02623cb41e1868102d6001c20e80d901ae036c19481870d5a21a40619197135e25f409e8c4b1c9e0ce46fb519782d6030c7968329000e1a04138866107de578c7fec9a7183a336220ec0071e5a1a0420e884d827a1a9c4d78e84883b2ac41f5800704e241f431083ee800f001c426841c9a9f353c8dc8af89ff326d44d68995136226a46af898497bf029c0ec8bde9ef71a3c35f4f41935626c4a2689a8883b49d4003841d1bbe1f2c7fe8f409cf31e3c2ac874e89ef13dc29d4d5194363fe44db4add9dda2b9a4bfc6bf23721a4457448698f9e3a849da4007aab6001a2e8cca115c62bd48e58ad2800f39e443495f7000e49ec20e80d516d212fc79694cf28ee00bc1e0843703ea1744488919712fe3cb41498acd97122b7456693bd15952b7657f8d4f15e917462a995770ba121a6003886910c6446c7bd86831cf225fc06a91970526354439a8b8915ba2ef27bdc0d50e6a33943538e79083a25fc30f8eaf97123aba434cf7b073221a27bdc97f2ab639e443483791ef52b763d38acd100a29fc5788bcb15e52b366a786f7159a46e42558adca30f353c4c34ead8d4e187c7564f7b8e022e243d44e79883a3dec79694cf1cf203547bd8b69000e12fc3738031242e461ca9c8f80a30f03548c3841d1ef6001c93d91eb811a06da2e8c4b50ba106de1e08435086e0c948e481b703a5461e20e8f7b299e001c0e084751ef6107417e8f2ca25b190c4a54f7b9ef6446c20e8e791ed901f63738ea10eaa01f424684872b5214ea7bdc41d1ffa0354003808d083a3dec86bc3990e5a55941864f7b9e821f2c3e88007242e49d42fc86e7083a3dec434839308e2098c07785592285413e194807c9ff32b4c571904f13dd3eee54f8a609f433e449c2873e9ef32bbc56a8af728422b9268fc6a71a3d3b4e181853a9d631b9c73d8f2b0f3d3ab66728b891dcd3a862aa87549cf339e417584049cf3302417e846c8eaf1b9c3ab4e2b95aa2b2472a8ac6992b46e44d845d18ba232542c74d4786060fba68fcce51d55001e003886898c72c5c50e4bcf95f62bb495d8b02977b2b4c57a8afb1c1a2b8a58bc9f11a3e4a7456a4a6589562b8a003c2fd000d2986574922f15bd261e6318af6930727bc5718aed24a626da434c41d08dd1d1e9f5865d017e307473c4007883a11bc1848006804327bc544924f15d9001e06a8735083a11bc06a841d07c61f2c6a3927507260e9401086892bbe33bc32e93eb000e13a46ef80ef04c20fbc34286a72b35001e06a80210d1210741f187cb1a8e49d479683c32bbe377c00342e3936a26c44d4921b1355) (q (ReplayFast.packedGroup 6 0x348c68c866709c22b5a527ca4f0d42294a610c1f90566584c38b91b307861f2c3e88d0f1c81211e423918897cf07648b54bcda6323a124fbcba11d7e140c762499f93ee4a244cf4b6ba6121d3a58bcae30eba2b92553cc491d863b0476b8b9e89d312342748fda8e2f563c1a744ed80fa0ba41598fc10e2e1a0c2768735130e001c67344ed85d207e403e871717ee17e48d983c30f9e1f441598333000e06441e98aa709f2023425a8b6b09da339c3968b891bf23ae45d18047162d2dae25a87cf0fa21c3424b84e909d63f6a553c07d0e2e001c174868305663f0467389878cb24fa43538ce51d9113b630f9523069e0d4c1c6858521f613b424b471785d201f41598fc123660f0c9378333000e07e40c883d30e2e0e44673898709f202345538b890c3e37e45d18039162f01ec409880d0542324413e8e271dde3942553c2e9000e01f493782b31f821c5c8d983c303f20e44673872d130f133ca1385d9130e283e6238d3315b5261e75994810b9607046b48db68e2f01f41598717073a28ec1aa872b11cf2c34820471785d207e403e8bf70bf20acc7e091b30f9e1f44346855d0e9e1c5c39688479fb603ac2dc95e50cfd1c5e8d987cf0d1a15743a787d10566133c38b84968c1f47ec3bc45fb94fe2bd454c8af7290a2bc2217c7df14990a2e3e887cb17cd07e615c921483a71f1c93a407d800e074c155807d03f20cbc67386830bf507e603e82e9085e074c15c82ab0e1a0a2c3e786e70dc20f9474d8159013a037c39a8eb080fb211c0e982bb000e01f467381f919ce400430748d597122bf454e8fe514b51de6570915715a1183e56a944d15c917ee67286a71c9e4c34a5941f994fe295c57983b7162d01f60e992e5108e0ba4217808d05760ae41558293000e339c0fc88d50e6a023403e872d130e1bdc8dc8b1c83f307e474d8913123e42d44b841f9832200bc2fd81f919ca1a9c3bc8d731742312c0e081af01e600d46df8d27040243b484e92e913e101f6373855d0c1e01f43a78375209d17ee373802b0aba17ec30787e92285235674d8bcd29d9183e370855d11a910be0e982bb0526001c423942719ce10bc3078683195e261c6c78ae514a22b647ec8a7a8c1f074c155842f065e001c67388470576509c2678b6b27d23ad43078e4c90d3311c380d1b923f62be2217c42f03a60ae415582e90e021c3493a86e71d361a0c489891f12e23f644a94701908e10bc0e982b905760aac14982e90e021b143738e9b0de6256a380c2b9055649d4acb950b0bf10b7618182dc885f001c0e982bb284e211c155829319ce10bc380832f10d21a0c8c38cae90d3133c2ec85cb1d66392c307c905188e34cc507442f800e339c0e982bb284e211c174842f099e17645b594811d863acc6238d92885f0ae415d82ab0e1a0a2c3e787c70dce0f946108cc11d350a2e3aa93630e9d074e307873505d20fac1f18163085e183c0e9800710d2339c473870083a702349be8fb101761cb418681d301b20a2a473c3e307860cbc3968b890c3e37e47288c4d29660ce41724869800e339c17483e30f9e1f2c3e883eb02c621a45f380c30d4e33949868c4b143a2b5405389f08c1f10bc1f183c30f9e1f2c1d687d105d20fac0b18141000e211c5538731284e339c68b832f11ce310c3418caf162e193c3074c43899e030c6998def18863ad464e8e469a67128c2548aca9a2f001c673942702c6056493a886917ce30ac4c38c4727d23ad2623c4a509522b1a553c42f07c60f0c3e787cb075a1f4417483eb02c60564423800719ce2a9c4be8701065e329c62386830e4e3e646578b890c3e3a6c72888fb0622247a653ca49158651ac5394aa7800e339ca138aa70e020cbc4738c470d0632bc94b8986988f176406185cb1be63b0c6238e4b193b0ce4a554aa7800e509c673886917ce133c2ec80c3130e52046f98ec3188e3acca55833b0f5a2a9a217c3e305d20fac0b18141108e19040e0842e98cb49b4579442f8f9e1f2c1d687d1000e339c2178869193910be0038ce7018610bc6328be7193b3dc44734c6599ca1a9c625930d1b7e08044f84be7a286027c2ae85f896d7211c32c4b1794fe48a450a48e791ce2842217c42f1396361453749918b963fc24bec1bb1856450a434c70d2285211e00382e902ca3f041f28ce70d0e1a049728e5b0ef333943538d73194e312c10189f12156279a208c3e50f9e1f2c3e8841117ce450a20ecae520ea27c2174c86905720aec159841d05d2001c396830312fa0a4c42387790de61b1c4d94779827a1de2423c27113220f9459283c5299a061c06b80bb193a09c45048846932309c41f0861716d521a620e8c6507d60144174948710d2264404280070e5a34cc68b83eb04e22c5a699c41d0cb929866dc8a608ef309c43bc4869810a3cb400382710e5a1cd443490b30cba0fbc09e93eb1d05345e4d9898f133a26e499d89b696d7339c5b5486981d2035c434484d8f9a565c77a441d85d21cd420e477992e636aa356c8e10ef2524220ec84d0606107442682b905660aac17480071a2e0f940ae86ad16d2545c77a8687096e1a048cb80e901ae03acaec85df11c23b4c3e984eb0fd11ab60ae82710d5a545c25b86812a5a062c35383ef027a26bc75b8d731b7e2e84693897b01f600ec7b4909c9a2f0f041f086ad098a104220ec41d0c42) (ReplayFast.packedGroup 6 0x22e470808b013a39ea040c37712fa020418642e985d229da2a9d1331e56508a26bd4d7061912e64d9875f13711246523899d173a281a206ca0f1d1d06de7b88ae280ff0fbc4c6407d80fe01f40db94ce854f2a545728fe514a106de1e0940e80ff01f4003807f036e578404e8019004e1a243458bf71cf6103400c809d0e6a1cb43998b8919ce135c153895a881b01f40db95e10d121a143458bf7013a0064013807f1cf6254c4a0894b26a6329a174ca93149a28349a58ad0854f3ae47288b1d1f0652ca0dbc07d0d1601f40db82af00fe1cd41538731284e1cac344840d188e4a2494a8af8854f007c01780310f320afc73d8559054d0abe3958748854f0ca4a6b80d90bb61eda151cae1124e29ea0dbc07d0d1601f40db84850d12124425c807f000e0a8c15385210a3a1d3c6738b891d723b1c76584ed0c124fac0af8ca8854f01f403f81b709721a2415182a709221d3a151c485000e13ac39385d927d21964a138ce729023b0a0dbc007036e01fc151872d11b90a8e0db807f00fa0a8c153c00719ce1cdc5c4868914ba198c17442a38dc61c9c15740058546001415342e9a7d63b2a0dbc07f0dce06dc3a742af9faa0aba0dbc07d090e1c6403f85530e6e13e400386890ab2157429e8477036e0acc93782e91dde08841aa922319ce2ef471585c71d7638846f98d291d8d06de03e84870e3201fc2a987370aba001c2db81b72936023417e82eb19ce1a9c6728ebf1c4a39a47668ba12b7a3b120dbc07d00fe154c2db84870e321cdc27c8689000e06dc769853b05ee4fac67389468b6f1b9c01895a9209d154e24386e70e5a0abe2ec86890e4e509c15790c10e42526c17b866307fd0abe3e583e30cb20aba03fc07d0d1601f403f84b90aa65784014809d24662ffc3428bf70b6e259c4a9894111f6247c68389128b6f027406f85b721f654d4b00455380fa1a242a980070e6a339c3a3474985663dac107455380fa01fc34480070aa6187c67384eb0e8f1a144c34719857606ea2a9c07f092201f425c85b70e163f6a25cc09f091a5782206ca7f15ee295c6328a1485bb184c945860a859b2a04750407f80fe1a2c03e425f81b2036c3cf408b8c3e23843a480df1d6101fe003807d00fe022c673873529362974a138fd505b9022e03e807f0116097a157c5d91faa0b3212fd1b529360f140af830304bd04f637b85fa811701f403f91b50f9e1f44045813d0e5a14b430f84972b2e578209ec07d00fe526c52e8fd5097101fe03f91b305660f0c09e8a3b29be083e39a89d6827b01fc8d987cf0fa20acc0db808b00fa04f461a85310612125c63982ae827b001c34493eb24de41f4199820f081a13e4294821d04420fbc09e8aa6881b176438c8a38841f4b7c206855280ff01f40db820f00fd0afe3739274841f1a2439a87af0e624fac267942707fe0b3415f83eb07c6036406b815b0fa21f2c97d8187041d01fe045807d00fe1cb430f8747010a14c418183e30fa21f3c1e184972b2e57723a3c07f0e6606dc396840d0932001c03e868927d6267c741440d8a7616b4206407f800e01f40db868901164fac2ec8a390e8e0c0c15f83eb07c6034c06c807f0f3a056c3e887cf078657841949575092d1d1e003871999ce235a25ad09512a5022e03e808b2936057c52e809f2bc2121c2d98719059a12d42ed9091010e075238cc07d0116297404f95e10d12001c32086590e5a1cd43ac861f0aba339c7e48f7885bb1ebc16e44b98bb2509c18188c48117022c03e809f2bc200c417c8a3b097249ba2a9cbeb284d12e6159895505d308841a942cd9da6222ca13408b80fa027caf08031059a16cc0db82e9011612d63d7840dab521cb43cf408b80fa027caf0801f090e1a2429e8ed30a76022c184872d0e6a187c2ae874685d301f404f95e1003e06dc4b48031059a121c344800727ca28e4107c20f0f5e1762166c74b065d083e00383ff2586083c18482f70606525c2068c1d13f106de166807d80fa2da417484bf097249ec0db87992bb203a452941b789721a0c174807d24f62da425f81b703f20f0401791330e3216dc247919701d25764356879e836f154c25c807d16d20ba425f80311e5a49ec1e081f914a603a4a9d8a01096a06dcaec4a53805e0f043419196896b01f4174855309722da425f8f5f24f603a4aec86e714a61f2424b84b50cb1294e03e8b6905d212fc93d800701d2576437385531ebe07e401883c12a762804a67864102821f4c2f2860d108f211c4fbcad90d262b922a9c4b900fa2da417484bf005e49ec1e081f90e1a154caec80e9232d12e625c873500fa2da417484bf078212e439589111ebe001ca678f2d05260c0c4fb87e9226527de0a08a53099e19644fb83fe94a72ad4527956923722af2527cabb2896184a4fbcf73283a2cf225cc4b905d201f44888f5f03f23cb41498b69097e00bc1e089f70fd2039456649f79ebe1a32423ca9515ca4ba452844ed95c6171c56344b98e5a01f45b482e9097e24440fc802f00623cb47af83c1099e176432c93e9155a0c0c67e83fe836f0c0c0db407d85d207e403e91b3056649bc3e887cf1f82050427687310e4e12e493b92df2c261c5c2fc8499090e12147778c2123123f6c42385ad01b603ac2dc952d17620d5487a8309000e339c5e6800719ce27dc3098ab493ef27dc3098a4f1ace))) (q (q (ReplayFast.packedGroup 6 0x1e74503403981fa001c03c803915462c0c5318b891fc900e60038079052200e415d80fd05ca2b34003829100f2339c17642e599ce0b944fc471b861e4f8a329cabf1552151455b429180f20a4458080fd17122bf43678bb50c8f0c3c3a0461d863a2ed21c2c9b3142e2b5c4f5429180f2001c07e8b8905220f041c28917089610d452d830f27550e1603c800705db03f4172cdb911a90a460038079154203f454e86cf154a0f0413ac435061e54ca07ec727007101e601c82bb000e01f421087190e660c1c03c80fd136e2a8c5318b0319ce2a241db94bf049e27bc34482751436562c187949484eb09d41878c17234e439a13ac3b72929077e36d82912b7d03f6003807900fa0c1c67380fd15162a9453383b723ee2874ac5830f085903f6003807d00f2339c01c87330e4e1c6436d82bb06160bd418395930842077c07e8689099a1874591827481fb077c67386db128e564c1c282e516420bb44a791a7016a13447ed848901d6061c3428f7f0c8e197c9f580fd1c4609ec6fa46478fd232b2172d1f705c90e160ef8ce70db609d459091a72312097c8ad93f10fd237fa13ad1f7142e2c6c4de41df99ce36e454e407980721c6424c8733000e01f42108079158226dc5518a63160652bc4f786850d122bb4a288ae280f300e438c82bb233201641e08a610932564c399807d084201e413a8033097a2b948d1868503bd09d624c815d1e9a2b9434181df8ca6534a03cc0390e4e547c03c81df273200e4393951f00f2358450b41df8ebe2a9a03cc00700fa108401c871905761b6c1e08a612b2601e43428689152e39dc54a4079a33201641e08437025e574ca604039800e191c13a8b89168a339c01c8afb1f062c0a01cc647000e09d403e8b89168a339c30f81df11620acc6fc833309f20f4c1c2830705ea0c2c7358e2717460e0c01c871b00f10e1600383d315422a64a168307061639ac1c28ba2968b191c13a8b89176a0c3c5a28aff285a2bd25a2c64704ea2ed41878b89168a2c04a168af6968b001c3238275176a0c3c1e08b89168a2e645ce933b285a297a5ced42d15f12e66579940914ad0e361c6834e968b2a848e38a9c96374cec4c789fd15af093c6954aad95424f2c50349558ebe557a13ac2750c8e001c4aa82b3150a2ab4566ca8b154a55545334aad99ce36e45518a632aaa2a22542ca9d14b65554541495584ea191c00388b199ce22c4a3348c7942a4e6454c48b199ce22c45568db914362a8c531960d151109d6a8f88c70d12191c5428afd15ca2bdc36386f312aa09d2556ca9d15f62a9e52d9455142d2a7e1e08b6914c2019a542c00700fa547c54281cd12ab001ca8f88c71162191c0a0868b12a92a165088ae314a2515454a4a8193662a7457d8acf0b8e5052530c327086925ee54e89eb295e296a463c3c116d2191c03e8421000e0c1c18082f506164664463928502d623847cf8ef52921231e8cc83c1118d25564aa8afb1c1a2b4a4aac95523b62a124aaca9d1c1a2a4a463c8c712f628745818d2b1549231e0a088c712aa28e4530947b28ea2a7c3af939928f129865de86132b5a12ac3af8a0d27322a4a463c2711bee05043418a810cba4fac67288c714c22f3a540c217086d191e39681de883b26e4572864708390c161828c5c883b10744dc4a5393622b6c92f89e8947325cc52b8af724fa2a62500cae1142229ec528934b152927e65458aa514ce52cc77849df849e26f24ebc1491421267e053833e931b157c3aa48779396265443b8a6e8047107c01181951901261e25b951692ab27945288a95295e26aa4a3d1af216e1d3a458ca15116224e654c8a5708962bda48bcaa10896297a486c0ed266922c657a91f71531219e4d88adb15ce54044f4480d922e26da07ecb9f1c46399c6fa8ca51a4a3b046b88ebd01fa00e41ad811f045e2c423cecbf125fe0cec4ef46cb936a26dc3ae89b88c3323b417082d11e950b8697f8bf113be0cec4fe89bd140e52bc50e42d1936212a44d541df83be1cda150cbd912f1077e03e830b00fa001c210830706020bd40ef86fd0d0e0a8434582712332249c1e0866327d61a0c16882e0869337146e8850916c50b866fb8437173e34946de812f03ea06644588b9913450b464938663121a10dca60812f03ea0144458858f1e520ffa150d3eb0cc60f4c345827119ce388c7338dbd1bea2e7c1ad827b00720b444338fa70d9620344088c49054220dcaa28333194a06647c290b31a49077e03e84210bb2077c9f58663099e2ab416cd481141e3b520efc68905c201f418092850bb20bd4183800708420d245b483c1233237dc0ef82d9127219844d387d313421c3c31283fe869309c419992850bb21bf41e9942719ce19844d3818b06922e7c7618dbd03321c42170c07d0602001c2108689250a176413886190d021e741e091991bee465ca9d8661134e339431289a1168a374c5dd819905c11e76a138c590f3a4a5425282e88f17315458d46198dc217643408619078246646fb86210c4a186c4d387d30e1e0ffc84f46198dc2509c4a386250c320fa43e5914325663c243c58a70928f19844d38ce7173113c68d784f100620afa493d1a3260d022e374808a922753641d548dda9522cf2266c4cd2c1d187630e94908f3b2b2c57a8a152a122a623a4ca7713522a4c3a3cf31149916de53f83111429) (ReplayFast.packedGroup 6 0x121c51e4a6986021f2c1f481410842001c5348b9d91ea239448f89291d12254a5cdc9d9152622c494e4b99940e280c4c289bd1d12284a5c3d585170709646954b819d122bb2534ca69082600e43e387510e9e1ffc53085b1006257b41944a6986021f2c1f49543000e104c21082f5007254b43ac81ad0ef629a4124830706161e443c787f7048e03bc08d85bb0f4e00825bec7190e661894a8a4b55953a2d165498e0d15292cf600f87c714c21ffc4c6c01f003a1e443c7832913192c6e13893eb1a7a3d0256bc7190e6644aa406cb0b17c220340cc91f7159b265421f898e93bf277c4c24a6994d2281c50189fd137a47345094a6994d22b4c6958a9294d329a469589ef15da20345ef8a8894d327645238a6f152e029c5344aaf8dc21f8c3c4872d05ea41fa27bc65d0e6e0c1c185835517622f0c06d84f6954f1c5c3aa8751003e5702480c90118f62d540ca8cd6953f1a943fe4a71856644dc5904a6983b22fd23c5c4bd2a2d0be638c82bb0e661a249fb86db07d21f2c3fd83e90f961f448a1848705f21e3c342898c8bff10840038f4d03161e2a245c48b0bfd1e2e9f5865f0bb209c4a6489a30e222dbc3c58b79170e33146e88bb7040a34d2530c7f71b961d3a527cc2b147b0ca43c8918894731a0c1b449ff8dd638da4fcc0dd13f10fee1fd843693f323841668032930300cc2ae8d028ab339ec04e88e114d200ca15fc673055600e40e9c8d103a61f1c15f85591302039a339c0390ef62abc4fc80e7221a1f1c33987f893f31dec98f920501b2404439a94a483a71dec0e988d10f6e1f1ca6b80e6931700e43bd931f000e37a48da90f111a21f1c073920501d240441818bfd1679260690280e90d5240420e9c8d117a6074a4bdd30101dd037606e9597031253a249cc0310bf1245e3f282db080d2436470890d0fa600c4790490d91c200cc24a874f0eaa1e4419448e38fca23843e9840705ae3bd246acf2d16d20efca5048478ebe4e62390c5cb257917d601c87e30f121b8495b85c92bc21c842468fee8b932e0caab44f18cae0594003808d2bb6035c71c42e58ef623443e38735060e1edc6e1941d24a904ce3f1878922a6561c53840fd8dce1f8c3c4913305d63f2a01cc0390e6203f4099803905ca1724278830f147652ca2e4c2e5000e01f407e8ce7007210842e485f514760c3c7b38ef1131d17d6172800701fa339c7b3807d084204cc2e489b5130a49b44c745c985ca001c03e80fd19ce108442342e5800e03f409980391542291c5528a6f05ca281cb088a3a85cb339c5238a3d14dd04ce00380fd19ce04ca148c5c90b7a3e22099c07d01fa00e40998a3b061e001c210829109e20b944238ef10c96263a278ca8b1de2299a172c2e503fa211c7b388d5131d0b964238f6713fe25e2148ca47154a54dc5374133800e03f4673813300fa1084278807d000e03f4099842103fa17d41728847052223561db87db08ce1fc43f9846504b2096c126907b06be238c46f80d107ee540c86548479ece26522faca47154a1f6c2fa46ad94063cc44c246199362295c7988a7e8beb291c55290bd14dd13c634493ea85233d9c4dc413380fa001c07e8039084204cc39a829085cb291c7b3898e8523509c3958ce705c228e466d85f4826700e439a82e501fa001c01c807d0842509c2788ce7052204cc17a830b0d02186230ec2591161186633185f51d7a388c46b87030f5e3b2a148c07d0842269c07e82e5007213c434382908beb26cc4bd8afc8523001c03e829101fa339ca1384210cc6211c2548eb50b0e0c2c46b41338d024faa07ec0390e6203f409982b300720e741e083552332085421b42a795e62b2c5788af7258a2b9a099c0fd0566466401c839d06aa01441e08133250a0a9c97880bc85db2a846c289ec854f1a1c099c0fd0566466401c839d06aa014430e951f05ca01f421091a302de1bac099429194ae2bdc54c8e3315cd03f601c873101fa028c07e868900fa10849f580390e6a03f4345800705ca0a443ac82a705da512c30981412332159e14982dc85db2bc457b89391f050a4607e807d06020b941e08b692332262c0ad8a9f11c20a443a740fd85ca00e403e842101fa159c39882ec8acf0f045e480ed01d62434aeb802d2576521a176c07d05da03f418083c1007210d41938b6923324a145cd816b0d590bb601c873500fa108433180fd00720c0418587af2332468c49388eb07fe36d2170c9e31ec62a4a148c7e9092903f603e8007084200e417287350e620c1c180830b01fa0bb4340827123320f046fb892727d6198c21b94c100a21864170829113010bb6003807d084200e417287350e620c1c18082f5061603f48cc83c106d200740168031232e03ac2b382ec86d310dc1b48bc481fb46641e08b690fd2235407e928502d623842fa40fd8d06550c3f48b810cc2269c0a08df7124e245c2dd80fc91ab0f043f4919916d210d419388d50d1a253e942816b173623c248bc3ff149e2ad246ac3c1233210d41938df716d21e64a8b87b70b76162c07e44ff96c636a46ea8d9b1b92371460084ff16f922c64ce825113b10da6074933485db19844d382711bee465c3538ce501ae38f47708ee71ba6380c6a4808f06d2025c2cf8faf17750b96395803881fb198c9f58271124e01e407e82919e961e7416889a281fb46144c24079933a)) (q (ReplayFast.packedGroup 6 0x133c32f93eb19622eac171819f032a371483c8d308a1f1a2401087350e620c048cc800506161084209800704e219844d386811ff253240c5813923b2189a27bcefd0ff513b657389e914fe473452b44db84e2143c0c3873312f226a44d1919b135512564ce842f92f22b347b14021860200841f483c323320014183841300725854ac5431f8ef21b2494a95ad22021d22010c30123320014185841300721084003802107d21f2c1e2868902ee061c342948b1e3a1ff2010c3012332001418584130842001c1f483c504e200840bb818783164fac69e4177932a26144c7899d269626d2010c681000e1084180919908261244010415b8c322a62002c3070602056c1aa81770442056c183830106aa05dc058841300720fa43e780050ef61cd43a7857d0f6d0016183830102b60d84209803907d205dc639835501621f3c05a88ab1cf21a141e287cb0616108400386890bbe001439b8a8503164fac32e8f4129923c744008759030e2d1454c41879e8219749f58619030e09ee4c68a88830f4a2424c853b09b61b1c3d384ed0e0a179c92c842e800b104c01c815b06020fa43e7830706aa05dc05a8c73115639e405885df078a1a241b0833306160bd4210800707a61bb4399866327d613d40c589a116de2de4002827b10ba3e9c46b8e810cd2172c6a14177860e0c040ad8355082600e40c38bc3245a061c210830702b631ccac5831f092a05dc34091a32c120c0427b41778602056c183818708260d541b08007028202840bb85ff13b229bc54b9237152917fe7368247939655544e24177800e104c21083070602056c1b0818702822cf4639958b063e125439b83551762035c0bb80db178601445d280a1061600e49428ef52a2e261c47086a9048e14ec84487ff0eb217fc3abc9d914de2a5c4588f748bff1e9cac2825908ce192c2ff42478a42125c29e916d0e91061e183830102b60d54209803907d21f2c0c3877b0e6a1edcad087f8830f0c040ad83e90826061c1e287cf060e0d841858421000e1a042878007084209c420987330e32176433193eb128e062c6da94c911ae2b344ce41878602056c1f483c50f9e0c1c1aa830b082600e42108007030e1314123850e8bff30dc6a989e314ee0764564450f83162c6a262c77b0f6e242c3a74247800e10840ad8413007209c40c3830107d20c1c1b08e5b078a1f3c3e587d12b160d546398737098a189c320818b0042143c00f95210bfe03ac2af874f0eb2091c35fc9d914de493c54b42478f4e561412c86bf0d1e091a2ffce9f0ff9143e1f487cf0f9622ac05e8e7901ae069a0c3c30102b60fa41e2830706aa0c2c20984210e661c6439894f71646456c06b81870cbe4fac4c194c91346143c4d544958e321ccc3c5951482b7056c34285ff082612540d6954302b60c2c18383010842001c340827127d619747a0879d064d1d465cd8a068dd321dc37445ff892a10845be449582b61a14180841300720fa46f483c50f96056c1858421000e17fc0c5868116350c9e5068a17092a28420adc15b07820c048cc940f064d0e1612c8384892b383450a43858d8634ac40243278602056c1e08435064e0e14346919907822da44a743858602056c8cc83c1060e104c01c8421000e1f1c24a91a309fe0e145de877b0f6e2f4c3a7438596aa10dc09781f52a761ffc3ac8385118e4e649448a0d09562842374d1f713be119a27fc7190e66543224ac41300721f1c0ad83c10602466421a83272a8610846fb8b6906160bd418380072a2e0b9424a877b0e6a1edc6e186250c4213d40359091134e01e427f825912e625d466d89a8892b001c2108413092226dc5768d6928711246248899d148e3d5c54b4491892226144fe8f57142512465c38ef285f31e9c9cc880485cb12f438c415b86160c1c18084130072108400382e509220be41ef816902ce056c56b88d1035a2ef45d084950fa61ba45c088e1013224a440688fa892b05044688bbd0bca3c8401884950d621d5c3ac93eb16aa4e643068a1085f3104c01c82e511a2124418083e90d12001c185842105f21cdc3a8892b147b2a244db8aa3131b3cc4531475187861ac43e787510f9e2632358c32901d203b43c886b092570f141e187cf0fa228f48a18e7b0cba3c246158759125614ea51ec3c3065203a407681a685f3104c17c8038920347dc43bca3d173d12460038413084200e417288d11202050459e8b992a860f7c2ff830b060e0c040d68a69290e468c7908ba10fa62e042488b0b17c221dc0cc8acc97030ca45c280e901da1ac63588800967b27bc54489b717022a8a534c90102d60c049428413035a001c21081411732550c1838a69092209dc73d4a69920205ac180928507be0b9404e88e10c361f4a51ec25915992406172890090ef47dc43b89851e6227f2480c30107d21f3c3e88413007223448a18a3d0ea22634061802106020fa41e284130842062c003827106160c1c01c8cd9147a12441c091f712022b3251ecfc30ff517fe38c87330db6251c2ff83df2c0d17fe4ac83010e661c64ac9830b05ea0c1c20982f30bfd0b962098039167a0c043e583e9082600e40d6830b05ea0c1c210800714d205a40ad81df05ca28f25d0cb9f16ab2d5454c4b9f88ce34ac501843f13f928f6110821d27d619747a08bbd00f2514c3a441df8e321ccc0ef950d27ee) (ReplayFast.packedGroup 6 0xbee267806b27d219642ec82d885cb49bc6f4898b07cd02060b4800524de021400382bb0e661b6c3988719232a4fdc7a687d10f961964040891324220c2408a914482d3001404284f107ca37a404281690e6d0b065658a7f13d22b9c50a80a717cd083e3aa874f0f2248120b4c7192b2613348ca4085858202140b4820f077e1f94340800505ca1cc47ad801b07dd0b960b4820f077e1f9416086810cba4fac003814110c6550c4068271000a273417d82bb0ea209646d08c111b220ce42be42c1841e0efc00282e4841f0c9c0428005000e102c9f5865d0582136c159820e858319749f58005000e28f426d82c1063e056a26dc2710282550c40687510d5a0e143a3825919d1102e3408168864f001c002926f02d209c434093eb0cba0afc0ad88d70f16203c061801b030d05a6193814102d21f9404283bf0816313c8d18f210fa61bac39893eb13ae260a205c169064e00141df815d07df1f9420490210ff90e464b388f5123e23ec4a0891912a50c9e0028169077e0b960b7918e82d3021417283270282001c9f5816902b62b344c388d682d31cc40b4432785ca02140b5907d0282001c1388005064e0fbc15991b307860e444638a3d11b2066412c840b0c82510a1f7c1410e922e643ce8ff8864f001c0a08b9d000a0aec4cb88c7236606643ce8b9885cb0214002926f000e09c43a486ad057e3fe41c282590e8e029c1f592e518090afe002919282df0bac7f3416982820b8c9f589d6810b02140b483c505ca05bc02591a309fe0efc0c58005000e09c432e83ef1e8102161728169078a0efc0c583c30f9e1f2c3e88005000e49bc6f482bf2286027c2ae8033064e1cdc0428b1a864f001c38c804f09b50afe002926f05ca05a41df82bf064d104638c95c3090e439a193c00507d50b9634082e4834f035c06d81a685cb05a41df87cf000a0b940a083e1064e2a9c187820f000e0efc1e2818b04e2001459e83450c82102c4c789951de22672205cc0707dd0d161a28a931162510a1a2c3451156263a1a2c25928861d1a193c2e5000e05a41df834485cb05a41df83c30f960014003926f0d620b941f58293082219040ad897f155a22c2172c2e52b8505a6002866911c605a48d982fb10ce19cc175861708150bee00291b3000e2d5427688670c2e09c49f5865d1e82096419383ef07020bec6d44b0b9e82261c0ad48e385761ccc38c951507cd19a634081698cd2050447191a309fe00140b48fbb287e46e2471c66902820014003815d02d62c2c5ce88e2961719a400291b3000e0d160a083451731219e00283e2868b1d443ce83448cd300141f24169936205a443344ed8cd226da15fd2e505760a4c00382bf09da260c2488a688d2b1a542174247848e10bc128846895af313c1b44acd953226745498a9528822a5a556c25914d12a162338b9f1d0129a664a89b289db13b44ce4a538dd2260a13dc27b00d5277e5088ac7014e27924ebcf7115b22b84563940515bd26360d689b0930f1d1c8e5894f94a23cc453d4947947e295c4fe8a551abe297a495ca5115c228449a58a7a9217355454a48ed8dee056a46bc9a922ae26aa463c9a9135a495c4da48ab9de22652182d615060921de12c943913cd217650993df1d2920361a2899c8d5b1ab44fe479d91b20e1412c929c8f1713b43a3838504b2304464180a713ad1de63e380e68e8f1d1c53b474993b22a4c5378a970eee2a82382c9bd13da27ac9e589e88cd327bc1278d508ca310fc50144ed940e276454995c715290d164c289a9068a25e2248cb9f049e0e164e28f3113950b8e57f8ad313de2bb43bb8a88804313b454c40058042001411082e2835b355456d41698ca22b6a002c005004205042108169035a26a44d591db136106b62108005004205a40038b552346582420981ad27d61974138825919c2371470f91dd2b5a38345294169800a05a4010830b060e10843998b210cbe4fac5e18669171500160b4802106160c1c1808413007205ac00287310e6a01ac312862106aa02f45e18384800b0b8c010816b017a036406b80db0d0200143cd86a908261ffc01c42e382d20c1c803419995422a4c92b8a9682d3104c01c81990e621cd40358021000a0c2c17a8307060210840b484cf141e197c9f58e2d175637ec73882e303fa059c69a8c51017e46a41c2c0db19a90b8e50795431e9623b20b4c41300720664398873500d600840d6830b060e0c04210800702d2550c13886490cc201e417189a9237e25e2171c2710cc2192403c82e32782283213dc2e9251e336c3648af883330014010830b0842104c00381ad09224fac0cc8733177a3d041c2850e833319749f585d9134219a40518177033209ec55141998b962edc6a181990d8519a68d1951509e60ffa248c6810921143e2878aa28afb2014361450f95322ab454e4491804205a40038413000a0f7c0a084210a1e10d4187857d09222bfc5698af518ee2bb22bec005004205a41ef8007082610841808307061605040d695430a1e0da401885650e6619a42be85d90cc2269c13882e304b220146e84669936e26144ce89a90c3354244d1457d940e27645238aa115262a5c053817d0a8a2fb2287c49116790b8e33089a704e21e72010c0050602104c01c919900420b8c51d955107d10b8e209803900421cc439a806b000a0c2c210850f141e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14210868727d6001c2098a3d00fa1ba47b88a9480fb104c00286870842001c51e86e9005327644ce814915290016002807d0782533ca07802880fb00a409e8081000a01f443195b7175a270488d829329a206b439a80810052001403e89c122360a4c09e95b7000e0bca040c029000a020493791b307860acc09e822124e1020609e802901ba56dc4e0911b05260b0439a802901ba446c14989c1263604f400283bf0fca2734adb960b175a12249f586631ca6020413d40dd81ca0aec149813d0052037434483e681bb039415d8293027a001c06e93e90912183c15f40e5800a00a4a4e83eb0282526c00393eb02d21cc4399800700520014a4d8a3d293a19741f5816712d24fac09e83e30fa21f2c9d081410bb2268407294811daa39643d3890505461d6c54041ad899e4fac244865f1ca61c0413d41a7899e01ac2ec93eb0cc60b6209ec029000a037409e807d2b6e2eb498d911b02820a4c9f5815f9ee22b7c8dc8ada827b00a4002813d24821a14af0803102be37a40e983e282bf218c157413d81ba00a40028007035a04f4431926f1ed60a9a09ec1ad01ba00a40af8bad2636446c0a082930279057e0d680dd005200140ef91b502be07e43e587cf07860f1418f808d064e57843428e79034e1ac405f82f91cf50c7e0d680dd05f50be63c88fe329c5077e0d680dd000e077c153c14127d605a6585816883bf06b406e8005000e0fac14981691e82056c3a3894f095623b20d6c0dd0052001400382bb2b6e1ccc52e93eb0cc228f41f585d920fa34bc4d0413d827a56b453491b9035904f6266898c81bb1a240144085897226da014c02901ba0f0421a830f000a00a4a6783c123663cb414982bb0282021206ec6810d1a001401483c12366001ca6781411ebe09c440680dd0052001479683c12366533c00382bb02823d7c40682710c423e949178d46810b0214ad691b906ed03763538ce50ea209646d94085899a2b2c4f492a9142900a609e80dd000e0014014807d010a050434095b7081a446a09ec029000a01f443182a703be56dc09e82f9052612249f4860f072104f6153808502b20014014807d10c603740ef95b7082a001c17c8293055604f42ac87590efe48144c0893712c6256c59484e120c1077e014816503bd0a9e18f93eb0cbe0a9c2678489010a05048d184f31da2184c208cadf09c22ad218fc68101b90a9e00280292b6e01f206ec02909ae0be415d80dd054e0a4c18f841089af0374002802900fa218c04295430282001c0b282f905763fe467286a704e21d4412c88771826318c42e80a717521fcca518a928913283c47c44118e020a9a179c2f30bf51036149873509da17ea06ec0dd0d1904f609e95ad237217ea06ec005005201f443183bf010a05940b5815d000e0374470840d0faa550c0a08ce50d4e09c4631880d0ea20964609885d0fe621dc22280a714ed021600280290109103620387d305ae213217cc00500520be21f7ca0515ed0be688d807c85170b5c16d904e83bf0014042cf6d00f90206434806a805300a4042808102c600140ef82b323660f0cb0a871683bf0214040816503be1cd400293e90cb21cc403584cf0819077e0148007010a02040b2814103be0a2c39981690ba20ddc1f782f90eb6102e57082e9a89a2b42145d5b705f5077e0038029010a02040b281df0e6605a415f83ef05d2383449541df805202140408165028200149f482fb05764b74072c4990c262b8456f82a327c62b8a014c005005246cc3e588d1010a02040b280290566058c38b830f10c6001c072873302d210447788a4d14ae513452840e5810a02040b28029000a46cc3e783c302b2058c5fb80331cf2218c15987171dde1f2c9f482fb0e3229c4615837927b2462454f87590f522bb45898ae280530214040802903be1f94adb83bf02b205940b1832701ca446a0efc08501020594002840b0052021404081650282077c399837707de46e4149815902c60594399832711c2001414583e2882329dc53f944d14f50fbe56f944d159d0dde8de8ada83bf0214040815902ca058c17d82bb0db61c6427f93f709120ddc4be87cb03bd00a6042808102ca05640b183ef00520efc3f28327121900a62088735010a1044046808102ca058c0ac83ef000e05040028169004217442be91b905f21d6401482931cf63bbc26b402982c600a449c457d950627ac57491cd14b513b618f84cc89b7299456944cd8dea1efc363861115bd1046042808102c605940ac83ef000a1cdc205cde913160f8a1f7c7330e3210449fb8a4e810300147b6808087cf1cd41604391959627a450a827b25510b0616082f3863e1c02160caf315ea2bc413d93e2857f0afc54c427b8b6e2bca040c005010209ec8c9868124de001c0b482e912560fac14982bf09561c0215fc2c114ad09ee0408007000a49bc15f873104f61cd417987491256179ca258b1485e72b2c5798a7f13d21ddc57342bf8102001c002926f04f60afc3a482e312561c141748947058212ac9448a83239a2ba2160caf314fe4d2c50a427b8102001c002926f010a1d241c884f105e609ec16042f385760bca040c0051eda0202193c94b12c62504706895a81030014937808501020fac1f282b90f9e0a2a0b4ca991526513454a408182d20204002800724de2d5416083eb05261bdc18fd1b92b59) (q (ReplayFast.packedGroup 6 0x14040806714021cb4010408182660012001c68900fa00a427881650102019ca1380051efa1a1c17185d90b96000a040d26f000a1f8c3708d58805301f4002802900f300e41df87e72c0500a603e800502de001c0028f7d00fa037401484b52bc204f403c808102c605041f582bb02ce056a09ec0050e4e1e243cc813c8053001c06e82710052058a06ec00500fa03740b7c3bf05be3f9a06ec0051efa1a24003816f000a037435f807d24de05048d983c3056649c40508e6d070a25e20b7c07d000a001c3c492b70e5628f409982b313f6557494285770e5a0c3c3cc89a70689059e94b872d00d501f603e868b0826108403e8689000a00e43958067027b1cb40d3407d882600e42108005000e01f41ee872b02ce04f43438683055d04f609e80dc82cf001c0028413007201f4395842104e20f141ee83df0786059c0b7830502ee1a040c3849482ef001c2108413000a01f4395816702de0f0c0cc869506f2001401c87e30ff6548cac54167800e104c210807d0f9e1f4401c8005147a059c0bb849113b22a4c0d6c5c70c9642120b3c7e30b921e248a195871f9501f6002872b060201f209ec681027901f60038413084201f434093eb01024eec1f4413d826605dc09e816682df00142098aaf007105a639682fa80fb001c20984210072001403e80dd947a04cc06e864b02ed01f60b483e880f32a1c4da8aa11e62297a033c727000b00143418079000a01f4033841310c61a1cab58a450d4e339439a86591d55057e3418d1e80f30014345800500fa019c88d82ab08263db443183c1147201f4033807922360ae42098f6d07822da40028687124212fc38686e71fb603ac3418bc5086d01e688d82b90826218c1e087e5259a235409a840880cf01f4033800500721a1c34583c100f20acc93d87350e620e748d991990cba468c035892706aa0c2c279858b07fd01e6002807d0d061a1c34583c116d201e4072836915ae00c425f40e5839a533a03cc07d0072038c033c07d0782019ca098079056624bc8cc86850282058a03cc07d00ce057c051406780fa001c033927b208e09c4072865d27d601e44ce8a4711624c1203cc15f00ce001c03e82b3233205041e0927b176a0c3c0d6843703ae0bb410389eb27c627ba033c15f00ce01f41e0800701ca143c03c842107ca050421b81d71b0a0b020afc15f0d1600120b1d3eb1ee229444d58f5715b1057e03e83c1000a03940af82b324f6264c8c59199016e53020afc0050d0601f403c83c108420f8c14983e50282019c072815f0c8247ac9f4407980ce001403e80e50cba4fac0b181410d0601e4149815e80f30f0432e93eb02c637dc0a0800704e22d045e294c124223e1402580791ee226ac5718b831421058e0038271299e466417f9047299226144bc899d273e26da033c06700fa24441e0800516d2058c3438435061e4fac0a08f7115be2b84367816e835b35a44ba93e312ed05be56f8ae327c22b82033c07d05763cb40028b6902c61a1c48883c10e321b6c25d84cb05ea3e7c033892080fb0014345807c82c70aecb0c83e881032a544a789aa80fb039403e800501020504ab58683036e0b040accf71048d022e27089a280fb01f4045800702c60a4c15d815882c701f488d803882b3353c2fd408b800a001c03e803910c602040b781ad02b2058c0459597059a17e20d6c1410d06260c20e8fbb25ee1d7c4d78d212732242a0b7c0050072104c431816502ba05ac4fc82ab2235020603e931b007101f6002807d02de020415991b314760e7434187cb0f9e0f0c55584c506a90206002868300fa05bc04087e503a600145ed80e5077e245c15382d902b2058c88d82ab0aa655ac172873521de01ac32c888b035a175cb0e894a85cb1f94ae442d9a346313c4ff42a78e6205ba0e9c07d1eda02060e982d901ca0204003816f00fa1cc41728a010e6a00862f3800700424fa49b4806a835b0be453f4081800a1a0c072816f0e62001c39a808082df01f40b7800524de050415981ad1f821a0c15141ada4de001c431800502820acc153416f800a1a0c0d687e502de0e440ac816507ce1034149832705e5103688d81ac87cf10541df800705760f9c36d86dd12ce23ec4b18929280625aa1f3c48b0df50e4603e8f6d03590c9e17c91b913d60c7e9278ae885f3499c4f442f3950646e453f41ad800a1a0c0d682d982820394151c1b705460b068de89e4854746f4123d24f15b106de8de8a7a835b06b40038247052606dca248a98836f15f40db91b913d1091e03e83ea836f15f48dc8a7f14ae473457341ad80fa464c0a080070e66001434393e91ee206dc54a89e51b0e2ad20b7c24700fa06b41df816e848f446c0d641d38d0600120d6c0050d0e1a0c00381ac82d30504151407d800e01f421082710566104c07293eb02d2091c0a081d2855f09c415180298282074c01442a78d060a8e3ab8247848e17fc0efc37923d106b652989d914de22c454b80291ee901f603e80e5000e10842098005035a1cd4341808083a74fac32e842f129e09648878384810309c49f5815b0cba01ac040842f129e09641c284a9029237144938c82835b4fac09e8169952a00a47b841678052242a09ec42f150a1ba44cc40e58d0e001206eccd9120222c474a8a9681032674326899d148e2a7454b87df02fa138431e407d8e62) (ReplayFast.packedGroup 6 0x482427981c9297a21242ee8464877f183c27095628117269c33082711b6222c412c808b077d0ea6343865a85df16b43cf42d787960ea20afc0e90e66105c07482d705b6105c33089a70e62057c06e42db8fca0ae494842d781d21ccc16b80e9082e0ff432f93eb02e234543988405082e0b7c68f95a5268e1b6c14540dd8ab2037216bc0e90e6603a420b83fd0cbe4fac65193eb0cbe0b7c16d82d7082e479c68a873105de56949a386db209e101680685e287fb105c33089a70d02345468f40e987fa105c20280e927d6197423a909702e204b468a8d1d0d0a1a9c755852529e111d620b82b3082e03a432e93eb19464fac20b865d05de0e9e34291e685df1a9c75589af145a052c4fb40e9882e0acc1fe872d080a105c344868108ea0e9c177899b01d111d68138474880b105c15983fd0e5a105c80283990eae17d435693eb0cba2e4c4cd8461194638641f684051d0646c46b68f8d185a39146d894d7047a42ba2fad0050eae105c4cd8689074e105c34080e981d217d23abc2f120091af6ab3898481d3105c35e868701d1101e3e484068d7b187c3538ce51d5d177668e8b9307da06fc65186bd023e3e722d0ce130b42386a0c4c5dd03110ff633089a707f9135e11482271a3a46c46b643fd882e0ff420b82df1c321f9c26594f30dfa11841f68e832106135c53691b10732535c4358d6d224e391215dc31d05751d46ac289b68c9b193423847498dbe0ac437d42c38f9a0b0c77a474790924b020dbc7a70f5a1d641bc81b68e3f1a5c9ab47198d224b622f1c2b30d0a178a358c6db0d6206ea38bc3030df51c5655e8a1715f6542456746eb8dd62612386cabd15be4fec567470589321c0614981ba8dd726a40b891e701823b3c4bc420f8db606ec2ab820e8dd30a2c20246e5960252cc9d58afc8dc7176476d46dd8c92170ca6546bf8d261aea358d3f7209d1ab62028c0908e11a564f6814f15c11a3656f814f13d519ce18794348cd328440a789bc8c9b4124237463d8dce07ac47089db016a264a1adc35b19ed186e0ec8a2a8c2f07647fa460fa7fe28922fdd3eb0cc617ea2fcd2af0bf2541c07e45ff935609444f245fb891241aa2ebd2912a323c742eb86a881d345bc07580e90f3e55842af80310dce413a2fac5f508dd17e635292908beb11c479b905c8bc71a9c67285d90ab2269c3308ee28baf1c54a4644078fa2101a2dbc5d9099e19642db45d1a2be0d422e4c643145116de24493e90ab23b522bec7e516a515664c88b65158115462708ace89ff154427f85512372156450684a5141515de2aa8abc8aa315449448a168ab30a6c3778a27251e28922aacae9247e2b3a2a9c6971601154698e92891461143e2e593ac89ff2af42528ace89e307fc80b44ed80ae0b12275c5512ac113a619a842c89af0b7c3f3846d21065224ad744cd813a480a265c3c905ae101a262c1eb087512fe2aa8032897740645e044b993e60bf44c944b589d613a224acef511e112461cc82cc89171a8c3c9929885f30be44f942cd88460b3223fc3df13a110be190899307be02dc4e84421875a45e220ec423011a435a20ac75900b9104e6a687a683330664938440d89c23b42204c29b06790fee351855b2bf90fae39a806a87d30a6c80143e7a5ee18ac6764393874a0e4c8ce80ee87cb0a34b0a42bb8dca0aea1f1c6e71cf10f7e3738ea087bb16e46e7412980c204a21e2c68927d10a1e0018286877f11844ba439fa1724b321c8c22f1f890e160768d9686d3026c85f4345844e29aa155d51925222c3c8e09207295a0c641cf82ab06a90cc611286a8864f0c84a758b5e860b0d844c9809905f10bee1909591003e1a049ba82651a36157a17cc321137610e4a8d85b31d150bd61e3954f086d0bce934908f05db1d6468842e59ff653a20ccc05103310b8e2f3952685b31064166c26708e90b061e391c10bc60fea15fc7e5294d0aee1e4908a85735224810840485671f946ef42af88e24d7c10991f2855711cc79b955922bd0a9e131826b02d10a8e1908a9a848f564402a899283f337b470c8ea50e3e2e4a062c1d5018a07420e9c52d0cb1073629e81a6836f46248d38354834f1d648c441998e2e2ec406c8330830f192c9c94177958e029c508416f95ce2bcc8318aca82d71e0494d8fcb0e522db20b4d59301f9059e4d685451351058e2d685ab0ffd05761c38d7c82b7122474741598dc241fa09ecacb15ce1514579407386421de403941338c8629ea07ec7910f1e03ba072c47f1f6903762ec8ea48103489c555407d861e14f487340798ef6234480887c72a39019e3218a508073190c56d40298fc21f7452d402193d2095c54c40078c862792002d0a12409000e0028003000e104c95f40078072001c00287e300060f045b4842124f612fca0981f91e5a533c01886e301fa3e041b44007800a1cac01c8007000a1a043938020800f001c0a08163000a000c5b483c10072001c0b5815d2a92186c9bf400781ca000e002807d00f2001c00280030e4e1cac010c68302d1001e3408003800a00a40018039077e4142001c029000a000c5d680070042050416081b702b21cb49f44021800601f47b640078052000c03e95fe800700a403e8005000e000c0108f6b0bea2974a4d8293057e019c5004021800601f4010926f02820a8a033c72d23fe509a010c003000e))) (q (ReplayFast.packedGroup 6 0xc7c57e800314621e1c7f48293255e4a443c2868f18e21a943e4488b9fd20a4c435c4652aa64342386c31f15fa4abc18f8afd0fca234457d886b0e1a1d6434593bd159d1c360018a31076227ac386917490d70c3c43580031462490c27f82b326da2a72435c30f063e2bf43ac87e511a22bec215886b09fe000c5188fe9052633741a78acf10ef0de4a05486b85662a7427f8003146227ac7f48867a4420a4c1bc8ff689e30acc54e82571eea1a1c56785c709e113fe0018a3109fe2bc4a388fe889ff1cc418f8afd142e0acc54e8afb23ee10fc52d8277255d0c7e3c58fe905662a7422290d105260c7c1bc830f066a0d3c50b431f8566404c54e42b389fe0c7c3898cf10602531c159821f13d5218e724868715bd0da68bc83212a3626eca7583df0f9610e42d987fd1e160da218fc31f13d60ace1598a5b000628c492589b320ae13fa1c7c3212a3626eca758d7d0b66097c7859598863f0c7c54184ff10c60c641c7843910ce08441a8486789fe218c1c7847290c70c7c54184ff10ce218c57c9179064239d2431c86710c62bf457d8c9f10d31a14574486790c60c7c541868515d217bc24d4863863e2a0c27f853d13761a1457c8ae90a8a21763458ace8e1b076457486811c922b7a18fc85d1366000c518831f0e1a2ba43448c6f15bd217642e831f93d60c7c386c70d0d022b7a386c78b0d0a1c3242ec49109fd1c36300885c89ff218c27f85558d0e2b3a27fc4ff09ee15542e1870c8aab1554252870d957a1cd427f4555942e1c3494389ea89ff218c38689eb142e0acc52d8afb10ce2b3c05385c7000628c41d78869136615542118af128e20f640a084ff0af2023432b849925491556399855490d3051c128820c8aab219c55e88630d021552433c68710c71e2c56f870d10bb1a348de484d8d022ba2406cb890fdd1c36344868b101a2bc4399870c85db1a4c72a82ed0fdd203650b800314620acc9658a5a8ef31d646c4953685671de45ee82b28ef31e2c406877920122a0a406c2b30282352cab187cd8d122b7a159c7791506000c51883b113d60acc20c924713651f268318ae88567258c0018a310ef22a0c1d889eb05662bf41eb868d0d02541457447bf85261e761cc834e89ef1cc4578440f85121e1c1f2951925222aac27b840f048a0a0c6788799a2be531a3c9cdcd0e811de632f87790fca2bf457c91c52bea2bea3c5c00314611de6793865f26f51d5e3ec875d27511ba64e2814f14a11ac60018a328d5b19ec6e545f98386188ca6e45d7812a4412281c5d70a062d842808b628a07140c2828dd08baf371c5ae850d1b91156e344865889d70c245cb870305e22dc21c2c6411ef50c8e33286a6855b197c051428b9e4e1cccac9800302be1b6cac984170cbe1cc439385d705161ac4ad182ad0792539c9f383230bf213ac2ad86830d020e12275c4eb05de1ab434393e90cb2347a356c6a70d5913ae353918909d61aac35645f9a0ba25ea2ebd593082e4abc2eb82a70bf11ac620b87310e4e1b6c32f86e9209e536448a4385870a1ac232fc41708e2197c1e38de70006099c0af465f882e197c23746ad99ca1564753465f878e379c68a91c50eae105ca799579259a1de432f86ad1d46507c62087891d2215b475385290bb11e265678ad325ee2b5232fc3c71bce345432f92cc8ef31de495046ad8d061ab23bcc3c7259a09246f38d150006075c67286810d2e1de23c0c66913e91de64f891df146d1d5e3ab841708de2f74178899a8eaf105c23892cd08de0f1c6f3823b20ba156c356cf5905e2414a307c60f1569197e33a86a685471c9c81e8d8b07320adc34488e6848f0adc05141f18db6445c19081bb054607c412344eda0a20bd2196d36519750bae5618a8f088a29ca0d9c643158d062603280970b3620b206ec0a3065901fe39a868b052601fc3d786890e62133c2fa83030602007c47580dc80ff1a1439885f500a60bf403f87b681bb2314356407f8e6217d400f8283000613b418082eb06060bf4345865f283a2f4c3a787cf03661a2406e9205086e494410994e303124fa432c807e8d5b4fa455a848905ba2aea32fc0a329a117d6141800305890be617c83268bc71a2c4e245dda3161f3c13244f189e24b3a2bec75d27461fd43339120870b439c1c292048a4b1ccc52444d7884646da23fc6db0642376423f44cb8536000c50f4475930a0c444ca44058d0a572a07bc0f726b10fce27d8d2c8797229447e43bf807601dcab680fb1b31072679e94a482b7524c59381a3032e2cea06ec0d92205022e79e8f1080c7057c0e4806b00c61cac33089a701ba022c34580dc811709c46d8868712e658742ff406383921f94265815b0afa057c04583cb0cc2269c39b8e190f46018c1fe8e99077e4b0ca89804b1e6a023c0888c3f1d4a36c4731922d0b2a135c55583f31c890efe3f283fd134e19840358a790d1231f2045c1c90fca057c33089a719460ff474c808b0d120efa0e4c6610392269c68f872b074f1a0c06e41c98cc2057c0e489a707961a1468f41c9934e0e9a0adc2df02be19844d381c90fca0ff474c808b0d121a2c0ad43fda1d248243fc43cb934e1984045884909e63a621d3cd1f0d020e9c65141c985ee057c4d386611a3e0b7c34281c882b7133c0ad43bf877e10420e4c661134e09c4582808b1b623a6445884d721d2) (q (ReplayFast.packedGroup 6 0x3222089ccab0606375a086c2b3119e1be46eb403f821a044c60f8b7109a6441c269832d1c3a044c5b881171b2a043460f81191c1216ec0788813103e00fc2ee825f03ce32245b8825f1c3200d416a927900b21ebc67d8569195602b46eb8333066e1be41bdc5f51c090b5627c837284bf142c2828e1105aa384a01fc1171b2a177440b885b09a6045c6ca810d183e046470480f1007e3224102857c807f0dec70c8813103e0cb470e811316e2043460f8035022e365408c8e0901e2035c12f85a11c2618ac70d812f015241c401f83330c7904be0fe82011ab604bc487463d9bae275470245a1865a3874246851d11d5097e70a85a11c26147470a85a104be384a2d0c81102262dc402f810d183e024408b8d95023238242cd856684bf38541968e1d02262dc40868c1f05aa1ebc3858e1104be4c4c376806a86f70cb470e81171b2a17743ba85a083cf205c42d8813103e204402f8205119e30cc12e803f1bae0ccc1bd8e0513aa1aec0f38e148bbb08ac70745a19c26205c42d84d302262dc402f81171b2a043460f81191c1203c42ee859b0b4238541c38e0f1ab6118c88c45dd902202442b344d382262dc408b8d9501ae18f2196c11316e2043460f8035022e3654078832d0d4a386c2ee927909a601dc2d1c1911f26067c8118c8889a7177470985a30d4a386c08c8e0906be044c5b8805f021a307c04881171b2a03c440884d3117a089c6ad45dd8bba38643528e1b065a384408c8e0906be044c5b8805f021a307c01a81171b2a146c36f8f291c2a167c2b793031ab6134c88346a58bba386419681191c120d7c0898b7100be043460f80350122045c6ca80f101ae16941168ceb102a14cc3529279204a1b7e089811701b6035c0c890f31f251a965b88d950d1b33e431ec1911f26067c1c645dd865a384408c8e0906be044c5b8805f021a307c01a8091022e3654078850b20ca20442ee8e1b0b4a08b445e45dd81e20464089810d183e045c6ca832d1c222dc401a850b20ca205c42d81a51c12134c6ad8201044e15f612e857788c6383a269c811023238240898b7100be043460f8091022e365426985679662383a269c59f1c2a19ec79e432da1b6384c2d181191c120d7c0898b7100be043460f80350122045c6ca80f101ae0cb46758815204a20dc0c88f93071b4234644432d822e365406b822d044e386c6ad867508b10ace2698be30ad23034644426d8e664fa209fc26d1846369c836813e83f30acc0fc86db0dbe1f1c1968aab056e1cc4393838d294d0cb6341832c8aab11142be432d8d0e07e436d87330e621c9c196873326790ace34387330cb21a0c343872703f21b6c399873105660cb69f48eac856707e436d87270f8e1f3c39893c5294d07e615b86fb03f20aca18fc32d16590bc66e08a34856716341aa41f9856e1bec8c687330e4e161ca3782f1060e0adc37d830906661bb40fc41698f3e05a43cd41f983a64fa439e81f885232a8452f843f150d091e1598a9d05222a0c12389eb063e2b7c12b800314621a342aa41df84ae11a40ef8e6c8aab492481b8a5b03ae4b3218fc6870aaa2bf4159831f06662a7412389eb05222a0c4ae8acf04ae159c5788f6324fa11342278a5b259a0f1cabc81d7086a2be48b5830f014a459ca1690e50fda1b022b3c56705662a7412389eb04ae2b3c2aa872f157a170c2bb456795f6159c567457795621b022aac5770aaa2bea2bbc68115d20c7c1488a830d0e2b3c039925715f115562aa856785662a7412389eb04ae1a0457485c7259d0c7e0018a31142e0acc54e824713d60c7c34684f1142e091c4f5831f15be000c518868d265e2bc41598a9d05222a0c12789b30ace492452d841b0e62411457d8b892731159e12389eb142e0c7c56f800314621a349978af109ef478c3828da2863f0acc54e8a17063e0e0457d84f7000628c4a38942e863f0c7c2aa44f1a722083218fc003142e0acc54e824713d615a4801947115e21ccc3988714848f0a4454184f105662a7418f8afb142e0e041238af1000628c4a38840909ff0c3c9d744f1863e2bec3458acf09e213fc57c88c10a8a21a227fc68b09e22b3c18f8afb05222a0c4b184ff04ca18f42ee44ff8a7a2302278c24715e21a2458e4247863e2bec3458acf0b8e091c27884ff061e2be44348545284a3bdc3a2424785222a0c278824689ff1a2c567831f05222a0c2788afb15f22ed421a843914621f3c1e381ed14b62ba484c85451df62302278c85d063e2bec1488a83222e285c159939715390c7e3c584f1063e285c397943115e113c627887cc863f0c7c1488a832af655e4149909914b513c63988af1157a0c7c1488a830c9e12a400184f10ace55ea278d47105b90c7e57c831f15fa1a2456f868b0d0a2b3c63f8ae8863f0c7c578868b0d0a1cbc2bb431f85222a0c0718af90d122b7c3458685159e2c745749425264217a43598efe852313fc1598a9d0522296c0018a311fd20a4caaa4291800628c435283b105222bec1eb868d13d613c442642918f922b3c35289eb09fe0ccc18f8afd05662a744ae89610f46095c7b192210882110c948868f05221b023e4c6a513d6000c51883b110c51a9634582b3153a13fc0018a311fd20a4c435831f15fa1a9456782b3153a2bec3f285c70e1b1ff43fd868f0eb21b0423187aa8d4b1c3457c8acf09fe) (ReplayFast.packedGroup 6 0x9e4163838d1912088c01e877301521a7440e42c7806636540418b71009e041c60f810d1c3209e429781110c7a0a1e7048d951c1e11b44e7427981ee035c0fe8201040a356c64491490c4635d2086c03304f1020e06d828719e6020c70c862f021a384a097c205025d046e6368d5a810700cc6ca828719e608a4037828500be03dc01f8e1701e22d9c70985950236042c70485f9102a4d64702828d058e025c0498e151ab604ec04142c79c1e01bc0198d9516ce384c08d810b1c1200fc70b8595050a017c59888110d490a1e037828500be00cc6ca80f70c7a00fc70b80f101ae04dc810818f1c1e0f241438c8903aa00dc5b380771c2620442ca811b0216020c7048e15012e2cc2143c0f7026e40840198d95035e1a32142c03301ee1f3c3e580d7032200947c9403381ee1f3c3e580d7021e2dc423b8e11006606440128cf31c86065464486230a5a196a019c4771c22034c06d80d9241e382406b915f183e043c5b880f70f961f4431e803f1c2e33e44088871050e15a42b68e15090e1ab49d88d5b0e720a1460d8203191204c402c8033058e0a346eb91cf1c090a1607b80d901a60ccc19d83371bae3814142805b265a0ca2143c63d19f2204c40f803501ee1f2c3e880f101b2034c91c8cab01560ccc19b87731bae07f47028d5b050a016c143832904064cb425e83c123f2322223bc0d301b603649078e0901ae457c60f810f16e203dc3e587d10c7a00fc70b80f10ae21e2c6ad84bb186248e41018333067632246eb813100ae0b1c14384770dda4c5225dc0d701b2036c8af8c1f021e2dc4069920f1c1203dc3e787cb03220094679819519123cf425d833b1bae1a147a244bb807e385c2b884ba8f17035c06c80db22be307c01f8e170ae2034c9078e09021e2dc43b988c3103a22943c58f3c8eeb19943ba477381ee1f3c3e587d101b20ccc19b87728f932ae43c5c6650cf61dd647e8e148ee74e0470246a596e217e631e902a8beb07f42d1c00302e90e3600181310bf10436242851709dd03de0868e1901ee307c08482798b46365207bc27916e2043470c80d7071a17d4708877501a6036c07b80d90d4a36549078e0904f22dc40868e190c7a00fc70b8cf92472204440d833306760cdc45288b91bae381484d91731c3a1ce43a590291c2917d63ba80d301b603dc06c86a51b2a483c704827916e218f43b985f524710e360c88e4303460e323b9c27916e2043470c81911c86068c3b98c888eeb03dc01f8e170ada38542b885811c211dce06b908c8d4b0434346ce190b4700fc1c2c6b91c2d04be0978c8884f3043470c803f1c2e043c089c6b91b29043613c8e130ee6307c1c2810d1c22019401f8e170b2a15c4707810f1b2a0444704809116622074089410d870a14bc13c810d1c250e163b982791c2603dc08d838483c714b4560411b983e2dc401a803f0c7a0924346811b0b462084427885911520de467c8811012200fc70b859500ca03c479e86650d4a15b470a867b1ab60804113825d03c60fe445e46a581e2035c60680ab20761a923b9c0f70c7a041c0848b711b2a168c81580f704f2384c08381090b46159c7088811021236540858e09007e385c2ca80650c7a14b434ece0f08c62cc423689228acf04246ca810b1c12041c5b8803f1c2e384c2ca80650c7a03c406d80d90076453c03b86fd1022206c40a88a51172159c3d187a51c3a1e6c707873904563e6c8148e050e9638522b3c03f1c2e04246ca810b1c121654032863d01e23c5470a83871ab6024c2b345a39b2a168c5b8427981ee036c2908b7f21d103de01f8e1701b6386c3598e1901ee384c290837309ea21cc79740f781ae036406d803f1c2e386c35b8d9522be307c0878b71006a0454704863d04f2385434e85c701ee38741af8f8b1c2e15c47088e090beb0ccc19d83371bae381402d85f48d3b09e470a80d701b2036c01f8e170d6e36548af8c1f0122043c5b8805f022a38242cb863d0eea0ccc19d83371bae38144ea91731c3a1ce41af87a504fe32dc34e8773116d1dd606b80d901b600fc70b86b71b2a457c60f810f16e212ee31e84bb118509e601f8e170d6e365408a8e0901ae036406d915f183e043c5b8859708fa15b413c90c9103a2294348854a84f300fc70b856d0c7a0364199833b066e375c70291730e72153438a88a881ef0454704810f16e20244032803f1c2e165c31e80f101b6035c2b485710eea3844702848706b2158439c80f710ea3f4c43c881510564aac67c823319e606444508d5a81ef0cdc1ac8065062a473c13c8dd719c61c5407b8233046e356c09a8cf28eeb15a42b889c7090e3842346c06f049218f406b88150d1917d637c85f48e2b20545e0463d807e385c06d84f90c7a386428385011c22433470946df80c233ca352cc89025e385231ec63d09f20dcc31e80db1c3a1a948ae8e108d4b1a9470d803f1c2e14240f3c1e716e11a9601f8e170b3218f427c80f101b6035c5b38f291c2238542778509012e15ac017801f16e247540888107259236547048c1f19e6044c1af806104523eca31ec4f9007e385c7008e1309f6043470845a1905615f6113822909a7356c6018cf2821b04447048065007e385c2ca810f1b2a041c60f8091021a159c40e432d837233ca0f3c10f02331adc6ca410d809e044c2b4856d1c2a121c08684d10c46)))) (q (q (ReplayFast.packedGroup 6 0x1042b784af1132206c67c8b710a3e3cfc0b68e1282e7189404a8e151c221a1c00c8e7f183e15bc4d4416d8c5e33ca04ac687004a169c2ed8095025f14cc70c411180321a9c4d78e1a812b1a1c2d386811e12384c3178cf30c563ce470d40338a6e2dc200cc0951b2a04445b880330032385c04a8d9503220094097826f1e0a08f470d8cf302da146c08a416d82222dc404a8d95004a0644097826f047a33cc0ca8c8904e2035481c41318006057c0c6412f8032385c0c885331f29044600c8e170322044408cc5350cc1044600c8e170a6e386400c8e17012a36540c880252a26023c644801b032e56bc679410fa252023a00cc0951b2a064400c810f02222dc4586880f1e8e0e641384111821e02546ca8191004a09bc0878019012a36540c8823d19e609c40ca846f06963222087c019012a034e10f8d948033006470880d3022203ac0878b711c8645740698cf3012a3654088823f2a55045631a8e12821f00640878e108223006470880d319e602546ca8191004a0c4c5b88195191244d404a8d9501a633cc0128191003238441898b71032a32248e1826e81a7006470880951b2a06446048c89021e2dc40d180d30cc23862087c191004a0c4a069c0951b2a302464480191c22068c2968e18809b03e480780aa8067386472181a31812322200ccc1f01f206440128571003213e427d85091c262dc4181808f0612375c00f8e09067632ac47588251c3a220c1af95e88033307c2b88041093216ec026810f0066034c04f8e150b1e11ec25780030c02009c00c819111fe05cc0a58c8881a70de45b8805f0ae203e404880951b2a0644069886d1026206c40a881f1172319c2e781fd2092089470790670f5100ce0268b71183e2264019410f809a2dc47048c1f0e2a15c441088a9116a230c6558cb306660cdc6eb8e1d1c0a0a0c4ea83750656385439c95fa809b307c088801f009a375c2b880410322043c1848e09195620844138893117232cc70e88eb1c26192c4af8e190c02196a088c191004a023c087c5390c963862069c5990b2e38749e98e1a812b0644012809516e2034c679819b03263864644804b020d042e2b889d281a706448d8809516e206440698c89034203de07b8e18820f14e404740f78a7232240128d5b03fe48049618dd7183e0c2470490931c1d034e0968191012a2dc4025800302da1a2484b4095834a38640cf8c8903220252054c00302e10256310865c807f000c0b9403390362f02012c0251c3600cc6ca803f006b1adc70b4033804a386c07b80db01ae03648af8115183e382404a8c890152213c0198333066e1dcc7028d5b04660a341948203024242ea019c0a91042035c06c80db22be307c0878b71006a00cc01f8e1701e244f486480ad1c2238542b492b28153025464480d701b2036c8af8c1f021e2dc407b863d102a33e40ca81a319e6043470c40958066009470d8ab91ab608cc06b80d901b6457c60f8091021e2dc401a81151c1200fc70b80251c36165c31e8c8501070d7470740338cca020c0198d5b012a307c10082031b2a322408781150152015c18640a981ee199404180331ab6025460f8203191204c434085f4812b009407b87d10cca00cc34186810cfe356c04181fd01a604246ca81ff191204c402895432b4e0f841e093b5078615740cc4033807e385c0128e1b012a00cc60f409581ee020c0fe813b01ae07cc2198e05012a383c8a080251c3608e401f8e1703ce00fc70b80251c36165c31e80352c09020e01f8e17004a386c07b863d01e2020c60f8091020e3654087811516e2382402f80350d663864085810d19e604449ea8d5b0ee602a4707817b1039044638a884e821b04dc448410b804a386c11c8e0e820f00fc70b802501671adc70d4083807e385c0128e1b0067042408c40258c7a00fc70b80331b2a17740418e11004a2dc414283bf0076204c40f80b318ce042a059cf3d020e307c0198d95021a356c0ff8c8900a203dc09880831c22009414285670c7a00fc5b883bf102222940598e1701a6199447e8e15091a4ed434095a6821b020c708863d007e00cc012828516e20efc40888a5016603dc70b80d7027607d46078774820f020c708863d007e00cc012828516e20efc40888a50166365407b8e1701ae08040978d5b1c2a04ec0fa80898cca23f2012c0b30066365407b80d7020e307c0128201040a356c644813b229207d4025868102e9009601f8e17020e307c0418e1118ce208c42d81111c1202cc07b80331b2a17743e787cb0c7a03c406b8e0f08da0a1c231808904ba009415c8cf302fa270a059c0831c2200cc6ca863d007e385c0598d5b021a04440838e09183e01042b8868b1c1e11b4231835d124a2a3498186b90b2a38642918e12821b07f40418e11006636542ee863d007e385c5b88285007630c4085ccf5183e042c2bb8e08816707f40418e1101ee00cc6ca85dd0f9e1f2c3e8863d007e385c07880d9021a2dc4142805f077e30c440a8c1f0216159c05880b31c124e049538e051c2a164c9ac410d83fa020c70880f7006636542ee87cf0f9600fc70b80f101ae04440838e09183e01042b88c670ee6208c412885b1106383c231835d04ba0e240c885c1004a1b7c4e4408381ee00cc6ca863d007e385c078808316e20444083804f1c12307c0868e1916ce14bc70980650b2a) (q (ReplayFast.packedGroup 6 0x182486380110215013670b80f90066322401e801903a638640268e110a0e1824633810b10420044167404d83a638643d18e170066322401e8165090a066c70a856d0b26013427c872b0d66530c70d419b83a6386470b828303350a1e28c8f2885070594446848503ca2dc428c872b235d07960198c89007a006467c80950ad23c24356828682cb074c70c87a31c2e00cc644803d1c2614042ca804d0ada38542c0816483a7079470b80f90066322401e81d31c26148c7948e150ada02ac40e88a505063c5c5b380b31b290a0e2918f291c2a385c70888fd0cca0a0c146c6911c350a0e52c90e883a71e8c70b8033191200f42ca81d31c2215c427d804c83a7385c0f28033191200640128f17062636540dc8cf3023e0a0c70a856d167e18040e94283806632240f28025062606e4679811f1e2e3654297804f007a00642438731056613544108601059d079670b8033191200f400c8b71186238441418cf9012a15a42b68e15050a384c0f28e1b070e4be4143cd5b0cca08920f2c6b70c6a36546798891026a0792142c5151e510a0e70b801916e230c470884f91c0251bc3878709090a1964330861516961f4a13ccb711bae0064a398e08846715ec0ca42258066322410181211022212c10a81e0843700cc6448d5b04062dc407980191c2230c45978e171c32169c10bc533212108561188e0e83cb15b470a809f0ae23844243856901f200cc6448d5b0406048401e8019004a170c10a8b7100ee2044409884b1f2e31e40a98217036a386430286b31c3619ac3c193b103c207941ab873904620ec47f490a30859085e11e802520f209bc088c2db0d0a044210ac23d036204c45df41e780663224102803d003233cc08f81e71072055410a8569181a207432188a51c3214d480b903b1c263c0439594fa842b33cc0f388390066322408f82050492006410a8e11218e386429a81c2842b33cc0198f0721b6073c709896f2a51070e01290d30385079e0198c89004a208460685690ade3844295840103875294a9541c18ad214f42bd857f1c22307c0e18d5b2b9e07020e1c03319120484776834483830704121867b08b1070670980591c3506562d380250a66176a0bac033191207fc09080191c3205d48638b71032a38420d5cc0d183d069601285a7006632244279081034a38248268f42834b089c00c81a4835300641b88e09034b01fc7074195890e013c2958cbe82eb00cc64486b91c2e03ec35a8b2f1c36384462f86ab1c2619942828c6c8153089c0198c89024233cc0548b7101f6228c597884f1c220784096c6650d5502a6679862f2b9e384a03fc10120a9016631a8051236233ca028c62b0c6a0cb470c404b8a423ca201dc03b20c901063178e18807f38741af8e08806700640d284f9007e0164708804b00a207f403f85690afe307c0208033012b33e4079911480ff01440fe803f0096169c0d284f9003200942ef8095183e14dc3da8b711c12306c199833b066e375c03f8e04812b39fc01f4051809600fc01280510afe2ec2028c1a5012a01445b8808d015101460d2803f0a3a384c27c8c1f003233e42998e190c56386c40c88831026207c037804b0b4e025401280511bae015c2ef8569247232ac1998e351c124134908823f048a000ca98817080af1e8c3da87af1c1238741af886480a3069401f80190096169c04a802500ae13e400187330e6a05d42ef802d0ad20b141999238809700fc0d2812f012a06540258b7100b2384470a847b007e069427c80190a3a384c2cd8051183e33e42b788110c56229470d854b0b56091489d40519c2a069401f851d1c26166c02c8e11004a02540ca804b16e200ec02f809709f20264028821b042a36546ad80fb20ca1ad411388111c3622f42d5824506ae03ba028c051012a065409685a2832b00fc0d28cf30a6614740e08e18824b2dc400c807a80b300fc29481a4807f025470b81251c32065470880590d7236540d5812d035200fa0e0c62f1c2506f62dc80ee835f145c70841ab99e6065470881251c32069431785171c2506560928e191c2e066c0928e19012a06ac6ca8195037a4faa0cac025012a06940928499035636546048cf3047e386470b801916e214ec0f3956d0b6a09bc4088841114a1f246ad8fa907da000c89691f9032a43aa0d5c12502f70e1470c404b825a012c0d5803e824b0694092817a811316d41c382431c2a02243544125834a14b411281af19e607046ca8e1703862dc431a8e1b0b2a040c00c8e11007655b423c914f1022204c40a8841024a085c6ad41258c6e08a402f81030126049482c880707721b4c383906707e9089670b81a5046609e400c82831c2207f411242838a5a069213cc095015108ce29c8b7083cf00640fe821b03cd089611081e79862307a0d2c1a5012a19620d2c09527d238620d1c56921a506863158e1a833f11f40c492ed0a9a0d5c3b187392a4a38720ccc62d21be386a04ac0951c2e188470c81991c261a040c9419b8d66386a0ccc6211c32025470b862f19e63024089419591ba08fc817951101dd064e35c86b31b2a3d2470d417b8a42384a0b9d56d0ad611ec97e8812812b0094343809521a652947098e1b02ca18d467981af0cc1059670d81619c2618ac70c40958c4a384404a8e1508f61a1c3008019004a13e42998e1902e605940b08bb1183e) (ReplayFast.packedGroup 6 0xdac3d28e60820f02a470b80531c2203e4347804b1b2a00cc644853d003255b4408884b070e356c090822703fe3bac0f040f98096365405480b31c2d03060298e1109f213ec7948e1281530654009404b802602a460f804b0b4e15fc10b404b8026385c060804b1c25030600c80531c2203e45b8956d103622e4408889b102a03fc02f80a9183e004c22e810719e62244060823d0036356c04982150b2a014c708809f004a20b41ab80ef0b6638742eb876306be38141f98e09021715a490941078b2a00640298e1101f22dc4ab6881501fe017c01286351c360e1c3c18d5b06ae024c117882c81f302a460f8013004a01240e381068153014c0098033191202a46ad82030022031c07c84f91e5249e207cc0330026014c64480a91ab6080c00880c716e238440228019012a15a410d40c7838e0462054c013018233cc4148e1b0152031c08a40f396e2034e1848e08818f585c00940a98026030467988291c3608dc0198c8900c202440298e11008a009470b80f90c6a165c70985af1e52369c27c852306ae3e1c0924053802600cc6448053183e0a1470980a9002208141018d951ab6030467986351052386a060c135112102a6119801280a7004c2968055004a160c05e84870d121342009c0130342386a009c0f3183e16142d880331912004c6ad812101e6307c70c8019004a16047088053018202fca7781fd003e2dc48638b2f0abe20d4063866521b9014e0198c890b02384402285b10026356c090809301e6307c70c8019004a0ccc054801f0092014c2af93b116e2375c332873900be142c6368d950f060d5c18d8e0504fa0c5443a8815101255b423c81531c2d02a62c08e1101e6307c01280bd03fa034c0198c891c32004c6ad81210032431c41c86b91c2e043c12280a8802703cc60f80250342386c33d8243002607f460781f7003600bc09d80bb22f2290a009c10b1c2e38640798c1f0342386c2d8867b256a38442838033191218240228243004a027c077801902da33cc08f90c7106a20fc43888990c5e384c78495bb0ad212bc0098175249a084408941758e720d5c2138325062e38120b6c0f3183e068470d8b4904223654085817a825b1acc70c410b8cee00940798c1f025a386c2bf8e191e12042a096c57f013e19ec12186ad0f4200bc00f86e71efe02fc8bd80fd1fd903ce0d08e1b03c603cc6ca81a11c3600cc6448205002238640548245021e20e40ba410f90b20692079ce190066322400c810f16e203cc0e98e130a0a33e40b68d5b04062cbc1128011025a38420b6c53d0336386c33d8f1f0a7a066c70d8e1903a6384c00881fd169205b20e9c53d021e066c70d8b7103a6078e1c38d5a83a712340198c89040622340f2410f821e1234781810f0b5e38640198c89002207f41018d5b1e3233cc316957f1c35043e7098e1903a605b4012823d0362043a0e9c5371c26386400881fd1e3205b20d0c53d0337386470a819b0d66385a08dc033191208f4120811b1b29066e70c862b02a70dbc709410b8c56384a02dd0db1c25013602684f91bae0cec70480110066322401e80190f6a0c242ec8b710ad203cc605404d9bae0cec70480110066322401e80190a521ed418485d916e215a404a4011833638240a98b710022042c02d8033191201340908d5b023e33cc00c86f90342306c199833706f506865b8805b0136385c27c8e010a1a12148588e1909e646c48e48615160d066e17e810b8216054e0198c89009a047c67980111c2e009418981b90362044c70c410b82162dc400c88da821709e45b880331912013408f8cf30242356c120811d1c2e03e401e80a10032009471a904d00ea204c40f91ef1c2a16bc2d88e131c361adc3158d9511223862026c011009a385c0198c89007a028400c8025021638640cd81d303422dc404a8cf9183615a440983331f2e05540a9860107a6078c6eb82791c6a0a6c1b683ab050626c449a89e885071ccc2ac41e38df23d520d0c01103360a1c008810b1c32066c0198c89007a006470981e30ad20a0c0aa883510960684243803319121ab497c8d5b0cca0854958428383c615a4008804f0336121c300853109a1078e70b810b1c3203e40198c89007a006405588211072190c0aa41d38a022234709419b8216385c07c8033191200f400c8e150ada02ac410883902aa190c70c410b9c2e03e40198c89007a00640858b710336385485491ee8337042c5b88011009a385c0198c89007a00641428e01012a171c0f1410b8c82004424c8e170066322400c80250a5e3c5c1898d95037233cc0448e13021638540268e1701f21adc70d83871ab605942e185c7158105960198c89007a006405590351c1d042e2b68b3f0c66182a044c0111e2e365470b8b67016500460268e170066322401e80a1003238446188c6716e2208440e8839108a229400884f909f6141c7098e1902160dcc794815502a6387470a858f0c0e40a439d8711038e06e46ca8cf32086232a008ce171c22319c40e88a5104220e400c8c3116e215c40198c89007a02840b28e190022180408581530336384c2918f290cb638542c781c711fa277434882230112386a0cdcc671042224c44f881d0ae20244032847908ba12c440182992371042e0198c89023e0484269401198ce208441c80f9007a042c008815482cb319c410883901f2))) (q (q (ReplayFast.packedGroup 6 0x375a04ac0131c2a00242cd8e130b26385c2cf8e1d0a3e0dca03fc0331912386430482490026385400c8cf3039e047c961804d8226307a004c0531c36002402680951c2d01360268e1d00a63864004825f16e2042c27c8e0f0456386c12480131c2a025c019802500fe384478381cf048a438400b8e131c0a4504032883111060c0c1848dd7166a382203fc04d1c3a014c70c800909f213f41b98e128013013470e8e0f0456014c70c8e1b0026385404b8033191200940048b71006e03ec83280891026205c1ae9141103e216c70480170182090c60f86b91ab60d1c70b81ff165e429470840099c1e042c004807f06ba034a004c0531c32386c0098e1500663224030800900ca33cc70980bb1c2e043c70886090ad6045205dc0651c2638640198c8918be147c86a8e1125821824496407f9c36013470e85b91c1e08ac0098e15012e00cc6448025105620c445e881f110621540608c1f0132012403f81fd03fe02ec6ad8333048603bc1b88fbd1c1101fe11580131c2a025c45e8855003201fc06940c1845600cc6448019040a0304619807f04ba0ccc704846101950136707822b00a6386470d80131c2a025c0198c8900321d641b581071c22046460f803d01ea0814060804d0112317c709806508fa3ed48b084eb10aa01fc704408980be0492026c1071c22014c70c8e1b09f201345b885050111013608c8c1f018200cc644820501ea041c7088e0f06d608ac70d80131c2a025c62f8e1300ca20ac40f8303009a30ca08cc1071c22014c70d8025023213e404a8e170b5616242ed41199c1e0dac11580531c32004c70a80970066322408c8b7100be00dc07d81259f0e419208cc1071c22014c70c8e1b004a1ae470b85ab0b12438a087c51921c1041e707836b0456014c70c80131c2a025c0198c890032182401d8b71020e0184004806519e6384c0898c1f021e04542b4856b161a385c344851f125904560098e1508f600cc6448045003212bc4478895114a20ec2a581550cca07f40ff8f591ab5043e0298e190a0e043c70b41138ade2cfa083c0131c2a025c0298e191c1e08ac1b580331912041c2838e17021e307c07a856f2ae620aa087c4f92b42386a083c0131c2a025c0298e191c1e08ac1b5803b16e2041c085c10101a5041e0098e15012e08ac1b5803b16e211ec0198c890c12011400c882d1056458441c88931fa6215425785690ade307c0248b0d29de07f4199807f218e3824007921306ca381201dc05f0a1603ec7c3803a812b386427c85070a023844044d0e11c25014e70d80131c2a014c70980650b3602540448e171c020c247048e0f0026385404b85cb01673094598887a8113025470d8089002638540298e130b36019404b8033191200942d585db0bc215a405992790afa1ed43d78e091c3a04041af882b103e303407cc58b183d02ce70d85ab0112009497740959c3602240198c890032009404a80b316e200dc07d80771026207c07c85ab0bb615a42c481aa81f300640198c891c3602cc5b8803701f601dc40d88b91022212c4208815012a004c70a80531c26166c03280971c2e030460f8055020e33cc08f8229030222f407c82431ab6383c2289080820f386c04a80c1183e015470b80531c2600640198c8901662dc401b80fb00ee204440d88b9102a09142ee80f98132004c70a859b08fa226c2738065012e009445e8357010603bc70485b91c3a175c3b18e050216173a059c0b30182307c0448095004a16342ad915a818300cc6448205002102ce0128095062606e46798089002638540198c890b56176c2b48589183e03d408340958112004c70a80531c2611f42cd8e110166139c060809501f604047048fe109d5025606085ab002638540298e130b3611f40448e11012a215c4218813006632240228065012e0064012807716e215f4415835701f233cc08f8181021e026407782431c1e356c2238fdc821f009406085ab003200cc6448e11008a004c70a80531c26166c23e8089012a204c03b8b7100ca025c2be882b06ae03e467985db0ad2307c083c20502ca079a07cc24503723f1a060c0131c2a014c709859b08fa022470880951166204c05984e700ca092404b80191c2e0efc081856b1e2a2dc42d087a30dfa00cc6448045002638541ab87631c3a16e43cd879f0e7201ac37692bc816702240098e1500a6384c23e859b113a025642f88a70066322402280131c2a00940548e170b56176c2b480950a9502a642f88a70ad623f404ac4b10cca1bb403586a6811314b42998e1109f2004c70a80531c2611f42cd80191c2e040c2b5853916e255b48a788111036205437e889b114a22e447e854d07e619943d1875b0d4e38743fb85b90662067a029c2490a424cf42da84ef003e0094019804b0cb2198434086891e761aa405e81cb0486307c5048088809716d428d85e10e5643a2009c0331912004c0258d950152307c10280112c2e02a460f804b1b2a00cc64482050022014c7088045002600640ca856903822dc493c8094815316140258d950152385c06085b10165030607c80a91c2e012c6ca80130066322406081071c263c2479492a70cca148c6ad8c6d16e1041e0838b7129de0ccc58681fd009202a470b859500ca03e40258d95020600cc64483871ab6024c09082270d0a158c7078d091c0a1d2c9098e1d1c12) (ReplayFast.packedGroup 6 0x6c708801116e2005c0098e15003216a42da8e171c3655b440886910795006e00b848521b613bc70b85b51c3604b400b848509de23aca3780091b2a006c08681b520f2101c797401b802e436c70b80170b6a386c679823700222dc407f8e1d00be004c70a8097003620548338e0e803700445b880ff0066322401b801900e900460088e19002e006c28c848500123654012804f011e06c40cc8cf2803738440098e150036385c0088e190a0e00cc64480450c1230bc3328193002d004600d8017001236540198c89004a148c0e392c3183e004410187971ab5006e0048d95018e005c86d80170a3e16a40048d95003633cc11e81b121e5006e70c8e11002e147c0048d950606375c00d8c1f00922fa200dc0331912047c03080131c2a11ec02280091b2a025c013801b0029009e0098e1508f615bc0198c890c12011401384b3023e00246ca80190532055c00d883c804f00246ca88970037220c3168e1b00ae421a00bc0091b2a005c11e8e13004a00d40138e190c56386c139826f007e385c78f91390d0244b400394ad0012365411e8033191200940c791c90036356c3418203017a307a01fce13004e386400b80091b2a00d478c8b710a0a00cc6448037004a18ac70d80131c2a006402680ff1c2201dc409881f007e47246ad8daf00a100fe70980271c32005c0048d95006a3c645b88505003200cc644803701fe01dc4088813103e22943158e1b009a3844012823d04de060c01f80519ad6307a01fc0091b2a005c11e8e13002638540198c891b5e15b46ad92f32075009e01a80091b2a005c11e8033004a22440da8027027204dc098813e806b00246ca8017047a00d40da803e80830f1470c40358012365400b823d006a099c01fc111031900d67098e190c56386c0fe80091b2a00d460f80110d0a3c7a01ac0091b2a384c70c862b188a386a00bce13001236540128cf3002e18d43178e1b1c32071c78281fd006a14e496140358012365460f80c70021005e0288b71002e33cc0098e151c26166c0048d950c6a18bc70d8e19047e00d427c8e0109c2421c78f91390f4619943f58679007e40ec70e87b1115900d60048d95047e00cc644803700263854709847d0b36006401a8e1701fe01dc408881b1136229445c92ed2076153402085ce806b384c0048d950026385400c8f1f006a19942c4903b183e22a440a8cf880a300cc6448b71006e005c67980131c2a384c0048d950032384493c86351c36013470b8f1f0cca40ec454881500f501360048d95047e004c70a859b003255b407f88111036453c45288b9205223f478a80418eb61994a0b8e1c806b009429994a4802f33cc0098e151c2600246ca80250ad2005c70b80351c2215bc60f8099008218d470d85ab20be177c78e8405072901060048d9500923c8c020403599e6005c70b85691c26010429381c2802f15a40098e15001236542b6856b183e384410f84028013002401a8009045a004c70a80331912006400b8e11008a014c02d804d09f214d428d8b711c2603ec03b8815031101360048691009a014c0098e15002e384423d803319120114004859d045a00640418c1f00de384c03f818900b22054453854b094601dc0288b7080df0094037408388f615bc60693d70a9501be2c590d280b3014c0098e1500121674116809700ca01fc415404d8066322400b8e11008a00240098e15003201346ad812103fe199c0378154809b014c0098e15002e384423d803319120114004859d045a025c012804d0bb217842b485a91c26019403f882d112612bc02c927880ff03ec08080f2809b005c70880131c2a00cc6448019009a0904a0e8cf3023e044c07c404d80b6005c03f86591c22004c70a803319120064012868103ea1a1c00d811d017a013203fc0830d1201fa041c0530066322400b8e11008a004c70a80090b3a08b404b801916e203ec812407f83ae016c00b8e110026385400c807f0ba6086460f856f03ce06e44d2407f804a323202dc0131c2a025c00b8e110012167411680531c3200ec5b8805b1c3200cc64480131c2a002400b8e110106356c04b859d045a014c01d8b7100fe090431591c91c2616a486a84f5091e474c8aa95b90e39020e09081ff0cce32e4037cbb31729014e0298b710012016c707835d06d638247f08e1c80a30024019862b00b2014407b405b8a3e14d40b040538012014c28e8e130c5604ba029c06f002e014c93c85a909ea1c2c04a4053802e01bc0298357006638440048249004a020c70985a921aa00ac077805b03960ea42ed4083803203241ab80131c2a1674012914f0c6a1bf467980831c12016c05d85ad0f660bbc0b4806a817738743b1803f1581016e0098e150482334408d405380121ad470c403f8f6a1ebc01f40178012005c0098e150012167411680970066322400c805316e200dc07d805b1ab60904812809b004a0d5c07785ad012b38741b58e0e80b72dc40198c89002638545b9800880a7002478381b91c3218ac02d401799e618d402d40098026385470d80090b36164c7098e17002e317c70840179c36014c0098e150012166c70985931c2e167c70e82d51c3200cc644809516e200dc832881710b6204c42f881110e203342c880250c1211ec25785690ade150429f8c1f18da02646ad8243002e03bc0678e05035238240fe91cf2462)) (q (ReplayFast.packedGroup 6 0x54c4ca819b1352069400b89b119b606aa0d2c731130a000c4c48d011361054e0cd89a902a626c40d48247034a336c4db81ab8e6a268a0d4c0031312054c0c1819b1fd21af414995551116263c22282df13724e2c7848fee834b1e8c0c1819b1352054c4d889ad08c2091c70689ab0d1204fc3a892ce82a7066c4d486db02a60a4c0dd84990e6226dc17987331345066e0ca89950d1625e400189891fa2066a0a9c00302a5068e921918c83431a1c8f3419fa372091a0cac68b0329067639389b0832b06540cdc687135506564bc8003131206544d8932f130a06662108e48832b000c4c4814f09ed064e39889b683071a044d58461000626249f5865d0d0a060a0c7d44324c2118c347818da18a1eaa0c1c97904e205c46bc417b8e4e091a0bbc99d027e119a0bac33f16ee1d0a0b9c9a9136205cca2689aa82e726d402cc68100b105b651389bf014e27d20b5d0cf20bd05a65548f0d156d059e0f8829308420f52089d32f1575025e9668675252101ce345807281270c8421c4091812225442f78093012e19c2048c00301221a144794091920e024c048868122fa2522070c4170225037e4c490091329027e04e809f01be0384689416593c6095c54941618c3628820acc07f1359055e52b8ae715ee3f6453f4155813e12fa0a9cfe9131104fe30e82a08017479c005413b847e06f209cc23f2a7d04c67f4899480ab135402a835482574f6c5f941278b8e047634b903281cb1f9c0ac4089800628d201dc50321860d22007c14b23c5003634b87d90fd61e8c09885c727ba2d3c3af87650ece4984a8287f3216a1b04325864908aa09548b8811d001a075c2148201072203948b685e50be214f42a7867f115e2534419400d8d2e04c42e387d927ba2d3c3b2876724c21fcc85a86c10c96115412a91710fd61e8c3af8649023a003c32186412a0a07f4213800d22da15e4105853d093200ec7e7847b028256ac31f81390a9e17948a588af0c4e19fc4a18832801b1a5c09885c70fb24f745a787650ece49843f990b50d82192c22a825522e21fac3d1875f0c920474007844503fa109c05280a711d20224006812702560394314813922962d447808d7e827334ec7808b4681cb18fc07287c482571a5c93086490ece1d7c3ec87c3077618fc7e78b111181049e2f983bd0255003e0fe84270272029c1008d8322963514006c00d1f6e21e40078127062a10c209cc5690af2316c01d8b0d177104762b481fd084e332ca0081390d5e16c42da811d040215e424c803b1f9e314c5868bae823b047409d914b1b0253fc6bd413b9a7e53fc69b411d8c5e3edc6bd811d03e504e62b48243048a04e466780612b563edc105800f024e029c88f413983fa07fc100839118d22ec45f74131826204e434186972a0a322c55b4139a71e04de3968246826b3fd40ff9008826324fc85a95051592061c00d8681158d04be34b8c8a825b171c3868464824b0d6413e9014823f1d6c93992891f221e9c2f385ef24ca30ba08dc6930fe9032e225936b08ce0e0c065411981c6028a08ac29318e1044e32f82c0822316f4469410f8fc605aa086c7c714c1042e37384b4820f0cec73641038dfe0fd207bc425061e3ba2066ca491576033407b83c70e4e2b0c55f80ffa38e091a07dd3ab048d03e65478381141503de066865f01ee2b0c54786970d0e1cc42ac8689207e1b0207bc65f01ee106c5618a8f156a518c4d140f7a7d219640ce8731074d03ce1d893c70d02034ea828ab6819b1cc456080cd157e033eafa8ac2819b0334398828b15822a3c17590d90db62b0415b81f90df61a242ac81b6819b0a2c4f08a8f05d63d8a065c3af1fca4ba484c8f530b4a08b496840c986d20e3a063d28f094a1b1417940c59cfa10ba060c29b07020d0c1ed82051a5502ee5c7958c815335a42348aa2812b115c3d4408f96061114551408393fa1944503407b930a27d40a58a10809f013c5154075919a28d202bc07500ae01ec128868913cd01ee39a807515da1904343807a80ff491c4f3407ba8862b2203ac0750c823a5203ac05704a2195c344861d11ea3d5c68a89c480df53e4155405f81fa496a027c04f144d016e51589e724962952019c03313f9016639c88c680af1cd4029c657136e190434089ad0d22498434389a880a3487c8b5404fa0c628ca026c177014e55c2025c9f514221e048f1404982ce26d2020c003144900fe3748a1e806f26a496a8978806b280c50e8445140d00ce2658a56804f2a9412b89f0804b1e3402e401b8fb21a5c2f38643229a3dc4a6587ef0fe608ac081859906d656ac31d4019a3ce571200bc2b703e1004e05a835080230e84a8c92910fca1e1c5ed8cf1047e103c2e840098012005c0d780331912006c70c8609003200445b880131c2a005c004803709f205cc28e8e168037002429080168013004400b80091b2a00cc012802709de00ac01780351c2e006c01f8e1b047e421c0258f1f22720104139826f072e031200dc0351c2e005c00d8e1100222dc40048d950a16386499e85d4807f00cc644801116e200dc00c807b002638542ce803f0036384423d8033191200445b880371022204c452885f0962152c376866500d6144a01fc0351c2e005c01281a2806b004c70a801b1c2211ec0198c8900222dc401b80190a1255b44088813114a02a414688fc804f) (ReplayFast.packedGroup 6 0x91a0d7c26703f506ae8b486c082e71054123407f80fe2bb4577817307d506a69108a9682e71cbc55b4123814e39ba06ec73100d502e63e5843521421f8c3cd87ff2a76495203fc0dd15de036c55b80b902462bac03f8a7d02e61f2c3f181a1886a067638d824682e70e64971847282a71b0412487ab06f211ca03fc0db156e048c57583b112a61e8c7f483d70526010c0a9807f006e52b452a81a115ce067409b415387620f5c3448ad90296124401b412392a6000c3d1873315ce032453e81231592171c7f482931c0e3c9c050841d1fd600dc56c868900b5048e3438ad9076239240d740c982e60b4c06440dfa5a600da05ccaef156e037406d812302a60a4c0d48a7d07620f5c54b8153052606c41aa80df0172279c0c2c14f0d0e2b6206fc15305262a5c3998ae7035229f40a081ab061e06c41aa831b05320a7c564888b2aaa45d42218a55024206d44f38b0d028e053c06f8ad90836015c0ea81d12b2a06148af41b5812202844a681fd03c2213c40485c7093e15e20d8c3792442279c3459395159106ae1a7835306f24e549108ac90172279a0d4c73315ce0b4c123842f159238340d48ad882a73fa40d5832114f9048e55b80dd01b6054c09141ab9fd2426453e91c114a9048e575812315ce06ac56c8b2b1b462b240d7c68b13cd06ae344812315ce2a5c4f391b9048e3fa41ed8a7d028e426406f936f14a9054e5758ab703560c3c0a941ab956e0a4c575872d048e1d6c0d2d21d0f510676944875b250249cc3d38607185d048e0488aeb129a0ccc3768727048e4f8c187819d14fa4a048e08a55075e42649249273008609f41528123090244ba0cec7a30e4e091c57593e3061e1d6c1d88fe907ae0a4c0d0868b033a2b220d0c14113ce3f440a38ad900a6586a0cec877069d054e9f1813681bb036c55b873301b903be156839e81bb2b9c509829b237204da06dc0031455002e001865d001503663fb874e817f544424580ee80b3029c00c404993de27b43ae89f0806f00dc4da80bf00b2012205fc6870093000c02491e7237a26aa024c0bf006e1a2c3428048817f02fc1878037136a03644db873101b9036605f830f006e26d48b393e302f626c205fc0df133a02fc3df80bf01b2037c81e899c81b3037c4ce80bf13620e6401b89b51356000c4c48b2b13520f6c93f91e6817f00dc4da80031312261405f80db08ea0ce406c40db806e26d400180db0d7a1d14098c6cf02f5036e001898901b604c206ed167136102fe4c28037136a02fc14980dd08ea0d0206ec29301b700dc001898901b3028c8f383da817f054c345803702a6036406e80bf0d0a159205fc037003e02fc06d86850ac5037601b80dd136a028c23a8003182a1af40ce86852821067639887511851037605180dd065e03b45ba40d9806e26d40a980a308ea000c06c8c19184e1af406e832f248a1d44ad48c5681b300dc4da8153014611d406c8ddd006e054c06c89a9136a028c23a80030d7a06742dd8574833b395c398875081b3028c06e832f01b24f3a0a9c985006e000c8f381710032054c0ce86eb0186507c06d801f0ac2321c19a8c98833b16140ce4153800600644c28153033a160c1a08037136a000c6d286bc833b000c0b891e7190e1af4399866327d6330a0a9c00302e2479c01b86eb0186036406d801d003e0cac2b08c92810b2f2c0bd4037800602141498989006e04c2042c085136206ec24c819d12f2000c4c486db02a626dc0c989a9231a4faca9789aa833b515c0a989b7010a26c40018989006e26540cac3b12416064e2e381bb093223040e687a6806f054c4db80df133a06544d4905b049200dc34493eb288500de4bc8085136206544d48153136e005c0c98985006e0a4c9ce807d0681064e36d81bb0e66126417989a2810b000c4c486ed010a26e40c9819d131e06844ca83270d7a42620d0c19d131e064c4bc8003131206846f289aa83431a0492789ac833b02144dc80df133a000c4c49541048e3404793898483271a2c4d48193048e383434489aa8327021459989b883074a24123417385f202c61908b5f2a3602c421c824301f90256190947f0049021606f899d00062394042815f131d02160488153136e1fac06f80031312237c0b986e1048e021497b8db9275a340404a417382e626543bc955e82e7000c37680df133a05cc1498d9d0d79054e0a986870006262439a89a313564fac0c1952f0d1625e20c1c73105a105ce00190991311054e398872b048e1cd44d489b119b6268a06fc153030605cc3458153030605cc34380de82ef064c1ed40df88c2000c4c48153030625e40bb813f08d20d740b9856901be26ac8f38da303273efc73641838326037e0a989b5000626240ce89b10306037c4c286bd070203046308979014626520c1c19d13621e8c0a989b5030626b44d480491f221d64365875b048e57bc94c40df81be000c0d040df833a26c4001898902a626d406f9249131e4b6c12387e705be0bd20cec003131206740d2868b12f206841ed829303bd068634581a0834b054c4da81830092066a0cec98502a626d43939403048d066e940817a82a70674123819b1352000c0a98995034a26c48dc8e0d05261af44d581a98d120bea0d2c19b135206944db8153132a005c3998619130906760ce819b034a26dc4d4872d018e268a0d2c72b048e))))) (q (q (q (ReplayFast.packedGroup 6 0x19642088f130dc503b6076810d803a3d3a084c00108e103b62f38057075e1f8c12387c7093203b49398ad10e661c5c5548f1303e503b624c8057003a128c07681bb0e6619642ec855906023a92076c5e7075e1f8c12392730e662afa05fcfe9150d022e04594bb003a1f9405f8a51149a4444524860b09561ccc52b40bf8faa1f8c123805729763a4c045801d017e2b6456d8ac70d2249843988ae2817f022c3f580bf0caa01fa05fc057075e022ca5d87e3048e00743ea87c70d2202fc56580d901da1dec3a780f18a7a3bb2076d26115e9036607887c4817f015c1d7808b29761f8c123801d0faa02fc39987c50d9e2b448888abe817f022c39987310d221f8c123801d0cb23c4c06c8aa924c22b02045c7e3048e022c05f80f100ae00743f280ed14a23dc434586e881e31b1c3678af281db015ca5d83af0faa1f1205fc08b297600743f287d50f8e1fac37687330cb202fc55a807f01da1a447ab860b006e12648de863b0df605040bc83030602074205fc7e3048e00740788731017d03c69328ae10e322baa05fcb5715d9022e3f18247003a022c05f87330cb23c4c3988aed1582036627087c70d223bb429e80d91db902fe0458057017e03c48de868b1b8103c605f94bb003a1f1c39a877b00d61d3c29e8eed26d22b9a05fc08b0fc6091c5718ad90e6a2d5c035408ba976015c3f18247003a1f943ea80bf14a20ebc04591bb15b5022e56c86910f461ccc32c8ab508223c4c2e58edd01163b6a05fd4bb00ae1f8c123801d0fca1f5405f80f11bc603f634589e881e31f543f2801d0fc6091c02b94bb017e1ccc34580f11bc6279a078c69125b203b46f289e081db149452b40bf9bc63a4c2f14057803a000c5148057145e5134513868b000626fc03a8683145501d634891fd1bfa3dc202bc00314521f1c02b82b70e661bec51284991ea1015e02b8003146a27d403a8a2307021ccc8d58a2480eb000c02b8a351452179c3f18247003a1f1c3e58075017e182c24c87330e2e3c4c51281f30b9632d41078a2a817f000c3e5905b086e00040eb868319be28aa03ac00313ea28cc03a86cf0e820c3c21a94b480af000c02b8731145d015e0018a29003a5874994402d8d2a46f200ed56b005a00746b287e3048e32841368039000617243f28067075e015c54a91b905260a7c08f96290172555409940b98f9645e202bc26d00721f8c123928904da00e400185c90fca019c1d787e3048e1f5430191ba805b00746b2905727d500761368039000617243f18d01048d0006000900b27b600041359559005a02fc1238267295a002c12480030f9610d421b84231fbe08dc82b830f239211bc0ae80ed02c61a8c5f2832b0ffe1a0400e87591aea0c240e886410cb214b402b8ad3146a370420f4057a8864eac568402d800209ac13395590016015c3e58435086e42840fa802d20ae0caa02bd3db0ffa1fec9f6813a8003000434480012ab209bc79b953f022e015c05c868128c902e67be87cb086e1cc4839873509ea01ac340953d07fd015e79b800b00021a0405c92e2800300049e8821300021ffc5af837517aa002c0018f3702e2479c3cd87310e6a17ea000d3db0006057c347800b0fd6000405193b907ba1fec3e58685086e52ec0eb82111b1616dc27c866d00fd000683c80370c9619749ed9559084e000c3f58461209204e4137816b02e2479c078810902b631ac64d8b2d198a018411a835d0002116c4438889102a220406895d10b7e0e2a005cb3302c21a14005816100ae2dec13080fd0219058602b800b0846105c01b8249000609bc11f901102c228d451381ad137d015e0058423082e41e401b846b0006045c91681bf146a287c513864b0b8e05f46a186610cba1a0402b41bf801611ac08b922d04d2108c20b824902c300dc0b0864b037e510c53141bf8c96492ca2189ee82c3293492589e28017090c0b080030d0a1a040b8800a82c305843f292e282c3090c1208003006e494439b84f900ae09543f5807f049241e412e81bf028244fc0b0821d04bf4b1c4df425d861211ba02bc0570cb90956aac82af0c99058612a8a1f02c2332212ac1471eea492c51f42438482090c39a826b04c609543ac80fd12d64ef44a04255a55e098c12a83fb072611ba12ac2630219091653f829b1441090e39b877b2616058c84842418e620a2c399824704820a9c2ec8559084a46247548eef211200243818e9684831ccc39886610bb215644d38ea4847b1ff42dc87fa821b1fec3ff925507c6043202ad36100a908de21182372ab211c211bc42320ba11ba119c3810f460a0c3d64107820e0f6a117c7dd05c508a634b8ac2844f19247b74225ab320aa4a91421b8c9e2b620eacfe525d2169422583af08ca119c84c8f53020208b40ea42178d224cda10aca55040b426451541fb85be4144a7a41f985860ac415d41f38cb22faa0e6d1e71905032e0e688ba8123024406540b3812202ca0f3c09120dd006e048801a8223024408841e5812209fa094c0910251078e0488fa283c302446a041df812221ba0eac09125a1074e0488fb6839f024440541cd8122201a068c09101a1072e04888bc802b024400a41c7812220220e1c0911f1d07060488f88837b1764267855909123a320dccb25039600da07bc5c7281a064c3ac829301ed06de9128192836b108c01b41b1aaba) (q (ReplayFast.packedGroup 6 0x284c4f38169014e056c3f5807f22da14f43939269048e1d643ad918915d5056e577873302b505f6399804080b706140018a2b13ce016c01b817d029e2b6421182a2830b279c0018a2b030a05f652a8003249228aa0b4caed01b605a40b541738436451a0b5cad913ce379452a416982ba2b9c39586871592058e123816199b604e20afcf7d048d05763988aec82b71b74020413b8a0e010209cc7350081045e9448136822718248044111962e2b8207cca8b15121d7454340d389560b72067c00302bd0336222888a81774b4c00d40958bb23aa2035c7d70d8e0b248c8863125d1010602080d3012a2a3c56080bb00d62b0c06780cd01222924abc8a7305d6222a048d33b012103360698ac1019a044c05d806b15862aec55f86531481033e0698095158202ec55d8a0b01f20a6c06740bb819a2aa40698ac1012a2a3c08880bb14e63fa4445829305d64d243f28559032a063c08b868127d1045e55f8aa901a62b0455b8653284a4a04079c49923e2091a05dc0d3158202ec4f08111019a445c079411381761a144f04111812a2a3c0698ac11416033411940f3957e02ec4f086850ca6066a067cfe9067a13fc53940cd81761a2c4f040bb817603340798ac2819b034c56080cd157e01ac05d8fd1156a1a1c09c40cd81760ec439c8e49156a1a1c34081688177034c5608a73019e29240888a0b2af2470455f830f01764f8c12340bb81a62b040fe8a73019a01ac0678a490222282c96687e5238255e455f80bb063a0c3c1e3893723a20b0c55a814f0f2502ee3ac875b1002091c36c80ba819b29cc0668abb1586044450580cf14920f1c0698ac12af210d43398abe819b033c37680cc8223034c04a8a8f273e2b02067c0d3012a2b0454780cf273e282a067c095151e033c0358ac308963d8a067c3af012a2a3c0698ac104ae0f54149846903e20de455f8727033a0d3a04ac0d5144a02544f080cf1416044455a81130dda053c804924914e604ec5244111819e282c06a8a25022229cc0ad8681022e1b6c0888a7301aa28940d1809513c2033c5058aa9014e045c4ac811114e62adc0ec80d5144a034c9b9803708462fe40fb92e10ab230f208bc11114e602544f08abf0d0e2aa43408777156d04460698ac1019e282c06a8a25012a278408b8abb027629243438aa9273a06dc088413b819e0fb407780cc822f035451280cf2862282a088c6810ca5033e06a8a2501a62b0449b80cf157e0444561806b019229cc08b8139832a2aa208bc0cf157e24dc06981111586032453980d5144a02544f086871fa22ad2088c7eb019e2afc04a89e101a62b0411487d9001a29cc9c781730fdd02563458095022e2afa04ac1391576044453980d5144a24dc32f8a49012a4b2c505409586420c14a3e8293012a067a09cc0d315820354512813b02722afa09dc68b022f1a145548739022229cc0698ac1156e194c9e18ac30d12126c2f48ab48223034c56080d5144a044450581170276021455f413b81aa2894088811701a62b0409cc28b149206dc3458aa8822f056c505411181aa28940698ac11fd2033c1498abf0d16381c55485590142064c2bc86890911033e0698ac101ba01ac06740dd8e4e067481e40d38272471409c8a8f01a60f1c08b8ab7126204ec4f0825701ba1cc40358ac30d2645e455f92cd1ec61b040eb844f288e19bc234854503c9037606e8a0b151e04ec4f08117156e04e40018a2507da24c45618693019a095c14d8f630d820f6c1ea844f089a05340a187c10f7a0ecc23486f50fde04440f2413b822e2adc09c8003144a034c1e3813b1416028c5ed8ac30e621a4c55d829b07aa1f0c739866c827704e40699579022e2adc398806b15861a4c09d868b0ca504ee08b8eeb156d04e6020813914921cc40358ac30fb6045c55b83af02763fcc55a413982721cc455d80d30d921b1c55f88c9048d04ee09d8a490d1227849258fdf006d04ee524873100d62b0c547844b0fb6045c8538ab6827329243988abb1416000c9658a2481a704ec3988003144a04e45058a73022e01ac56180d313c2057480483a105b21a2430740d381a629ca0aec06b05d62a3c5398003144a04e44458a0a8273000c09c8a2482b7378455d413b8e62509a09cc73115760a6c92e411f8d9e08ba08bc0410d0a1cc455d8683155227848f08a9081632b8404dc003005a28ca04cc1050381017e049832101320d4c15a89f30736026c02f4099813202c202fc1eb03d2017a039c68500e5015e35d8057224503b636986d10ee20052045c00120b5015e2e08720803b022c341801d0fca015c5288a4d22ae295c39993fb1491015e07680570fc62b1c1238735156a336c3988ada821b0004239405781da1cc408b811f0fc6091c2f38057075e0434255927315a1047e08b80ed0fc61f1c3bd874f21121cd43f18247003a1964267806b09123b4466d8550822f015c07683af0fc6091c00e87c7022e1dec3a790890e6a1964267806b0912103208bc5e7048e49cc57940ed80ae0ebc045801d01da045c2f383af0fc6091c3ea811f0bce51346f192ac823f46ec565411795b62b1c00e87e3048e015c57185c70d8e25143ea87a70ec61d848dd944324c21bcc94493950be617c434c8047053204040f140ed8fc6091c0768ae3022e2b8493287331569045e3f1801d01da2b1c57185c70e66) (ReplayFast.packedGroup 6 0x2060018a2f0d160014005868915b631bc26b89b080df03640018037145e051c0378081000628bc077821a80df00dc0018a2f028e07f40ce821514fe0004037419d806e000c5178081828e4b9a02cc1af13d202043c7800b1596000c4ad810f14fe0c9c2398237142a507c02c410f800628bc7e88ada8103020406cc1af13d102060408a7f15964d740088af5003a1fe4347819c81032b2c0018a2f01c60c9c08487fb13d2285421187cb014e00dcaea8436802302043bd80d90f8e1d3c29e80110d062b72008c08101b2007434489e90f8e1dec98580110e9e14f42dd8a1527362b2a06cc8d101031cac06c8a7f000628bc123808115e50366008820f000240c2008c3a1002211cc00086830d0e007497140118022376c0058cf08023000c5178a7f15e60044394824701031b3c040822f15b5020634080050d220362008c01114ae000c51787390082089c0f38ccd05122aac04083e5051e17940879317048d089e00e87e30d02091c5ab800483cf256c1808dde81b32bcc2f780d928be079c27193330d0e00e20f3c5690fba255c113868715b600e41bb8f4f1a7201140f383b303e503663ee85ef01b108a6001821d8d0a27a4517868103cb08a456d41bd95ee11843428021229a1a0401c41b99c922b6a0cec03924c1016e53f8a15035e2a640ce805b136209640dc94bf15ed06e610e87e504862bd446881e4835f0a544d886890439016e50a8a99033a2eb402d8a2f15ee0ec47f4824109d211920ceca9914ae000c517891d1fd1016e3f58a15084e2eb451783b11fd2016c54c83ef033a119202dcbad159628bc20d90090282109c9a68af50b8e06bca77805b126906be9a682670d1206bc0de808d03710986342816e84bb1fac23083ef0896295c12ac3c7268e10dca1480048487285454c8d2b0d120082120ca1515962a6421f8a570fca109c3fd87590486090457a424391a23df4579827b01f509061c0812c846b03f4119cadb000628bc114c14f06ed087656d800325a628ba10dd00914fd085680481f28427038c05142118c924de49c4420f800628bc0778a570d1627a43438de515b50816225957914ad07e63408ada83ef41dc54c41f3800628ba071c0e303d71a1400240e38d162b2c0718af5166e1a2401c41e58d0205be0b78691000907463408004839b2c3c1e381f923a106fe9f98a948363000c7dc81cc835b26fc9278a2083531f844e24049969e061c02441a599ca2bdc579943715e9067619a949482ef1a0c0024159a7f6010208bc75d1465041e7ff801a81ef0b7c3f383c709d900160ce8107159203dc5738005022e12ac0bb411782b2010407b811715cd05660ac80f715ce2bb40838ac9094a4a540638aea82b30a4c0ac839d06aa02840838ac901ee2b9c0d1c4a5293d067eabe86f4833b067452a8003040906760018a2b1fd229f40ce8aeb01ee2b9c0838ac9000a2cac0bb419daaf205660018a2b01ee0564573415d894a04e207bc0f7020e2b240ae8aeb0db61ccc65e8731008212641798aec82bb057407b8727048e0adc3ad819ba7560c3c0d241778d122b6207bc0031456284c07b8a7d0e622bb40838ac9010a065457540f7820e05dc04580050146284c3988aed152e041c07b8ac882ef1cc45768aef020e2b240b9c73300821714393816ba75a091a0adc7590ebe06c2083c68b0009036e2e2804080ff12a4020406b80d60752002c005152e036c39880031456279c00280db0f462b9c0d48f6306ba01fc56c814f23c205da03fc00313ce00140b58ae715d63d8c0d4835d06f2056c53e8a2b01b601fc509829b020e08540a383c7006e41440cf407f8006279c0028f6314561b2412b894d066605a4187874122ce01fc5779383089e1fb496686c103ae36148b5814d21c901fe3f58f7d00fe1a1c1238cdb159105ae573815b14fa036c0b58a1302e647b45774173aaf23ffc52a416b800650c4515415b800628ac06d89e702b62b9c76f807f0e56091c66d8ac90d0e05cc56c415b8e62036e576815b01b6279c12b816b297e29f20b5c25715de01fc2e58a7d246a05ac3f28a5482d7095c20987ac82d310d421c83ad03ae01441ea40db800a279c06d8a55152e2bb412b927d00fe19246c340db93ce001454b80db02d22bb40b58aef000a0f1c12b8a1322f23d8c227844d086e10d40eb830f129a2bac3ae8741040e06a43dc86d50dae05340a183831f9a078a0b5c005273e2a5a0b4caed02b61fac03f85cb13ce095c32486c282b7001454b405b8c82532a002c05b1e4e001202dc00500b64714576405b80b62bbc03f8005255e1d64931405b9426000c515800500b62b9c1458aeb0e4e091c5e595b514f9016e14d91b91fd2091ca798a7c800b000c5158a55000a2b9c02d92cb1425016e52a805b00fe1f6c0b4815b15d61d74995415b80b6295403f87db02d2279c34b938f001a1fbc123841514f9016e0b4805b025e2bba0acd4311425016e0028ae700b61a1c56484a519b64a541238b3315d5016e001816b145500160018a2b14aa0ebc0ac87330082108c0ad8ac902d21c9c12380050992016c2878aef031f00749af405b82b62b24020800509922954393824702d229f44aa8aef003a086c2f640058e4e091c211815b159205a402d85cb0a1e2bbc002935f030b1a1c00e40058f4e1d643ad8aeb03760014212415b80b6))) (q (q (ReplayFast.packedGroup 6 0x1b0402d84688203014c5508a1902022bfc0a989ed0206004406086b082071ccc0818ad11432014c550810115fe06d61c0815fa90601020a9ca1900a62a840808aff070211940298aa1005a2c042258a5f088a2a1c1e39459000a10dc0eb923a825f1a244f641038d0e02fa080ca19000602c451940e18e56091a05fc053154200b458080e114be112c08080bf0d610406199802d00a62a845808965000628cc0708a5f08961f6c23284670fe61fc404881d50202093434d876f038103861f6800314662b8401680bb1601037e12b84f0817f014c5508a1923ee2bfc058c7312862004204bc44b0fb63f9416481d5075e040a029c097000a02c405f8ad100a601049a9815280a702fc5688097005a2c047188053006e1cd4a228afe80a702c42488052817f1a2c058c003146627b4058802d012e014c05f8b010fb6001434987ef0eb2037c34a81ff0d8216ec343917715a2071457f40df800628cc92480b0817f025c80b8004816302c402940978d62014c3428097006e27b40a392490161025e3408ae1017e025c00880531c163c9c20e40bf8d021a1414986b115c2368c4f640b19e4e297a04bc6850d0627b4029800307323c9c6c582b7207a1c9c5198a5f161a3bbc92581b50619014e0018a33143202c4008829b017e00b45808053012e106498885530faa1f9c7ef880c812f0384029ca5f014627b40298003025a28ca029c09715c2297c05189ed1432014c5198f5f1e5a1a1c01b8cef25ca36b45684053812e2b840168b0114be028c4f68a19075e492c01b80b100220a6c1ec8fdf02822bfc09780410d0e014c0468ad129724a92058c02d16021cc457f809ba71e05ea04bc0a30c02026a016c02d012e2a840588a870d0e0004239839901622a1c04b8aa10d0e042406f89ed000628cc1cf8a5f025b492c0da402d800628cc06f802c812f04b40af83c7086e07ec0dc815f012e04b41e3843506320afa0dcc09715fe037c4f6939f1431025e06f812d02be1f9494892071efa0f1c21b8731171e025c16b81f482bf000c51980df13da297c0af8de515c100b60168ae082bf000c5198a5f075e1f840af41af8fc2095c1d790991ec60f5c14c829f0892111c0a18469070607442f792cf1dda1f142e0848303c5057e06f89ed04ae1a04343800515a217bc34881c515fe1cc400891bb02bd06961d7942b002104b654380b181be27b404080b081bf037c0dc81bc81bf06bc06f812d05221cc406f8aa1000628cc0968a8707620044a1581a4835f037c5508003146604b40d7868905222b840dc868b05d200420a9c68915c1037e3448ae1052a000c06f8a32825b077c344801d0d162b4457f85c7025a2a843fe87fb0d1e1d640a9412d83be000c5198685000a028c0de868915c217a400e868b15a22bfc2e3896504aa1c3452f92492132119c096814502a20a4c126825b06f20df41aa87270142091c8b68e5d0da62fea0efc68b15a21a1400287310d12004457084ab0bd258a430541bd80221a24345840a83731f94345873115a22bfc2e381b92a1e20020dcc68f0d761a24b1441af950e2bfc8fb81a59116286208bca37022e28d204ac559012906763988a3482df1f4c68d826509260994190867c82af1f1c172413d87be276a087c37d07f101be0e3887480b7113c0ef40598946010201cca3313ea28840428a3480431914020401180422a6402c803914fe004457b895b216a033c52b405980b2004401c815700b2001401c8a7f00b62b6c344819c80b70fb40c8801100362bda02cc191002200e453f8af7216a006c0fc4039807217bc02c40398072016611480048073004457b86a100721f6433587ef0a7a1d647b281d7226210da01cc03900b2028c4f44059846608a40dc40398006087402c80211532004457b800502de016c343803914ea468202dc011034901660018a2f00422a6432f8a57075e0874002801115ee1f645a7875922f61b14885402183e6016c4f4805915b6053c0378a1508c200842784059802206f457b8ed900b2084409c405980222bdc02d89e9037a01bc50a80e31362016457a809114ae0f1c8288b9125ee091a071c24f028e13c2037c05900222bdc0378205037a42ac002406f80222bdc02d8461037a00145798b910bde3bfc565802122b201ba02dc01115ee4004008825d15ed016600881bd000a118457b81f714fd004602d86890022008402c8acb01c62bd409c864922c5038e02c8acb0b8e0044010805b01b34b3c0e8405b800628bc56d805b1be227a202dc0590d0a001402d8a7f01c6036202dc01100b22b2c0878adb000628bc54c8af500b6171c00e80fd8e1a222a02dc05901fa27a4109805a821f2b6c11989e90d0a00142f4801d00b22b2c0878af3027a4d4c77f80410d1e1ca43fc87591f41043e00e88d081fb000c51780591596004454c8123142901be3438ada80b31a1c11a401180b203f40088a7f00de043a040d24f03a101660018a2f00b209844f481e500b209844f4806f80224d7453f4059835e27a40088a7f26ba0162008c011041e01bc211810880230204008868303cf000461d401181020014008895b0192000c51781b915b617a4637849b136204f4a56868b1bd506e6002868701b102060018a2f14fe0ec4040868513d24d740dc408194fe0014040819da49e27a2040c0050d16020406cc13d1dd9) (ReplayFast.packedGroup 6 0x31e08d80110f46031c016811719a5031e08d819d0022049c02080c70d06289a093c72d146e046c00883331206091c3eb86c70ebe4eb438392f71f06049c3d441e1888a3f220cec1e1000a28dc0fd802d033a1d7c12391530a7a4e9a0fdca370eae00120e7c1cf0fe107863ac819d800a4ecc51b412786ce08e40e781e08237046c0fd8a27146e06740938a2882371a043988a35146e046c002420fab6a05ea0fdc731146a28dc0fd95f5005907ee398868b137e28dc51a847f03f508160bb868b035903ee944801080c7531401680fb005a53143938062825f171c51340fb8e72045c07d411b825e26fc08d81fb801a2882097c12f005a07ec3448a2883f7395429e91890eb22d3a0fbc5c924c104be0fb8a290d2617a49e18a27025e288494f81f38d1626fa097c1f7025d046e08d8a2303e600b40fd8f27143d07ee34993fc83ef4f0c3438a2683e71a4c190865f02b64fe450f411b8d2626fc12b811b0d0e0714513411b825e00b4190815b039e046a097ca290d261d748fe87ef03ae1f6c9668a1e817f00b401480550e6228dc51180110d9207cc4df812f061e02fc0028d57144e1a1c12b85c9234102fe0f980290e6200440168683017e013c90d8a28825f00a402a89bf144628dc21c843503ae0f1c50f87db089607dc00286810d06219c09741f78052429c51b41f38d0a00140148055144628dc0f98e33143d07ce34280050052013c5148a3728b64b320e7c4451fca2884abc8a1e81cb0b7c39680e483933bcc4de4169829e0f4cad9825708d20de40b4830f064200b49f182470e4e0044a1a942d15ca00746a641a38e6600420c2c185152502fe4f18681000602fc513418593c6058674e92cc829305040a49293006d04e624c84d9008101765698ad50d2e2d3cafa87890eb201740164129908e091a08cc24726de00da081c003146d021e8a98246810703344e54079937a095c503407395ca29442298a7a80773ccc0e740298e56091c01487310d161a24008803b02c22b1a01dc00300521a2c01d873100221cac1238e0d144e29dc363822e807700a4344801d00761cc4039808280770464014c0790d0600ec0438103005204e2081c73103e5021e0018a268053000c01d80790d0600a40b681a280771cc4014803b00f21a0c00880e102c2021a073ccdb0081021ea1d8a0c80f712940204079800a1cac123873516ae0102031d42d002100ee39a803b17b600a43988659255e198434386810eb2106c002904500f500ee3f2872b07fa01045ed80290e62000c95787850f5e00ec822873d00f20bdc031959f010e460a01dc041082e0c2c20d89a704e204fc01d407b805a0044559807a8053039c46887e5017200a2073c0e70f961f9400e8029005a10d43438681061e1cac1238735073a4eac3ac87b703921ffa073c73101070e7401680110ff61d6467f407b8006283453b8de1144d01e6001801111f6247c6f08908805300a4016807900f600a4016877b010623443e380e70e9e040c0188dcb2021040e19493c92021020e0148103005901ee014802d073a48b439a807b0106040e0c288d081070724808407b805200b4341839d0e6a010491685bb00aa1cc4008872b048e336c32486c30d0a0592014c0030e56091c39c86cf005201eca628083003a28a40fb868f0c86179c7b7813881071cac123873500822d5c0e8407b827200a4081807b0e620044395820f048d01ee03d873100223784102407b8052020c3988011142207e4001812900f507e625481388253284439a934d008252ac8a389bc80f7284403d94750c25020e01482130e6200440fc83b1010650ac4fe4083842607e4398801100521cac12386cf0f4606940418a070fbe0ec40fd82c91fd2553491a82cb053e096c1fb8ef1105e04a443f41f9800600a40fc42138052000c5108a0302074b5c081402982721cac01487310022091c1098219076e08548dd421999b64a5c53b868714f5085639582470022084c02a8011252e17bc00286850d022a5421f80d48427336c94b8a4d0d0e2942108c3b1075e28fa107ccdb0d0e2832102c1a5147d07ee50183b113fa020c1fa41f9943e28844fa934b144507de3fc87590e8107d64fa924913f9079651381dfa89e29320eace3f048d0706513829b141906f62e1804083730f5451b4153879e1312097c01105c22cac06a41038e62004206aca951ec62792038cac725a6289a02ac0010e6a0e84398846120ae00dc33193eb00aa07f43458489099e01c410f822104324b0c6bb4071874239c4928804108c20ccca638c5105fe0b9c5d58e2d00e20d6a02ac73501aa415c928841700024fac331804107421cc48f38171020632c4267858d00aa12142c394c705fe0c7a081c0d523ce010400884a9145204069248a5080033c9c3448cf10e26000421190cf0e2633c42118e291e6e1e62000ccf10d121cd41d080d701d608ec08086870872424419087b70e560002080c73519e2098c01b823f01ae1a24340800501aa0e84080812f02061ffc8088687044904be50f926b1389040e7ec8a3724d627c2080c0d5144228fc92589ca80030894acc800120d102fe56381b329c9016e3408ce4809f00b439880110d0e1b243408ce5009e001401685ef20c6410ca308a4c80a701ac526402d817e04bc0168053154204041998b0112ca154c12b8f63169e)) (q (ReplayFast.packedGroup 6 0xa4414d8013055a028c01486891dca07ac0cd85ef0d220a8c526806701a50a8e1d7866b0a7a54d48dd8246854300440f492cb05231a24093412f825e28d2147ca1f0896288a146c15d033d070651381c107a90a260948a3484ef000c51141e9802607a413b868b141a06f41448729048d0a2600982770d1628343448a110e623834008427783d2004c345880483d3004c02e8a1d03d61afc00986891ac90786009860103d617a40f08a0d1aca49620f0c1e10d1607a211ac6c50f720bb20f4c29b21322934255819e83c30f1c0f5801303fa10dc21a81d7061e0784008829b033e10248fe84ab095a12841bf916516b2028c2ce80ab0e72506a0f0c1eb03c21cc41e3843703ae07ac8fe805d171907861e38381086e10d40eb830f22ca102429e80110e4e091c9f1802d04ee46220cdc19b03c2091a0efd1f71421066e0cd8ae300ba2b943eb81de8337004c50880031452017457281eb0e620044349819b270e50aa0f0c01301461b8402e8ae503d61a4c00980a303c214f43a787590fde511c3ed81d7259a29420f0c05d03d64e9c57241df83d60174572869325e9071634581eb00ba077c5728ae3158e1a4c0e2824920b5077e09381eb18de0a5401b419b80262844a1583ad086d058e3ac875f0a7a021a093c1eb0d16000c02e8a370d26049c51a8a2724c2000c2e441278e6200440018a2903d617a43458a27000628a404ec5c924b1024e3f88b0280bb07ac00985ef00ba09540518eed0a7a51743e7874f0eaa1d64187819b02c6004c34480a31dda14f4a2e87cf0eaa066c3a7825500ba10cc049809d0f221e3c1d687330d164fa42f7802903fa17642ac81df024e53bc36186bb0cce358c5a68d6f1686118c3068a9483bf09247f193eb0d85049e001801d044605043fe868f0d760f5c9f7409380521d54187874f0f221d642f78379127a3c3c34582230126050409387330932156430887ab15c5066e344801d26be1a2c183810c82c71a2c049c2470052000c00881631cbe27f40198a631dd2291a02ec0130d12000c05180290e4e3fbc34580110a7a1cb42ac8489046a1bda009c01300ba066c96691c103ae0784187868b0d124a44347809283371a2c02e8003018a066c0f580110d92054a0cec0212641054e2f7934320862932049d1fd27ea2b1a02fc6c922ce15140ef405d8026017c016405395aa08ec5498fe51499004e0f5815301261a2c0a9801303360044016805d00aa2d0496680c5033a15140298a92833b1b249bb405d805a1a2c02e801315a615140cd80110d9206743e1928280bb1a2c00981e9005a4f0c3d1805c83d3024c0a9c1d700261a2c0a986930d1247f4563415380262c7c016951b0eb2511a08acee52215004e0f58289005a0c84009951f22f2546c21c83ad0efa1dfc0f481150371004e3458ad512e22c0c143832102a61e9c9ca875906f2004c92d428985121a2c56a42898d124d14572419ba22e1a2c398802d033607ac344828916062b545728545118201649408725048d0a260168727048e2e2436792c50c8e2b543eb8ac70bd24d443e242878b8e2c0a0cdc1eb03364a440f59117000600b4062868b0e4e091c3679257098e29320cdc68902f61cc43479117005a066c2a2928123ca2b8a0cdd117005a1cc43458ad30eb61a2c3988ad30e4e0adc0cd8246850b1b84776853d0e9e3fbc3ac8b4f16050a0e8c4802c84ff00743fd427b8a8a00b213cc0211ee109ce924820d04db27f40538a4c84d74d040d14269938a185c51f426384220f5a130d249138909769248a6284b301fc7a74243946e053c4f84241944e051c4f1423b95a61d7456a4237882e287a119c233046b15cc0e04233833e289c4fa9287137d08a61bc839d073202a2113c003044a01ec3784225944e50c4506411782ba0042031c11700c507de03d857882db28dc51a8759022e1d7c12381fb22a504ee0b68177035a27d44df8257027634ac51a413b937e095c0148a3723423c6c39887350e56004409d818282db06b44df8257144e05b4106822503a21724a21914d03ed089651389bf0d2242b4109817d0e6a02220fbca3700520bc20d6c221035a074451380bf005228d400e81f7174e1fe20fbc029146a1a3c0fb422182ee06b606281ac80ef13e403b40418a22010210fc4dd0081087626f80408437142c02042198b96010210ac4e10081084e3248040800b19fc00241fb8aae00120f7c1ef000907ce2ae800483db19dc00241e183da00120e7c5fd000906763ec910a819300a40644025a1f20092093c6db277d0136199804c818b03143418005024e28a406285c900ea07ca093c687018b03140168a27024e495c0024127833a049c0088a27017e00a451a86812b0223020cec0bf005228d451380c5005a1514002819d0b92079c51191810d0a26fa0ceca27018a00b42a281d082fb095c0e2412782f602fc0148a35018a00b4932817c818b02fc09380c50eb2058e5138029277a28d2093c0bf02370b4c123847f085e031e73e8010818b02fc169824701720c84992917b0ea600443e786e70876031435687f8817f031c51a81270eb2046ca8d80be823728840638a35023628dc02a8a23088a004485580050d06289c0b180c70e5628d2093c127005a06740638a3500aa288c0e78a36833b1f6451b4127818e28d402a8a23146e1ce405f81e11441) (ReplayFast.packedGroup 6 0x44062805f13b2279403580ba80bf00b4062869726ae091c02f872927d1017e71794e5152900f601e81d0809f00f40e88003009e004c05b80c4809f2b94552801313e204540b0403d8026017c0eb80d7009e00f44f88aa515ca361408ac1490541013e343804e807b013c06b83c7086a0c3c00980530022027c016805f03ae50b43b68569066606fc08a89e5128a03cc06a916b04ae113c01e8b091e350456a2d805e809f009406b83c7086a0c3c02f81d700a6004404f802d00260ccc9fa8ad5152650b43b5876d00060314027893b13c60a8c5638e65040e082c1ed80470496094c4e440d78006035a079c9e51b0a2a5206bc05f03ae014c0088013018a03cc06b82a70d26357433640f3818a014c008809f005a1b24343815280bf027c016805300222d049668439018a0c3c079868700bd03ce009805300222d0496680c5086e0eb41eb80d7807e56cc03582a0816f0a84153409f804a4f6c00983211376546c8bc8439079e027c05b80d7027a0e74acc40b7aa361df49ed88bf209604544f9409f8efa0c841a7842f13260e8c0b381ec804b004c07984b9064210d41e683cf2a3626ec2d98439013e045401281ef02ce02dc0aa4167817a007c0bf4025864210d41e7951b137616cc21c802525e63c2c0fd9598822b0c8421a83cf087226ec06b80af25e607cc99640f381e60f1c0298011005a10d4187942d01ee2e22079c02d01e6059c02980110d92000c0628291022a07420b3c167005a000c0e6416781e6014c016801102ce4b6c123416781e600b400180530022004c36480c502ce2b9415091e30e5a01fa0b3c3c704e903ce00989ef15462c0c0798003018a059c6e0816082cf00b434380ff95a61a5c83181d081e7014c0088aa31606298c035808880a7014c065c003017d014e029860101fe1cc40b340538026014c01681e10196083c4f840cb8e62014c01681e1040603cc1e383ed029e39246d191ad2b1221f43e087bd0526011c24c827523e22a944b6824717124a04383911d08f6032a079c01313de2c0c6d191ad2b6a0a4c079420383c2014c016820f15c90786029802d07a61cc40e6c2a90555014e1e987312af2014a07fc73107a6005c0168053078e073407f416795ca000c0628167160600b41e98053078e07340d040538552004c062809103c22b9453383af02ce00b4153909905261a1c02981d1022a17bc2a286c51df21bec101919e83c30aa40628167005a0aac0f081d085572b8c54a8ae528122942154c013035a02440a7924907ae298c148819900590a9e9248a66812302444f7413987b20a4c3998139037502464f889c501222762152c3d324924e7cad942a3958e053c4f142a184862b92148c7c1075a0ebc13a8a6684db0c3c3c94235a3f600b2111c2191435086e18780d2825b04b40089431143504b60968aa31436086c4f78097046a2a240508fe920120cec19c814122ea17ac234421b825a2a8c5698a1b03fa029c4ac822306161ccc2ac85d916324a1c10d933e8247048c571422395a6029c148412d95a6286c11189ef014e09b44ac812d05231ccc2ac85d9187909b650d801104da2a2432f92cb14c509b650d82559bc20042111c09715120ec450d825500220a2c11a8a631fd20f5c0508339028245d4a9b81d71606002c1114255812e2a246f08a1a846b025c5448ad3046a3fa43828578846b1ccc0de412d851604b453140d381a6091a0e5ca952932072a0f8c427040907a634489be83bf54dcaaf830f02b5074e0e98a290b9249640d141d394524fbc0e5c0590c15071609d8a22838326f48f08a1080fb064c149939d00fa4aa20cec68f000e1aea0b7c9c5007e09b4736415f939637c453d41138d2205f205cc0b9022504ce4e5814f14f5044e36d816f280e07c207ec7e526721f4a051c9e3032a27ba046c0570d12000c0468029003a028c0898a29152a2b8c038870d01fa077a089c08d03d61a24001815f224614f402b91e5005a3fbc12380a317a200842e481130e6603ea051c1eb0d12025c0af805714f604cc5e8408d83d6057c04680570c862f42046c0570d12057c04b81eb14f62a545728445014501de007803680e3171c571405783d61a24001815f012e1a2c5138a77158e24ec549807120123fa48fe9123006e05440a2829303b6067456a8029003a2b4c08780572aaa03f452685cd0b2615643fe823d0396074c40880770836023459c95eb2275015e34581eb0d12000c513809714ee2a4c0ce8ad500522b4c00e8ac7201205441d8815f141a07048fb8d2b00221c3404286b900ae4c820cecfe90762525480980cd066a2832051c7f317521fcc3dd80a2833701640ce415f8d2207aa051ceff0cd61fd43ac954b0059025e09380970d12071204bc06701461b6c12a81eb0d12066c0af8097148e1f6c176409783d61a240cd815f024e09542f481e914c6025c04441e980ce07a4094c7270251057e093805d00ce07a45528b0307021ccc345815f15a907860f087571c66298a0f0c7571545049e398806681a700b45c493aa8147004c05140678d12004c00181eb00ba028c0f480110336019c06986f50536049a069c7c1046a034a033c19b00061a2c03380112b0212ac0f08a92837328dc2e4914c81a728dc14d81b880cf1a2c0698013055a0a845268a630b8e022c53394cb0d12019a069c01103d2)))) (q (q (ReplayFast.packedGroup 6 0x418c016924f0052028c00889d90116015c2e380030016109c05b92cf04b6405c0ed81dd1dda150c29f924f11de097c7f4810f00860a640f140c5816e022c02b85c7013e000c51186910d82095c0f440b783a2027a054cb3703a1015e005809f00ae02044f1409f813e02a456381b31e9d02a605481a3013e2b1c05b800b07620f5c3038fe901521bbc3e2872d0fba091a050c4ab0345027e04f808b00162cdc927808d000d027e00580b70152022c0508a95289a00440ca809e81430074045808d01422794910825728310286046800b016e0ec404580c9018a434418780d704ae096c12688ef07ae3fa4087846523ee05440a28b95052609f41bc8669109e214c7d5834d038e21e406880a1062a151c8b640d788ce0316046808b0b8e02dc00580c528863f4400340c9801602dc046808b0b8e3fd40629443206e001a062c01d0116095c231819d031902de0018a271452179c0e940a9815202be04680c48153022c0148559015200b4057815927d22a548c0808d13c902be5638021015e4edc0bd40a980160ec405483d700ae0a8a057c01109124492054c08b00160654014808b0912230490687368117000c005802915a628d41d883d50526022c5718ca122ae3d3c008849900b206ec04fc725005a047c123408b83a200a4005924f011a27ba02ec5590f4d013e39980da801702a404f808b0212002c04b8029018a013c50d89ef1546048c09680c90059013e04f808b0212013c12392bf01d60172027c0a90b8e013c9db802c8153027c045810901ad013e054809f011604240058097018a00a49ca93bd0eb202bc00886db0326564c8c48293057a14f40f980b72b620e040e780fd009d02be68081d10381022e057808b013d02be04f809701de04fc01480af0016035c01b864b018a510c09640ef815e000c005809f0152025c01484230836035c062812d01de07443748781036e0692077c26103ea0f6c924807d006503ae05481d081af027c04b800b00522b4c50680eb13c502de55189d915264e7450340af8152074404f8097015e105c20d8271027e4fac32e81b0815f0074054809f001600a402e810d02563d743fd83a5047a07bc3ca8bc680bb000c005809f012e031402e80af02de291a057c09f012e000c062800b0052492417887812b66171c15281c88153000c057809f0152025c4df40af815e02a4005809f016e26f44f180d7005a2ccc04582471a0200444ec87330369035e2a2906325021a3c5ea8246816f025c04f40af8152027c014809713dd02a605b800b03fa00a406280a901de035c0578a0702262832057c381152602bc9679017002207fc9ad40d781ae2012077c00b00522b4c096827b1dd9035e2e38381152502a605b800b03fa00a405480d70b8e03ac40240d783fa02dc05480d7259e080480b40a9805202a206bc1fd016e002c06287ab0eb2035c50680eba73e2a4a06bc1fd0aea14f42a2802d23124b3c00883e900f1031600181c4816f027c0848423006e002c0778003005202dc0978216816f09440a38272815f01f413d939c813f29dc0058a03000628840148a890b8e027c1088a3f07aa09140db802d02f61d6c9f183350f55027e0148a890b8e247c68a8ef314dd013e84c89fc8017002c0278a77005200b454485c7013e00b4393801124ae4a5425580ae813f4edc123404f83ce004c00180c5005a00a404f80b7009e4b348e081d7061e1e4c07b82470eb627bc6b48206809f000c062804f01a700a412e404f800603149248a4d03a21514027906325021d643479299048d02f69248a46816f027c01680b7017a032692b81d0817b000c0628029149a004c54989e312762b4c0b281af00221ccc2ac80b984261b0a05bc013000600b401491c1061e02dc569824127c6046205bc02d23820c3c96681d7013e4fd40e8409f8026000c0168029013e470418780b705e2479c9f1936f048d02de8e0830f259a075c0098003018a00740c283d701e61e4c3e091e30eb21d142b7856b100245f40ce409f8026000c062805d0026000c062801d0052027c17881690b8e06743fe409f800603148de810080bb0a8c975404f8a8a000c99880c48017002c02e8003018a02e4027400b813e29dc05b800b017a29ec0018a2109ae31bc01b40bd8006288448f802915121a244e585ef0b8e1a4459b92cf0cda192c0ff8037295a098a05bc09f14ee00a45448a6f016e1a440be8689139502de53d8029013e29dc544819b034612ac70688c1241a091a04fc029013e005c15b8a89032629da04fc011013e29dca2680af83a229ea04fc1eb009f000cabc804e80bf1bcc68587ac809f0314008942f05260d8417d83790452013c92493951499013e9ca82a2809348ac0644005807a004c02480eb03de10dc21c87d106420e640bb805f08e6007c11f85610009012601e8049009e0e6401e932d00260d54057905704de11ca027c04f003e00f4009805f82ee0d547b080bc809f0e6401e4049807a000c0278d9d002600f402a802d238e091c34b8049006e0e64396842304264c3c236404f807a3674062803d1e4e013a029cae5054246f2027c03d00aa2c0c016801313e20a44027805300221c9410c87a71c9207440884053807a0154581802d0d921cb410c86f10f4e01ec0bb823a809f0154069830f0f3900f60018053013e009401e804f0026) (q (ReplayFast.packedGroup 6 0x1b4049403f812e46b44f7402595a62b8c016802500222cac01f800328d100fe57180250022136c00a8003146a415c03b4025805a002c00a8003004a40f4393821a804b28d4571800b160605ec50d86cf1a1a0c3c1888a892382406c531401580d20054044803f011a01a400a89ef154637048048a89004a36140eb92cd01a500fe034808d002a2b8c0448dc100de01a400a808d143627bc9978ae2802b00fc0218a07015e02344ec8a95002a46b49978da309321c040084043815e0f4c046803f2b6600548048a6f2af202f201fc08d015e011c025803f007a010a01fc08d009602bc023803f1b46015c4de4051a85e0042025c047007e023405783d300a201fc008829b0f0228740258f7104f21bbc1f3813680ff023400a80af007e011c149805107a606ec24c91e3009604a41214051808e02bc046803d00a201c604189f080a302bc023803f029e492401e80bb01bd011e0468047015e002c2b487eb007e01444de838123ee34ac038829b01920042038cfe9213202aa028c00b002a046c023808d001602bc00a801d007e272c02183b100a2008410c90f680a30a4c26080110e5a02c2023c015001615a4057803f029e46b4804849907b639247928293008e0ed41d980eb0376004406084a11aca066448d81c7104202b4736403f802a00fc028829300e2002c2178a11003a551a038c03f015e02344f2806915ca009450880c101410146028803f015e02344f2801521322944abc93271421014601f80af002a0de41c08a112af20d849128a50807f02bc1e9808d13ca29ec8048051007e10fc09a923480a3023405789e507a629ec0458ae524420e0400a800b201205340a18fe907622514aa082470fba01442f7817680a31f148dd80ec802b01c40468003027600b400a86c90262004200ac08d002a00b4038801d00fe279404880d504ae4e7c2348a1106f235340b4874114f6010c187842b00a1024600a8039020240240488a7a80ff179c04691bd029e410c37480a5139608bc123872d0e4e0084008807f0c15029600a803901230f1c016936f034101c6001808d2b6646f454a4015805a023403880150006288cad98091201229ba048c08d2b662a94052806f834609e200ac08d00de01c40488015011a000c09d4015805a035c06f875d0029037e7e88a8a802b053c1ed80df088a113448d8e49235a562443e87930f82011c39f847b191e00547d5887923ae1ef48be8c970fdd03ae1c1825308d1037e3f887bd1c91035e01689f11396278c2aa8176812301c4034808d004a000c04889bd00ae26fa048c003011a01a40128071005a0244008813b014a03460608a1c814b179c36487d90f8a0eb413a4091800601c4399808d0276053c13c4071805a2b940348b170122009454a9399142101be034802d00de2b9454a8b170122009450880712819024653d800301172a5404689e51dbe28a2037c069005a0234068875d01ae01bc48d89cb0006288472481331b4646b4ac487c3076602943c98047093a071c3d58875024901be034808d01a200b49d280df005a01a404680d10eba3f9406b844d000602340458069004a02440eb85e7011a015c03740a58c220f5c3e083f080df023447b89bd0cd245f41ed86112b1221f43c980a523ae12740374091811a01a401280910cd227f413690fe81230e040ba830f21fe10f404883ad1c91037e04685e70396000cad9826a81af01a404680d101ae27647e8827681af00b422293a481a300b455289f101a22a2c8bf8a1d1fa2032a068caa5004a28741c080a7133e0c3c0688a671bca2ed451b40d1878e2ed421e9219146d03365378fe9053605cc00840a18252004202cc0a100b1032639982191de502ae11583db067a0d0c0a8836301ea02ac22f8885103902c65628246811726fc12b81b880d3022c0018029019228a40348a11007a02c453d40698192000c5148731002201a498e40c980d2179c30587350041022e0018a9500522a940458a6f144601a400780a2811700a40018a2300d200f43988a07263a0042034c08b00d22a52045c0030116049c0348a7b145202c450880b78e620952058c029019a2b92051d0b50035015e9698057020e27c2045c0690116000c50880b11451022e0018029007a06b40348ae514f63b7c4f240698e6207e40084057829e037a021cfe902660f6a01cc0370072052c9f58f2480734fac01b801d007227942538f7680731a2c005c08b001602dc02193ea8017002c04580a30006015c2138029144e28a432181ad137e179c306944d0f02004403e80388087022c05180570152171c064868f0d820924021827f0eb201a43d540c98116031600e87fc816f022c02b80a30152007449940a9958e06cc1518f7080af010c14a8003006e02a402b8a26815300dc04593eb0016028c8a88ac7166e07aa051c02901162b8c2f38ca1000628d40518de313dd028e0458029194207ac5718ad30d222f4204fcfd113dd022e34481d10bde1a44005809f0762022c0218029253e19ac4f789e311ea1514a56802d03522ccc12391bb032a004204fc003013e002a045c00b00061a24045809f810226fa045c0370d12022c001864b0052027c054874c813f4024005408b8016000c51382412011015e32580430052000c51a812f28864984124868f16b5010e062809f0d12015c00580b70d22) (ReplayFast.packedGroup 6 0xa410c8fd914c50016000801d0d2200140078a89002b086401440018042003c00386870002008c00e80050d220054142802b0b8e4984927864b006e53f4211803113e100ae3488a8b169e058c7754023800e1a1c00e8005004200b434890630029007e3448006800b001c34380050046000437082650a7a3bb400e4005805a000c01180bf0042003c015801f14c60ebc0028b1f15a500164b58003000a02fa00fc02b000e3b943ae801e80572b5492b801c8047005c0118097005500c634b81aa805f14f4009c013005900ae0078001002200ac396855929961cb4109402b801e000456a8a1d050e27c4053872d03ed00a610986ba8043003c00b802100521562010c00703a2003c00b841700421764014c72d0001009677f802c80471c9c00040218d220c8c753401595aa293485a8a76801f1cac000c007048e0054016800f00520004010871f143900860108731001d00860018011002a003c01482470042340451b4021805a001c01487dd0ed2007e02d87ee801f006c007401d83a2001a007c00700b6003c01b8007003a2c0c32592610d0e2b5200ec01517124d54123401b8032001a007c007001e0066343800a801f00545c4861f0846005c00787330129003e00a8b89000e091c3ee802d0022074434887ef001e3e4200ac0150e6a091c00380150e66004436380030032197c00d8a3514c6131c0e84019800e005434387330022000c123801d0042006400f4021825a28d200ec007002a1a1c39980110006002c12386c70fba02fc00d801d1511006e00d82470fba1d7c3f786970035007e0b5801b8006005400387330d0e002c00d8ad5050e2c0c51b824700221b1c3ee805f15160076a9385ef03a1006e0038687001628dc0089431143900660978d011009005600a80178d0e001a00ac0170ab2176400a84f30032108c12382151d2d00661238661134e17642ac82151db5005e3988011048e1b1c0038001044d005600b8423002a1b9c00385f70d0e002c00c84b7092e49440854019802a1b9c00385f716d6001c25e80110932060a00bc015003e00bc0158031048e000c00380cf002e1a1c00587e9092a0f4404b8747093212f407d4017805e001c0c580370dce17dc00f82470cc21a1c39984b70016004424b87e90d8e146c2918fad012e099442480c303a2008c0f2401581e207ca007c54515a9001e00780070006005c005801903e228841cf8a1f000e000c00b801d145200540c787fd08461a3c61c80368033005c0058003000e025c10240178032000c0038a370fb2005c3d18a290b92025c34b811d137e1fbc097807502d9006600380031452179c5108019002207c404e8a268033003c00180071442005c3d18063146e005414581df143d003e003800f0195004e3ac875f010d003e003800300161a2c1104007801e001c009815e800b482c00240078036001c01680172bea0092003c015000e005c0248321004a056c5a740078032001c14d80110526008400d800f002e00e401f802d008257d44f840418042001c14d8011003637c401c403f83761ccc24c93e91e9d00e600b809b15c9001e010801b001e005c00a800713ca2b949c795f5169e091c016875929e61b8452883af07b200e48a9853d1dda07ea01cc00f07a6005c02680a922da4a8c1a0401b802a00e4211818e800f003c0108da30bce001c1e98015287a183401b8423031e0a8484c801a8043004c53d800f026646f2009c00f07a6004c8f390088027004c0c8800f004a028c0104025801e0f4c0294021802e00344f24019801e0f4c50887812379004e0058177018a1a3c00a801d001e17bc94f88f50846377a007c015001e0a5401c400f802e006400980211516026c00c80150732003c1668036801f004400c8013004229ec3458a770956003a010d243003200541cc84cd002600841e9834f061e43442398267006e454407480728043005400b87a30d160adc6c580dd016a00b439981bb00ba46940d340198032025c0108041004200b401f8025002e1e8c00c80850445010639380170f46091c5c493ad0dc9008601f83b1004a005c00c81fd002a11841458219008e04e4010915102a2010c35d86c3052608b480e81bb09320102023c01715ca077c52840439fd200fe0128017012e29ec54580210432532a012c7330033014403380110536280c50e8a1122a2028a00bc015002e015400c8097007e009450880b714f500fe01f8015000608dc00c80970006288400b8029146e3f640f54019807e00540018019084605c200cc003002a00fc0218015007e108c00c8017005219749f5804b203e331c34881768033005401f8019008e108c025c65d27d6320c7b885fe808f000c01f80150087108c8f34019802a005c02a8be50492000c01f80290372108c0018015002e01548f3801927d63c944ef403f802e1cac0218247018e00fa021c731002d00fe00a80170e620044001802514520154508829b0e6a4fa432c8dec804b005c39a93e9002e1cd439882590021005e00b809713de2b8c00a91bd24be05041788bd7006d005e0448a8915c6027c345803f004a002c581801500860a2c00b8a63216a2a22021cae315a65134008403f95c62b4c0018a3500b200fc54483b100860044a3483d480872b8c569800b004a000c51a8059007e2a2400a828b14c62c0c3ed84532a6e))) (q (q (ReplayFast.packedGroup 5 0x2a2a011c3330046006c00f8001004e27c4008801715aa25b4004846700624dc494385bd0071008639a8b028033002400b801b29462b52006c01b00320044001801d00424a5401680bf000e4a24123872b050a1a2400640218032006c000803d003a005c004801100f62b5483b8a768033000c00b801b003a1a4419180090022089403d80e70dee091c01192e900661cac16f85d90ab251a471d857914961eb2009c0170012008400c40098002006c009803d14de007c4ec80091549004e00880010082281a007cce704d1003600d8001007a00341998015005603ac2f7800f0cd64a7c29e8a8b0eae004c9d9400f8472004400d942f053217bc34f86a112da2a2c0ec8fd70882003c338854918e90056000801b007a0034015803f21562a2a006c01b00022764552950514dd001600f80048013001ca8281d0800b001439a8014800b000400d8029007a00440068003017e00ac0218a8b151201ac3ec8a3f000a1fc46dc875901f203941234005802203ac226844f000a00240c3803680130b7c37e841b00121cb4140821d0385010e008801b00ca3b7c581810f007e110c002872d043a087c007403f826a119a015c001007a01c2006c001003600f44ec8aa5154600345374029802e0044000802b005200fc0108041800650c45114021800600440109431137d00860088041006e010c02380c1004204b40164047888a00041478a2126de0a22021c01b00222c0c0688a368083093c69580e3146900fe000801b005200ac0088a07006a287450d89bd089a113c22589fd000627d407b800580ca091c27284e3000900a6015801700020044014803f140e113422780030002283450387a313ea0a340ae804100f211a2020ca0d00ca01042bc82330b362182020c0650b2a026201fc0290056005c0088007007e278c00189bf053607441ea931d274e1a8458f83b5076615bca19885116b100fe01f80170022000c112403f802205743d1802b00ca004401f92870b2a02cc4cf830f252a4a240ea802c807f00ac00880a700ca0004943928d0b2a11f4104820d0462048401c829d052e0a6c0e3803f08d209da01fc35d020a062201cd2872552400c37a91fb020a1b346824029802e006c01480108063006c08b8ad48057005c00d801100324004014cad513e22874011815d0051008e00d8a1d00460042014c011046a00a48848246805354d429e928c8033001c00c80010036519a011c29b0205008607f8006803342ac0e84015842a0382007c4410886006c0088001011e0016a178299053e03acac481e28003001c00c8001003a1a440078005002a2c0a002c021000a000400e800f0d22) (ReplayFast.packedGroup 4 0x15a40de800b004e02e2001c003000200240078017152500463ab93b3005e4e9a007c0050e6200240008a07001e27645518a23000215a40058aa5012e0332007c001154615a40058aa5000a57d403e802c8013001c00481d0801b002c0028b03001a2b4a004c0170016003c0028011048e1f74004801316064e9c35087ef0a7a1d648c4902c8027091c0058005108e3bcc0278ad48023005c007800b000a00443508ad50e622c0c779872501b500462f7800b0cd614f4008939927662c0c56a95350049004629e800b000a1d648c4802d20c61c8c11d400f801600145068a1d001b17bc35087d90fde19ac77f87590a7a0a0a004c731000b008c00e86a10bde1f640018001001e00340338009000a006c00890ab20ee19ac336844b089e00d4510824507b618e431f8121003100360048023001e007435085ef0cda075c00a84450896003450192cd13f90036007800d0e6a004a00cc06105364d6c0cf83d5032e011423d83b30076060200ad0010045003e00d80cb003e007400a800f0002006c01e8023003a001400c87d90bde1a849d98eeb20c618fc3ac853d005a05e43a787cf02ad003e0048011003e008c0358001003600f4007801c8047005c00d8001000e2b5400f802700460a1c06c40238036007c4f88001000e008c50e803d0102)) (q (ReplayFast.packedGroup 1 0x1c00486870986002c0078749007a2a944b889f1004e0b0c54580130c82460401040138c4e07440a08f748013001c0048687001f002c56a40098002) (ReplayFast.packedGroup 0 0x50e62000400b800703a200440064001800e1a2400180050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45384 : (runProg 6 (evenMask 217) (s45384,get4 s45384 0) p45384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h48 h54 h58 h60 h61 h64 h84 h94 h95 h107 h110 h112 h116 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s45384 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3263 u95 95) u125 125),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z654,Z5222,Z654,Z654⟩,⟨Z1381,Z6933,Z1381,Z1381⟩,⟨Z2136,Z7557,Z2136,Z2136⟩⟩,⟨⟨(R u84 Z181 84),Z3548,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u1 Z825 1),Z5576,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1677 1),Z7075,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R (R Z7736 u28 28) u95 95),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4282,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5871 u60 60) u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1823,Z7226,Z1823,Z1823⟩,Z2629⟩,⟨⟨Z514,Z4772,Z514,Z514⟩,⟨Z1197,(R Z6829 u28 28),Z1197,Z1197⟩,⟨(R u110 Z1955 110),Z7383,(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z2856⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3375,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u110 Z696 110),(R (R Z5338 u60 60) u124 124),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u84 Z1434 84),Z6963,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u110 Z2175 110),(R Z7600 u95 95),(R u110 Z2175 110),(R u110 Z2175 110)⟩⟩,⟨⟨Z247,Z3649,Z247,Z247⟩,⟨(R Z885 u20 20),(R (R Z5648 u60 60) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1720,(R Z7132 u28 28),Z1720,Z1720⟩,⟨(R u43 Z2413 43),(R Z7755 u28 28),(R u43 Z2413 43),(R u43 Z2413 43)⟩⟩,⟨⟨(R u1 Z392 1),Z4420,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1058,Z6733,Z1058,Z1058⟩,⟨(R u116 Z1852 116),(R Z7256 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2665⟩,⟨⟨Z559,Z4839,Z559,Z559⟩,⟨Z1223,(R Z6853 u95 95),Z1223,Z1223⟩,⟨(R u7 Z1995 7),Z7430,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2877⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3422,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z742 71),Z5431,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1555,(R Z6998 u28 28),Z1555,Z1555⟩,⟨Z2242,(R Z7644 u28 28),Z2242,Z2242⟩⟩,⟨⟨Z297,Z3823,Z297,Z297⟩,⟨Z908,(R (R Z5705 u60 60) u124 124),Z908,Z908⟩,⟨Z1750,Z7158,Z1750,Z1750⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R Z7783 u95 95),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨Z440,(R (R Z4548 u60 60) u124 124),Z440,Z440⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6758,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1874,Z7282,Z1874,Z1874⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨Z585,Z4952,Z585,Z585⟩,⟨(R u121 Z1268 121),Z6885,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u48 Z2038 48),Z7461,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u57 Z2946 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3491,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z787,Z5505,Z787,Z787⟩,⟨Z1606,(R Z7043 u28 28),Z1606,Z1606⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R Z7692 u28 28),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4042 u60 60) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z958,(R (R Z5784 u60 60) u124 124),Z958,Z958⟩,⟨(R u43 Z1773 43),Z7198,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u121 Z2544 121),Z7837,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z479,(R (R Z4703 u60 60) u124 124),Z479,Z479⟩,⟨(R u7 Z1141 7),Z6788,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1920,Z7346,Z1920,Z1920⟩,Z2831⟩,⟨⟨Z621,(R (R Z5000 u60 60) u124 124),Z621,Z621⟩,⟨Z1322,Z6903,Z1322,Z1322⟩,⟨(R Z2081 u112 112),(R Z7513 u95 95),(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u57 (R u43 Z3034 43) 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3321,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5246,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1390 u95 95),Z6938,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2151,(R Z7578 u28 28),Z2151,Z2151⟩⟩,⟨⟨Z185,Z3610,Z185,Z185⟩,⟨(R u65 Z849 65),(R (R Z5584 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R Z7097 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z7741 u28 28),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4308 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z6716,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1831,Z7240,Z1831,Z1831⟩,(R u116 Z2642 116)⟩,⟨⟨(R Z541 u107 107),(R (R Z4797 u60 60) u124 124),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1206,(R (R Z6839 u28 28) u95 95),Z1206,Z1206⟩,⟨Z1963,(R Z7401 u28 28),Z1963,Z1963⟩,Z2862⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3382,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z710 7),(R (R Z5380 u60 60) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1459,Z6977,Z1459,Z1459⟩,⟨(R u43 Z2191 43),Z7605,(R u43 Z2191 43),(R u43 Z2191 43)⟩⟩,⟨⟨Z268,Z3665,Z268,Z268⟩,⟨(R u84 Z891 84),(R (R Z5661 u60 60) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1726,(R Z7144 u95 95),Z1726,Z1726⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7762 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4464 u60 60) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1070,Z6741,Z1070,Z1070⟩,⟨(R u116 Z1856 116),(R Z7264 u95 95),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u116 Z2698 116)⟩,⟨⟨Z573,(R (R Z4857 u60 60) u124 124),Z573,Z573⟩,⟨Z1228,Z6858,Z1228,Z1228⟩,⟨(R u71 Z2010 71),Z7440,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3428,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z758,(R (R Z5452 u60 60) u124 124),Z758,Z758⟩,⟨Z1559,(R Z7005 u95 95),Z1559,Z1559⟩,⟨(R u48 (R u43 Z2247 43) 48),(R Z7654 u95 95),(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩⟩,⟨⟨(R u7 Z305 7),Z3866,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z928,(R (R Z5730 u60 60) u124 124),Z928,Z928⟩,⟨Z1755,(R Z7178 u28 28),Z1755,Z1755⟩,⟨(R u57 Z2512 57),(R Z7791 u95 95),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z453,(R (R Z4583 u60 60) u124 124),Z453,Z453⟩,⟨Z1108,Z6763,Z1108,Z1108⟩,⟨Z1888,Z7287,Z1888,Z1888⟩,Z2758⟩,⟨⟨Z591,Z4966,Z591,Z591⟩,⟨(R u121 Z1276 121),Z6889,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2045 48),Z7470,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u121 Z2956 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3501,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z798,Z5509,Z798,Z798⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7048,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2313,(R Z7702 u95 95),Z2313,Z2313⟩⟩,⟨⟨(R u71 Z330 71),Z4062,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z999 84),(R (R Z5830 u60 60) u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1792,(R Z7205 u28 28),Z1792,Z1792⟩,(R u121 Z2551 121)⟩,⟨⟨Z485,(R (R Z4722 u60 60) u124 124),Z485,Z485⟩,⟨(R u7 Z1148 7),Z6794,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1924,(R Z7355 u28 28),Z1924,Z1924⟩,Z2836⟩,⟨⟨Z628,(R (R Z5045 u60 60) u124 124),Z628,Z628⟩,⟨(R (R Z1339 u94 94) u122 122),Z6909,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u57 Z2089 57),(R (R Z7522 u28 28) u95 95),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3069 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3351,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z680,(R (R Z5275 u60 60) u124 124),Z680,Z680⟩,⟨Z1421,Z6942,Z1421,Z1421⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7589 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3633,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z859,Z5597,Z859,Z859⟩,⟨(R u65 Z1701 65),Z7110,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u48 (R u43 Z2402 43) 48),(R Z7745 u28 28),(R u48 (R u43 Z2402 43) 48),(R u48 (R u43 Z2402 43) 48)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4362 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1032,Z6720,Z1032,Z1032⟩,⟨(R (R Z1844 u52 52) u164 164),Z7247,(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,(R u116 Z2649 116)⟩,⟨⟨Z546,Z4812,Z546,Z546⟩,⟨Z1212,(R Z6843 u28 28),Z1212,Z1212⟩,⟨Z1977,Z7407,Z1977,Z1977⟩,Z2866⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3388,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z719 7),(R (R Z5410 u60 60) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6984,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u43 Z2202 43),Z7612,(R u43 Z2202 43),(R u43 Z2202 43)⟩⟩,⟨⟨Z287,Z3689,Z287,Z287⟩,⟨Z897,Z5668,Z897,Z897⟩,⟨Z1735,Z7148,Z1735,Z1735⟩,⟨(R Z2453 u107 107),(R Z7769 u95 95),(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4505 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1075,Z6748,Z1075,Z1075⟩,⟨(R u116 Z1860 116),Z7268,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u116 (R u84 Z2705 84) 116)⟩,⟨⟨Z577,(R (R Z4892 u60 60) u124 124),Z577,Z577⟩,⟨(R u57 Z1242 57),Z6865,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2018 71),(R Z7449 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u116 Z2911 116)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3446,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u48 Z771 48),(R (R Z5471 u60 60) u124 124),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1564,Z7012,Z1564,Z1564⟩,⟨(R u48 Z2255 48),(R Z7659 u95 95),(R u48 Z2255 48),(R u48 Z2255 48)⟩⟩,⟨⟨(R u7 Z317 7),Z3927,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z940 u20 20),(R (R Z5748 u60 60) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1760,Z7187,Z1760,Z1760⟩,⟨(R u57 Z2521 57),Z7799,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z460,(R (R Z4643 u60 60) u124 124),Z460,Z460⟩,⟨(R (R Z1126 u94 94) u118 118),Z6776,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1900,Z7300,Z1900,Z1900⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z596,Z4985,Z596,Z596⟩,⟨Z1282,Z6893,Z1282,Z1282⟩,⟨Z2057,Z7479,Z2057,Z2057⟩,(R u121 Z2963 121)⟩⟩,⟨⟨⟨Z156,Z3517,Z156,Z156⟩,⟨(R Z807 u112 112),Z5522,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z7056,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7708,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z334,(R (R Z4114 u60 60) u124 124),Z334,Z334⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5855 u60 60) u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1814,Z7214,Z1814,Z1814⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨Z489,(R (R Z4732 u60 60) u124 124),Z489,Z489⟩,⟨(R u71 Z1165 71),(R Z6808 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1937,(R Z7366 u95 95),Z1937,Z1937⟩,Z2848⟩,⟨⟨Z644,(R (R Z5056 u60 60) u124 124),Z644,Z644⟩,⟨Z1358,Z6913,Z1358,Z1358⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z7532 u95 95),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u110 Z687 110),(R (R Z5308 u60 60) u124 124),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1426,Z6953,Z1426,Z1426⟩,⟨(R u110 Z2167 110),(R Z7593 u28 28),(R u110 Z2167 110),(R u110 Z2167 110)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3641,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z873,(R (R Z5641 u60 60) u124 124),Z873,Z873⟩,⟨Z1712,Z7122,Z1712,Z1712⟩,⟨(R u48 (R u43 Z2408 43) 48),(R Z7750 u28 28),(R u48 (R u43 Z2408 43) 48),(R u48 (R u43 Z2408 43) 48)⟩⟩,⟨⟨(R u71 Z370 71),Z4408,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1051,Z6726,Z1051,Z1051⟩,⟨Z1848,(R Z7251 u28 28),Z1848,Z1848⟩,Z2656⟩,⟨⟨Z551,Z4832,Z551,Z551⟩,⟨(R u84 Z1219 84),(R Z6848 u95 95),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1987 7),Z7418,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2873⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3415,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z725 7),Z5419,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z6994 u28 28),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R (R u43 Z2210 43) u171 171),Z7623,(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩⟩,⟨⟨Z293,Z3696,Z293,Z293⟩,⟨(R u84 Z904 84),Z5686,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1741,Z7153,Z1741,Z1741⟩,⟨(R u48 Z2472 48),(R Z7775 u95 95),(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u65 Z428 65),Z4542,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1082,(R Z6754 u28 28),Z1082,Z1082⟩,⟨(R u116 Z1864 116),Z7274,(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2719⟩,⟨⟨Z581,(R (R Z4903 u60 60) u124 124),Z581,Z581⟩,⟨(R u57 Z1250 57),Z6875,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2023 71),(R Z7454 u95 95),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2939 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3471,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u48 Z777 48),Z5498,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1574,Z7027,Z1574,Z1574⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),Z7678,(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩⟩,⟨⟨(R u71 Z321 71),Z3996,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z947 84),(R (R Z5766 u60 60) u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1764,(R Z7192 u28 28),Z1764,Z1764⟩,⟨(R u121 Z2535 121),Z7818,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z469,(R (R Z4686 u60 60) u124 124),Z469,Z469⟩,⟨(R u7 Z1132 7),(R Z6784 u95 95),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1909,(R Z7310 u28 28),Z1909,Z1909⟩,Z2825⟩,⟨⟨Z609,(R (R Z4989 u60 60) u124 124),Z609,Z609⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6897,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2077 u112 112),Z7494,(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3524,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z811,Z5545,Z811,Z811⟩,⟨(R u1 Z1663 1),Z7060,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2334,Z7723,Z2334,Z2334⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4246 u60 60) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1007 84),(R (R Z5864 u60 60) u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1818,Z7220,Z1818,Z1818⟩,(R u116 Z2602 116)⟩,⟨⟨Z493,(R (R Z4749 u60 60) u124 124),Z493,Z493⟩,⟨Z1182,Z6814,Z1182,Z1182⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7377,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z2852⟩,⟨⟨Z650,Z5209,Z650,Z650⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z6922 u28 28),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u121 Z2119 121),(R Z7538 u95 95),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3258 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z657,(R (R Z5233 u60 60) u124 124),Z657,Z657⟩,⟨Z1387,Z6935,Z1387,Z1387⟩,⟨Z2138,Z7561,Z2138,Z2138⟩⟩,⟨⟨Z182,Z3550,Z182,Z182⟩,⟨(R u65 Z843 65),(R (R Z5579 u60 60) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1678 1),Z7078,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R (R Z7737 u28 28) u95 95),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4305 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5872 u60 60) u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1825,Z7227,Z1825,Z1825⟩,Z2632⟩,⟨⟨Z522,Z4776,Z522,Z522⟩,⟨Z1202,Z6831,Z1202,Z1202⟩,⟨Z1957,Z7389,Z1957,Z1957⟩,Z2858⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3376,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z699 u94 94),(R (R Z5350 u60 60) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u84 Z1437 84),Z6964,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2177,(R Z7601 u95 95),Z2177,Z2177⟩⟩,⟨⟨Z263,Z3651,Z263,Z263⟩,⟨(R Z886 u20 20),(R (R Z5650 u60 60) u124 124),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1723,(R Z7133 u28 28),Z1723,Z1723⟩,⟨Z2441,(R Z7756 u28 28),Z2441,Z2441⟩⟩,⟨⟨(R u1 Z396 1),Z4423,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1062,Z6737,Z1062,Z1062⟩,⟨Z1853,(R Z7258 u95 95),Z1853,Z1853⟩,(R u116 Z2693 116)⟩,⟨⟨Z561,(R (R Z4847 u60 60) u124 124),Z561,Z561⟩,⟨Z1224,(R Z6855 u95 95),Z1224,Z1224⟩,⟨(R u7 Z1996 7),(R Z7434 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2878⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3424,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z746 71),Z5437,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1556,(R Z7001 u95 95),Z1556,Z1556⟩,⟨(R u48 (R u43 Z2243 43) 48),(R Z7647 u28 28),(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩⟩,⟨⟨Z298,Z3824,Z298,Z298⟩,⟨Z909,(R (R Z5707 u60 60) u124 124),Z909,Z909⟩,⟨Z1752,Z7159,Z1752,Z1752⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R Z7787 u95 95),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨Z446,Z4557,Z446,Z446⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6759,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1876,Z7283,Z1876,Z1876⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨Z587,Z4953,Z587,Z587⟩,⟨(R u121 Z1270 121),Z6886,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 Z2041 48),Z7463,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3495,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z790,(R (R Z5506 u60 60) u124 124),Z790,Z790⟩,⟨Z1614,(R Z7044 u95 95),Z1614,Z1614⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7693 u28 28),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4043 u60 60) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z969,(R (R Z5786 u60 60) u124 124),Z969,Z969⟩,⟨(R u43 Z1779 43),Z7199,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u121 Z2547 121),Z7843,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z480,(R (R Z4704 u60 60) u124 124),Z480,Z480⟩,⟨(R u7 Z1143 7),Z6789,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1921,Z7348,Z1921,Z1921⟩,Z2832⟩,⟨⟨Z623,(R (R Z5010 u60 60) u124 124),Z623,Z623⟩,⟨(R (R Z1336 u94 94) u122 122),Z6905,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R Z2082 u112 112),Z7515,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3323,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5256 u60 60) u124 124),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1391,Z6939,Z1391,Z1391⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7580,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩⟩,⟨⟨(R u84 Z186 84),Z3611,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u65 Z851 65),(R (R Z5586 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),Z7099,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z7742 u28 28),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4318,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6717,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1833,Z7241,Z1833,Z1833⟩,(R u116 Z2645 116)⟩,⟨⟨(R Z543 u107 107),Z4799,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1207 u20 20),(R Z6840 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u110 Z1965 110),(R Z7402 u95 95),(R u110 Z1965 110),(R u110 Z1965 110)⟩,Z2863⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3384,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z713 7),(R (R Z5395 u60 60) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1461,Z6978,Z1461,Z1461⟩,⟨(R u43 Z2194 43),Z7607,(R u43 Z2194 43),(R u43 Z2194 43)⟩⟩,⟨⟨Z269,Z3666,Z269,Z269⟩,⟨(R u84 Z892 84),Z5664,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1729,Z7145,Z1729,Z1729⟩,⟨(R (R Z2450 u107 107) u112 112),(R Z7763 u28 28),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩⟩,⟨⟨(R Z410 u137 137),Z4468,(R Z410 u137 137),(R Z410 u137 137)⟩,⟨Z1072,Z6743,Z1072,Z1072⟩,⟨Z1857,Z7265,Z1857,Z1857⟩,(R u116 (R u84 Z2699 84) 116)⟩,⟨⟨Z574,(R (R Z4866 u60 60) u124 124),Z574,Z574⟩,⟨Z1232,Z6859,Z1232,Z1232⟩,⟨(R u71 Z2012 71),(R (R Z7444 u28 28) u95 95),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3441,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z761,Z5453,Z761,Z761⟩,⟨Z1560,(R Z7006 u95 95),Z1560,Z1560⟩,⟨(R u48 (R u43 Z2249 43) 48),(R Z7655 u95 95),(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩⟩,⟨⟨(R u7 Z306 7),Z3868,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z932,(R (R Z5741 u60 60) u124 124),Z932,Z932⟩,⟨Z1757,Z7180,Z1757,Z1757⟩,⟨(R u57 Z2515 57),(R Z7793 u95 95),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z456,(R (R Z4584 u60 60) u124 124),Z456,Z456⟩,⟨Z1114,(R Z6769 u28 28),Z1114,Z1114⟩,⟨Z1893,Z7289,Z1893,Z1893⟩,Z2761⟩,⟨⟨Z593,(R (R Z4977 u60 60) u124 124),Z593,Z593⟩,⟨(R u121 Z1277 121),Z6890,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2047 48),Z7471,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u121 Z2957 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3503,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z801,Z5515,Z801,Z801⟩,⟨Z1649,Z7049,Z1649,Z1649⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7704 u95 95),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u71 Z331 71),Z4082,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5833 u60 60) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1794,Z7208,Z1794,Z1794⟩,Z2556⟩,⟨⟨Z486,(R (R Z4724 u60 60) u124 124),Z486,Z486⟩,⟨(R u7 Z1149 7),Z6795,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1925,(R Z7357 u28 28),Z1925,Z1925⟩,Z2839⟩,⟨⟨Z631,(R (R Z5049 u60 60) u124 124),Z631,Z631⟩,⟨(R (R Z1340 u94 94) u122 122),Z6910,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u57 Z2091 57),(R Z7526 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3352,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u110 Z682 110),(R (R Z5290 u60 60) u124 124),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R u84 Z1422 84),Z6943,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7590 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3635,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z864,(R (R Z5606 u60 60) u124 124),Z864,Z864⟩,⟨(R u65 Z1703 65),Z7112,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u48 Z2404 48),(R Z7747 u28 28),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4364 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1044,(R Z6721 u28 28),Z1044,Z1044⟩,⟨Z1845,(R (R Z7248 u28 28) u95 95),Z1845,Z1845⟩,Z2651⟩,⟨⟨Z547,Z4813,Z547,Z547⟩,⟨(R u84 Z1213 84),(R Z6844 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1981 7),Z7412,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2868⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3390,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z720 7),(R (R Z5413 u60 60) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1490,Z6985,Z1490,Z1490⟩,⟨(R u43 Z2204 43),Z7613,(R u43 Z2204 43),(R u43 Z2204 43)⟩⟩,⟨⟨Z288,Z3690,Z288,Z288⟩,⟨(R u84 Z901 84),Z5669,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1737,Z7149,Z1737,Z1737⟩,⟨(R u48 Z2459 48),(R Z7771 u95 95),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4506 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1076,Z6749,Z1076,Z1076⟩,⟨(R u116 Z1861 116),Z7271,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u116 (R u84 Z2708 84) 116)⟩,⟨⟨Z578,(R (R Z4896 u60 60) u124 124),Z578,Z578⟩,⟨(R u57 Z1244 57),Z6866,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2019 71),(R Z7450 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2914⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3447,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z772,Z5472,Z772,Z772⟩,⟨Z1566,Z7017,Z1566,Z1566⟩,⟨Z2257,Z7663,Z2257,Z2257⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3967 u60 60) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z942 u20 20),(R (R Z5750 u60 60) u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1761,Z7188,Z1761,Z1761⟩,⟨(R u57 Z2522 57),Z7800,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z461,(R (R Z4644 u60 60) u124 124),Z461,Z461⟩,⟨(R (R Z1127 u94 94) u118 118),Z6780,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1902,Z7303,Z1902,Z1902⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z597,Z4986,Z597,Z597⟩,⟨Z1288,Z6894,Z1288,Z1288⟩,⟨Z2059,Z7483,Z2059,Z2059⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨⟨Z159,Z3519,Z159,Z159⟩,⟨(R Z808 u112 112),(R (R Z5530 u60 60) u124 124),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z7057,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u110 Z2323 110),Z7713,(R u110 Z2323 110),(R u110 Z2323 110)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4115 u60 60) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1004 84),(R (R Z5858 u60 60) u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1815 u107 107),(R Z7217 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨Z490,Z4745,Z490,Z490⟩,⟨(R u71 Z1167 71),Z6810,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7367 u95 95),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z2849⟩,⟨⟨Z646,Z5196,Z646,Z646⟩,⟨Z1359,Z6918,Z1359,Z1359⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z7534 u95 95),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z689,(R (R Z5310 u60 60) u124 124),Z689,Z689⟩,⟨(R u84 Z1428 84),Z6954,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u110 Z2169 110),(R Z7594 u28 28),(R u110 Z2169 110),(R u110 Z2169 110)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3642,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z882,Z5642,Z882,Z882⟩,⟨Z1713,Z7124,Z1713,Z1713⟩,⟨(R u48 Z2409 48),(R Z7751 u28 28),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z386,(R (R Z4413 u60 60) u124 124),Z386,Z386⟩,⟨Z1053,Z6727,Z1053,Z1053⟩,⟨Z1849,(R Z7252 u28 28),Z1849,Z1849⟩,Z2657⟩,⟨⟨Z553,Z4834,Z553,Z553⟩,⟨(R u84 Z1220 84),(R Z6849 u95 95),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1990 7),Z7419,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2874⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z733 71),Z5425,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6995 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R u43 Z2212 43) u171 171),Z7624,(R (R u43 Z2212 43) u171 171),(R (R u43 Z2212 43) u171 171)⟩⟩,⟨⟨Z294,Z3756,Z294,Z294⟩,⟨(R u84 Z905 84),(R (R Z5696 u60 60) u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1744,Z7154,Z1744,Z1744⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R Z7777 u95 95),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4545 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1088,(R Z6755 u95 95),Z1088,Z1088⟩,⟨Z1866,Z7275,Z1866,Z1866⟩,Z2731⟩,⟨⟨Z582,Z4925,Z582,Z582⟩,⟨(R u57 Z1253 57),Z6878,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2030,(R Z7456 u95 95),Z2030,Z2030⟩,(R u57 Z2940 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3472,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u48 Z778 48),(R (R Z5501 u60 60) u124 124),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1577,Z7028,Z1577,Z1577⟩,⟨(R (R Z2290 u107 107) u112 112),Z7679,(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩⟩,⟨⟨(R u71 Z322 71),Z4002,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z948 84),(R (R Z5777 u60 60) u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1765,Z7194,Z1765,Z1765⟩,⟨(R u121 Z2538 121),Z7823,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z472,(R (R Z4688 u60 60) u124 124),Z472,Z472⟩,⟨(R u7 Z1135 7),Z6785,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1911,(R Z7322 u28 28),Z1911,Z1911⟩,Z2826⟩,⟨⟨Z615,Z4990,Z615,Z615⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6898,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2078 u112 112),(R Z7502 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z3031 57)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3545,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u1 Z814 1),(R (R Z5549 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),Z7071,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2336,Z7727,Z2336,Z2336⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4248 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1008 84),(R (R Z5866 u60 60) u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1819,Z7222,Z1819,Z1819⟩,(R (R Z2611 u118 118) u122 122)⟩,⟨⟨(R u43 Z500 43),Z4750,(R u43 Z500 43),(R u43 Z500 43)⟩,⟨Z1184,Z6818,Z1184,Z1184⟩,⟨Z1951,Z7378,Z1951,Z1951⟩,Z2853⟩,⟨⟨Z651,Z5210,Z651,Z651⟩,⟨Z1370,(R Z6923 u95 95),Z1370,Z1370⟩,⟨(R u121 Z2126 121),Z7542,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z663,Z5234,Z663,Z663⟩,⟨(R Z1388 u95 95),(R Z6936 u28 28),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2140,(R Z7568 u28 28),Z2140,Z2140⟩⟩,⟨⟨(R u84 Z183 84),Z3606,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u65 Z845 65),Z5580,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z7079,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R (R Z7738 u28 28) u95 95),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4306 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1013 84),Z6713,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1827,Z7231,Z1827,Z1827⟩,(R (R Z2634 u52 52) u179 179)⟩,⟨⟨Z525,(R (R Z4782 u60 60) u124 124),Z525,Z525⟩,⟨(R Z1203 u20 20),Z6834,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u110 Z1959 110),Z7398,(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z2859⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3378,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z705,(R (R Z5361 u60 60) u124 124),Z705,Z705⟩,⟨(R Z1443 u124 124),Z6966,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R u110 Z2180 110),(R Z7602 u95 95),(R u110 Z2180 110),(R u110 Z2180 110)⟩⟩,⟨⟨Z265,Z3661,Z265,Z265⟩,⟨(R Z887 u20 20),(R (R Z5652 u60 60) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1724,(R Z7141 u95 95),Z1724,Z1724⟩,⟨Z2443,(R Z7759 u28 28),Z2443,Z2443⟩⟩,⟨⟨(R u1 Z398 1),Z4425,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1064,(R Z6738 u28 28),Z1064,Z1064⟩,⟨(R u116 Z1854 116),(R Z7261 u95 95),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u116 Z2695 116)⟩,⟨⟨Z564,Z4849,Z564,Z564⟩,⟨(R u84 Z1225 84),Z6856,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1997 7),Z7437,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2888⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3425,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z749 71),Z5438,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1557,(R Z7002 u95 95),Z1557,Z1557⟩,⟨(R u43 Z2244 43),(R Z7648 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u7 Z302 7),Z3825,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z915,Z5714,Z915,Z915⟩,⟨Z1753,Z7163,Z1753,Z1753⟩,⟨Z2507,(R Z7788 u95 95),Z2507,Z2507⟩⟩,⟨⟨Z450,(R (R Z4581 u60 60) u124 124),Z450,Z450⟩,⟨Z1103,Z6760,Z1103,Z1103⟩,⟨Z1879,Z7284,Z1879,Z1879⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨Z588,(R (R Z4964 u60 60) u124 124),Z588,Z588⟩,⟨(R u121 Z1271 121),Z6887,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2042,Z7464,Z2042,Z2042⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3498,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z795,Z5507,Z795,Z795⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7045,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2295,(R Z7698 u95 95),Z2295,Z2295⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4044 u60 60) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z997 84),(R (R Z5788 u60 60) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u43 Z1782 43),Z7203,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u121 Z2548 121),Z7847,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z482,(R (R Z4713 u60 60) u124 124),Z482,Z482⟩,⟨(R u7 Z1145 7),Z6790,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1922,Z7349,Z1922,Z1922⟩,Z2833⟩,⟨⟨Z624,(R (R Z5019 u60 60) u124 124),Z624,Z624⟩,⟨(R (R Z1337 u94 94) u122 122),Z6906,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2083,Z7517,Z2083,Z2083⟩,(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3325,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5266 u60 60) u124 124),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1392 u95 95),Z6940,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7581,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩⟩,⟨⟨(R u84 Z187 84),Z3613,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u65 Z854 65),Z5587,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z7100,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u110 Z2396 110) u112 112),(R Z7743 u28 28),(R (R u110 Z2396 110) u112 112),(R (R u110 Z2396 110) u112 112)⟩⟩,⟨⟨(R u71 Z364 71),Z4320,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1017 84),Z6718,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1836,Z7243,Z1836,Z1836⟩,(R u116 Z2646 116)⟩,⟨⟨(R Z544 u107 107),Z4800,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u84 Z1209 84),(R Z6841 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u110 Z1968 110),Z7403,(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z2864⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3385,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z714 7),Z5396,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6982 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u43 Z2196 43),Z7608,(R u43 Z2196 43),(R u43 Z2196 43)⟩⟩,⟨⟨Z270,Z3668,Z270,Z270⟩,⟨(R u84 Z894 84),Z5666,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1732,Z7146,Z1732,Z1732⟩,⟨(R Z2451 u112 112),(R Z7765 u28 28),(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u65 Z415 65),Z4473,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1073,Z6744,Z1073,Z1073⟩,⟨(R u116 Z1858 116),Z7266,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u116 (R u84 Z2702 84) 116)⟩,⟨⟨Z575,(R (R Z4881 u60 60) u124 124),Z575,Z575⟩,⟨Z1235,Z6860,Z1235,Z1235⟩,⟨(R u71 Z2013 71),(R Z7446 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3443,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u48 Z768 48),(R (R Z5462 u60 60) u124 124),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1562,(R Z7008 u95 95),Z1562,Z1562⟩,⟨(R u43 Z2251 43),(R Z7656 u95 95),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u7 Z315 7),Z3895,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z935,Z5743,Z935,Z935⟩,⟨Z1758,Z7181,Z1758,Z1758⟩,⟨(R u57 Z2516 57),(R Z7795 u95 95),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z457,(R (R Z4641 u60 60) u124 124),Z457,Z457⟩,⟨(R Z1123 u94 94),Z6774,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1894,(R Z7297 u28 28),Z1894,Z1894⟩,Z2764⟩,⟨⟨Z594,Z4978,Z594,Z594⟩,⟨(R u121 Z1279 121),(R Z6891 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2050 48),Z7474,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u121 Z2961 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3505,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z805,Z5516,Z805,Z805⟩,⟨(R (R Z1653 u94 94) u95 95),Z7050,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7705,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u71 Z332 71),Z4098,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1001 84),(R (R Z5835 u60 60) u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1803,Z7210,Z1803,Z1803⟩,Z2560⟩,⟨⟨Z487,(R (R Z4729 u60 60) u124 124),Z487,Z487⟩,⟨(R u71 Z1158 71),(R Z6796 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1928,(R Z7358 u28 28),Z1928,Z1928⟩,Z2840⟩,⟨⟨Z635,(R (R Z5052 u60 60) u124 124),Z635,Z635⟩,⟨Z1341,Z6911,Z1341,Z1341⟩,⟨(R u57 Z2093 57),(R Z7527 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z683,(R (R Z5301 u60 60) u124 124),Z683,Z683⟩,⟨Z1423,Z6947,Z1423,Z1423⟩,⟨Z2164,(R Z7591 u28 28),Z2164,Z2164⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3637,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z869,(R (R Z5615 u60 60) u124 124),Z869,Z869⟩,⟨(R u65 Z1704 65),Z7120,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u48 Z2405 48),(R Z7748 u28 28),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u71 Z368 71),Z4368,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1046,Z6723,Z1046,Z1046⟩,⟨Z1846,(R Z7249 u28 28),Z1846,Z1846⟩,Z2652⟩,⟨⟨Z548,(R (R Z4824 u60 60) u124 124),Z548,Z548⟩,⟨(R u84 Z1215 84),(R Z6845 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1984 7),(R Z7413 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2869⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3412,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z722 7),(R (R Z5415 u60 60) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z6988,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u43 Z2207 43),Z7614,(R u43 Z2207 43),(R u43 Z2207 43)⟩⟩,⟨⟨Z290,Z3691,Z290,Z290⟩,⟨(R u84 Z902 84),(R (R Z5670 u60 60) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1739,Z7151,Z1739,Z1739⟩,⟨(R u48 Z2461 48),(R Z7772 u95 95),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4507 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1077,Z6751,Z1077,Z1077⟩,⟨Z1862,Z7272,Z1862,Z1862⟩,(R u116 (R u84 Z2711 84) 116)⟩,⟨⟨Z579,(R (R Z4899 u60 60) u124 124),Z579,Z579⟩,⟨(R u57 Z1245 57),Z6869,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2021 71),(R Z7452 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u116 Z2923 116)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3469,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u48 Z773 48),(R (R Z5486 u60 60) u124 124),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1569,Z7018,Z1569,Z1569⟩,⟨(R u48 Z2260 48),Z7668,(R u48 Z2260 48),(R u48 Z2260 48)⟩⟩,⟨⟨(R u71 Z319 71),Z3976,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z943,(R (R Z5752 u60 60) u124 124),Z943,Z943⟩,⟨Z1762,Z7189,Z1762,Z1762⟩,⟨(R u57 Z2524 57),Z7808,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z462,Z4646,Z462,Z462⟩,⟨(R (R Z1128 u94 94) u118 118),Z6782,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1903,Z7308,Z1903,Z1903⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z598,Z4987,Z598,Z598⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6895,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2069,Z7485,Z2069,Z2069⟩,Z3018⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3521,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z809 u112 112),Z5531,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7058 u28 28),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u110 Z2325 110),Z7714,(R u110 Z2325 110),(R u110 Z2325 110)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4116 u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5860 u60 60) u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1816 u107 107),(R Z7218 u95 95),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨Z491,Z4746,Z491,Z491⟩,⟨(R u71 Z1171 71),Z6811,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7370,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z2850⟩,⟨⟨Z647,(R (R Z5206 u60 60) u124 124),Z647,Z647⟩,⟨(R (R Z1363 u28 28) u155 155),Z6919,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u121 Z2115 121),(R Z7535 u95 95),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u110 Z691 110),(R (R Z5312 u60 60) u124 124),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u84 Z1431 84),Z6955,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2171,(R Z7596 u28 28),Z2171,Z2171⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3644,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z883,(R (R Z5645 u60 60) u124 124),Z883,Z883⟩,⟨Z1717,(R (R Z7128 u28 28) u95 95),Z1717,Z1717⟩,⟨(R u48 Z2411 48),(R Z7753 u28 28),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z387,(R (R Z4414 u60 60) u124 124),Z387,Z387⟩,⟨Z1054,Z6728,Z1054,Z1054⟩,⟨(R u116 Z1850 116),(R Z7253 u28 28),(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2658⟩,⟨⟨Z555,(R (R Z4836 u60 60) u124 124),Z555,Z555⟩,⟨(R u84 Z1221 84),(R Z6851 u95 95),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1992 7),Z7420,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2875⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3418,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z736 71),Z5426,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z6996 u28 28),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R (R u43 Z2213 43) u171 171),Z7627,(R (R u43 Z2213 43) u171 171),(R (R u43 Z2213 43) u171 171)⟩⟩,⟨⟨Z295,Z3818,Z295,Z295⟩,⟨(R u84 Z906 84),(R (R Z5700 u60 60) u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1746,Z7155,Z1746,Z1746⟩,⟨(R (R u48 (R Z2476 u46 46) 48) u176 176),(R Z7778 u95 95),(R (R u48 (R Z2476 u46 46) 48) u176 176),(R (R u48 (R Z2476 u46 46) 48) u176 176)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4546 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6756,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1871,Z7277,Z1871,Z1871⟩,Z2735⟩,⟨⟨Z583,(R (R Z4935 u60 60) u124 124),Z583,Z583⟩,⟨(R u57 Z1254 57),Z6880,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u48 Z2032 48),(R Z7457 u95 95),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u57 Z2941 57)⟩⟩,⟨⟨⟨Z88,Z3488,Z88,Z88⟩,⟨Z779,Z5502,Z779,Z779⟩,⟨Z1578,Z7038,Z1578,Z1578⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R Z7689 u28 28),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩⟩,⟨⟨(R u71 Z324 71),Z4020,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z950 84),Z5779,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u43 Z1767 43),Z7195,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u121 Z2541 121),Z7827,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z476,(R (R Z4701 u60 60) u124 124),Z476,Z476⟩,⟨(R u7 Z1137 7),Z6786,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1914,Z7325,Z1914,Z1914⟩,Z2827⟩,⟨⟨Z618,Z4991,Z618,Z618⟩,⟨Z1316,Z6900,Z1316,Z1316⟩,⟨Z2079,Z7506,Z2079,Z2079⟩,(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3546,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u1 Z817 1),(R (R Z5564 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),(R Z7072 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2339,(R (R Z7734 u28 28) u95 95),Z2339,Z2339⟩⟩,⟨⟨(R u7 Z340 7),Z4254,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5868 u60 60) u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1820,Z7223,Z1820,Z1820⟩,Z2613⟩,⟨⟨(R u43 Z503 43),Z4769,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1191,(R Z6819 u28 28),Z1191,Z1191⟩,⟨(R u110 Z1952 110),Z7379,(R u110 Z1952 110),(R u110 Z1952 110)⟩,Z2854⟩,⟨⟨Z652,(R (R Z5220 u60 60) u124 124),Z652,Z652⟩,⟨Z1375,Z6925,Z1375,Z1375⟩,⟨(R u121 Z2128 121),Z7547,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3319,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5245 u60 60) u124 124),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1389 u95 95),(R Z6937 u95 95),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2145,Z7572,Z2145,Z2145⟩⟩,⟨⟨(R u84 Z184 84),Z3609,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z847 65),(R (R Z5582 u60 60) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),Z7089,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R (R Z7740 u28 28) u95 95),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4307 u60 60) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z6714,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1829,Z7232,Z1829,Z1829⟩,(R (R Z2635 u52 52) u179 179)⟩,⟨⟨Z540,Z4783,Z540,Z540⟩,⟨(R Z1205 u20 20),Z6835,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u110 Z1961 110),Z7400,(R u110 Z1961 110),(R u110 Z1961 110)⟩,Z2860⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3380,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z707 7),(R (R Z5371 u60 60) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1447,Z6976,Z1447,Z1447⟩,⟨(R Z2186 u122 122),(R Z7604 u95 95),(R Z2186 u122 122),(R Z2186 u122 122)⟩⟩,⟨⟨Z267,Z3663,Z267,Z267⟩,⟨(R Z890 u20 20),Z5660,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1725,(R Z7142 u95 95),Z1725,Z1725⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z7760 u28 28),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4462 u60 60) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1067,(R Z6739 u95 95),Z1067,Z1067⟩,⟨Z1855,(R Z7262 u95 95),Z1855,Z1855⟩,(R u116 (R u84 Z2696 84) 116)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4856,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R u84 Z1226 84),Z6857,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2007 71),Z7439,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3427,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z754 u95 95),(R (R Z5441 u60 60) u124 124),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1558,(R Z7004 u95 95),Z1558,Z1558⟩,⟨(R u43 Z2246 43),(R Z7652 u95 95),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u7 Z304 7),Z3854,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z917,(R (R Z5715 u60 60) u124 124),Z917,Z917⟩,⟨Z1754,Z7167,Z1754,Z1754⟩,⟨(R u57 Z2509 57),(R Z7790 u95 95),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z452,(R (R Z4582 u60 60) u124 124),Z452,Z452⟩,⟨Z1105,Z6761,Z1105,Z1105⟩,⟨Z1883,Z7286,Z1883,Z1883⟩,Z2757⟩,⟨⟨Z590,Z4965,Z590,Z590⟩,⟨(R u121 Z1274 121),Z6888,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u48 Z2044 48),Z7469,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u121 Z2955 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3500,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z796,(R (R Z5508 u60 60) u124 124),Z796,Z796⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z7046,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2310,(R Z7701 u95 95),Z2310,Z2310⟩⟩,⟨⟨(R u71 Z329 71),Z4048,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z998 84),(R (R Z5826 u60 60) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1788,Z7204,Z1788,Z1788⟩,⟨(R u121 Z2550 121),Z7850,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z483,(R (R Z4716 u60 60) u124 124),Z483,Z483⟩,⟨(R u7 Z1146 7),Z6792,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1923,(R (R Z7353 u28 28) u95 95),Z1923,Z1923⟩,Z2834⟩,⟨⟨Z625,(R (R Z5034 u60 60) u124 124),Z625,Z625⟩,⟨(R Z1338 u122 122),(R Z6907 u28 28),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7518,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3326,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z679,Z5271,Z679,Z679⟩,⟨(R Z1393 u95 95),Z6941,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2160 u58 58) u170 170),(R (R Z7588 u28 28) u95 95),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩⟩,⟨⟨Z189,Z3632,Z189,Z189⟩,⟨(R u65 Z856 65),(R (R Z5596 u60 60) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),Z7104,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2401,(R Z7744 u28 28),Z2401,Z2401⟩⟩,⟨⟨(R u71 Z365 71),Z4330,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1023,Z6719,Z1023,Z1023⟩,⟨(R (R Z1839 u52 52) u164 164),Z7244,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,(R u116 Z2647 116)⟩,⟨⟨(R Z545 u107 107),(R (R Z4811 u60 60) u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1210,(R Z6842 u28 28),Z1210,Z1210⟩,⟨(R Z1973 u118 118),Z7406,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2865⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3386,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z716 7),(R (R Z5406 u60 60) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6983 u95 95),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u43 Z2198 43),Z7611,(R u43 Z2198 43),(R u43 Z2198 43)⟩⟩,⟨⟨Z285,Z3670,Z285,Z285⟩,⟨Z895,Z5667,Z895,Z895⟩,⟨Z1734,Z7147,Z1734,Z1734⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z7767 u28 28),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩⟩,⟨⟨(R u65 Z418 65),Z4494,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1074,Z6745,Z1074,Z1074⟩,⟨Z1859,Z7267,Z1859,Z1859⟩,(R u116 Z2704 116)⟩,⟨⟨Z576,Z4882,Z576,Z576⟩,⟨(R u57 Z1239 57),Z6864,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2016 71),(R Z7448 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u116 Z2910 116)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3445,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z770,Z5465,Z770,Z770⟩,⟨Z1563,Z7009,Z1563,Z1563⟩,⟨(R u48 Z2253 48),(R Z7657 u95 95),(R u48 Z2253 48),(R u48 Z2253 48)⟩⟩,⟨⟨(R u7 Z316 7),Z3915,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z938 u20 20),(R (R Z5745 u60 60) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1759,Z7183,Z1759,Z1759⟩,⟨(R u57 Z2518 57),Z7798,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z459,(R (R Z4642 u60 60) u124 124),Z459,Z459⟩,⟨(R (R Z1124 u94 94) u118 118),Z6775,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1897,(R Z7298 u95 95),Z1897,Z1897⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z595,Z4979,Z595,Z595⟩,⟨(R u121 Z1280 121),(R Z6892 u95 95),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2053,Z7475,Z2053,Z2053⟩,(R u121 Z2962 121)⟩⟩,⟨⟨⟨Z141,Z3506,Z141,Z141⟩,⟨(R Z806 u112 112),(R (R Z5519 u60 60) u124 124),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z7054,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7707,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4113 u60 60) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1002 84),(R (R Z5837 u60 60) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1813 u107 107),Z7211,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2570⟩,⟨⟨Z488,(R (R Z4730 u60 60) u124 124),Z488,Z488⟩,⟨(R u71 Z1161 71),Z6802,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1931,(R Z7365 u95 95),Z1931,Z1931⟩,Z2843⟩,⟨⟨Z641,(R (R Z5054 u60 60) u124 124),Z641,Z641⟩,⟨Z1352,Z6912,Z1352,Z1352⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7531 u95 95),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3355,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u110 Z685 110),(R (R Z5305 u60 60) u124 124),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u84 Z1425 84),(R Z6950 u95 95),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2166,(R Z7592 u28 28),Z2166,Z2166⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3639,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z871,(R (R Z5630 u60 60) u124 124),Z871,Z871⟩,⟨Z1706,Z7121,Z1706,Z1706⟩,⟨(R u48 (R u43 Z2407 43) 48),(R Z7749 u28 28),(R u48 (R u43 Z2407 43) 48),(R u48 (R u43 Z2407 43) 48)⟩⟩,⟨⟨(R u71 Z369 71),Z4392,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1049,Z6725,Z1049,Z1049⟩,⟨(R u116 Z1847 116),(R Z7250 u28 28),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2655⟩,⟨⟨Z550,Z4825,Z550,Z550⟩,⟨Z1217,(R Z6847 u28 28),Z1217,Z1217⟩,⟨(R u7 Z1986 7),Z7416,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2872⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3413,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z723 7),(R (R Z5417 u60 60) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z6993 u28 28),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u43 Z2209 43),Z7618,(R u43 Z2209 43),(R u43 Z2209 43)⟩⟩,⟨⟨Z292,Z3694,Z292,Z292⟩,⟨(R u84 Z903 84),(R (R Z5685 u60 60) u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1740,Z7152,Z1740,Z1740⟩,⟨(R u48 Z2463 48),(R Z7773 u95 95),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4508 u60 60) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1079,Z6753,Z1079,Z1079⟩,⟨(R u116 Z1863 116),Z7273,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R (R u116 Z2713 116) u124 124)⟩,⟨⟨Z580,(R (R Z4901 u60 60) u124 124),Z580,Z580⟩,⟨(R u57 Z1248 57),Z6874,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2022 71),(R Z7453 u95 95),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3470,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u48 Z774 48),(R (R Z5497 u60 60) u124 124),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1571,Z7022,Z1571,Z1571⟩,⟨Z2283,Z7673,Z2283,Z2283⟩⟩,⟨⟨(R u71 Z320 71),Z3992,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z945 84),Z5763,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1763,Z7191,Z1763,Z1763⟩,⟨(R u57 Z2525 57),Z7809,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z464,(R (R Z4685 u60 60) u124 124),Z464,Z464⟩,⟨Z1129,(R Z6783 u28 28),Z1129,Z1129⟩,⟨Z1905,Z7309,Z1905,Z1905⟩,(R Z2771 u125 125)⟩,⟨⟨Z599,Z4988,Z599,Z599⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6896,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2072,(R Z7491 u28 28),Z2072,Z2072⟩,(R u57 Z3029 57)⟩⟩,⟨⟨⟨Z163,Z3522,Z163,Z163⟩,⟨(R Z810 u112 112),(R (R Z5540 u60 60) u124 124),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1659,(R Z7059 u95 95),Z1659,Z1659⟩,⟨(R u110 Z2330 110),Z7718,(R u110 Z2330 110),(R u110 Z2330 110)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4245 u60 60) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5862 u60 60) u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1817 u107 107),Z7219,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨Z492,Z4747,Z492,Z492⟩,⟨(R u71 Z1174 71),Z6813,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7373,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z2851⟩,⟨⟨Z649,Z5208,Z649,Z649⟩,⟨(R (R Z1364 u28 28) u155 155),Z6920,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u121 Z2117 121),(R Z7536 u95 95),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u110 Z693 110),(R (R Z5325 u60 60) u124 124),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1432,(R Z6961 u28 28),Z1432,Z1432⟩,⟨(R u110 Z2173 110),(R Z7598 u95 95),(R u110 Z2173 110),(R u110 Z2173 110)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3645,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z884,Z5646,Z884,Z884⟩,⟨Z1718,(R Z7130 u28 28),Z1718,Z1718⟩,⟨(R u43 Z2412 43),(R Z7754 u28 28),(R u43 Z2412 43),(R u43 Z2412 43)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4416 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1056,Z6731,Z1056,Z1056⟩,⟨Z1851,(R Z7254 u28 28),Z1851,Z1851⟩,Z2659⟩,⟨⟨Z557,Z4837,Z557,Z557⟩,⟨Z1222,(R Z6852 u95 95),Z1222,Z1222⟩,⟨(R u7 Z1993 7),(R Z7425 u95 95),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2876⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3420,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z740 71),(R (R Z5429 u60 60) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1554,(R Z6997 u28 28),Z1554,Z1554⟩,⟨(R (R u43 Z2215 43) u171 171),Z7639,(R (R u43 Z2215 43) u171 171),(R (R u43 Z2215 43) u171 171)⟩⟩,⟨⟨Z296,Z3822,Z296,Z296⟩,⟨Z907,(R (R Z5703 u60 60) u124 124),Z907,Z907⟩,⟨Z1749,Z7157,Z1749,Z1749⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R Z7779 u95 95),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨Z436,(R (R Z4547 u60 60) u124 124),Z436,Z436⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6757,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1873,Z7278,Z1873,Z1873⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨Z584,(R (R Z4950 u60 60) u124 124),Z584,Z584⟩,⟨(R u121 Z1265 121),Z6884,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2036,(R Z7458 u95 95),Z2036,Z2036⟩,(R u57 Z2945 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3489,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z785,(R (R Z5504 u60 60) u124 124),Z785,Z785⟩,⟨Z1579,Z7042,Z1579,Z1579⟩,⟨(R (R Z2292 u107 107) u124 124),(R Z7690 u28 28),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4041 u60 60) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z952 84),(R (R Z5781 u60 60) u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u43 Z1770 43),Z7197,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u121 Z2542 121),Z7834,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z478,(R (R Z4702 u60 60) u124 124),Z478,Z478⟩,⟨(R u7 Z1139 7),Z6787,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1919,Z7332,Z1919,Z1919⟩,Z2830⟩,⟨⟨Z620,Z4992,Z620,Z620⟩,⟨Z1317,Z6901,Z1317,Z1317⟩,⟨(R Z2080 u112 112),Z7508,(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3547,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u1 Z823 1),(R (R Z5575 u60 60) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1675 1),(R Z7073 u95 95),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2347 u125 125),(R (R Z7735 u28 28) u95 95),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4272,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1010 84),(R (R Z5869 u60 60) u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1822,Z7224,Z1822,Z1822⟩,Z2626⟩,⟨⟨(R u43 Z509 43),Z4770,(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1196,Z6825,Z1196,Z1196⟩,⟨Z1954,Z7380,Z1954,Z1954⟩,Z2855⟩,⟨⟨Z653,Z5221,Z653,Z653⟩,⟨Z1377,Z6932,Z1377,Z1377⟩,⟨(R Z2131 u107 107),Z7548,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45384 ok45384)
