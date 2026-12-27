import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s35028 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112159246352408) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 1116991674103791644) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021443) (lf 136352864403528) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778798148) (lf 828753600296828940) (lf 6778798148) (lf 6778798148))) (node (node (lf 352267) (lf 1026922976333217803) (lf 352267) (lf 352267)) (node (lf 1515657) (lf 7527172396562072010796) (lf 1515657) (lf 1515657)) (node (lf 13490495625) (lf 1117024664687607914) (lf 13490495625) (lf 13490495625)) (node (lf 15906726061) (lf 6272631657866327261206) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731940489) (lf 125351037239307) (lf 9731940489) (lf 9731940489)) (node (lf 35737416605713) (lf 1117012566435643444) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448519) (lf 1103490771497566246) (lf 14027448519) (lf 14027448519)) (node (lf 2007221) (lf 891813892027105312) (lf 2007221) (lf 2007221))) (node (node (lf 102814874558611) (lf 136351924568088) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526453) (lf 1026922976333529146) (lf 12953526453) (lf 12953526453)) (node (lf 1826967) (lf 7305631303900850290696) (lf 1826967) (lf 1826967)) (node (lf 3277089) (lf 1071964475802632260) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204359) (lf 1026906486007955484) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 7822320292945868685340) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840344261) (lf 1026932871938179148) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007335) (lf 7674755338759085572108) (lf 15504007335) (lf 15504007335))) (node (node (lf 112710479126669) (lf 954873081225707592) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816082649251) (lf 1053936877919010860) (lf 102816082649251) (lf 102816082649251)) (node (lf 129206375243971) (lf 1103473177566429196) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090855) (lf 936849887629803542) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3422740499) (lf 136354877988966) (lf 3422740499) (lf 3422740499)) (node (lf 132503030833297) (lf 1116994974383554614) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192781) (lf 134705074077790) (lf 62128917192781) (lf 62128917192781)) (node (lf 17249018097) (lf 7453277329477995986980) (lf 17249018097) (lf 17249018097))) (node (node (lf 17594132414476) (lf 136352864206872) (lf 17594132414476) (lf 17594132414476)) (node (lf 12953542839) (lf 8633977051981774651456) (lf 12953542839) (lf 12953542839)) (node (lf 50033282596890) (lf 828759097586614280) (lf 50033282596890) (lf 50033282596890)) (lf 3244331))) (node (node (node (lf 2483134469) (lf 1053936877918584843) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 8634058096983858167836) (lf 15369412773) (lf 15369412773)) (node (lf 56630151028807) (lf 8634103163766457532500) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040039) (lf 882793492458504212) (lf 2040039) (lf 2040039))) (node (node (lf 385035) (lf 136352864206859) (lf 385035) (lf 385035)) (node (lf 26391299260428) (lf 7379562419573154644020) (lf 26391299260428) (lf 26391299260428)) (node (lf 43985633099844) (lf 1103469879702585366) (lf 43985633099844) (lf 43985633099844)) (node (lf 7584202832) (lf 7305658335394219212826) (lf 7584202832) (lf 7584202832))) (node (node (lf 46732801187861) (lf 85768349646872) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 981884780768084022) (lf 12148170899) (lf 12148170899)) (node (lf 1080978823360118984) (lf 6493884492663606050824) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3293449) (lf 936849888703545382) (lf 3293449) (lf 3293449))) (node (node (lf 10805829783) (lf 136354072313880) (lf 10805829783) (lf 10805829783)) (node (lf 4362469408) (lf 1035933474257371200) (lf 4362469408) (lf 4362469408)) (node (lf 1576312102422429726) (lf 693631310173995020) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3162443))) (node (node (node (lf 1122439) (lf 136351522545716) (lf 1122439) (lf 1122439)) (node (lf 11879637157) (lf 7822230229749414133804) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453641) (lf 1117021365078933594) (lf 44535120453641) (lf 44535120453641)) (node (lf 60480320782378) (lf 130854232637460) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1695879) (lf 1035944469373550603) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 1117002670830846004) (lf 7449485359) (lf 7449485359)) (node (lf 8707800064226900869260) (lf 134702523744288) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9445818464107209818288) (lf 8781559990880253329434) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 819742003734659206) (lf 864790088797028376) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499191) (lf 7527172404258653405242) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 6272568599774962565128) (lf 1728707) (lf 1728707)) (node (lf 3227925) (lf 8191264189316566958122) (lf 3227925) (lf 3227925))) (node (node (lf 53330676293657) (lf 7822194192156302082076) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033746499) (lf 1117004871196311624) (lf 5033746499) (lf 5033746499)) (node (lf 6778806339) (lf 828744804203675660) (lf 6778806339) (lf 6778806339)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 131950455947288) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 8633895967397272535068) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 8634112164368642523208) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789637) (lf 7453250294686092181516) (lf 15369789637) (lf 15369789637))) (node (node (lf 1400971) (lf 136351924568075) (lf 1400971) (lf 1400971)) (node (lf 58826892337187) (lf 8412616112101741101100) (lf 58826892337187) (lf 58826892337187)) (node (lf 14027399305) (lf 1103473177297993736) (lf 14027399305) (lf 14027399305)) (node (lf 15906676941) (lf 828753600967917590) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715081) (lf 16644104288) (lf 10805715081) (lf 10805715081)) (node (lf 11216124826914795126800) (lf 1080962874132398132) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966972619) (lf 1103512761730449446) (lf 14966972619) (lf 14966972619)) (node (lf 2105589) (lf 7305793446681575456800) (lf 2105589) (lf 2105589))) (node (node (lf 120409073868947) (lf 1026926274868150296) (lf 120409073868947) (lf 120409073868947)) (node (lf 1116998273120780468) (lf 8486529196882861523002) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122059885166742) (lf 6493992579054663139336) (lf 122059885166742) (lf 122059885166742)) (node (lf 3195173) (lf 1071965575314260038) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 1080949681804935196) (lf 1335435) (lf 1335435)) (node (lf 10773132750418740527108) (lf 8633977032190565351452) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377247941) (lf 1117021364139409484) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526599) (lf 909809593067159572) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552835717) (lf 109960223260744) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633859947400709554314) (lf 8634112148975479734316) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314800843) (lf 1103496267310956556) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 7453376400973216923670) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 136355146186763) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607889) (lf 7527172402059630149686) (lf 132504104607889) (lf 132504104607889)) (node (lf 62128917192721) (lf 1103503967650562116) (lf 62128917192721) (lf 62128917192721)) (node (lf 3187075) (lf 936849888569327652) (lf 3187075) (lf 3187075))) (node (node (lf 10738704538) (lf 1080976068271767576) (lf 10738704538) (lf 10738704538)) (node (lf 1581239) (lf 1117004870659440704) (lf 1581239) (lf 1581239)) (node (lf 120410684874907) (lf 882806691161735176) (lf 120410684874907) (lf 120410684874907)) (lf 3211569))) (node (node (node (lf 4630814725) (lf 136350984929291) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 1035913683048071196) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736546106405347334) (lf 1117019165652992084) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1974501) (lf 101166075904020) (lf 1974501) (lf 1974501))) (node (node (lf 647215) (lf 1026932874287022156) (lf 647215) (lf 647215)) (node (lf 130303739125901) (lf 8412580087702768582708) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 1103489670912180246) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194349) (lf 7305703371390492999706) (lf 16175194349) (lf 16175194349))) (node (node (lf 83418980840614172431630340) (lf 1080949679992307736) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824099) (lf 1053942375477149750) (lf 12550824099) (lf 12550824099)) (node (lf 1080978823360086160) (lf 7674476113383164837896) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3244301) (lf 7674737338654227218470) (lf 3244301) (lf 3244301))) (node (node (lf 1302683) (lf 16643784728) (lf 1302683) (lf 1302683)) (node (lf 12953526433) (lf 8486529200181396406336) (lf 12953526433) (lf 12953526433)) (node (lf 14967070927) (lf 765688905285664780) (lf 14967070927) (lf 14967070927)) (lf 3178833))) (node (node (node (lf 1122313) (lf 900819990092513334) (lf 1122313) (lf 1122313)) (node (lf 1450151) (lf 7379517379178834346028) (lf 1450151) (lf 1450151)) (node (lf 13490512069) (lf 1080989262411497568) (lf 13490512069) (lf 13490512069)) (node (lf 131407411962059) (lf 936857579513495572) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7600842271574581133446) (lf 136353670062164) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 1117004869854134324) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 1103478676735262756) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 828753601639006240) (lf 679987) (lf 679987))) (node (node (lf 18143619751945) (lf 981883680853491736) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639127) (lf 8486403096093294919738) (lf 12416639127) (lf 12416639127)) (node (lf 1744981) (lf 7305586267904576503816) (lf 1744981) (lf 1744981)) (node (lf 3211543) (lf 936849889374634032) (lf 3211543) (lf 3211543))) (node (node (lf 87046201075363972919820304) (lf 1116987276057215004) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161584323) (lf 8486457146985404858440) (lf 14161584323) (lf 14161584323)) (node (lf 7181459491) (lf 6272586616372495335436) (lf 7181459491) (lf 7181459491)) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 774704907143184412) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 8855274910680699322396) (lf 12013854883) (lf 12013854883)) (node (lf 97926090784102505085681668) (lf 1117024662405906504) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 882806691430170636) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 80999653353768227677749252) (lf 918839882200645643) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 1117004869317263404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979623499) (lf 1103489669972656136) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 828755799991205910) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 1053967664244621323) (lf 14027071633) (lf 14027071633)) (node (lf 106114751783085) (lf 8855464075059188760628) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845519) (lf 1103489672657010736) (lf 16040845519) (lf 16040845519)) (node (lf 17248936159) (lf 7674755349754201849888) (lf 17248936159) (lf 17248936159))) (node (node (lf 8043618171440365453450) (lf 918844280247222296) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3959832602) (lf 1117021362931449914) (lf 3959832602) (lf 3959832602)) (node (lf 16711852233) (lf 828753600028393480) (lf 16711852233) (lf 16711852233)) (node (lf 3162407) (lf 8191246189211708604484) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 837764098019508268) (lf 1597603) (lf 1597603)) (node (lf 15369281699) (lf 8043735265026314502172) (lf 15369281699) (lf 15369281699)) (node (lf 8412670172896167502018) (lf 8634058127770183745620) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1071983720075411622) (lf 765696601867108372) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7527046280383705464964) (lf 1026930672914726923) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 7379517383576880857140) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226456714) (lf 134701985955860) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040943847) (lf 6051252716781923729434) (lf 16040943847) (lf 16040943847))) (node (node (lf 29138736029715) (lf 136355549110384) (lf 29138736029715) (lf 29138736029715)) (node (lf 3959857203) (lf 8412616117599299239990) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461298454544) (lf 1103512763877933126) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3260675) (lf 8191264186018032074788) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 1026937269984591896) (lf 1302559) (lf 1302559)) (node (lf 1532079) (lf 8634031095177303195712) (lf 1532079) (lf 1532079)) (node (lf 120410617757850) (lf 999900281473581064) (lf 120410617757850) (lf 120410617757850)) (lf 3178821))) (node (node (node (lf 11074117765) (lf 918833289358835764) (lf 11074117765) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 8634103132980131954716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503794375) (lf 1026940568519573594) (lf 15503794375) (lf 15503794375)) (node (lf 2040049) (lf 909820588183601172) (lf 2040049) (lf 2040049))) (node (node (lf 1302673) (lf 1080976068271767563) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 7527172400960118521908) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 1103503964563554326) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507191877809) (lf 909828290133966874) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 30238650343447) (lf 900814488306286616) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557179428) (lf 1117018064128081974) (lf 3557179428) (lf 3557179428)) (node (lf 5704933443) (lf 882780298318872584) (lf 5704933443) (lf 5704933443)) (node (lf 3162383) (lf 882806693443436586) (lf 3162383) (lf 3162383))) (node (node (lf 1318945) (lf 136354743484440) (lf 1318945) (lf 1318945)) (node (lf 17248559265) (lf 1117021363334103104) (lf 17248559265) (lf 17248559265)) (node (lf 6510329936) (lf 891789696731086860) (lf 6510329936) (lf 6510329936)) (lf 3342673))) (node (node (node (lf 79791760533807327459983364) (lf 100064887046198) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879620745) (lf 7379562415175108132908) (lf 11879620745) (lf 11879620745)) (node (lf 114912455614601) (lf 1080992560946430048) (lf 114912455614601) (lf 114912455614601)) (node (lf 1071986469458690250) (lf 6051225692985136201750) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 3288473613) (lf 1053962168901124186) (lf 3288473613) (lf 3288473613)) (node (lf 1433771) (lf 8486457135990288580660) (lf 1433771) (lf 1433771)) (node (lf 7449747535) (lf 1103492970386636836) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 828755800662294560) (lf 2007219) (lf 2007219))) (node (node (lf 50031738740763) (lf 1053941275965161496) (lf 50031738740763) (lf 50031738740763)) (node (lf 100617327796375) (lf 1117004870256787514) (lf 100617327796375) (lf 100617327796375)) (node (lf 46734747664404) (lf 828747002958528520) (lf 46734747664404) (lf 46734747664404)) (node (lf 3326231) (lf 7674737344151785357360) (lf 3326231) (lf 3326231))) (node (node (lf 864779649745649808) (lf 7527082315773431414812) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15235342531) (lf 981894676372734024) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 7674539165976971395084) (lf 15369789603) (lf 15369789603)) (lf 112159246352395)))) (node (node (node (node (lf 1138821) (lf 918820095219302428) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 8412580074508629049372) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289283) (lf 1117009269511323724) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 1071957875780075532) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017453136196747268) (lf 136352327270411) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 129204361732267) (lf 1117009267363840044) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291233317385788735498) (lf 1103512759717183496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856897071) (lf 7674638250666331865110) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1543675923) (lf 136354743484427) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 1117019163505508404) (lf 11879686289) (lf 11879686289)) (node (lf 62127843434569) (lf 134703329247300) (lf 62127843434569) (lf 62127843434569)) (node (lf 17181819102) (lf 7453232293481722200100) (lf 17181819102) (lf 17181819102))) (node (node (lf 18143888236557) (lf 1026930672914726936) (lf 18143888236557) (lf 18143888236557)) (node (lf 12550824091) (lf 8043681241621995257920) (lf 12550824091) (lf 12550824091)) (node (lf 50033349713947) (lf 6494019600652427411464) (lf 50033349713947) (lf 50033349713947)) (lf 3309863))) (node (node (node (lf 1409359877) (lf 94567060471852) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 8855392004271011168284) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172895966150788) (lf 1035944469373648980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 747685501624123412) (lf 1892581) (lf 1892581))) (node (node (lf 253969) (lf 1080973870792310856) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 7822257255745224917044) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 134703730999316) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 7453205266386399789082) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004497941) (lf 864776894657298456) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691405331) (lf 1117002670965063734) (lf 3691405331) (lf 3691405331)) (node (lf 132505178579145) (lf 5534653800828964536328) (lf 132505178579145) (lf 132505178579145)) (node (lf 3178761) (lf 7453277330577507614758) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 136353669611544) (lf 2080595991) (lf 2080595991)) (node (lf 864793395251757214) (lf 8486484164185122619456) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 53332690034719) (lf 7674755336560062316552) (lf 53332690034719) (lf 53332690034719)) (lf 3227975))) (node (node (node (lf 73735) (lf 1035926877187244043) (lf 73735) (lf 73735)) (node (lf 12282290339) (lf 8855491083462813499420) (lf 12282290339) (lf 12282290339)) (node (lf 8486430125394151096454) (lf 8855464095949909688410) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 108863999754260) (lf 1925227) (lf 1925227))) (node (node (lf 1433739) (lf 981901276328181844) (lf 1433739) (lf 1433739)) (node (lf 1062946280693858444) (lf 8412616116499787612212) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323533) (lf 1103478676064174106) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248952529) (lf 7453376403172240179226) (lf 17248952529) (lf 17248952529))) (node (node (lf 10256632915856673923078) (lf 1053936877918584856) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1098979476296319140) (lf 1117024661197946934) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14698586323) (lf 5682272789415183171592) (lf 14698586323) (lf 14698586323)) (node (lf 3293455) (lf 1071957877793341482) (lf 3293455) (lf 3293455))) (node (node (lf 35736342732825) (lf 136355548889112) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027619828400288) (lf 8412634141893413404744) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6510215200) (lf 1071933684510261260) (lf 6510215200) (lf 6510215200)) (lf 3277151))) (node (node (node (lf 13490069641) (lf 136351656796214) (lf 13490069641) (lf 13490069641)) (node (lf 1351817) (lf 8412580083304722071596) (lf 1351817) (lf 1351817)) (node (lf 14027399365) (lf 1117021365750022244) (lf 14027399365) (lf 14027399365)) (node (lf 1071985919098699946) (lf 828750302432985110) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5435957257) (lf 136354072313867) (lf 5435957257) (lf 5435957257)) (node (lf 1958063) (lf 8412697181293080428596) (lf 1958063) (lf 1958063)) (node (lf 6375989319) (lf 1103475378334548006) (lf 6375989319) (lf 6375989319)) (node (lf 134155586912434) (lf 7305703374689027883040) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 85232590957989897410068490) (lf 954863182198259736) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639157) (lf 8855392020763685584954) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 6125039683181291503624) (lf 1827027) (lf 1827027)) (node (lf 3277083) (lf 891820490707484740) (lf 3277083) (lf 3277083))) (node (node (lf 105563922088080) (lf 8412526031313100505116) (lf 105563922088080) (lf 105563922088080)) (node (lf 1613893) (lf 8855419050058031251528) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 7453205258689818394636) (lf 15772442819) (lf 15772442819)) (lf 94567328481304))))) (node (node (node (node (node (lf 155653) (lf 116557561364504) (lf 155653) (lf 155653)) (node (lf 3422855203) (lf 7379517370382741323804) (lf 3422855203) (lf 3422855203)) (node (lf 46734412161093) (lf 8634103157169387765832) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778798116) (lf 7305658327697637818380) (lf 6778798116) (lf 6778798116))) (node (node (lf 614411) (lf 1035930175722176523) (lf 614411) (lf 614411)) (node (lf 828759099600830600) (lf 7822320301741961707564) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13490495625) (lf 134699301371912) (lf 13490495625) (lf 13490495625)) (node (lf 16175177957) (lf 6493992586751244533782) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715085) (lf 126450683084811) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446957) (lf 1026919677798645812) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966989007) (lf 1103492970520854566) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 909828290536620064) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407060603027) (lf 900825483422728216) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184565) (lf 1035930175722487866) (lf 136902151184565) (lf 136902151184565)) (node (lf 1630359) (lf 7453205256490795139080) (lf 1630359) (lf 1630359)) (node (lf 3293473) (lf 909835988728627270) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1335431) (lf 1026906486276390940) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 900805693824106524) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342661) (lf 136353132838988) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 101165136265236) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552868493) (lf 954873077803057163) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167055019) (lf 1080958476085887020) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314784459) (lf 1103475376589717516) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194347) (lf 999900282413105174) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570224147) (lf 136354877718539) (lf 5570224147) (lf 5570224147)) (node (lf 12953460881) (lf 7379562420672666271798) (lf 12953460881) (lf 12953460881)) (node (lf 62127843418129) (lf 134706147819630) (lf 62127843418129) (lf 62127843418129)) (node (lf 17249018049) (lf 882806693040783396) (lf 17249018049) (lf 17249018049))) (node (node (lf 17594132365324) (lf 954875276826345496) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953542831) (lf 8855337980866691924032) (lf 12953542831) (lf 12953542831)) (node (lf 122610245066955) (lf 7305703361494888349704) (lf 122610245066955) (lf 122610245066955)) (lf 3260715))) (node (node (node (lf 4630618117) (lf 1080958476085461003) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 8855419025868775440412) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027628456416746422278) (lf 8855464092651374805076) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1892553) (lf 891800691847462932) (lf 1892553) (lf 1892553))) (node (node (lf 385031) (lf 136352864755784) (lf 385031) (lf 385031)) (node (lf 97318390292645) (lf 7822284277342989189172) (lf 97318390292645) (lf 97318390292645)) (node (lf 43985633099788) (lf 1103472078725873686) (lf 43985633099788) (lf 43985633099788)) (node (lf 7584202800) (lf 7453232287984164061210) (lf 7584202800) (lf 7584202800))) (node (node (lf 46732801122309) (lf 1026906483658555416) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550856883) (lf 8412697182392592056374) (lf 12550856883) (lf 12550856883)) (node (lf 941365585509941392) (lf 828739306377019400) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3326217) (lf 999900283486847014) (lf 3326217) (lf 3326217))) (node (node (lf 1319071) (lf 125351037239320) (lf 1319071) (lf 1319071)) (node (lf 4362469408) (lf 1053947873035288640) (lf 4362469408) (lf 4362469408)) (node (lf 14967070927) (lf 720652908340871180) (lf 14967070927) (lf 14967070927)) (lf 3195211))) (node (node (node (lf 1237127) (lf 136351521865739) (lf 1237127) (lf 1237127)) (node (lf 12416508069) (lf 8412526040109193527340) (lf 12416508069) (lf 12416508069)) (node (lf 44535120437257) (lf 1117024663613866074) (lf 44535120437257) (lf 44535120437257)) (node (lf 58830449360938) (lf 891820483057057812) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1433759) (lf 1080980467862077524) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 8412634130898297126964) (lf 3154468903) (lf 3154468903)) (node (lf 1062963875027697804) (lf 1103496268653133856) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974947) (lf 828752502127362080) (lf 974947) (lf 974947))) (node (node (lf 18143619768341) (lf 900818886352863256) (lf 18143619768341) (lf 18143619768341)) (node (lf 64874877435926) (lf 7822320309438543102010) (lf 64874877435926) (lf 64874877435926)) (node (lf 1728659) (lf 6493929528659879837704) (lf 1728659) (lf 1728659)) (node (lf 3277077) (lf 882806693846089776) (lf 3277077) (lf 3277077))) (node (node (lf 53330676293649) (lf 774704904257503260) (lf 53330676293649) (lf 53330676293649)) (node (lf 5570650179) (lf 8043735289215570313288) (lf 5570650179) (lf 5570650179)) (node (lf 7181492323) (lf 7305586270103599759372) (lf 7181492323) (lf 7181492323)) (lf 3309935)))) (node (node (node (node (lf 286731) (lf 16644104216) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 1116992773615435804) (lf 12013838499) (lf 12013838499)) (node (lf 46734412128261) (lf 1117019164847685704) (lf 46734412128261) (lf 46734412128261)) (node (lf 125909316706469) (lf 828759097855049740) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1663115) (lf 136351925231674) (lf 1663115) (lf 1663115)) (node (lf 58827831877675) (lf 8486403088396713525292) (lf 58827831877675) (lf 58827831877675)) (node (lf 1646729) (lf 1103475376321282056) (lf 1646729) (lf 1646729)) (node (lf 15906676909) (lf 7305658333195195957270) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456905) (lf 16643784715) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333678096) (lf 136351522226228) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040714443) (lf 1103478677137915946) (lf 16040714443) (lf 16040714443)) (node (lf 2105581) (lf 7674728328156437577760) (lf 2105581) (lf 2105581))) (node (node (lf 6862900449933387776138) (lf 1035933474257109016) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1531963) (lf 8855464078357723643962) (lf 1531963) (lf 1531963)) (node (lf 1745097) (lf 828752500516749320) (lf 1745097) (lf 1745097)) (node (lf 3227941) (lf 936859785516154954) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 136349911932956) (lf 1597579) (lf 1597579)) (node (lf 10773348923200854310916) (lf 8855337961075482624028) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 1117024662674341964) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526567) (lf 936831191234035732) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552966797) (lf 109960491696200) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913991695816810634) (lf 1117019162968637484) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314768067) (lf 134700912082964) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192058031) (lf 7674737329858134196246) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013756563) (lf 136355146457194) (lf 12013756563) (lf 12013756563)) (node (lf 8855301943827497320592) (lf 7822320307239519846454) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 101553310987325458780586000) (lf 1103512763743715396) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195139) (lf 7453376408669798318116) (lf 3195139) (lf 3195139))) (node (node (lf 87971467575436) (lf 136353132675096) (lf 87971467575436) (lf 87971467575436)) (node (lf 1581231) (lf 8043735284817523802176) (lf 1581231) (lf 1581231)) (node (lf 122060489244874) (lf 891813890416492552) (lf 122060489244874) (lf 122060489244874)) (lf 3244337))) (node (node (node (lf 9463472261) (lf 136350985707564) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 1080949679992864796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736546106338197510) (lf 8855491114249139077204) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2040037) (lf 909817289648668692) (lf 2040037) (lf 2040037))) (node (node (lf 81605370723245044590002182) (lf 1026932871938015243) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 8486367063997741006900) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 1103490770423824406) (lf 130306155323595) (lf 130306155323595)) (node (lf 17248952559) (lf 7453277323980437848090) (lf 17248952559) (lf 17248952559))) (node (node (lf 83418980840616371454885892) (lf 136349911056408) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12550824083) (lf 136351656443958) (lf 12550824083) (lf 12550824083)) (node (lf 1080978823225868432) (lf 675614712372822024) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3260685) (lf 828759099868315690) (lf 3260685) (lf 3260685))) (node (node (lf 14966579355) (lf 1035953265466703896) (lf 14966579355) (lf 14966579355)) (node (lf 17248559289) (lf 8855464081656258527296) (lf 17248559289) (lf 17248559289)) (node (lf 1827023) (lf 792710503452540940) (lf 1827023) (lf 1827023)) (lf 3211601))) (node (node (node (lf 40133852209157) (lf 954863185889493046) (lf 40133852209157) (lf 40133852209157)) (node (lf 1515687) (lf 1116992774689177644) (lf 1515687) (lf 1515687)) (node (lf 13490512069) (lf 136354743484512) (lf 13490512069) (lf 13490512069)) (node (lf 131407411962027) (lf 936859778536783892) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1187857) (lf 119856096346202) (lf 1187857) (lf 1187857)) (node (lf 1450159) (lf 8043735278220454035508) (lf 1450159) (lf 1450159)) (node (lf 5436465227) (lf 134702523777060) (lf 5436465227) (lf 5436465227)) (node (lf 64877763379250) (lf 7305658338692754096160) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 17593863946248) (lf 98962489376792) (lf 17593863946248) (lf 17593863946248)) (node (lf 101717107859607) (lf 8633977048683239768122) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734814781461) (lf 7453160220494521352200) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227927) (lf 999900284157935664) (lf 3227927) (lf 3227927))) (node (node (lf 87046201075363972919787536) (lf 6715425576528734748700) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235326147) (lf 8634031099575349706824) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 828747003226963980) (lf 15504023779) (lf 15504023779)) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 810733704162213916) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 1116994972638724124) (lf 15235080355) (lf 15235080355)) (node (lf 97926681079912863791333380) (lf 8043735291414593568844) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 891813890684928012) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 1026926274868150283) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 8043735273822407524396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 1103490769484300296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929895) (lf 7453250300183650320406) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14027202705) (lf 1080989263955099748) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849709) (lf 1117018063993864244) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 1103490772168654896) (lf 1712209) (lf 1712209)) (node (lf 2105583) (lf 8191264183819008819232) (lf 2105583) (lf 2105583))) (node (node (lf 8043618172539877081226) (lf 954873077803057176) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3959767066) (lf 1117024661466382394) (lf 3959767066) (lf 3959767066)) (node (lf 16644735176) (lf 7305658325498614562824) (lf 16644735176) (lf 16644735176)) (node (lf 3211559) (lf 8781560015069509140550) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 918828891043889196) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 8412670146501176623132) (lf 99517413499043) (lf 99517413499043)) (node (lf 7822338331541218279556) (lf 8855419056655101018196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175128805) (lf 101165404733460) (lf 16175128805) (lf 16175128805))) (node (node (lf 7527046286980976582794) (lf 1035937874518523976) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 7822239241346715402292) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058123378647646346) (lf 16443179028) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943823) (lf 6272613645666841002010) (lf 16040943823) (lf 16040943823))) (node (node (lf 29139004465171) (lf 774704900767711256) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187603) (lf 8486403093894271664182) (lf 3557187603) (lf 3557187603)) (node (lf 114912858317001) (lf 1103496271471706186) (lf 114912858317001) (lf 114912858317001)) (node (lf 3293443) (lf 828755801064947750) (lf 3293443) (lf 3293443))) (node (node (lf 2214846491) (lf 1035944469373550616) (lf 2214846491) (lf 2214846491)) (node (lf 1532063) (lf 8855392024062220468288) (lf 1532063) (lf 1532063)) (node (lf 999919527894007962) (lf 1071957875511640072) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342661))) (node (node (node (lf 13221601413) (lf 954862086377865268) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 8855464061865049227292) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893165251) (lf 1080983764853325914) (lf 13893165251) (lf 13893165251)) (node (lf 1974473) (lf 101166881308692) (lf 1974473) (lf 1974473))) (node (node (lf 1433745) (lf 136353133158476) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907620) (lf 7822320306140008218676) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886871693) (lf 1103512760656707606) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177937) (lf 936849887898239002) (lf 16175177937) (lf 16175177937))) (node (node (lf 84022336846697872777953286) (lf 954857684640038936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557179412) (lf 1117019163639726134) (lf 3557179412) (lf 3557179412)) (node (lf 5704933395) (lf 891787497707831304) (lf 5704933395) (lf 5704933395)) (node (lf 3211535) (lf 891813892698193962) (lf 3211535) (lf 3211535))) (node (node (lf 35736342749213) (lf 136354877718552) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115288670369) (lf 1117024661869035584) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332622835744) (lf 909804095509004300) (lf 53332622835744) (lf 53332622835744)) (lf 3162463))) (node (node (node (lf 9740205138888510980100) (lf 1080963975187660854) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450149) (lf 7822284272944942678060) (lf 1450149) (lf 1450149)) (node (lf 1646791) (lf 136355146186848) (lf 1646791) (lf 1646791)) (node (lf 1071986469458690218) (lf 6272586621870053474326) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 5435957261) (lf 1080983766665396314) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 8634031088580233429044) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 1103496268921569316) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 7305676353091263610912) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707987) (lf 1080962874132037656) (lf 50031738707987) (lf 50031738707987)) (node (lf 12282290327) (lf 8043735281518988918842) (lf 12282290327) (lf 12282290327)) (node (lf 5704810516) (lf 7305604282303086018568) (lf 5704810516) (lf 5704810516)) (node (lf 3162395) (lf 7674755358550294872112) (lf 3162395) (lf 3162395))) (node (node (lf 88521290514576) (lf 7822230220953321111580) (lf 88521290514576) (lf 88521290514576)) (node (lf 14161633475) (lf 8412697192288196706376) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 6272613637970259607564) (lf 15772475619) (lf 15772475619)) (lf 9060483083)))) (node (node (node (node (lf 1204357) (lf 954848892238331932) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 8486367050803601473564) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 981896875395989580) (lf 125907840311491) (lf 125907840311491)) (node (lf 65427854647335) (lf 7453367388276404027404) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 95117487743109) (lf 136352327884864) (lf 95117487743109) (lf 95117487743109)) (node (lf 102815948431523) (lf 981879283209945132) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410416455883) (lf 134699569807372) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076833839) (lf 882806692101259286) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1812111379) (lf 136354743804004) (lf 1812111379) (lf 1812111379)) (node (lf 16174686381) (lf 8855491096656953032756) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192783) (lf 134703463465030) (lf 62128917192783) (lf 62128917192783)) (node (lf 2105593) (lf 828755800930730020) (lf 2105593) (lf 2105593))) (node (node (lf 15944730714125) (lf 1035937872303685656) (lf 15944730714125) (lf 15944730714125)) (node (lf 12550758555) (lf 900825485033406528) (lf 12550758555) (lf 12550758555)) (node (lf 51683154083914) (lf 828755799051681800) (lf 51683154083914) (lf 51683154083914)) (lf 3326247))) (node (node (node (lf 2483101701) (lf 94564442800139) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 1117009266290098204) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172896167501956) (lf 1053958868151566420) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16712081639) (lf 765699900402040852) (lf 16712081639) (lf 16712081639))) (node (node (lf 385041) (lf 1080973869248479243) (lf 385041) (lf 385041)) (node (lf 26391299309604) (lf 8412553066105004310580) (lf 26391299309604) (lf 26391299309604)) (node (lf 44535388921869) (lf 134704133701652) (lf 44535388921869) (lf 44535388921869)) (node (lf 8855513644349823500462) (lf 7674566195271317061658) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46731190542357) (lf 900805692213133336) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282405043) (lf 1117004869988352054) (lf 12282405043) (lf 12282405043)) (node (lf 114912724066449) (lf 5903588682303826657288) (lf 114912724066449) (lf 114912724066449)) (node (lf 3211529) (lf 882806693175001126) (lf 3211529) (lf 3211529))) (node (node (lf 6375596059) (lf 119853210615832) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 8634058116775067467840) (lf 1581121) (lf 1581121)) (node (lf 12913153249393756454942) (lf 8191264170624869285896) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260743))) (node (node (node (lf 188423) (lf 1053941275965161483) (lf 188423) (lf 188423)) (node (lf 12282355879) (lf 1117021360918183964) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 1117018066544001114) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 111063023042580) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695883) (lf 116557293027412) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 8486403092794760036404) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 1103472079396962336) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248952497) (lf 7674737332057157451802) (lf 17248952497) (lf 17248952497))) (node (node (lf 10256632915856606773254) (lf 1080958476085461016) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 134152768102578) (lf 7379562422871689527354) (lf 134152768102578) (lf 134152768102578)) (node (lf 14295916739) (lf 5903633718300100444168) (lf 14295916739) (lf 14295916739)) (node (lf 3326223) (lf 7453376411968333201450) (lf 3326223) (lf 3326223))) (node (node (lf 53328528777241) (lf 6641602571436743295004) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 8486421118188385828936) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 6051207673089068548108) (lf 1859683) (lf 1859683)) (lf 3318163))) (node (node (node (lf 900799099506311300) (lf 900822189384204346) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12416589961) (lf 8633941012189639344172) (lf 12416589961) (lf 12416589961)) (node (lf 14027399365) (lf 1117024664284954724) (lf 14027399365) (lf 14027399365)) (node (lf 16175177963) (lf 7305631311597431685142) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288604689) (lf 136354072715354) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 8486484157588052852788) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 1103478676869480486) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 7453277327278972731424) (lf 2040053) (lf 2040053))) (node (node (lf 87421711769747) (lf 136351656099864) (lf 87421711769747) (lf 87421711769747)) (node (lf 136901614297269) (lf 1117009268303364154) (lf 136901614297269) (lf 136901614297269)) (node (lf 1728711) (lf 6493974564656153624584) (lf 1728711) (lf 1728711)) (node (lf 3178785) (lf 909834889216999492) (lf 3178785) (lf 3178785))) (node (node (lf 105563922071696) (lf 8486313007608072929308) (lf 105563922071696) (lf 105563922071696)) (node (lf 46734143692867) (lf 1117012567777820744) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772442787) (lf 7674566187574735667212) (lf 15772442787) (lf 15772442787)) (lf 98965375057944))))) (node (node (node (node (node (lf 286725) (lf 119856096296984) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 7822239228152575868956) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 8855464086054305038408) (lf 55530505183301) (lf 55530505183301)) (node (lf 55531914428452) (lf 7453232280287582666764) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1155211) (lf 1053944576715079738) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 8043681230626878980140) (lf 1400875) (lf 1400875)) (node (lf 1712329) (lf 1103464381204840456) (lf 1712329) (lf 1712329)) (node (lf 16175177933) (lf 7453223278585886048278) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456909) (lf 128649974775819) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446929) (lf 1035926877187604532) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040730831) (lf 1103496269055787046) (lf 16040730831) (lf 16040730831)) (node (lf 2105593) (lf 936849888300892192) (lf 2105593) (lf 2105593))) (node (node (lf 120409073885339) (lf 954868679756480536) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622837) (lf 1053944574500405306) (lf 16711622837) (lf 16711622837)) (node (lf 14967005383) (lf 7674566185375712411656) (lf 14967005383) (lf 14967005383)) (node (lf 3326241) (lf 936857586492899398) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597575) (lf 1035913683047514123) (lf 1597575) (lf 1597575)) (node (lf 55528357404677) (lf 8412616103305648078876) (lf 55528357404677) (lf 55528357404677)) (node (lf 125908377215173) (lf 1117018065604477004) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 882787994900283412) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049477) (lf 954873081494143048) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167022243) (lf 136350985355308) (lf 129205167022243) (lf 129205167022243)) (node (lf 120410416439491) (lf 1103478675124649996) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192090831) (lf 7305793441184017317910) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403111059) (lf 136354878021734) (lf 10403111059) (lf 10403111059)) (node (lf 16174817457) (lf 8043645207327418089526) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192777) (lf 1103490773510832196) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248952513) (lf 891813892295540772) (lf 17248952513) (lf 17248952513))) (node (node (lf 88521223397517) (lf 112156629106712) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581243) (lf 1117002671636152384) (lf 1581243) (lf 1581243)) (node (lf 122610245066907) (lf 7453277314084833198088) (lf 122610245066907) (lf 122610245066907)) (lf 3309867))) (node (node (node (lf 2483200005) (lf 136350984929287) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 1117012564825030684) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 1117018066141347924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712081637) (lf 909815090625380372) (lf 16712081637) (lf 16712081637))) (node (node (lf 385055) (lf 954875280248963148) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 8043645206227906461748) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336164282380) (lf 1103478675795738646) (lf 42336164282380) (lf 42336164282380)) (node (lf 62129789599792) (lf 828755800259641370) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 83417800140907063963435012) (lf 1035913683047514136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 1117012566569861174) (lf 12282388643) (lf 12282388643)) (node (lf 8855378520966094717072) (lf 7305541231908302716936) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3178765) (lf 1071957877524906022) (lf 3178765) (lf 3178765))) (node (node (lf 14966595743) (lf 126450683084824) (lf 14966595743) (lf 14966595743)) (node (lf 4362469408) (lf 1080969471202164800) (lf 4362469408) (lf 4362469408)) (node (lf 1827035) (lf 738667307118788620) (lf 1827035) (lf 1827035)) (lf 3244363))) (node (node (node (lf 1368199) (lf 136351522578484) (lf 1368199) (lf 1368199)) (node (lf 1368229) (lf 8633886968994110799916) (lf 1368229) (lf 1368229)) (node (lf 43985364615176) (lf 1035953265466703968) (lf 43985364615176) (lf 43985364615176)) (node (lf 131407546245323) (lf 936856480001851412) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695903) (lf 136353670029396) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 8633995059783214399540) (lf 7449468971) (lf 7449468971)) (node (lf 1062962225558880396) (lf 1103473179177041956) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811091) (lf 7305649331493499338784) (lf 811091) (lf 811091))) (node (node (lf 13745439023113) (lf 918833285130780696) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957911) (lf 900822186498523194) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569923) (lf 828744803935240200) (lf 14698569923) (lf 14698569923)) (node (lf 3293461) (lf 891813893100847152) (lf 3293461) (lf 3293461))) (node (node (lf 87045020344130017658339344) (lf 8633850931400998748188) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13356277955) (lf 954873078608461896) (lf 13356277955) (lf 13356277955)) (node (lf 6913024067) (lf 7453160222693544607756) (lf 6913024067) (lf 6913024067)) (lf 3342703)))) (node (node (node (node (lf 548875) (lf 16643194891) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 7527109337371195686940) (lf 15235063971) (lf 15235063971)) (node (lf 55530505150469) (lf 8855491107652069310536) (lf 55530505150469) (lf 55530505150469)) (node (lf 15906676933) (lf 7305703363693911605260) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 900825483422728199) (lf 1155085) (lf 1155085)) (node (lf 58827831894059) (lf 8855337969871575646252) (lf 58827831894059) (lf 58827831894059)) (node (lf 1663051) (lf 1103478674856214536) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 7674593214670058078230) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940553) (lf 16644137056) (lf 14026940553) (lf 14026940553)) (node (lf 11216124835161333661712) (lf 8486529193584326639668) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14966972615) (lf 134702523826218) (lf 14966972615) (lf 14966972615)) (node (lf 2007277) (lf 7453376406470775062560) (lf 2007277) (lf 2007277))) (node (node (lf 8043492070650799079562) (lf 1080969471201902616) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 32439015923739) (lf 1117018064396517434) (lf 32439015923739) (lf 32439015923739)) (node (lf 2040021) (lf 7453223270889304653832) (lf 2040021) (lf 2040021)) (node (lf 3260709) (lf 999913478834339920) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 136349911056395) (lf 1335443) (lf 1335443)) (node (lf 11611185315) (lf 1117002669220233244) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311429) (lf 8412697198885266473044) (lf 125907840311429) (lf 125907840311429)) (node (lf 127008828350631) (lf 720660604922314772) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 6346382602072256233604) (lf 1026930672914726919) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913990596238000266) (lf 1117021361991925804) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8043708269824413548682) (lf 134701180551188) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194319) (lf 7674755344256643710998) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161240211) (lf 136355549077616) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 8043681236124437119030) (lf 1466419) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 1103492972668338246) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3227907) (lf 7674737337554715590692) (lf 3227907) (lf 3227907))) (node (node (lf 10537353356) (lf 981901273039798296) (lf 10537353356) (lf 10537353356)) (node (lf 1581215) (lf 954868680561950784) (lf 1581215) (lf 1581215)) (node (lf 122060489244826) (lf 909828288926007304) (lf 122060489244826) (lf 122060489244826)) (lf 3309873))) (node (node (node (lf 11074084997) (lf 900818890580885556) (lf 11074084997) (lf 11074084997)) (node (lf 56628540137507) (lf 136349911613468) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490512067) (lf 1117021364676280404) (lf 13490512067) (lf 13490512067)) (node (lf 1876169) (lf 101166210138132) (lf 1876169) (lf 1876169))) (node (node (lf 1187979) (lf 1035940071326973963) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 8633941016587685855284) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 1103492969447112726) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194321) (lf 882806692369694746) (lf 16175194321) (lf 16175194321))) (node (node (lf 1237015) (lf 810742494416699416) (lf 1237015) (lf 1237015)) (node (lf 6863008549520194945170) (lf 8486529194683838267446) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728595) (lf 720650709317615624) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 7305703380186586021930) (lf 3293453) (lf 3293453))) (node (node (lf 1302679) (lf 1053967664244621336) (lf 1302679) (lf 1302679)) (node (lf 12953460897) (lf 1117018064799170624) (lf 12953460897) (lf 12953460897)) (node (lf 1826975) (lf 101164465160204) (lf 1826975) (lf 1826975)) (lf 3244369))) (node (node (node (lf 40133852274697) (lf 981884783653765174) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368201) (lf 7379535393577343860780) (lf 1368201) (lf 1368201)) (node (lf 14027399367) (lf 1053968763756265568) (lf 14027399367) (lf 14027399367)) (node (lf 131407411765419) (lf 999910174259494932) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1140957193) (lf 1026940571136852058) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 954862083492184116) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 1103489671851704356) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 7453232291282698944544) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 1026919677798285336) (lf 1269787) (lf 1269787)) (node (lf 12282388647) (lf 8855337977568157040698) (lf 12282388647) (lf 12282388647)) (node (lf 5704925252) (lf 7674521149379438624776) (lf 5704925252) (lf 5704925252)) (node (lf 3277079) (lf 7453367408067613327408) (lf 3277079) (lf 3277079))) (node (node (lf 106113677910173) (lf 7084360458003596869660) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624729795) (lf 8855392028460266979400) (lf 13624729795) (lf 13624729795)) (node (lf 15772459235) (lf 7305604284502109274124) (lf 15772459235) (lf 15772459235)) (lf 9059893259)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819740903416971292) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 7379562406379015110684) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853827) (lf 954875277631717452) (lf 117111478853827) (lf 117111478853827)) (node (lf 56631493189671) (lf 909828289194442764) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81000834017446539126980612) (lf 1035933474257109003) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 954857685445673004) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291179273090748661770) (lf 1103492968507588616) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929871) (lf 7305703369191469744150) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7674638256168252833928) (lf 1080989262411497483) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174686383) (lf 8634112153373526245428) (lf 16174686383) (lf 16174686383)) (node (lf 62127843434573) (lf 1103496269726875696) (lf 62127843434573) (lf 62127843434573)) (node (lf 2105567) (lf 8781559994178788212768) (lf 2105567) (lf 2105567))) (node (node (lf 1286173) (lf 981894675969933336) (lf 1286173) (lf 1286173)) (node (lf 32438948806682) (lf 7527172407557188288576) (lf 32438948806682) (lf 32438948806682)) (node (lf 1794139) (lf 7453232278088559411208) (lf 1794139) (lf 1794139)) (lf 3227943))) (node (node (node (lf 1089541) (lf 918828887084204043) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 8486457122796149047324) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412634141899923931268) (lf 1117012568583127124) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711999717) (lf 909811792090447892) (lf 16711999717) (lf 16711999717))) (node (node (lf 7527046286980775231620) (lf 1053952273028038728) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 1116992775226048564) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 134703328296980) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 828750302701420570) (lf 16040943791) (lf 16040943791))) (node (node (lf 46731190509587) (lf 810733698323546136) (lf 46731190509587) (lf 46731190509587)) (node (lf 3959873587) (lf 8633977046484216512566) (lf 3959873587) (lf 3959873587)) (node (lf 132505178595533) (lf 1103503968053215306) (lf 132505178595533) (lf 132505178595533)) (node (lf 3318163) (lf 7453250308979743342630) (lf 3318163) (lf 3318163))) (node (node (lf 2214846487) (lf 1053958868151468056) (lf 2214846487) (lf 2214846487)) (node (lf 1499311) (lf 1117009268706017344) (lf 1499311) (lf 1499311)) (node (lf 1826911) (lf 7453376393276635529224) (lf 1826911) (lf 1826911)) (lf 3162439))) (node (node (node (lf 13221798021) (lf 98962489376779) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 1117018062383251484) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15503777987) (lf 136354072363098) (lf 15503777987) (lf 15503777987)) (node (lf 2040009) (lf 909823886718533652) (lf 2040009) (lf 2040009))) (node (node (lf 1695889) (lf 136353132675083) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907596) (lf 8043681235024925491252) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323589) (lf 1103472078994309146) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177905) (lf 999900282681540634) (lf 16175177905) (lf 16175177905))) (node (node (lf 10256524826167014998022) (lf 94564442800152) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 29140413874196) (lf 8855491097756464660534) (lf 29140413874196) (lf 29140413874196)) (node (lf 6107586627) (lf 909801896485748744) (lf 6107586627) (lf 6107586627)) (node (lf 3244303) (lf 909828291207708714) (lf 3244303) (lf 3244303))) (node (node (lf 53328528793625) (lf 1080992560946429976) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197695649) (lf 7822338331533634011208) (lf 141300197695649) (lf 141300197695649)) (node (lf 6510329888) (lf 936825693675880460) (lf 6510329888) (lf 6510329888)) (lf 3211615))) (node (node (node (lf 9740205143286557491204) (lf 136351656763446) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416491657) (lf 8043645201829859950636) (lf 12416491657) (lf 12416491657)) (node (lf 13490512009) (lf 136355548889184) (lf 13490512009) (lf 13490512009)) (node (lf 1071986469458493610) (lf 828747003898052630) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 2214731785) (lf 136354072313863) (lf 2214731785) (lf 2214731785)) (node (lf 1433767) (lf 8855392017465150701620) (lf 1433767) (lf 1433767)) (node (lf 6375989323) (lf 1103503965503078436) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 7453250305681208459296) (lf 1859763) (lf 1859763))) (node (node (lf 85231410240267290920763402) (lf 136351521865752) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 828762948696850582) (lf 954865382027067450) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14295916741) (lf 7453178234893030866952) (lf 14295916741) (lf 14295916741)) (node (lf 3195163) (lf 8191264192615101841456) (lf 3195163) (lf 3195163))) (node (node (lf 105563922088092) (lf 8043591149838238384156) (lf 105563922088092) (lf 105563922088092)) (node (lf 15235375299) (lf 8486484168583169130568) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 828750301761896460) (lf 15504007363) (lf 15504007363)) (lf 85771235328024)))) (node (node (node (node (lf 1335429) (lf 981870490002604060) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 8855301932278463594524) (lf 29140078338083) (lf 29140078338083)) (node (lf 125908377182403) (lf 8412697194487219961932) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911075) (lf 7453376395475658784780) (lf 16040911075) (lf 16040911075))) (node (node (lf 112709673787525) (lf 918844284206678088) (lf 112709673787525) (lf 112709673787525)) (node (lf 129204227498147) (lf 1117012565898772524) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206509478091) (lf 1103464381473275916) (lf 129206509478091) (lf 129206509478091)) (node (lf 110620845065368920025317422) (lf 891813891356016662) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5570207763) (lf 1053968763756265483) (lf 5570207763) (lf 5570207763)) (node (lf 106114751766673) (lf 1117021362528796724) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395977) (lf 134703731900490) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105585) (lf 7453250307880231714852) (lf 2105585) (lf 2105585))) (node (node (lf 18143888187405) (lf 1053952271081603096) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 8412616123096857378880) (lf 102816351084699) (lf 102816351084699)) (node (lf 51683154083866) (lf 7305676339897124077576) (lf 51683154083866) (lf 51683154083866)) (lf 3162411))) (node (node (node (lf 4630585349) (lf 94567328907308) (lf 4630585349) (lf 4630585349)) (node (lf 15369347237) (lf 981870487116922908) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 136353669709908) (lf 1630279) (lf 1630279)) (node (lf 16175128777) (lf 792721498568917012) (lf 16175128777) (lf 16175128777))) (node (node (lf 647185) (lf 136352864206855) (lf 647185) (lf 647185)) (node (lf 26391299309580) (lf 8633913994989921583156) (lf 26391299309580) (lf 26391299309580)) (node (lf 42336231399437) (lf 134705073340436) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 7453223280784909303834) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 954848888546885656) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550840499) (lf 8634031089679745056822) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579089) (lf 6051162634893771505672) (lf 132505178579089) (lf 132505178579089)) (node (lf 3227913) (lf 891813892429758502) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 1026940568519524376) (lf 6375596055) (lf 6375596055)) (node (lf 532528) (lf 1117012567240949824) (lf 532528) (lf 532528)) (node (lf 12913153249393756454942) (lf 8781559980984648679432) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293511))) (node (node (node (lf 319495) (lf 1080962874132037643) (lf 319495) (lf 319495)) (node (lf 15503646887) (lf 1117024659453116444) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453701) (lf 1117019166055645274) (lf 44535120453701) (lf 44535120453701)) (node (lf 60480320979018) (lf 114361557975060) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1302663) (lf 116557561462868) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 8633977045384704884788) (lf 3288719403) (lf 3288719403)) (node (lf 1062963875027697860) (lf 1103473178908606496) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16174948529) (lf 7674755346455666966554) (lf 16174948529) (lf 16174948529))) (node (node (lf 12282159251) (lf 136350984929304) (lf 12282159251) (lf 12282159251)) (node (lf 134152566751396) (lf 8412580091001303466042) (lf 134152566751396) (lf 134152566751396)) (node (lf 14295916691) (lf 6051207670890045292552) (lf 14295916691) (lf 14295916691)) (node (lf 3178773) (lf 7674737340853250474026) (lf 3178773) (lf 3178773))) (node (node (lf 53330676293661) (lf 7084324429206577840156) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 8633995070778330677320) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 6272568601973985820684) (lf 6913040483) (lf 6913040483)) (lf 3342687))) (node (node (node (lf 106507) (lf 918836583665713163) (lf 106507) (lf 106507)) (node (lf 1515697) (lf 8855301941074556616748) (lf 1515697) (lf 1515697)) (node (lf 114912455598217) (lf 1117021365884239974) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726117) (lf 7453205264187376533526) (lf 15906726117) (lf 15906726117))) (node (node (lf 5436088337) (lf 125351037239303) (lf 5436088337) (lf 5436088337)) (node (lf 35737416622125) (lf 8634058110177997701172) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449862223) (lf 134702523793446) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 8781442900588476366880) (lf 2007269) (lf 2007269))) (node (node (lf 102815008792731) (lf 900822184887795736) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526455) (lf 8634058113476532584506) (lf 12953526455) (lf 12953526455)) (node (lf 1728663) (lf 828750301493461000) (lf 1728663) (lf 1728663)) (node (lf 3211553) (lf 936856486981271620) (lf 3211553) (lf 3211553))) (node (node (lf 1335331) (lf 8633886960198017777692) (lf 1335331) (lf 1335331)) (node (lf 46734412128323) (lf 1026930672914923592) (lf 46734412128323) (lf 46734412128323)) (node (lf 8634112179769926238370) (lf 828752500785184780) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 100064886702104))))) (node (node (node (node (node (lf 548869) (lf 9060483096) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 819740900531290140) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 1117018065336041544) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778552356) (lf 828755799320117260) (lf 6778552356) (lf 6778552356))) (node (node (lf 1269899) (lf 1080966174479351866) (lf 1269899) (lf 1269899)) (node (lf 25841543503907) (lf 900814489917128748) (lf 25841543503907) (lf 25841543503907)) (node (lf 14027399305) (lf 1103472077786349576) (lf 14027399305) (lf 14027399305)) (node (lf 16175177901) (lf 7674584207470803320854) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940557) (lf 131950455947360) (lf 14026940557) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 1053941275965521972) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13893198023) (lf 1103503965637296166) (lf 13893198023) (lf 13893198023)) (node (lf 2039993) (lf 999900283084193824) (lf 2039993) (lf 2039993))) (node (node (lf 120409073901723) (lf 105559559241752) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711688377) (lf 136351924879418) (lf 16711688377) (lf 16711688377)) (node (lf 14966907031) (lf 6272631650169745866760) (lf 14966907031) (lf 14966907031)) (node (lf 3178789) (lf 999907981276201030) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 1053928084040663068) (lf 1204363) (lf 1204363)) (node (lf 55528894275589) (lf 8486403079600620503068) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111478853765) (lf 1117019165116121164) (lf 117111478853765) (lf 117111478853765)) (node (lf 15503777959) (lf 891795194289242132) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093893) (lf 981894679258415176) (lf 112710479093893) (lf 112710479093893)) (node (lf 6862972516324592599178) (lf 1117018063456993324) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206509461699) (lf 1103490769752735756) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090799) (lf 7674728322658879438870) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013723795) (lf 1080992560946429963) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 1116998272918487094) (lf 16174686353) (lf 16174686353)) (node (lf 53331750363153) (lf 1103496271069052996) (lf 53331750363153) (lf 53331750363153)) (node (lf 3162371) (lf 909828290805055524) (lf 3162371) (lf 3162371))) (node (node (lf 87971467575436) (lf 1026932871938015256) (lf 87971467575436) (lf 87971467575436)) (node (lf 12953510063) (lf 918839883542921280) (lf 12953510063) (lf 12953510063)) (node (lf 122610245001371) (lf 7674638242969750470664) (lf 122610245001371) (lf 122610245001371)) (lf 3178801))) (node (node (node (lf 4630683653) (lf 136350985674796) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 1026906483659112476) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736542807803314182) (lf 8855473099850629562452) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175112393) (lf 936836688792256532) (lf 16175112393) (lf 16175112393))) (node (node (lf 647199) (lf 112159514951756) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 864790090944610356) (lf 95119232770189) (lf 95119232770189)) (node (lf 43985633050636) (lf 134702523662358) (lf 43985633050636) (lf 43985633050636)) (node (lf 7583957040) (lf 7453250302382673575962) (lf 7583957040) (lf 7583957040))) (node (node (lf 83418980732527781374738436) (lf 1053928081825431576) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 1026920777310273590) (lf 12282388627) (lf 12282388627)) (node (lf 1080978823360118928) (lf 7453115184498247565320) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3195149) (lf 7305793449980110340134) (lf 3195149) (lf 3195149))) (node (node (lf 10671579287) (lf 131948912312344) (lf 10671579287) (lf 10671579287)) (node (lf 12953526449) (lf 136352327532608) (lf 12953526449) (lf 12953526449)) (node (lf 14967070879) (lf 747674506507747340) (lf 14967070879) (lf 14967070879)) (lf 3342667))) (node (node (node (lf 1630343) (lf 900819985864507399) (lf 1630343) (lf 1630343)) (node (lf 12416589991) (lf 1116991675177533484) (lf 12416589991) (lf 12416589991)) (node (lf 114912455614661) (lf 1053967664244621408) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407546245291) (lf 909835981346619412) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1695919) (lf 136353669611531) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 8855355988668131672116) (lf 7449468967) (lf 7449468967)) (node (lf 1062963875027648652) (lf 1103475378200330276) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 811059) (lf 7453223284083444187168) (lf 811059) (lf 811059))) (node (node (lf 18143619768329) (lf 954862082686615576) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416639143) (lf 8412616119798322495546) (lf 12416639143) (lf 12416639143)) (node (lf 14698569875) (lf 7231799291609604079624) (lf 14698569875) (lf 14698569875)) (node (lf 3162391) (lf 909828291610361904) (lf 3162391) (lf 3162391))) (node (node (lf 87046200935750735069642768) (lf 8855211860285916020764) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624713411) (lf 8412670170690432434248) (lf 13624713411) (lf 13624713411)) (node (lf 7181459523) (lf 7674521151578461880332) (lf 7181459523) (lf 7181459523)) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 16644136984) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 8633913981795782049820) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021381) (lf 1117021363870974024) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369543845) (lf 7453277316283856453644) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217805837) (lf 900825487650652224) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831861283) (lf 1117002670293975084) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829174317131) (lf 134702523547656) (lf 58829174317131) (lf 58829174317131)) (node (lf 8855504637150434525356) (lf 6494019608349008805910) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11879587985) (lf 1035953265466703883) (lf 11879587985) (lf 11879587985)) (node (lf 11879702701) (lf 8634103146174271488052) (lf 11879702701) (lf 11879702701)) (node (lf 16040714439) (lf 134702523875376) (lf 16040714439) (lf 16040714439)) (node (lf 17181868268) (lf 7674737335355692335136) (lf 17181868268) (lf 17181868268))) (node (node (lf 8043618172539944263818) (lf 136352327270424) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3959832618) (lf 1117019163908161594) (lf 3959832618) (lf 3959832618)) (node (lf 2040009) (lf 7674584199774221926408) (lf 2040009) (lf 2040009)) (node (lf 3309861) (lf 1071971072872398928) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 136349911965724) (lf 1597587) (lf 1597587)) (node (lf 12148056227) (lf 1117004868243521564) (lf 12148056227) (lf 12148056227)) (node (lf 125908377182341) (lf 8486484175180238897236) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143297191) (lf 738675003700232212) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7526974222789667537028) (lf 1026930675263766600) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633913991695749628042) (lf 1117024660526858284) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 134701314785300) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194287) (lf 8191291199919214952470) (lf 16175194287) (lf 16175194287))) (node (node (lf 945853788618670227) (lf 136355548889099) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3691421747) (lf 900819987475267638) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461298487312) (lf 1103496271203270726) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3252619) (lf 7674755351953225105444) (lf 3252619) (lf 3252619))) (node (node (lf 10738704524) (lf 116554675683352) (lf 10738704524) (lf 10738704524)) (node (lf 1532087) (lf 8412670166292385923136) (lf 1532087) (lf 1532087)) (node (lf 122060489179290) (lf 936849886690279432) (lf 122060489179290) (lf 122060489179290)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 918833285130780683) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 8486529180390187106332) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893181639) (lf 1117024663211212884) (lf 13893181639) (lf 13893181639)) (node (lf 16712081609) (lf 909818389160312852) (lf 16712081609) (lf 16712081609))) (node (node (lf 1187975) (lf 1053954470104891403) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 1116998272784269364) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 1103496267982045206) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194289) (lf 891813891624452122) (lf 16175194289) (lf 16175194289))) (node (node (lf 30238247673875) (lf 864785690750451736) (lf 30238247673875) (lf 30238247673875)) (node (lf 1482805) (lf 8634103147273783115830) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 101164196724744) (lf 6107603027) (lf 6107603027)) (node (lf 3326221) (lf 7453277332776530870314) (lf 3326221) (lf 3326221))) (node (node (lf 1826975) (lf 1080989262411497496) (lf 1826975) (lf 1826975)) (node (lf 17248559281) (lf 1117019164310814784) (lf 17248559281) (lf 17248559281)) (node (lf 53332689952801) (lf 882782497342128140) (lf 53332689952801) (lf 53332689952801)) (lf 3293521))) (node (node (node (lf 9739988966106397196292) (lf 100064618610742) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 1116994973712465964) (lf 12416589989) (lf 12416589989)) (node (lf 14027399367) (lf 136354877718624) (lf 14027399367) (lf 14027399367)) (node (lf 129207851638955) (lf 1071967769371164692) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 2214731789) (lf 1035947767908483083) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 8412670159695316156468) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 1103490771363348516) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 6494019613846566944800) (lf 2007251) (lf 2007251))) (node (node (lf 50031738724379) (lf 1035926877187244056) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282388631) (lf 1117002671233499194) (lf 12282388631) (lf 12282388631)) (node (lf 5704925204) (lf 8781325793804024987656) (lf 5704925204) (lf 5704925204)) (node (lf 3293463) (lf 7453376415266868084784) (lf 3293463) (lf 3293463))) (node (node (lf 106113677893777) (lf 7379508363183486566428) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161600707) (lf 1117009269242888264) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 7453178237092054122508) (lf 15369789635) (lf 15369789635)) (lf 109960223064075)))) (node (node (node (node (lf 1106053) (lf 900805696709787676) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 7822284264148849655836) (lf 15235113123) (lf 15235113123)) (node (lf 125907571876035) (lf 8855392030659290234956) (lf 125907571876035) (lf 125907571876035)) (node (lf 65428391780423) (lf 936849886958714892) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 81000834017453136398098442) (lf 136352327852096) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102816082665643) (lf 8634031084182186917932) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291233317385855918090) (lf 1103496267042521096) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929839) (lf 7453277321781414592534) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1204243) (lf 136354743771236) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 8855473082258443518004) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412361) (lf 1103512762401538096) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958111) (lf 828753601907441700) (lf 1958111) (lf 1958111))) (node (node (lf 18143888236565) (lf 109957605818392) (lf 18143888236565) (lf 18143888236565)) (node (lf 12550824107) (lf 7822320312737077985344) (lf 12550824107) (lf 12550824107)) (node (lf 52232909840411) (lf 7674593206973476683784) (lf 52232909840411) (lf 52232909840411)) (lf 3260711))) (node (node (node (lf 872488965) (lf 981879286095626284) (lf 872488965) (lf 872488965)) (node (lf 125906229436579) (lf 8634031075386093895708) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670170696942895236) (lf 1026937269984690260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504023753) (lf 936833390257324052) (lf 15504023753) (lf 15504023753))) (node (node (lf 139275) (lf 1080973869248479239) (lf 139275) (lf 139275)) (node (lf 24741897609229) (lf 7379535397975390371892) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 134703462531092) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 7305631313796454940698) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801122323) (lf 819740897712504856) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691405347) (lf 8855337975369133785142) (lf 3691405347) (lf 3691405347)) (node (lf 132505178595529) (lf 630578715964833800) (lf 132505178595529) (lf 132505178595529)) (node (lf 3326211) (lf 828759099599880230) (lf 3326211) (lf 3326211))) (node (node (lf 6375612447) (lf 1080980466318344216) (lf 6375612447) (lf 6375612447)) (node (lf 1499295) (lf 8412697187890150195264) (lf 1499295) (lf 1499295)) (node (lf 53332690034767) (lf 7674737322161552801800) (lf 53332690034767) (lf 53332690034767)) (lf 3211591))) (node (node (node (lf 1105927) (lf 1026919677798285323) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 1117019161894895644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503843527) (lf 8486529214475047567450) (lf 15503843527) (lf 15503843527)) (node (lf 1117024664420122824) (lf 107764488110100) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1302667) (lf 136353133191244) (lf 1302667) (lf 1302667)) (node (lf 1062944631225090188) (lf 900818887963639860) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 1103473178505953306) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057660081) (lf 7305793443383040573466) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10256632912558071889926) (lf 1026915279751708696) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3557064724) (lf 1117021362663014454) (lf 3557064724) (lf 3557064724)) (node (lf 1745107) (lf 936823494652624904) (lf 1745107) (lf 1745107)) (node (lf 3260687) (lf 936849888971980842) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293663) (lf 136355146186776) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197630113) (lf 8043699260418551283784) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332622835744) (lf 999876089398591500) (lf 53332622835744) (lf 53332622835744)) (lf 3244383))) (node (node (node (lf 9740205143287027277830) (lf 136351656099851) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1515685) (lf 864785692898099244) (lf 1515685) (lf 1515685)) (node (lf 13490512009) (lf 1117019166726733924) (lf 13490512009) (lf 13490512009)) (node (lf 1062978719843958954) (lf 7305604289999667413014) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3288473609) (lf 136354072682586) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 1117009267900710964) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 1103512761596231716) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 828759099197227040) (lf 1728691) (lf 1728691))) (node (node (lf 85232590831888008332066826) (lf 900819985864507416) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288719541) (lf 8634031091878768312378) (lf 106115288719541) (lf 106115288719541)) (node (lf 134154714497220) (lf 6051252706886319079432) (lf 134154714497220) (lf 134154714497220)) (node (lf 3244315) (lf 8781560002974881234992) (lf 3244315) (lf 3244315))) (node (node (lf 864779649745649808) (lf 810733701276532764) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8338874188302428700867) (lf 8634058121173113978952) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 7305631306099873546252) (lf 15504007331) (lf 15504007331)) (lf 94567060045848)))) (node (node (node (node (lf 1597573) (lf 85771235885084) (lf 1597573) (lf 1597573)) (node (lf 55528357404707) (lf 1116998271173656604) (lf 55528357404707) (lf 55528357404707)) (node (lf 117111747322053) (lf 1117012568046256204) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007367) (lf 7674737324360576057356) (lf 15504007367) (lf 15504007367))) (node (node (lf 95118293082253) (lf 954873077803057159) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167038635) (lf 1026915279752134700) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410282221763) (lf 1103472078054785036) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503521126143666798638) (lf 909828289865531414) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1812127763) (lf 1080990361923141643) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607917) (lf 1117024661063729204) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843418185) (lf 134704134553680) (lf 62127843418185) (lf 62127843418185)) (node (lf 2105537) (lf 828759099465662500) (lf 2105537) (lf 2105537))) (node (node (lf 17594132414484) (lf 1080973869248479256) (lf 17594132414484) (lf 17594132414484)) (node (lf 102816283967642) (lf 8486403099391829803072) (lf 102816283967642) (lf 102816283967642)) (node (lf 51683154018330) (lf 7453250292487068925960) (lf 51683154018330) (lf 51683154018330)) (lf 3195179))) (node (node (node (lf 1409392645) (lf 1026915279751708683) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 8412697168098940895260) (lf 12148056197) (lf 12148056197)) (node (lf 56629748359235) (lf 8486529211176512684116) (lf 56629748359235) (lf 56629748359235)) (node (lf 1974503) (lf 101165807435796) (lf 1974503) (lf 1974503))) (node (node (lf 253963) (lf 136352864723016) (lf 253963) (lf 253963)) (node (lf 24741830492172) (lf 1116994974249336884) (lf 24741830492172) (lf 24741830492172)) (node (lf 44535388872717) (lf 134706147213332) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 828753601236353050) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 29139004465157) (lf 981870486713761816) (lf 29139004465157) (lf 29139004465157)) (node (lf 12148170915) (lf 1117009268034928694) (lf 12148170915) (lf 12148170915)) (node (lf 132505178546321) (lf 6272523563778688778248) (lf 132505178546321) (lf 132505178546321)) (node (lf 3260681) (lf 909828290939273254) (lf 3260681) (lf 3260681))) (node (node (lf 10805829787) (lf 1080983764853276696) (lf 10805829787) (lf 10805829787)) (node (lf 532512) (lf 1026926274868412480) (lf 532512) (lf 532512)) (node (lf 1576312652513787934) (lf 675616911396077580) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3342663))) (node (node (node (lf 581639) (lf 136351521865735) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 7379508371979579588652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 8855491117547673960538) (lf 40136939708425) (lf 40136939708425)) (node (lf 60480320978986) (lf 122058139484180) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1433735) (lf 1026937272333533268) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 8855337974269622157364) (lf 3288719399) (lf 3288719399)) (node (lf 936861435992506508) (lf 1103478676466827296) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303419117745) (lf 8191264180520473935898) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12282224791) (lf 819754091852234776) (lf 12282224791) (lf 12282224791)) (node (lf 134152768102564) (lf 1116998273186922554) (lf 134152768102564) (lf 134152768102564)) (node (lf 1794259) (lf 6124994647185017716744) (lf 1794259) (lf 1794259)) (node (lf 3195157) (lf 7674755355251759988778) (lf 3195157) (lf 3195157))) (node (node (lf 53328528744465) (lf 7379472334386467536924) (lf 53328528744465) (lf 53328528744465)) (node (lf 5033730115) (lf 8855355999663247949896) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 6493929530858903093260) (lf 7181475939) (lf 7181475939)) (lf 3162479))) (node (node (node (lf 221195) (lf 102263910301754) (lf 221195) (lf 221195)) (node (lf 1450121) (lf 1116998272247398444) (lf 1450121) (lf 1450121)) (node (lf 1646789) (lf 1117024664419172454) (lf 1646789) (lf 1646789)) (node (lf 15906726093) (lf 7674566193072293806102) (lf 15906726093) (lf 15906726093))) (node (node (lf 5436219409) (lf 125353386082400) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446959) (lf 8855419039062914973748) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027448523) (lf 1103489671985922086) (lf 14027448523) (lf 14027448523)) (node (lf 2007253) (lf 882806692772347936) (lf 2007253) (lf 2007253))) (node (node (lf 120407194837147) (lf 1080966172666970136) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622839) (lf 1117012566838296634) (lf 16711622839) (lf 16711622839)) (node (lf 1827015) (lf 7231844327605877866504) (lf 1827015) (lf 1827015)) (node (lf 3244321) (lf 999906881764573252) (lf 3244321) (lf 3244321))) (node (node (lf 2617548835) (lf 8855247889082935050268) (lf 2617548835) (lf 2617548835)) (node (lf 55530505150531) (lf 1080973869248675912) (lf 55530505150531) (lf 55530505150531)) (node (lf 1876069) (lf 7453223273088327909388) (lf 1876069) (lf 1876069)) (lf 109960223064088))))))
set_option maxRecDepth 524288 in
private def p35028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x636043818c8317021c0c54191810e06427e0c7011f9d3e660278fc08f3b01947cc479185f2421a3b9c79d05250e3607d81b3040a01fc16f805d023605a40cb803920e21ce43f487270ee61e4400a90fb02ee416c80b85e50aaa0e34849c7030dd51d4e344870e8ea3424c037443f8b063872065c4f90196406c3a887530fd21fac39c872b00e610fc00a50fb80fe046c0cb8174a1f317e401950f781ee41c287ac3d50e1e1a241c0824aa1e706540f950f1820607ca877c063038205823d2c68d05a51e7e149879f0f4a1fac3ed87a90e9a0c1c04883bb219140a602d9028a1db0a0479f4f1984ee3c62875c6cd0a9143a60b28e50a1cf07140f9508d8d020b523bcd08d0ef11f1e3d787c68a7314e426e50e58e8a438e3f48772a05f01f407882b9008202423ccc015205e1e62870c0870396436a7d8c04f1f61404606586bf2021437e2cc86ea84a701741294fc780c23f1a3abc75701954376089850101d1436e08990d98a0603a2858c01521621d2286bd0650129435618a80e88ec71f843b150d388c2434635f852ca19f0f8481a50cd8f6a1ce2865c7750f6d43260ca81f0a08f411c06550c785c6405a862c7b70f871fac3e150c381120ba407444b1811612c23dcc05901961d443f4873900e6001480d4321864203a23aac0cb0ea21d543f487e70e721ee40388007088542fe06587510eaa1fa43f387390f7242fc22144b5811612d2860c4630a5542fe0038072a17b00dc04a50bb8e7a1e8285cc05908c2111285bc7c90a5942d629e80e8a1671b742a4475b8eb6032a858c7e70e5942be06587510fd21ce403950ad80b2059c0aa4fb78b9e3eda855c73d0f9942a63a880caa0234044185501ba036094a851c059214540a681487a0a14f1cf43d550a581ea01de02c8076a14700ec03750a182ce03d416f9026a13f016481f50558b9e14c2813c05920aa1f6c3cc8251001e0014813505580b21d043b79054a08f411c12a509da0921dda819c015019640cc395509b8fb61e9281bc089206d42660738548a12f082416a47bf8f5e1efa832d065019542563a980ca9f6f032c2988fb70ea1424e83b81e4a1230164076809100e2423e39e874885230204148508d8fc21e8a845c7d10f5e1d3a844c7a50fb61d32837c085020a0b2c8374947928e25c4579813b13f9251e4a38139027a28da4a3c9b50282251a817c7db0e6507a681781e88eb31d640654fdd86620d4a3cec79d1fba0c1a3afc75f0fd61cea843c50501d1410e0809042a10b018c0e6836902c1420e1e4810903e142061988350a0ff1fa43ce507d839e03a283dc3bb061541e604080cb208e405a3cac7e70f2941de3bf873d8fce1cf2838c05d20e141d60b381e48e5f016c397476b822207e2397c0cb0eaa1cbc3b5815aa0e709dc169504f8f3e413c1845071807201ba3a3c7eb0e8d404e8098308a0df0144056506d81020174102905b05261e4c835c7eb0f3d411e8238794a0d3017482d506783660664065809320cb1d443f48744a0c703c415c8308a087021402580ac8e6b012c0d647298f221e6439487350e721ef482150618eaa032a821d04300e5417e3f387b8a0bb1e643ed87bca0b70814129505987c2112a82bc11f20894156037800302a5414e048830720a31d1c827c7eb0f514136045904b89fe03a2822d045019541263f3876aa08f1f9c3aa50458eae3f4c0a947ad8e6a1eb2821c00708891d9e3f48766a05b016c816504180b600ec07a8167207f01bc807c0cb201e1ce281ec7e10ef1408e8118790a07706e40a950398fd21e423bac7eb0ee940de10482ae8f6b1fa43da503581961d5439787b9088540ce3f58752a0631dec0f3502f8196403c3bd418f810e063a816c11f2057032c3aa90298e5e1dac0aa476d8eda1f843cb502782a601bc812c76720471fa439c477d83ca05143be90218fd61d7a80cc0892031407e39a8798a03b177c32e501b8f32032c39a8758a0330bc41554193810e064a80bc20504a1064e0928192a02b0c1c809c0cb20231e9c807c7e90ea1403613983d8a017144c26e4213810e064a108c21104261be2804c5250ba1401e0ed85d4a00b0284273500382de067a7ffc7011ffd400617d83bc9fff0cec1ad4ffd8a9e16727fdc1e1077d3fe60ee83be9fef14f43704ff582220f627f9cfef0df13fc6364870e9fdf00b401785fc9fdb085c17982a89fd707bc05081aa9fd30bc41534fe78d1210a426e4fe5882200543d887e90e4d152e33f84a309b915062a080d50a953f8e1cf808904120bc41544fb587da3ed27f0c08b0a0e0fb425a4fdf8f223f763f487a69fb71c7c3874fd981aa03940f94fd780c2042403d4fd58f763f4e3f0876c9fa3116430f86f89f9f0cf41ac4fcd81b60384019420d8416083437c4fcb8e0e164a7e4c06102223f1e243807a9f8b14440744fc389d614ba7e0c1091f7f0184240807a8fa71fa43e941fb819e03740fb41f583f603440fa4fbd8a0615227ddc52b1f731ed47dbc7e90f913ed6045850709593ebe04583e71f5d3ece280806708ce0f9422c4fad8a023eb27d8c061021a11f403d4faf899213fc2564fad88e215227d5c6ef0e1d3ea6248859a9f4f083c1534fa58d1a1c3a7d1c4910b413e86096818c9f3f156c2ae80329f3b0c0c3634f9b866a0e3a7ccc20f05de097a7cbc30305753e5628f85251845) (ReplayFast.packedGroup 6 0xda41dc85830b020eec6da8dbb09f2173c0f445e581a2034c07d81b300ba0b74040878307720eec0f2877b0bca1f7c35f84ef22551e0e1b083690eda35aa2f2c0d101a60b743c1877b0f5a41ec8ab443f83a2081416e843f0bca0a4c15882b30f3e363402881a901591e7e0e891328bcb021407d81b300ba0b74040906b213642541408d5502c635ac03181cd0b02451c6dd84fd1b7910fe1408d55032e046c2f282771b190fae15880b081973814102808107d603dc065913d01960fac702879f01a60444722820505ba10fc70a82b521e241fc149443f838603dc10282dd0792455c39c90f11ba6388401c816500e63794230843ea1e31ce43a280f7056a00dc3f28091209e01cc0cd851f1cd5391607b820505ba43c4722515980de00dc70a50f183860b741e491570e7243c2893c361224d455e102903920fe094414a836122270e2c1dc50f181ee43dc03780371ba51e7e06583eb0f3e3812722ce15056a00dc889479f838608143b9914d1c291dce07b82dd01020ad401b879e81970fac07b8e05040a0b74040877321e2032c72251278e0e0e22065c05d023600e40b28e7d0b0616047868f130376032a878c77307d63c0c8a782771dcd1de60ba877905293c661c581748ee70fac70290f121fa040c0e180f7040a396c0b28e9f1a3a3c6479381f903860144081808107760f443b9870f056202c434484d9224e0dbc1ad857d22ab083412551538e7a01ca8a8c50f22730f9422c50f1838643f4878512782c2449c344860f09b943c68a7820505ba43c472d81952271453e07b82dd056644528a0c7010df60e2289ac20505ba44d41598e4b2273046c87b80390e721cec83f9021052a44de8408144a26b03dc10282dd222a0a4c72587a10e7a43da1f5ce05226a0fac0788d47050238521f5c205010244dc1f58d46a26f09e489c5135a26a44dc8a090fd1b5945360e1914b879207e28a4c3b9228b0be438c51418206012c03d80ff228144de89b8f19228a36328a3c2f901d213a42888759037636ea8a2c2771b593c661df8f18a26f381413c8103009601ec1408477090644dc1598f26a26f081402e82dd01020a4c3d08e5b1e4e3e0c7bd811b008a44da8a1c3dd0889450614084891f1544fe34082d2a27b37e41f5c2b507d544ee0dc811f02a944e610283bf01023c643b982b51bfd44d689a8d82a09f0b748278292a26f0f7439645e5840a0b7415987e30bca0a4a89ac2811e0544ce0d49042a2630f942358436a25f1f24295512d89de13c4895cdbb0e2e36f2894c67f0e1d179610287a10f161d8484d805d01021792893c02d024e0d6c12551258096448e245807a8edb416c3b6903aa1db0be407445e5808a1ccc11581470bca10043004eed8c1e10da727c38b07760ee2702ce051dda43b47278d94a2431cf403b511f8e7a01ba888c1b3032e00e43a84e4fa222393a88ec3e5086d446e0b3811f223301bc88bc7390ece1faa88ac2010076444e14990bb00dd444602c80fb03660b74040819702d2046c01c806f0e721cec39f90e30fbe40843c08177028e079c2a7910f8b6e166a886c2b505ba020482980050ee5442e0208201220b02448448292a05340a414950ffa092055278cc081056608043b94e05a1fe3cfc70291051e314426812806ea20f42ec039510581e20ad40e8808104020fae1df877287d30fac1f486f8a207014416784db016144060dd87dea1ff3cfc87ec3c9020643ee0e181f8a1bb01bc39c876702a9435e16f80f100820ae482950d38222150a863c4052183147c26050bd8f2e3f4c0ad50b982ce40ea78ec2771e3942b63ca8250a15306ec816477385ba1dca829c07d20a5428603e90d6a037017480d504780ba411a833c0ef20cd3f460338fd0a12303fc869472980be1ca2820c1b52081420e07c90c0a0ab13bc82a505989ea4162838c07d212141b603390dc8fd706d485647e9836a42823f3c4ed21711f9603e90bc8fc70b8c836407380b201ca037c05900dd01d602c807480e30164038417580fe05d2128c05d04a1025603e8094813301f404c429381020a4a0bbc07f02ed05e603f8178888f017c223444580be1112048c07d0121125604184948887017c221444b80be112a224c05f0891095e02e825684ab017412a415b80b6056a0aac05b02a9055e02d815682b3016c0ac415380b6054a249c0830925125e0418496812701f4049409780fa025a3f0c52109810a5604082948933020c24c472d8fce1cb23c5c7e70f151d863f387608fbf1fa485447278fd21c9a3eec7e90fbd1f063f487c08f5f1ebc3f247db8f5e1f723e8c7af0fa11ece3d787b28fb31f6c3f1478f8fb61e3a3c4c7e10fb11e063f087808e571fac39547378fd61e2200ac73700291cce39980148e631cc400a472d8e5a0052395c72b00291c9e39380148ea303d402c8750a0b70174863503b823e016c81d5017836643ea7f6c1c321053fa60448fec9f9f02247f44fad821a3eb2256c08b095902d604280b481630214058435d8e020d72257c08b095d12ce04584b284bf019412f42af81120aba153c089054d0aa604482a8855702241554fa781123e9a156c08905591166033845882c3018c0b0407b80c201ea057c085015d02b604280ac8167021405946118dfa18422bbc6ff0aed0d6e380835a86bf1c041af43598e020d627d0c0871f41)) (q (ReplayFast.packedGroup 6 0x9bc10282e31b720a4c6f2808100ba37fc39c873f0fbe455c3c081cf1dce36ec7428db51e61379601d82b71bca446c6fc4dffa14601bc01b8dfe99733fb41e382eb05c6070c8ab83b904de1ce41b090a30eda3a122aaccb904fa3c0c2aa8e5a9dbb018c0e680e89b6b079c08f8db499730bac17183cd038644f4851806f04fa00e47938cb91e6938d614982b71d7a09bc7684e1d84fa3b4270dc03708c612fc0388dbda11e024a6ddcdff03323b9a6dcc2e3010201743d0906b0e7a1e5484a806f00ee41a4274803d006e116c22086131c3644e470e4d758cfe19da2aac2e3040a020402e811b0072065c03787390e7e438c393878102ee079c2aa8f388f073b2c01a87831ae9355635987189a8f13f42778ee10da23b723c1c2e3040a1e0c068810b020a043c0898d471b0636e40cc81b31b7635ac6d68fed1aaa0e2c08d87789b7706cc17582e3040a020402e811f0ef20e2c6dd83b906c240ec7e9912d0ead36ee1e38dac8f3f0f1c1dc478385c6081413f87831ad61e7c6d647a38d7a1a723cfc1cd078e3fb46aa838b052a1e8c81e901703f2360a3c1cdad05c61e0c6a3879f1b06066471a826f1b191e7e1e390428f070f1c08f81b905d60b8c102808100ba410c6c18f6f0ef20e2c3cf829305620cac3c183b9039e36ec85484fd09de36f43688db89edf0f1c821811f03720b8c1028f6f056240a2821cf73032a070c0fb50318ece40c27f6c1cd05d60f1c1b483b89f8b19ec7bbc6a30ce939f60d981b91cf93dce0e183cd05d60b8c10281b9023e1de41c583b906c21db26bacd7504f63b427b7c1952086360c0cb8d548dbf12dc04946d78dbe1b5c3874f6d8bba18127b3c0ed006e01ba7b0c0e70a853d3e0e783b89e73016488787de9e6b0f34175810500a20b2c058832b1e431a1478ec71d0e1d3b2e79f8ec784fa00d2761c68705ad3ae617581cf21b53a5e342870e9d27073c3f14e678be619da707c3dd0885032e35280e8806b00d40658f668f2307340318790819700d40658f549c0b0fa421b4751806e06643a84d9f86de1be23f1c2f91f8914562f68676871b1d843a441e98cf619da065c0351da207a410282df071a0ad4149909b0e9a03c4040805d006a032c0d981990fc61d646cf8097008636b47bd8fb11f161454827438d806a3b4401a8e15019607a401a8363071a36b23b9d07703cd0e361c68e5a86c704048924035806a0d8c79c8ecb1e9e383c7028efb1cce369472a8e970ee5399e7078f3905c63b2c77d819901de38d413a8f209c6b0adc8854e059e9e08141718e0f07920a046d281f5032a367c15b8f769b3f00dc07691048ee7066c08d803701da0814171806f0e721cec83f902105260a5415b913686c700d40f482df06c6367c7638def040a38d407d819d007e1dca6cfcd9f1c0a382473381691ca1399e01b819901f601bc39c873b21c64084728811b1ccd381616f82051c0a00dc3f14e05871a374a6cfce050502367a735c4bf0125381670282811a8e00fc6aa4e05840a0b7c3f182811a8d1f8e07d81990ee70ad4882436383d20b7c01a83631d8e37bc75c8205056a03c40e182930f42426c39e874d0fc635d401b80730fca413c28f877302223b723f1c2751fda3af40ca910a86c707a416f805d006a01fc0658e0901e20a046cf80370fc643a47498e51033616042c18f611eb606ec27c87df0e8a0d8a3f1c2811b3e00dc078806f0e761d1c728819b06c7024415c8f1c83d33b0c7028f34806b0a040f48f391d963d3c6d290fd1df63a5c7358f731d2e03d40d9807f05c6081401a806f0e7240e483f905b20d20a5419a870306c6047c86e4035820e0b8c102805d006a00f47b684d701620ac414987e30f4241ac309873d212a3ecc03b84411edd3a5e0b48e549cd703d40d98085213a3a5c0e68e55007203d40d9807f05c6444403783bb0e7239ac0699156a13b047c86e803b1eef09dc7904f7582aa3f4c3984e6f9cda39ba77ac5010a8539be08185489cdb1b64369870e9cd703e4171805d00de1ce48ab87df01be3dd20f4c28103d23cd46cf8e511d8e046c01c90fd1dea065c0b490f70e721cec87190211ccf405c0a2843f86620e3a0f4c43f020e3ddc140909d21e210fc083909d1eee07a40d980fb020e081416e8081010a42dc0b481671c52018c0e685810b0639b473384f9203618643c88e6e87970f2c387443f887e040c7bb8281225643c421f810322563ddc73581e8a27b455c39c513587ca10ca899c031086939ae0d980eb00ba0b740408e6b216e05a40b38e290b06399c2768461217d44ae0658eb89cd70e34735443f9eee0a0484e843f21e335d471a820505ba05a487b8739207241fc128829521db0cd41c8443fa13a3ddc0f481b301f6017416e8081010a42dc0b481671cd638a4031843f0b061f7c3ad8e670e721efc2308073000e110a85bc277229e44d40cb8e4aa13b032c8a68eb89eef38147614f7589de3ddc0e78f749eef13a427880e905f23dda83dc7df206139163ef90b69c4308bc01941e9819607a47024db58b6e055484e81768f3f06cc3d087a320d6412481e8781212a05dc0f385b71b761c5c6de84fb02aa36d42c38d6a8bcb1f6434f443f89d239ac27784f11cda39bc0e790ec83d303ec0d9820500ba0b74040843f01a6034408081071aaa36e40cb811b0ef20e2c2f281631ad6) (q (ReplayFast.packedGroup 6 0x66c71d4853a3a602140448dc9032e37ca40dc4910cb9200e045808723bd1fee40d88530ff605044014853827604e4429481b8fea204c09e881aa3af222c8ee91c323ae20ba8f3c5df0516124433151e58a9e478e09e856ea3c3086c84051df8ab216c28eed0ed10f1476e18b82d0a3b3187437c51d782de472447d51d58d0e0b528e9c0850112021c6f48eb3033a38c28e8c28b1d653dde04580891eed473e2ef8602a39b02140438eb51bd606747194727840a1c9a8e5c54909c5472604580872375471e380870ea38b021404381aaa387021404381aca383009c06b81609be306740cb8df0a37f153c2b751bd8d461b828ddc55f0b8a16ca8dcc053016146de145838ea36b085410b86f8a367020416e8758a18b13cc1f0844b218a12628d8c1130a8d46be02e81ff0e4d1d461f28750a35b13dc1f08619089546ae30c8448a353240c25a51a7810613d43ef51a581e203ec69d51a3820a0b1405851a183920e6c0c5519f8cb20aa28cec10f038603a28cdc10f2333071407451979cba118c72b519585d20b0c8c9c209054d46460e182eb079a0ee28c7c04d00f546362ef8604919345f40748087073d22768c6889d080e23228c6c409080622ba8c5c30307793b7e76f8442a313143c38c51878222040c6ea43f18afe0fc438c862908b146161598290a30700dc25d8092a303165c249512786c20f240e181f901a60ee419e9126a2ff153c7d4511fa23e1d22795d08f01211b7e07680371e56150c0ca86dea2fb022417880e8a2f719fc339517981ee01ba8bbc12b0732171410951758232047c6e04d6f8256084a6b5cd6f0cb635aa815c05b205542ee85d8290a2e70ad48b8c205052145be02a8032a2db080415b8290a2d717d437c516981460b528b3c2dd04020acc14951658d7e0c2a8a3c507228d458e0e4839b05e20ee28b0c39b1f9d0b3616681050161457e05581aea2bb1774301515b862e0f628acc23906b1455e391870ea29f19ec387514787da1162390c68b0e1d10ee390870e886310c400f843aa27b0c0c89cc5250d8d44de1c2835ea25b014c26883e7086544ae1978350a24b0cf41cf511b8ab215da88ac24506b9444619e835ca21f06140d6510b885215da882c24106bd43ee2148610a1f30a7c1cf50f18bda19c2874c4a30b5543760c285aca1b71c9419283d8a1b31bf43a950b78e4a1c3a854c23906b942760f085d8a0ef17c42f78032a02f074428985d8924715642d54825904a1c6c4914f73830a240e2af85ac86430c4c19048ef8d5e03a2470c303057923361208358912b19943874825904a240a441c29f0ce5216637e870e904b233447088ef1ee6225442c88830e1e1bbc80b8825030a17142d64f73919a0e9444188598e1e01fc0408701123a2162470c8cd00fe020c7aa88e1123f1bfc387491d86620e52466c8cd1ee6247a487c2090551233682788cd0cfe1a2448e9043121d413e041807d2051410e04180811edd40ee1c0835ea0531484261501780fe01f47f6c1dd03413dce04180810d0619ec487891d1edf177c3314f558a9e168279cc05d0f7a417c80f90610016094a79ac08309ee1f7a798c085020603a2797c053015d3cae08881f69e4f111486680729e2b071408890d89e27016c82c8fd502b53c463b387449dcf06740484ee18be619c276fd0cd00e13b4602580ae9d9704948774ec78b863af62af85aa9d3f071c092818a9c6b1a342724dbb838e05823ccc0f3008612fc04a45158cfa14523c1c18b031e04b42d5426f8f32094a01acdbb0f0609bc71a80349d0b00ec0394e7d8bf643e271ac27d1cb605a47814dbb806a1e0c6dd826e9c5317f437c4dff879a37e26ddc10f1bfe36ec70ec1c1079a07e26ffc10f07a643ea6fcc10f03f1379607181f89b773a7c0b28e5a9b730fc41f786f89b6b07040fc47798f7e110a399c78f0e6509be01a826f04fa3d52137c0351c3a09bc3c180ed006a1de413e8e148ef309bc3c18ecb006a03d43bc827d1e051de607c827d1cb63e2c17581c3010a41b405d83cd22ae1ce401c807508b6046c3ae8205017236e40ca8f730ef2051c74f838b1a3a3e0c2b483b908be0dbc6da8f7a9b73070c1e680eb03ed36d602984d707d210ca6a3c3d70e1d34d62808458999b140c3f1c4870a911e0e01a827f04fa36b22c3c6ad0e3109be1378ec71ea9155619d835884df3b2c01a87830aaa09bc6f7803705c60814037873920fe38d2137c5551da2041417582e3078e09bc75e90a30b0e1ce40d891568b0f0bac171808100ba445485182b10e720cac3ef91571a8e073c76f45558aaa06ec0d982e30fc6333473e8df91e2600dc0378739207241a438b8f150c32161c7864ccd8fc609f42aa81b105d60b8c1e68db48fc709f42aa81b9037606c417582e3010a36e43f183cd22ae1ce40378077007233340318d351d7237946dd4d359e6234d479a4ccd9e4e333479a4de5820a021417584611c523b741398f310a1a3caa6ddcf2f1a663cd23f1c105010a06ec0d980c703620bac1718e7d1e26018c76e87e31d72143478a8f111e1a1864230872920d136e60d981b105d60b8c851873922ae0f34781475188d611622aac5551b721d4265cc4ef0fbd1d4665c82fb1c2a3c0c1de87509b73155465c82eb05c60f340e18db5a2ae1ce48ac4cb9840a0b8c6dc829507160bac1e38fed1972) (ReplayFast.packedGroup 6 0x37406781f90499244e00980051e4d238e1978818829f174c0a788e291ff0c7c1ec48e38caa194440487fe900348346d441d5900e202428e86851001053e39185d30df6019c03180610e0e053c908858d0b1e0754387922d10d222e446d845d1b55236e0308da89173118c0b28e9a90d3019c434846108c6398a434c06700c2146e6a9845d1aa10936031806121790756031806111522284426813d03aa388c6a741d583a217520a7c58d0e0e01840128017245e192c0ea8655086e053c45488db247623fa0a7c655004a005c2e9864b086e1c1c031806100ae190447187ef10d2228445788b30ca2093c12688b90a52146c6b28da902a2053c91c48e38a4a194403088e32476244a439c52510e548ee2038da8a473103c200903283ab174c07c922f0c961c1c0318025002e163c21b92390fde22a443486410ca222cc45c824f0a3648ec02b803d00e61ce43ef81d50ba948ee74d81670ba948e6033923788c2118c7bc522f8e0e48bc0328063246b3a24919c1651c9948c639c87b5088548be03280611b2148b601280170c1a10da915c68b1fb548a609e85729013201c2928808a44f428c39c824f0fbd48461bd9210a44b429c18450bd9c4642f46a7806300c2488e0b18d64a17b018c71180611af9388e85e816702d2388a85ece3f02ca39e212bd0bd04ad48866b681631aad487e33e84aea43b0594750486d81c2033c436521b819e038490cce6d0a91485e00b80230d121a341255215830a06a22e9c7070ba5484e08c902a9c57059c0b48e2a8ebf1d7c03745d38caa16342e9521180ca018c907c33b06e9174e07080cf004a005c328864b0a9210dc907921103a20384067854900ce01847c28daf1efa117c2e988a8a423018c0308ea11b5e059c782520f8ba2201a906c64b086d482e07080cf21d5482639f87bb08c2110c003807082b340940ac520785be406a394c72904a5481637986f70431439607981bb0336165c73590e523dd480e0ff920185ce094a8ffc52b22a7454c3e651fd8096040403d51fb9f9a11628fcc50f08b147de2f986788b0f1c742c351f581ca03540fc51f389a247c61f384aca3df046c0cd8176a3db0b8407890608b4b169410941798b2e05e28f5c05b037a1d628f4c56107ea1be28efc49b1d8d4776055868d09c547360ec83bea01b142c33483f5095d399e04f81aa9c7738ec7338943027a28ca733c139028226c271dc96d13f204ec57746a98d521c62718c5570df1381e20385710dca1812479c6e706a923c620388ed8bbe1802475c55f0b56451c2c448dd880a180246cc1c322f915ae372856b0c09231e25184e49157177430048a7811e131a443c34106b921fe349887b8bc6197243cc68d01560b52435c053016920de04580891ccd20c617d86c290533e046d9845f1f11207e6c88f3b08be3cf240ecf331e7e196c7a248178436180a408c81109c1204e04280890d16091416b4811810a022418b880384720b423fec23906bd1386270888b09c238ec3288831110e21fc06d80cd0caa21ec2a48525010a022470b8f57056a0adc7b482731e5113862708e3b0ffa0cd44088817100623ec4258085010e204c46b8085010e023c0b78dea902f036c066808b010a205c495867f09ca38c4271481790960a2c40188fb010a021c1ca816f102706b4417481189c2212c3fe833511d220444098817236e24aa40cc7030bc61baa40bc08b011219fc33b85db0be61bac38189249027022c043854d0a9e16c447d481189c238ec06d80cd1022204c3298546902b0ae470348139c7613844258811121a204c32989309027235c474808b005600640448521102624ac28a891b087210247be481385163d5a408c8d711d2243406d80cd0056006443588c289c316348e4858f102a138446e88ab11d6231c3fcc54f0feb100c2b644e18fea1fe427048058a3a17423fcc085010e17540e881a689c316343fa87231c76036c06b80cd0ff2207c2c781f309c2152436e83d889c3174440b808b010a00ac00c85250a3a20a440c86450d0a10dc27047f99c76036c06b80cd2392163c0f991cd02de23ac41b88d9100a229c75981db027623cc2a485251c8d1fd68e487fd1c76470406b80cd011600ac00c808923861fe43fa88eb103a23c42c6858f0a2a23640f98805114e10dc47681db0276101c72047f58e4621e40458087011200d406b80cd0b2e07cc8e688110fea204c806835e8ff3196441b8853102205bc3fc4853866a46da41bc0d7019a20dc0f98852a3af147c36051d38bba1baa7bbc08b010e16ba716c5250d8121e606c80290c82097a438c5210ba120560458085102a121423f84de902b036c066808b010a00ac00c8815086e137c272886d8da6152240ac0db019a022c04286890c8a472a3fec8790ffa472443647fd8ffa470c40a486b8a8610cc28e84031ef91ff643880d7019a021c0ca816f0b1a21ac3fe81f303b604ec7164eb38cf63dda758c4090c0139ce341870e9ce316d42d9483d9c7e38cc0cc8dcc8ff320443fc80d7019a021c41e81f303b63ad271dc38723ad38c637f841f0e1e1c942a44e2f810a022418f91d49be70cbc413c13906a5208e19783529027022c044808710261454413828b1ce638c40b18eb29027204c15880190052021c1258823044638bc75881631ce1214e40e88f1051602248e988530332)))) (q (q (ReplayFast.packedGroup 6 0x3c043b7924301ba008487b82df0e7241fc1c6819507f637dc6f691a103163bcc1c5917287f7186c3b781d300ce3c041c681952486019477590f70e821eb416f80f7019e005c05682b1077e0c1a1c6c06700c639ec08c924300ca3bac87b87390e761cdc810874701ee00e422d81470ad20e3478787731e12100c1fd80931bee09dc77291af01061fc42668f0c8ee7019c0128017086612dc26b80931bed0e3603280671dd603dc22d80cf004a005c011851308c63c2c7768433086e3b9425b85ff03fe024c1158df705620acc0568ef322c206a20e9c61b0ede019c0318169071a074c3f98773036a3a74383880a8ee71dbc30d816900ce019403187731e923aac7b88119120d1dce3b7861b02d203d401c8d730ee534b62b481469a4b04640b480f50072446228bc119222d074e1c6876f0c3605a407a80dd019e019c0328021002e06540ce819703a63d2470f8edb015a062c158838b0a2e41bc1628f2d1eba428c0ff82e32175145e01080dd03160e2c03380651e923dc46a290f70e7241fc8d091711eb9074e30d819d032a1dbc0b480f500ce033c032806300ae005c2318d2d0a2e3a747458de31d4a02bc05684d1056209f47548e951a8a020c27590f70e721d043ef87ad03a60c1a28bc021032a037430d876f08c634b40c5819d00ce033c03280170a2e3cf47018f47015e02b426d839b04fa41ca28bc61b023206543b784631a5a06740b480670a2e384c13e8e0d120f445c87b4517871a1dbc30d85170fe709f469245178a2e35140678017015e0374010818d08c6019c26885a71f22173c27787f31a61145e6a280cf002e02bc056868d01ba00840c5806708b6137446f870f1b0234c428b84f109d614647c986cb120d3606040808307363d6a6a2c06700420b7c17191a11e9934c60da816901ea00e402b903e9a5b065c0ca816901ea019c067806500c6015c00b8ded1d823b3c73b8ed7015e06d42688ed904fa020c2758ec921ee0b7c8074d25871a1dbc30d816900ce3e14653cd73100d0e361c681b500c6019c6658c9388b6486a1c6c76f0c3605a407a803908b6038406785430a9212dc6498d2d071a39b2410d08f21ed0e3622d806700c61bf446f8ccb1a4a329c0d78119033a0e3420388209a5b0384067845b0a92150c0b4806700c6015c2668e6d199634b404186dd0d9a344c69884f724c5324e07080cf08b6152403380651a0239b23b7c06100ce018c6b4861b1b5649e46c081b50232058c0aa90490efe116c6498db701fa35cc0f38195033a1dbc6a24d738b9e48323b7c0fd00c2019c0318d69036a04640b181550ede1eb47e980651b26033c02b8017015a0ac46b98d9d25020b1429285191b461fcc16f87569ae703f4030806700c635a40da811902c60554824877f0ed241ac0328d9301ba008404082e3040a40ac14885170716079c0c581971ae5324e07080cf19261522940c0cf002e02b4158806500ce01846c982c51b460b7c07d8308a4f7067493d527f819e005c16380ac992701840338c931cd949f604082050e5549ee0778092a4f30f249275277807e066c0a350e5808e4392434c6f30aed186e30d886924eb116c383886da472164a434c0e1019e116c434854910da01846478e6c90d3186c43688689aff35fc6c2845d1b01491e8d08d70996b0b7c65a4e6980c601846b38e6388ba35b2462c45b118921a603088691aad32d61718d9890db398c436861b08b632d407080cf0a921b647e58fab0aed32d665a845b248d398e7318463196a019c73447738ee601ba436ce6308c632d422d806710da39a2939c2b90129398e65a861b00ce398a732c5bb0fb61dc265ac46108be186c22d8cb524363992938c06724df018c2c4526d87aa247a935c75b0fb616ea933c1ff04a1186e22d92670c363f2c2ba806700c616d42c44e338b2e38ca933d26724d3116c46f921aa4cf3974933806108c2353a933c0671cb149960ee85d8a4c703dc16f92618fbe40ac39c800300dd497e69784631a494976102901aa4b7088c1ab525985c641a2496c92d0606225a92bc6870e1d110616f81ff0572428404a84410e921e5412948df804a005c37f86fd086d231644e88c5080a237a92acf0508c23c02785cf0908c23c2a928c14f1211186e0a792511211048e3dd905f1fa64184004815482430b7c02b9095240e1cac30d86150242048c37552538dfe486a833c07f20cd494690685d0a49f037406781f8996b009400b86ff0dfa10dc65a524d806e40fa925cf852493117c7be4eed804a005c776524781c2033c2a480671a3639b275bd11f01250e360ce838c9bdb37b475b819b1bed37b60ce81971bd94916306870ea487019c0318e7b02ca390a885c557221549062518670a47f053c405523d8d1a02ac273520d8a4a48340a7892ca47707fc903520d8e3a053c906922f2473155c2bb522f88b6164a249c3e1092540b60dc902ca4231bdc2c4520d804a005c22d920d0c9210da906c45b1d36247a85ec84710c2088c48b4f278446181a74dc025002e1a143068434871b024c1c681469aa7018403e80830fe2350c2688dac90031fb481545d385ce0b7c6d986cf1b41053e2e98707029e163422d806700c2009400b88011b56483491b480188b60184012801708c211744004873a46e36aa437c87310dd053e0a786550ffd053e383814f1aa3) (ReplayFast.packedGroup 6 0x118403080651af20b7c07f81fb0e0e13b430d811908b601140ff91af04de04843e486bd037a4834297414b80c201946bc82df019e009400b8435016202bc2ff860f056206546bb804503fe08ac3c3878d0f1640e43b187ab04a2052c1838361069e0eec1c4426f80c201946bc80570cae184c13b826f1aed07560e9861b03f600fc3f680f309da118422d88df01ba033c032806100ae009400b80230fee493c0f9882907a606543878e9b03aa183421a84b70d1a024c87a874920be1c1c32b861306fa112c43783e102a236546d284411b191fde230845b004a005c3fb84350c1a20023fbc06108c2360c25d808d0a26116c2718e9b04fa20246bd47ed8c36074c0fd803f08b6237c3fb8833096e03cc230870f105209f413b80611af601946bc808d00ae35dc16c87ec9013118403080651af203cc02b88090f531ea43c7483388b61fdc0e981fb08c2237c387880110530f549274801802e116c0128435011a0184307827d1aee0b646bd82b91072147441947f781c2009400b84cf243e10d23f6c2b90fee1ea60ff82df24e611043a48151215909be0ff826e8f1f09dc6bb45d3836a174a3b2c6a30dbf1c7438c46db86c2458a36ac2e10fbd174e07d902a83f7186c0fd806103a6116c03185d31aca331c230921b2439174e30d81fb02ca174c0308c8f03a6116c46d845d243636ba2e9c1fb1aa2019403081fb0c3605946c8845b191e486c6d785d31b1607fc36d8025002e1b5421a860d0dbd1b560fd861b02ca12dc6a98119049a074c06e80cf00c2015c0f981950dbe136c2678d431b5a03cc04983e12161174e0fd8d51002e116c01281fb0c3605943078435096e01842e98d4301e6074c27686db00ca364408c80df00460eec36f868d0cfe133c1548dad04e6366c65a83e10daa368415a87a9060d1b7e03081fb0c3605946478d450499174e03081fb0c360594647824d01ba033c2e946db80c207ec30d8165191e093406e80cf007e011c0228d431b52362c2e9d1030e1e0f440fc41fb83a6186c031806103f6359408c86db1b5e13b43c781bd100236843b28907096e20a403081fb08b6186c0318d6502321b6c6d781d309da11746d4878f037a20046d087ed0ed240843a386df00ca364464780df019e015c696922d1dda362c0ff872b07c236b42688d471a8603cc04a902b0562174c1954d2d80c2018c6b2811901ba033c2b490f3028d241e03081fb08b6186c0318d6502321b6c6d781d309da11746d4878f037a20046d087ed0ed2408436f8c8f01ba033c0128017086610d42b4860d0c1e351c6c580452192051a414c7ed0ed240840fd806103a61b6c6d7845d1b52186c0318d650232116c03e80011aa6350c25b8d2c900301840318d6500ca364416f80ff10011e3e0fd80610db61e3c6d747ed83f6018436d8daf0c36018c6b281190ede1e3e90692508dbf07ec03086db1b5e074c276861b00c6359408c8d7d0fda06d407e8d7321fe1b7a3b2c04504e6362a36fc06100c635940da80651b22015c010877f20c2079c1718195032e491c6cd46db80c207ec6478c928dab01f403280611b22037c02b80230f861d1c395927d092a07fc6cd86591b160aa415882c3012a03c46d0451781c2033c26b854283f7145c07a80f701da074c230845f08b607ec7b48f631c16241c77b41fb88b6038406790b303a6118468f81fb0daa1b6c38741fb88b6019c0e984612496145c0768e170c36018c750811901ea49540328f411a3e00e406f80cf04e63ca40ff86df09b6351c19580ab03f51b7e0678025002e10d40588d2d0bfe0ac43b2878f0455145e30d803900de1cec36f8517105234c430d81d308c2018c750811908b6237c81087470072009400b8d93086610d42b4860d1b02051a6c9c4b7099e134470b80931b0306540fd8d4587a21c3a698c61b03a611840318ea1023201947a0873b20421ce401c845b00ae009400b8f8b01060f848d7927d1e523d5c776860f0ad210d40a38149032a0d3c93f921709c520a693486de8a2f145c30d80630e721d9c0e984611e0a3a843f9c1b50fbb04640aa45178c36018c22d873b0e8e00e407080cf0a8612dc26b87dd0a2e16d491f47dd9cf249ec6f045178c361ce43b381190a2e3c1c3b7c1bd02a9145e28b861a8dbf074c22f80651e7611847be87410f5a1ce43ee903908b6038406f80cf00ce0184011854924161af436e88291ec613ec30c82e1061241a434e82b1233e3d420e9c45b01c2033c033876f0fe6346c0e9923724323e120e9c76f0fe6019c22d861b0072074c0318e9d02ca1b7c7c280f900ca3cf40308057004634c47c381bd09de35147b282df21ee1ce43ef808100fa01fc7a98e131d9e0a0c16391609a8b1fcc3b7861b00c6019c74e81650232074c6988f87037a037406783cd03ee06540aa876f0fe6019c22d861b0072074c0318e9d02ca1b7c7c280f902321da47e990210e7e051c85185691dda3c92698c76f0c36018c03387f31d3a059422d803903a61b7c7c285b5241a201a36fc06701c2037406789070a92482c70986bd0dba3e24076806f1eca0b8439d87410e8e1eb418583bb0dbd34b60678025002e02bc21981951a59241e46f80e11cdd1fce93c81d28fe3136c21a4773857202421fdc27706b90e3618183c483a7019c0e98f01071a09f477c438d8c36019c0e980651dd6)) (q (ReplayFast.packedGroup 6 0xb1c74a8e9b0a7a139a754c3970df13a6e14b8e9b01d13a5616384b5004a0a5c0458e950a7a09e408a4e9b8382162274cc5a9096a009416c808b052e028c74ac3b301d139ee5d88f6f175d10ee37d843a8b5339ec2d44b899ede19845c58693171139ee05581ad1ee6126c24f818302fe02ac73d8e9505b139ee0458e7a9d2b3a5418c90c29d2b008c06f82ae9cf7082473d4e8d863a0b6273dc23b1cf53a2e37d91568b5316a448148cb850a12344654e87862e0b6273dc2af01be00ca507c43f141d108e29d842309cd39de0a088229cdf05042b74e6b885a39a612386109c3f29740a08c4e9c3b06fc0744e1b9ede198c61b8a470dce38360a083529c0704f40a089409bef12142a44ded8bb6198a6f3c14106ad378e11e86109bc305042b786e50cc536ee11e82d89b6f076c4c44da783ba369629285d89b3707740cf45a98b5236946cd493583c224d2177c14103ba32aa107c20f05de0aba6d2c0d301a20abc016818a9b3b07745e94d9b8936366a6cbc65311b516a66cb85a90936127c0458189053649c46ce80331b4a044c11d82d89b4b139c02a8da386320b626cbc49b0116028c6cb4d9d852e061c0744d9b8116365e17891a1039200840744aef95de3dbc5794d958ade1ba41a94d938cc61b9c2ef83951575363e07c91fe9b1b03c482947a98a161ea23b9c0fb0ee5360e07c92089b0301f48f64d7b880a22aa6bcc0ff22c935de0de8f129ae703c48864d6d89e24242220c681088135960878e1c9abf046c93b4d5d808249ca0bcc1bb02f1356e37f8e309aa713ec8d54d4981e639aa6a3c2eb233934ee01f8ee69a6303cc70d4d2d81fa415265ac05f20b1245601b907087d704141f548ff807e49ea448c72511fd21f60928dba90bb0e0488247e581da1f92427c67d21e116960e585a48d531c7435448438cd63fa241dc2ef1f4d20d641a867b107619f448a884f0d02210c111807d01020afc42148418c7e194c22c4835909e20ec4208835096e2174448887c994f12c4257855907ce15da448c84f10762242493c6190e512246448884092231b942d04905830a16ba468c5ad0dee0e7a42ec85d108301f4040892710821a0c6498910919f01fc040891c91971a4433048938a220bcc07448918106020431f88251103178c331487d8d1e020c04086630bc618e4412485d8d161a1c82189149083249c3438840907f1c2c38c483b909e20fc41a904f00fa020448286810cfa20ec649890090b70614400483f906a20fc821885b209e240242dc68b209e20ea41fc08301021984041807d01020af435f84c2906b020c03e8081107e19f434586830d12233c46888350cc61b9c15e8303112246dc42d483f90ba01f404088cb0d1a1a1433f883f122a244415e8303112601fc04180810cc61b9c1ca83a511012176653887d0d021a3442e4ca7810201f4649c223057d21f641a867f2086210242ed043119d216e1d2887c90af1a4442ac5c50e31213e42a885b10ba413c42786890cfe215a42dc67b0d06215e42d904310ad1d563aa8001001a3b7a642c00d0885244e37b8374920f409403848df820e02ca46dc50b05e619b435d472992261ca2437c5c5120520e6204918c90670e7c1618fe290532b645f38141144920866248409184d1e3601b878c8b4b04b42d24809890e47f2403c1011da120062ac85ac8fef1be41f487f18bee00ca3f6c62323f11ea633691a88f1f04347e3478d81da3cac0374787824a421230dc67f0bf212843384517807245e2103c20704bd110614f82d287d70b1402980ac87a70f7427687990e9207ee82f844283a7013c7df4121865e1baa02bc6192401005e0318061024207ec0e9845b01ba033c0328025002e015c1f58c851abe356c90d8829249e07cc22083bb07a606546b182771aba1c3c86b860d0fe234e21f5c06308b603840678025002e117c230851707d6150c2208e7f086a20a492243eb88b6117c28b80e1019e486422d845f08c20fac28b8063088239fc26d88290e1d0fae22d845f0a2e0384067921908c2018c06e80cf00ca3a3473f8de704ee493c0f9827d1d0e0eec0ca90d71d31015e031812103f6074c30d845b00ca1e1c01c845f08c205a428b83eb096e015c90d8e8d1bce09f493d88211d31015e1f5845b08be145c07080cf2432116c22f851702d203d4230806300ca015c2208e8d09b6134413e870f1d5a3a6404184f305be43dc39c87df036e1c5475743eb88b605a407a84610072018c07080cf00ca009400b854308823a3421a85ff0c1e09f47438e9903fe428c39d87470e6e1dcc11583eb1bcd1e1e030812100c607ec3c38d6d1ae61c1c484478780c2018c6428c928ee706743b9451780c6237c664444180c639a422f84611d4d075637f86fb0b25052e0d280ae8243048493a81fa824307ec30d87070242058c40541218c36074c0fd81210882052c0ea44418242186c220816503a9110622d81fb0242237c90d827700c2363c0328d9701ba033c01280171052493c0f9870f04fa0eec0ca860d1b4e435c21a84db1a9109be2a7856c83ab1764403414b88b60384067806500c2015c0b28d791b0a145c13e8d3b1af600fc8d28543096e1ea2090c61b0242058c653412183a6118422d861b023207ec03081d524f234ec383827d0b2635ec2b480ff029612dc268910b1b06020c1f0878f03a6) (q (ReplayFast.packedGroup 6 0xbbc2ac8a4f091a3b445d48eaf14fd3b461778559149e12347fc8aa518463abe0478c3f09893aa6177885b149e15642d68bbb179a216c52a85590b5a05b46358d9b027227425ddc16d091a299c5008b13159e2c2c5dd81dd03420adc74ad18d187f0fe42bb4b4f8d0e2df2527c68716fa0bba43dc5590dbf01542bb42ef8ca20bbc626864905de21ea357c2fb1e8d0bbe324865105de1aa41d786af163a31e463e8b571da23182357c6490e3a2d3c3428eaf187e0bbc5a78587075e1aa4012848d096a0f9c36f86910d5e3a5480e8f5d149d3a56342871d0e1e1bc41d988c90a7a401261fc71d091a3a545894b4f85de2c362c384b0952f10242038bdc941310242b649fd93d23cac52a49e59e5629fa42cc055086d0bbe177870b0e1a1a142c38719095e40341f985ad07321be2177c71d10b227f44f283af05de2a5c43dc6df0d221aa4246901d10f630fa4fec9e50dbe1a44354848d15e621ec57849e58e3a216438e8ea9075e0bbc5868b4f13fa27945288f1314112d3e36f86910e3a3aa424686a9203a293e43d8a4e961b0bbc586848d1ee22d3c21d8f4d15592d3e0a083af10462d3a7b8c6df0d220ebc21d901d1ebb05044118b50961b3d2438e86a9091a1c64348901d16193d6e04682c09ea72d2c7898aa49ea302840d64f4d8446379a7a4c65116393d1e0e883c4864f0c9c86a4f0b83ba07644b54c4183ba3fb415a83c0952f2a5c59e8f1318812c3658685e31e153a5674a87189e5b014405a4f2b8446473a789c22322553c3e2048f6f098a0adc41c4eeb82da16b2754c18514671c3c37785ac8c7b023c26242ef8ca228cc1778ea90c7a0e9457b8a3b176a3bac61e4eed865e3b9a775c1dd1de60f1419682fb1dd60d42519c2ef1d523bb458e8a330282296a786c2fb05a53c2e32e8ef98d221c62776c2ef0c7a3aa47768ef914aa28bc77bc5df1d613bb631e82ef074a0ebc2468ef91dee05047768f0990462d2a77cc31b1d313bce0ee839f02da3bcc7f6457186a61ba42b84eed9df22f347768ba89df3077477b814103463bce0468ef305a93bde5898ae91ddb10242628eed23193bce17d83c09ddb086c04682d69dd7086c1694ded9bda184231ec6490c793b9e10d83509dcb13fc28586e0969b159c0c485ac9103023416c463d850a0bbc754848d075e10ec5dd863d1ede31347b78a5b105339dc5ab463d8d522eec414863d188120a64148881187d20a64408a4f1cee2d3231ecc2518f2220433186e50ada15bc2018141105218f45274edb87da141c2574ea9830a16b446886ef0ace0fcc14d90b7095e03540728fcd014a232a74cc23d05a5378e1f38de29d2b1a4480e4de1839a16226dbc1c903190bbe24d82ef01160ecc38e83b10e1e1bbc938832122d203a26c9c4ff0a91315e0ee81d9138530c625a84ff09cd2e2e0ed85d8971336dc50c4b7d8dfe3c7257ec1250b1110ae21585769483005c45f488f802e223a45ac017116916a6072816085df16a417780ab14822bf45bb821303592dde016802f055e039c25a4afd81c603946f04afb82da2472371c6e30cc5290652082ee957b0cbc1aa4abb884248f24f9c53b01d1009601289f2948302ac5204ab987f223b2520c39b0359283e0b681ac93e7038425a48cb83f206aa330c71f0e310bbe2d482ef119627cc5078a411d2a083c7f08285091a3a6455d8abd15722974330869314ad2af655e89110cc2198c0b786930bb618c45c74abd957a2e4a55dcf6f1576244433086630d26176c3188b8902de293a55dcc4314a63b945c54a419d2a083c7f08285091a3a645208b7f186a291419881410cc6176c3728ea894833dbc62c86610cc61a4c2ed863118ad283e17788cb14822aec5074aef8dfa3f6a507c285141d2aee1428abb157b05bc48e4abb9db62dda55cc5eb0c6129062d482ef11962df45208c3113f305047ee49f39d2a1b7a465c2ef0b520a1424688cb15722bac4f98af302de24464888662919716a417789f91d3219241078fe1050a123458e8abb157a27fc330866311961a4c2ed863113f52af67728abe95770a142468aff0cc2198c46586930bb618c457d49f9850a12345778abd1ede364c55d8af902de27e255ecabd15fa27f4772c16f1ea93a6638d87191d2b0bc42858de1855e00c425a42ef9d2a16a474c8de105dd386e0e38125031937866f08285091a386c62786610d2618e46244e1b9bc20a142468e1b14ba1984349863914ad386e24682851bc2386c0a086630bb61b943738ea986aa15c410d83f90c2139ee08885489c373784142848d0cc6178c31c8b189bc3313452d8ee5163928ce1d7882316ad0bbe74c85a9050a1234177871f1d523b9c70d8de11cf63dbc7fc8a329bc337847b78a549dcf313452d8ee598c23b6e2a78e6e9d5312345ddcb1d1ede2c4a5d8c50b23d212d2177c2ef11961c62177c3a505de30ec51b8ff917610bbe1d28b1d07661c6428584b51db60fcc1fa83e701463aa463984e702220bbc2a78e6f14b50bbe5dd82ef14813b6e25a802522f93a662d48e989db307740d14ed78e0e35f26ddc3171b753b462a78ec98bba3b0619790929d5f1bec3874e998df61c6c38c850b096a0fcc1fa8ea89d2b3a6474a4ead80660d2c74dc5630df13a66285853506361c743704939828204f449c4e95863616a425a83e707e600947f0808b1d32) (ReplayFast.packedGroup 6 0x2ed41df81e1137123f66398c55154a2d5461146e3a316313a09bc409080e2f7a011c3a5075e25640118025168e2a844ac8023004a2d246108a9f177e319c48088fd032a0e2c1188c5109220ef42a788f702da3f8c581832f22560d4c15986e3026d2d26011802512b22efc54f843b231631a2550c58d186d2566011895915422ebc583822317860e845a44baf975e2f0e0128bc3087645ca5e1c95900462f0c550918b18e125668ce83a512b12b1e09e8e0692b32564011843b0b1a2b1c54a88f10b1e2a1a4acc959239d2c26016906e958f3cac563918b16113f0605381ae9e1f05b40d44baf867a0e0c1ad4b5589223c3a53dc5210bb129e609e8d9494e719545f14a63873e0a148f649bf86060ff24acc21b1f8110ee342843a80470e940114957986626fc2039228835714948b440238caa467438d86fb0e1e1a141d7802514c629cc01181ab12b2255c7fd89ce92b33fec4ad4957844644ac7958b54835706ac8c58a8922ae255a0d5c58d231606ac292909d12a623c44ac41ab95062a148f2895080471c6c37d870f030a008c37b85b109a606ac0e883be94e7298c32a8025046229cc5db898923ca16345d74a739586163453d8a7914e52b0e1118a6586a21b9c3014a638b1a08c432a919d0e361bec3878685004a47fc56191fb14c62c4456f91a515fd298e8c58a6514be23c453151ff867a0e141ad4a7994e223c453c51fb95a6259c8ab8af495872b045668ac911e22b0a8f6c5df0cbd472e0be808713e6472c4644023a3da0bbc754839f00460bc41d98f5101d147b62e4849b0b5d472e05084de93e714cc4f951af84460d428d5c49109814696203826ea33f04f4411519d804a45ce38d9172a2f30fa421a51738df619448b8c68f0e1d45b6204826e9fc70cf47f18fc1870a3f028b4c6c121121742466c0e50a8500964668024a1131a442da8b0c919b0cf484488cd22cb19342c951578a4a4272805c48d2015446628484b0919b0e1446650ff8ac21be2878c48d1ea941c618186c4a01f07842ea4fc7982e14945ea4f738a4214745f649119e3a238e02981ac9183147484e48bd8a421b12375c6931ee117a618082fd0ead16e609e8352804b192c11880248aa71c2c1ec45518abe1be2261c509095d00963268024826f44ac022832f024217a409b43fd83c20f1209bcfa90dd63e8c0dd85e702363dca012c025026e42245748ae115ee1fe45804137875e009484484c311c604dc5fd8b4518c223d447c8a9d183e100c28e856d0ae617642e884c10aa2154c0a181b7091e17047e387d6826f0654488854f071615bc13781370286100c1fe8b39118222f45478c0f1f523e8c2dc81750eee3f1e396821d225524462a78a9118522f8459d832f1032309c3198c2b1f2a0e947ce8ba891c7308c60090f518aa31cc47184031f52403c2da86a88987422461e8bef1532306428e8c351832313424884c3011a2cfc2ec81d122560adc488816d034d3dce0ba903d0e613c760d481ad020602c247bc54f1f45114e00e80310865106e2488910846317147b940258c9a436438f8f1d004a2b3c58f8ae1161644f4533402588a60094437910d21fe1a2478e8539046243fc3448fc70c2108c620d88f6804b1a2478e853921b206148868025083608c422988f787f21bf42b6854d0a9e1be447b906888a73c7484490d90e3e4462118c6f30bd61c548784025830a44340b686891e3a14e486c871f21121bf4012823120e217bc2b086110df20cb41a18453091a086c31c911922ae2c645808b1d156a153c40c51579eaa44ac5a244538ac2139426e83f70142114c2a45119976a2fbc6278c3d227a2a62886c689003e029c2168c3091c72d2c63790f511c631ca87fc6f50be23aa287acc550a9e30f2878c181010e410c8fd926f20e114e6042808b019a036c8e542ef810e00a47544025819e0092070c2ef0a71009607080250a921372118c5f10462184286ac5210a4a2b42864c5090a162c3285dcb1f15d225d456790b38a424272858c5e30d26197a856d0592123070c0d45089a11248e42178425083a155c821909120e20e9483950918dfa223c38f9244a1130eec91c842f083a10a48398557208641c406780dd237207e40d75073819a035c0fc91c4a0e341a4019906f83023aa2807d00f18a941a61a4834b006508662f882188b533f8425885a90b1124b64968846a0b306a40d6810303f130c661884e4a0af041c2a4505585d20aa278ec6fd0d063c72829c3e7095d410e37e83490be21be2807cc751846300424890c09fdb016c82b4fe98a421b027e6c54d0aed3f1e10d8fe3065a0d427dfc16d0b413e9e32684329f270c0c7c8c5210d8d3dc618186c29ebb00cc1a487f69da30f9c2594b0d8e361c6209fc13f16192eee0b08588969344ac5a4485b83ba175209fc651074a0bbc42d813f17761bfc38e92570ab216b40b68c2914b62f4463989e5155904fe328813f161b2eec5864eaf953a3c4c5a245f78bee1be2754c39f05e20aa261fc685216d2eee1778b7d8d0a2df2527c51d098127f661f8604827f0e9409f49e5811e3fb209fc64905de216c52785590b5a2eec7548eaf13fa279424685590b5a12dc0b6838b027e2a9411185591d2904fe80e8f6f05ca3fb46cd813f0aee0fe4932918d01e6088c8b6908901293abe177885b149e15642d68bbb13fa))))) (q (q (q (ReplayFast.packedGroup 6 0x4c1e2ca818ca60b46d47e75303a14e0c1a980c03700e1414e27f9052a5ff023c4ae52fd83164bde00d92f6a5f700bc00d867f0cfa10d297cc1cb031540461709010a5ef00bc21a52f5806200bc1a683e8a5e7058c6e652f181020b741599014a5df184c0ff8252949319548fe4a1b949225140f08a1a9b6b04246da52eda0b207040d452eb821207e2974c00d2037004c80d44c387ce130a95dc67d25754b9e38582d2a5cb47f414152e38d0e0b4a970c4a30b61489607b922500e54b7e275852ca5bb015412552db90fa162296cc6f30b5a16c41fa84c2a5af1c6496ac5c525a7142425652d18cfe3a2a772c285087d1a9677286a50ce141f629e907ca59f12ac2d5437786ee3ffa966c055249d4b2e2e28ebc85470a8c14b8022a09706fc043811120954b260df818aa58f03fc86852c58b0a46d2857c059215d4b0e01c811b032e03d40bb927f00e14b060de87dc82931da48108148a57f13cc1f08442a57b046c0d98176842f0aac15382170ce14aee2f68672a57314842eb52b78d4619ca95ac6871fb54ace07b8072a56317cc44152af891a19c2956c66d095d4aae1988390921305042b948a991522422954c55f0b8a1622953c6f506e94a9623f85769153005c2c788a891071a044414773807e1dca6c1c4ed1b0535e61708d788fe7058c3f946a18cf61a82951c0ab1c6939ae3468e6aa1f71a2487d4d5d81e23572463c67f118d34ee0778d3aa28b1c6c8a2522780ba489a822c05b2089048e02d8122a0bb18648d6905d04a94a86231803d00e11e5e3cb873f00de00141294edf82ce360c2308fd30fd600440018edea53f01fc8164311863a0c44074529da3fa388a94dc6910d814a661a0835a91df044484346ad8d5a23ba94bc49b0b554a562a79293827615ba948c2ed23354a3e1d683ab01d13a3604f8e8ca51b20ec318528b810a022c2725289810e022c2d8528782ba0dd2942c4f50b2e124a941c10101614a067eb81aea4ff1dd439d527d8b5616c476381cb01d14836217920ca45b48b40194de581a6379293dc1bf042549e60e181a6a4ef15841fb431385ae0b6418982aea4eb0a2c48e522385160aea711ce231afa488c6a7527385660ef27a5c41d0ab615da350c6a10ce53c6e0438089073d20567a588151e35493e045924ea4e306040d6526fa4021542845c183211549a617482a6919b03444664d4980863522931c33d06b549460e48212a49f0f9c019524b85e20aba923c3f3095905ee0bd81a9038204ba922c33b0df1490e92a8d7ca47f158c097417f82fe16b2916c1812159487e1378bfaa43b00e4038521b87ca485e19f83410065483620e91a4a4030d14900520b86ca1be2904c57d0df148061a38032a3f7140c2a1516980ba498a7b5d16920b13c1e7a18db11ed63a8c3f48f06a39714742ec51a5910e0d7419f8032a33b147426351738ac60d1c37c475580be1d528b4c1c5035144663838f7ca117159c2d64de382be1622468c5ed0d020a7c3398de3030a1c5c4684de3a116378a573cae70a3a2b7a845c681053e02ac11e82d69d4f027c16a4ea58d023f6a6f1c29f0bda1a0433b86730a16378c25644cb89961c3a6b3cea71ace11847524f53850a3d4a837c1850b611e3615c878c9fc72e942028ba89ea712343314ef989b606b2757c4b91b1d3a5653183588fe310243f84e21a11614ba638caaf04462c7a3f8c40717c1038620480e085df45745e740e1880e2f5a012c69318e1008e01282ef01c2008c3f88aac85df0384177833d00462c7245ac7c7092916a688c85a881c3038417786f7157215da177c2ef116a008c55287f196aa03822fac6f90bea1fc2703c4190aed0bbe45a802305de2c2a3c2c7d10f092d562ab8b08916b0e9445a4b0984462c2245ac0e100460bbc5aa88b4978716d477c4b558aae2c241118a7f1ff62572584c3510dce27f245acacf1ff625d2177c0e106ba2c241778bc30b1622d45aa4bc38436155c74a4b55847e08bc3808a631f3e2d261f4857694c708bc11f803293e71a1427349018ac245aa070c0e1004923f68f289d0804b0e94012802318d62f341df81e113a10486845852a81c3038401183af0242211e7a98b0a824303840118c3d0462008c1d28bc70e022a9447e918b1e4231d2070c0230462240442383af01c2299c5568a9d14d6177c2a781210e062aac32191a5151d03861d78023046224044238b4917860ebc11883a507660ec45318e2116aa381c79086850de20bbc79588f111da218457083f913e6038480285cb1191388658f8f1316b12d267578b0094c72d245318bc3963a3c4c5ab4a6397860c0c1e081d10d8e06a42e78a629c0f2ba47898b3a97873cac5674b49a3162ef2423c3a5108d2a863e0874494c705b47fe48478e0208c40118aa1153a211c5578f2122da2a42423caa100462ab41188a9d11e22a3c42383b107660cf4177916d11da2a441fc89f31692190c555869314c605b47aa848d09ba472c3858baf8b961c625a4c33d05de0ecc1d889f3075e2c240b0870104621a4438b8bb114c6472c26f844f014e16241ae85611c412a860118701175e2a844768409077e462c0f08b4913b12a86118870115422f0c638d1cf0d860acc8f64bc391e21a4c5e7864317492ebe5e883bf03c2275a5a4cf2113552a865de8bd31e422d545d44959847e0d72480c023074a) (ReplayFast.packedGroup 6 0x241c6ea9025274a37449b68dc701ca118c6e787510afe188c2c18dd71bb236fc8ba93a705ce4a7c9da41b1920e37540d884ef1bae4e94127c57f1ba106c69d78d37274a374423a89071baa409412793b926da371c0d880d1231e371491d9384a75f4ebc9dcc07f276b07246e053af8386370c4838dd5204a093c9b68dc70362073c3dc8dd705be173c9d380770e7e1e0485cc3bd03d5409607c93a8849f4ea430993a51ba206c4072824f276a11648a383e51ba6373c04193ae849f4db46e3824f274e409485c53b78ea2373a9dad3a508e637429d7c03d215d4e969d793a4a763117470753af920e37540e18dc309da03f476f93a8a2eb13e49d88dd0920f4ea40e181cd0392370c6df9175120e45a67e987ea920f073c6eb93a7039a36fc0e491750386370c07a890722d237449d88dc100fe4db46e3805d03621cfc8518dc5275e1d5a9d8c4fd09ea37649d98dd2a75f4db46e382df275d45a60e48dc100fe070c6e180f5039e375c0e68dbf22ea4e9c9b68dc7036213e43b791691fa6372c39f90a32761241e22d847b1b9e00f4483876ea7670fb43f653b184e637129d7c2731b951b463688548a04b409403b53ada36a0aba9d5c0f7275142e60e181cd0392370c85c8dbea75341d469b53a7a74e070c6e153a782ce4e960e68dbea74713ec27e8dd1274315fc6eb539f8b06374285cd0b91b814e761338dcca73713ac1ef8494a73309a46e553979b964e5613e8dcca70336e422c4fe185f21fb4287802b01d1095e004800b04ad3f7e35f80ff05b60bd41788dc71b924dd46e292591fbe4e02350c081040a481a228cdd901ce034c27884fb09fa13dc6ea8dd11bae374c2288fe10d4215227f0c5c51fc14e4e0958fd0a723059c9c7c1611b7d4c0e16e82b32606393c148462b993604ac37c802d05ea18ac1b3825e9f6f13bc7db43098d7e0c223cfc79f1b99098e6e682631b894e3632c82ae84eb09d46e2400f801e094a9c5c061021603a2811d02304a945be1f4916e9d9707fc16f84ed00be03fc06a85110a16375c6e980831d96370c0db906120be4afc22e81d31b9d3b2e04184ed00be4e0c95f87bd20be407c8308251037a06ec1b08dbf1d9637029c4d3831b9603fc01d80730e721ed49b88dd90a164afc6e952039d0618643de901f24054e1e07c8072a70b372c13d8dcca707118422e8d371f32373a9c0c2b306110dae1b58dcca6ff13ec224436786ce373292ec08124b94df66e491631b814dd69bc9374a6f7004c02b537981fe0b9c2308926a0a7132482953778992373a9bacd3704eb09d46e6537384c637329b8cdcb05c203fc230892726df371c9b6c26b1b994dae9b58dc321de04941e490ad03e94dae0d9887d1b8141d61408dcc9d0718641ee84fb089511ae23587ec8d5b027c0d745878e3a03a435685870a061b826efc68706364d5a41ecdeb1079376e2bd86f894c303d483a49e193c20adc1598dde93c3376c15a8e8293b72ed450f8141159d254e4a98a6113c204f44ed4a61827204ec530495392a624cc0a0894ca5bf37ac71f515381f2454c96f53698dfe164a9b3c82118ed10e602a8438a683014c37e86ff07ce4d0296fc4b925bd4d9689282d6a23b014c88e5363a056048c9b0c011088528d60e4839e93f7491c256935f0df125164a28a35027a27ea945c12b031547de00e8031086d206e2f1881a9c13022c04481e89bd31a248fb48858516022c0428089010e023c7048de9092205bc44251f788524a2a6ddc68b1b753b0e04280891d85449600c80292249475604280892119449618d824a906f1a0441b50cd806e433498848119b0e20426c4c08b011247da6a0c0850112475269fc1dd07891086344853908424a2a69ecd3f1b1234f41598d409b130ad415b8d88a1970e9418b84e09ad735ac6b04d9987c213cc2254d878112021c8924cb5996a432c0bc4d3f9a7e361c15c8d989a6b451c69a84e2a6bf00c4017834ca6bb10a443490faa5f316c497c85aaa6b7022404585149cd31a2c2178e68a6b30a7c22080af85ae041405745f18be208d487d535784720b4a9aac9c90a4226aa9a9d35315ed4cae37d86ff0e022c7c9958c4e99df04248c7497988c233ba4afc95f12f2050449b535388122ba29a8c0f901ee34520abc11902ad4d3e03a934da19a4afa9a5c4cd020e13fc2a2534981fe0c1a68bc2e705be345a9a3c1ff268b0b7c129534384ee323a9a0c4d108714cfe26b8f2ea67b1d1c049533b821e0b62950c0f925414ce625d8d8ea66f050451653358b96161a999ca4d028230f288ec6fd0dfe4472998c97504462742997ca3b027a28023fdc6ff0e02470c3fd532d82c200b412f532b827a2762808c0ff20214ca634085f30ce54c9e2f993258d6219ca786cf9b077a0a1478653238c822722990c09f05b14c7e8da82a8a63b190c2c9531b85360e7a899c01d22654c6608481f2a523144494853178d622c32482c4a312094c4e2af9246a61f016402d805f1ad14c0e98190a29d733ae4586528380964a0a350c5f30d4137ae989930f1bd51b3e36788da8bc30ae400980070f261d1c39b8d5d045617841ff8600a62b0de42aa5313833a37aa493c4fb124d4c4607680729beb0bcc1574deb9bea065c6f54d73833635ca987c19b1d694c3601b8090823f047c0bb530ba36a0a9a3c1c1c907361e0a984c50923e1)) (q (ReplayFast.packedGroup 6 0x376403b8dd109f2054e38b8dd680af4db46e381291b7e06e403b8dd10182186427d815500ee37449b68dc70c32045c01080270362054c02b80eb204a4eac0748dd51b96140c27f8dcd1bae374c1e391131969015e03b8dd109f64db46e38619025236fc0dc807f00b603043ac875b203e1efc02b415380ee374427d936d1b8e18640948dbf037201fc0608361208e02f603b8dd1025236fc08b8021004e06c4075902501d2375428184ff1bae35dc6e9407782b6114483a8d3702b6184c0a98361025236fc0178c9b017a373405c81bd036a06e40a88dd71b86370428683c9025604b48b18dc924b240e439c862500ed02f601780270042006c09481530182056c30980bd02aa0d840d88dcd0c52372c1e383b920d241b46ea902524ba37248b1923e8c5303049d580bd02b6184c92e8dc902aa056c30f815306c200bc00d8021004e00b40d88c9b0ac63ab41dc93051d4a0aba0aac2eb05e2372c6e493ab24b902f69d4815b02a60d840948dbf005e006c0108027005a06c464d80bd02ce4e8c6e68dc31bb218a417c83c91d5a0ee205ec0bd018e056c30981291b7e030408b878902a918b68be8dc8888b3f4c39f807482b700bc0ad847308b1056e0948dbf0182045c00d80d509d2143428385011bae374c6ea81bd010640946e6902b08e601ec8a68d3702ce370a0a9c1291b7e030408b815309d2143428385011bae374c6ea81bd010640943974153a752054c6e584451baa00bc239856308b204a46df81170362326c2bf8dd7037a056c7e9862d02ce37346e191870ed615242a183d51d2d18b69d58613025236fc0608c9b0f2e371c316862f025637646e084fd253d1e267e9879708a3189c6e34153888a3754017847308b2008401381b102a6044c836890721861142222d3a1204a00bc23984590c26158c0948dbf0182045c64d81bd09de1cbc03f82571b82371c095862c800b00140394367a5660016002825082a70bac0948dbf0182045c0178021004e06c464d80e9271603ac0878d371b86059c0da8153208a3f4c03f80010e7e3704038812b025a18920bcd39d1b8d04a60bc812904eb0be46ec412982f204a41758dca825304a46e382f502f104a69d5836702f2039c0928dc100fe00bc2c08dd709fa04a469b84451ba209d4309847708b109d69d58274888b4eac30c8275a47609d2094c36700ba04946e0807f0182418482f8759203e04a46e8861900af1e2402b412986ce04946e0807f018205e40738129024e00bc64d84450c4b116c7e844458f7242bc309803d276d0d9e0928dc103764e9a0bcd39f088a37640138021036205e407480eb06ce371c0928dc100fe030430c84fb0c4a370c0d98f3910651e26009844a8c4b03ac83a918709334e0c4938d36888b009c01081b102f203a407583671b8e01740928dc100fe04a409380c1005e326c38b86f91bae06ec2228dd309ea165c3c48756888b19a49c6417986ce371c31281791b9213a402e81251b8201fc09480c1088a374428685070a1e375c2d98dd31bb206ec2cb865b0eb64e643e384990c963182222c7e71baa0d9c6e3862502f23724274805d024a370403f80c1088a3764288850b1bae374c0dd831d219d4dae82f92be888b081427481251b82030400d80570c321e6c92e87bf037611146eb83e10a12374a3f3c62502f2372427480d506ce371c0928dc10182009c28087910a0637446ec8dd70c3206ec92e4625a0ea34dc07b939682f305e46e6836926d505e627483671b8e01740928dc100fe030400d87570eb241843ad903d203e417c3e386251bb205e428384ff1ba2375430c937b088b13a406a84450fce116c03d8d3682f304946e0807f018213a41b38dc700ba1d5c81e875b0f8e189408b802d1ba64e64157838b02f24e9e2c08dd6a733374c6ec84e900fe030402e875b0f8e418482f87590fb2196442784990b2e375c28685031ba2375430c83e10d3a111428f8494893313a4017801b0932125c1f083df096e37446e78469086918962748117005a143c288850b1ba2375c6e9859702f20f84312538d8b5a12d29b8c6690df1406e0108027036203ac81280e90a0a3752419d01b08950d9e1b583668cd709a49b8462d8c5a1be2312c49907164e321b3c129024e00b412f8c9b0c421be2060c2db0cd6376401680c106ce189412f436786ce0302335c0c105c24e6218ec4612751030605d82db022e00bc00d8021004e00b40d88dc705ce0b7c1718dd91b9637240608d472716370c69b831d071641a41cd8dc10cd60aa441983211b8a1c5c35d8dd7274e04a42b38dbf096a059c6e990a324fe05e29d3cc9b23b119ae6e382e31b920c7401780270042006c1738dd9005a326c3358eac863b371c16f8dcb0362009c16d80c1004203a41718dc905ce37640168c9b055e3f3c335831d22e60ee2060cdc705ce37642858dd30a1e37441f085111bae0b8c6e482df1b96030c06082db022e00b435982a9055e0b0c1c5839b1b8a37040ff81790eee1cb401d93a88f5319ac37c426789de16d464d8787210a370409385630b06374437c846104ce374c2cb92bf0f761e263c485c084cf421401787870f52372c9d28dd905ce099c6e353a58a1619a48d447a985c20b746ec87a91b913ede0db8fb6a70b14ac25b8fb5210f16542dd490785da421a091c123088506c69d481b108b6) (q (ReplayFast.packedGroup 6 0x37542878dd90d7e404c15880e7040a372464d869f0cb215ec98f42058012375412780051ba24e5c9b68dc705be41d469b93ab00b2020492e91b320c2184c3ec873d017a373c1f28205228e47e46e98dd90cb61afc34f4205a0ea34dc0048dd50e7a02f46e7800508d2374205ec03d08c64e1a004c009000a3744280806720ea34dc9cb936d1b8e4eac0d8849922fa372405e86131f66373c01e82050f8a1cf43ca806f02a2416a102c4e9000a374428080bd0c2611641ed846b1ba637640d8806722fa372432d824f092a12dc77a40bd88d6374c6ec80051ba214040d8806709d212648be8dc90cb64db46e38205049e4e5c16f802124b21e4c3cd906b0f861ebc14a869d07161af42a284b7092e16540b880bc893300146e88501049e019c9cb936d1b8e0b7c9d581b1093249743164499a72e4db46e382df275611ac6e9808320ea34dc02c824f0eb61f1c6ec8f350f4e00146e8850109d206c43098fb308b2373c1ed803d0b0640fc6df81670932370a274c00508de3742235c0051ba214041278067272e4db46e393ab036245f46e4846f228e184c350843d8b0609562bf8dbf037a375a127c4e9000a374403381b1274637641278dd709de13d46ea8dd308da41348a386ab0a91093e12780058c5200840d8800506c24e3c21e81b1036a370c8a58dcc82a30d8401081b102a24e3a002c0051baa41d469b939727564db46e382df08a200246ec872908be373c12a879b0f5e41746e984ff20a611ac32c87a288a31864228462989e613e46e98dd7000a375428190751a6e18a422d845f26ee150a314c0051baa4e5c9b68dc705be41d469b93ab124e11460048dd8887b4e5c9b68dc705be4eac21e8dd909f6114221ec00500123752002c43d272e4db46e382df20ea34dc9d581b126f2001423084ed1bb21ca4309862b1b92022417980e900c636fc335862901061fbc6cb8dd28c574db46e390751a6e4e5c9bc8dd9087a001417c862b0cd636fc76e80871b8206ec0a9466b837a054a317c6cb1fe118ae9b68dc7010213b483a8d3708c24e5c16f93ab0c53016485f449985c21dac1dd830b0d7a1a4c2a084b7092911ee01e846322a511ae23d84c90a890fee2309386863b4e446e1412989da11748a140059ba2371c0028dc507f637649bc93a8800b0b7c02f902509d24dd46ec850b0a22374c6eb808307c20c7481a8021036206f46df90751a6e4afc3de87bf203e1d0c094800487f70b7c17d850b1ba614446eb831d010640942748ecb1a6e00ec9c490af05db06dc6e1412986c2058202bc5ed0c2100269ca8dcb1b9a04a41358dc704ee043469b8dc501a609d46e186cd0a0a121402b870705be4eac01081b119360bb430986bb0cae17b41fd8dbf02ce41048518009222d0fee0b0857d24150bb60ff82df275600840d8825320721ce4851816727220da46df405780ae054a13dd1a11b8109d608881298d9a14146fb411787ca11aa060c68105b102f61098dc080ef06dc8d3405789f2374423791748043326c01780771ba2015c6e0812b025a008427484fb09f213cc6ec8dd71ba6169c9b884b4804300846ec80bd02a5008613a80bd1bae008402b8dc105da372c8708dd500ee374408b8dc70c3209ec0948dbf018205540da8dc320ea1262176c0771ba2045c6e38619017a375c13a827b025236fc0608021004e05540da8dc320ea3c5469b93791ba909d608b8dc700ee374413a82f91bb2186417582f11b9637247ef92591baa1e6c3df91ad1d06374c7d78dce84eb09d402b8dc1017a375c2d38dd30b2a045c6e380771ba21864862865b05e2372208bc2f500ae370409681170c56376208bc11704da34dc03b866b1ba1045e05e8dd704f604a46df8021004e06c46ea8f150a06370c07481b5021a34dc0b380bd1bae015c6e080771ba204a46df80c1022e40ac3aa808308be374c6e785a71f5d09ee0108027036203ac81280e90a0637520adc66122c502f69b780bd1b86056c6e580771ba20bb46ec8619025236fc0608dcd07f603d413d43fb837a055205ec15b1b9601dc6e882ed1bb2186417581b10c520fec05e83610f3d18a602b8dc10302056c6e5810f036237341e381f087f701dc6e882ed1bb218640948dbf037a03040aa42ed82b6372c0948dbf037a015c6e080c1022e06c4176901b07f61cbc31483611b860f3408783b9030207c21fdc0571b8200bc0168081010637241fd8dd28c53056c6e582ed203604a46df81bd0182045c815816725e609ee13d8d3682b7056c9d446258cda37d2228c61902a9056e9d581291b7e06f403b8dd100ae3704060802f005a055430c8dd902b602040418dc91ba60bcc1fdc50b0cda0abc0c484b482b704a46df80c1037a373402b8dc10256045c815872f02ce0d846e1870707920fec1c441559e724ba4225405782aa015c6ec81291b7e01fc03b8dd10182008401381b105da406c0ad80e92716043c0898d371b8637540b384ed2059056e02b8dd9025236fc0dc807f00ee374402d80c109d2142c282875b1ba637543df845082ab015c6ec81291b7e06e403f80771ba2016c0608dcb275605543ad87bf02b6142c2828dd31baa11461f0831d0885056e6e593ab025236fc0dc80c100fe016c0aa875b0fb6015c6ec87171bae04a46df80571bb206e40178c9b0e2617042ca85971ba6225425a415580ae) (ReplayFast.packedGroup 6 0xf3c387492785e619b4487487390e63e1231dc63b163920ce17f86990d8518ee32a8add160e25c4566863b16361494419463b8c962c3c32a8add0c762c542ee89270c01326e20386e58ada1b943004c179f4a008a5e1c16d10dd2bce29286c1178617424b8c97116392b9619181ef07b125c632a89710e461bec5728add0b1a2bcc64d8927182d326e5838f491636149423285d902d215ca60bc753161d2b967a48b1b160e2b9458e8c17142e2c3260bcae5160e3d2458d8af18a4229862da85d0942f1a447f449e188e61fb24a2c6fd1ce5249e203858d15e5241e392891e8b3b05bc2ce48958d1a247a41dc54f1e1e1672390c6fd0e4120ce2ec81e112e11cde34583171d311b460a0819e8bc3088c8ae433380fa0164076924c84531414368413383fe017415c804100fa1e4c2f087470e6e1cac8178229066604cc1a947ef8b921acc33047eba4fa12a407487e98b8e05fa3f3c6b11dc219e4340883a8f8f049c1a646ab8d5627846ee47bda6be36e23dccee91d12059c6c847af8506097e17a825e8f4f0dec2aa47a38e0a1c3a3cfc16f21d91e5e2ee8eb080af19f402b436b86d619ca3cac5c50f13157c874477982a21bcc97041e99cfa07a209bc13717da101460b475b890a15023acc4ed1dbd1d560da81e68e5f05a49614729827204f450b46db8d6e1c62367c06724351b2e0c58191039616aa355c08d13c23a0415c8e8e8d43023415a88148d3f251434f813b028225ba34fc9b302722bc2335c1cd05ea0ee2316c4ff095918ae27a91808c530fec27692308b7f01440d641f780b20b7c81f40d7819a035c0fb4545851642c2274c38522b11266343891e892f41dc12281b088df0dec7ff446b8cee0b5c28591f288d319fc920445180620a9c15682f30c3511262fd8150888f36847b484631ec510f61cd85a4878f1a0414f82d681971a9c065436b850a0e3a1b4c23926290d9e34682d8863b090c88842ed85da04ec09e89fe85db28e409c8af4852b2abc5528521152109ee04585092331099e52e8139163d098e7508e5d02ca36ba12bc1bf263109560e5821284a717cc2f6865684a301f416e82b52025093e34986c083631a2c30841798e4a471a0acc691257505561fc821b2319054e340829f0ced05462518d74817f090c1ae402183b20c0c77d8efd0cb63bba007c0331f3e381a005c67f0d1a008a004c1c924f1001e07e8cb8800b014c9274003a6de373400182df04fa372a001c005001605446e8800302a6461a001c00b20ea055400281150012374c6e181511ba2001c6df8d370042371c00187390ece40e423791470c26003c3f5400989ee13d405f40039b8600846e380071b7e41d469b816702aa001408a8159001605446e880eb00de00240018dcf1f66184c8b487968043098c0038dbf20ea34dc0b381551b96056400280eb01a606c4851873920fe05e40108dc882f3056400581511ba2189c3ce41558016001408981551ba90566005836102b2371c0aa80071b7e001483a8d371baa461c0898dc30fd2372a0acc361018e001c6df800501d641d469b93731b8a05548c38dc302ce0564851415582a237440a9c4ef2741054627d84f9017f054c6ec400b80164dba010c2012605002e0038dbf000a03ac06990751a6e00840d881791b8a07fc12787390e7e41fc81c878104a20d846e6800b02aa372c9818dc9017e0eec1e48dc3036a2984820819500fe09ea05fd0751a6e06c40bc8dc503fe001407580d3049e1ce481c825106c2002c83f81551b964c0c6e48253000e36fc05f9163244e06e46e0400b800e36fc0bc8dc503fe093c39c903904a2373400280eb20ea34dc02c816702a2370c3ef83c90015093e0bc8dc503fe41d469b803b000e36fc00280eb01aa326c037807302ce116c6e68dc3230e043c05e83fb1b96373c6e8843d07ca1d442bd86131fa2481c893825682f309dc6e6400b810201fc0058dc91b821b6c12840bf800e36fc00280eb20ea34dc040807f017e37246e086db204d05560038dbf000a03ac83a8d37021e370c0da90271b9a0d841e38155010201fc9be4155800e36fc002810f1b8606d407590751a6e01649304009a0ea34dc01e800501d641d469b8021036202f403791870639001e00290751a6e00840d88007021e370c004939106d23732009c5cf0b7d00260038179273e00243da8005000e043c6e181131baa03ac83a8d3708c213b46a992bf089237646e986130d9e37241718755036e4e9a004c00702f21ce40028007021e370c0898dd520ea34dc2c185811ba2375c27681b702aa099c6e64007a73e372c12a8dc705be001c39c87b520720024127845104a6004c223424f800e1ce43da80091b9609546e382df20ea001481c80211baa04542768443002609441b090ee8013001c39c8dcb04aa371c16f90751a6e11846ea84510b0200246eb4007804206c40b08dcb04aa371c1b093a705be41d469b800509f205540db8dc3230e4e0c1fd8367000e1de43cd4155800a03ac83a8d3700b205542288dd508c2093a12ac02103620dac0b0424fa17e00041fd400989f21ed400280eb20ea34dc02c844908961184006918705da1f7a002c009000a374412a8005273d08162838750801308146e480051ba2019c0d8917d272e4db46e382df275641d469b8059049e00146e885071ba6020c3ad87af0012)))) (q (q (ReplayFast.packedGroup 6 0x2132032c58f00c3018413e8064849b09cc1af40659016033c03083cd04990186030848524a6164a030ca41019e3534430806106fa21d471c891700ca42f432189210bba38f42c588e51d62234c91e8e77105538f648b864312420fe44554e398c9a2902032ca411a9a033c030837d10ea44ac430406180ca0184141864d0c86086c48b915d124135363268643122e2484067838100ca018446282829a871a1448f492d8e3e0f6245fc5b50d221982459d1c106b922a66a78d711a8636a46d690e51b61227603380632421223e8a780228c2b40e439c92b281bf13b422140dd8b2a12b2067c8bf0b1622748d688bf0c2a46cc40580df01ba033c472813d10c20de413b9111077118562c78920819f22fc2c780cf111e202c0f088a8819f22fc2c788e501ba033c0fc80651c72037406781f900ce390c45f858f01ba033c0fc86151a9a22fc44e827d0c9a194c13b8e3d122e24b475888b29a9b22fc00b888f01ba033c033806103e2163c2c588a9240e077440588e502763534721864d090a11fc48b8e471c8210042078628a40f22fc2c7882aa3e709dc88851c18dee15da45fc017117e46ce383889ca35b005c3208643117d35469398f9a9167234c1b3c0ab06cd02e605c8070913b354444e880a915f15dc37b835a913b190432586510e36195437d80df019e01940308017116622bc2ee88c505060cac3008fa50b1a2272462c21b22b9227644e88c51141225e34391c6911f225c44751998be61ac431851958e1619c244bc655112d399e0f78e66a3131a0487c86f10dea1c3c8c3c713110546062ac8fa0a2eb1be41ce930aa2d3300c8db8a88a2a719c433b82f3261545361788dcca08f411c36050438dfa410c756514b9b3e16228a1c4bb0fc9083e16880c1041d37ee6fd819b0332391a6fdc003032e37ea70ec0871c3940462789010a2631c241ec512f8a0e4c4a893c08f000537f61598dfca22f19841dc4123a6c600340914def80fa020c6f74fed80fe3fb22d1c5a30a12491a82ec5cf20b9444e7cf8576a203102426345678ace1594019453189e21afc29850f7821e0f3419550e182a6142c441501b8bda406a867cba3145607745ff50c5997249fc28b50c38d0217ec14e8672a17f0a7c846433382ca0cca83ac50b255941b62b3812e91270224449506380fe440282ec4eb01fa01dc897505383920e64945505181a203942a450478972197276ec22321011df61b9825e8e4f17e425586788cd70bb44a4814112e501d67ff835b068201d4130c1cd02c101d603a835f047219aa03ac35f04721c9c93180751ed209840e183cd05d6483c1dc40758e4e01d4931877d232633be06980e303e51df670b8e5d0e4e01d4931834f1eae1df40cd8ed3259204ac1ad477d856a03c472e803f1d42046404887490ec20514131848b19dd19ae03a80510cd602b2393ce5d1d423c1403a9263069e0d7c1ad86f70e4e385c028866b047202b2393c1b502c6046401f819d01de05143be87610e9202441589051077919ae03a81031e0a39740808daf02d200e40828f6901d6498c1a787271d423a7c769811b032e06cc0a2877d0ec60eec39f90f70cd63d023afc0711dba1ce2393c10302023c1472e8d251b5d145e01c80f502d201ba05bc27906bd01d61af827906b60d041af819524c639741a78daf00b200e43af8ea104c604640a2875d0ec61cfc03780750a2e02dc07680171ed2385c8ca8261010a3d5c7a0872714c51d7e7ff887d06b60d047ff8e5d208e3ffc93191c100c63974769811b00fe00e402c835b06820d7c1058195069e05143ae875f01da03dc70b8f6900a209848ca80331e823d5c393c3db0e4d1d7e72e834f00720654769811b0ebe0512828c11901e200fc68f81450ec21d2404882b5260a3d5a823c169208b05840e08f04a083020416e9060a07f044c2a45035853e4aea816c3791ffd409e37b855b0aba298c1ae502581561a34618501b847a06c2809c50b23e13f361fc8fcc9fe30dfc71f4fdf8c9631427d9c525049d064620388aa825b06440c78e1b025a00bc07284590b113ebe0e5818e9e930f9479ccdcb08b13cd66ae905120c53bf62468efb8d623b82777c6b10cad3b7e2ed83f903613b763b387f29d97142c2564e8f82ba04ba741c16f0da13a0602a860f226139ce116823b006539960b78139033d37de6fb932f027604e457b4df79372252c0a0897484cf099c4ec4df5880614742b985d9033a131a2dcc3310b7137769458ff30315375620389089ba737546e94dd9a5ee15da6ebc9c7131a07744a44d9d98ea367452e4a23927628540f08a229bab40342d54dd38abe21bc37c81c92515374647589038b023a7c4814dcf8d4621526e6c6f10dee4eb26e5c5cb2311306e292851f18351f9e2f987e6982f44a460b472f83661cba6e4c3f52749371e27892c68d4b19ec352449389e6124a587c46d161d371625c939a8453044c1144dc38e4a12626e0c4ed276136fe34691c68cd70dcc3354d9783821daa6bbc0ed2601354e18f92e29a6f00dc9884cb9832e4af265ac67b256d064e0e38192963b041c99f43d388ba0f4a58dc55f24f90c4e3438312962b1c0492245f7868a17da211c09d08450fbe1f283ef0aed2c3e28090d2960f39943ee4add82063cba233c4671de9052e081814a959b0ad4986497180a60f9c2688434879f) (ReplayFast.packedGroup 6 0xfe400b91c7075a0d6c1af86f5067e0d046b785bf00663fac0d6928f09a6372c93b443f87522cc419a92d122d1103e5b392d1060b2dac53680250c822da215ec035062203820b9c54f25261e7c4bb417181c21c6c37d803502e22fb45f382bd15a63e94541822322ba05ca15ec0350e3636fc541918b172d05c60708035060a05c4188840f17e62fe45cc8ad5150a088c7b88f2b0d222fdc33f82bc881f103c6028a8d15862b7a207c54f081e10fc5388ac3158110fe8c5854f14be478c4a8440f973a2a2456c8a411ee20cc4246869122d2169421f43118e361bec7d24171881e05c45fc8b9923162a120b8c71b0b3e05c4546846f166e214c2058c0c82e305c43cf81710a9e0c4419a89df142a3dc452091b71f361a442468a290b4b0a1433f8674862305c4876816d215905c623786fb0e36153c25b8b230622219c7b883031482471c34884f70cfe2c3459a85b5051623b434b838d02e23ff22cfcc05173a462c54443058e361bec5b38b6d16b6167c55b8fa514da190411183048b3f103c8c58a6c881f08e489b440d9e1e4aaa205c67f238d0ffe38f8fa486233e945344305a2ba2da2070c0e117dd0af67cb8603050a176c33940e197f600d40708b6f180e303c8e7821b057a2ce410d931515c2153c8f189a0857b0cd47cd90ed236e0a140b78a8f145a0a3e34680ab05ad05c615e840f20cd03865fd8035180e2dbc33f80e1181617cc3588673050a0e3c373881702e103865b780e10a9e22ac8ae83f90ade086c98a8ae1044620fc547923d25460d9c0898d9282e30cb4198835d15c1038633f80e116723e6c1429327181503862a785dd16720cd4849406185e2085c6a69304806b0184328803480cf3f143ff8cb480c32f845f780350c7e301c20488ab181500d6030803517ae2f543208666806b00d4033817117c603842d2417180ce01840b88ef717da124480e869302e719045f4417180ce00d40308beb152e22ac3208c0880cf00d4030830517ce300c5f984910a9e301445888ad0e363e8c7d4817102e616d4586869100ce1974147828d17fa179c3f085b720523e4420580f120650c165b58b671dee2d8a030cbe1006a01845f18b6311462fac5f6889f17ce12441828b971ede40741458691150619842da859f02de288400b871f114a19842e685cb0a820c4494781ef013e0f641408114860b12444768f6f203a0ffc206828f051a1a5418285230fce3e8a291c17102e640ca182c523060a1b1a2d2c8ed17ed018601a80610b4a10244768c0e8b4b300c6028bf30922153c7d1816d02de28945fe859994f640a40e8808d034d01865b58ef716cd00d601a859900c22f542d28bd70ccf153c5ed40618b3200d42d286670f5224845cb8be717d205b41c3915d043601841c849218f5216645f6871b1cfa462c54147e78dd20e423d4c0350b3216943d4840913f645b43d4c0350b3205b45f98c051ffa09bc2da8f5512422c32333c0350b3216943d48b608b4b1bec98b85f30b4a072c6b786f88b332fbc01a865717f605b42c2c6b10be63ff42da8f5502fe12348ca4061865a0cc41ac8ad2806b166437785850e36353401a93170d623bec6e780610d024b147e740358b3216142a6803517b62f5201ac5990b0a1c6c6a680350dde199c2bc8b0c8f532d9c3d48b628b0b166437986570d62355477d87e70e1618c42c2817e9aab1bcc9238fb50b46039c072863104ba445a6a6d2470b4635525efc1cd22912f6e5ec8bdb22ba086c89b8ad123c626424fdc8ab17e916662cc848d0b261bec38d864113f62f5c5ea854f0e1e199458685b50b3529067b890890b3527ee00b90c9095a0fd438d86fb011629045f68e7d15061c3c3328b0d0b6a2f7c5cb83a9251e27ec1c1832317ca0f6429081d10bad2f7e8c58bec94832f7c5208bf297bf2f7c8b690c9095a0fd438d86fb180a39f4544918b173a3a541d489fa97bf2d9c3d4c79716d116663d48dcf1c721c6c73e803517be2a045ed8599172a2f648ae821b04460e1c1af8ad08b332f647b8915d0d22086c111867921ca2b4201acdcf0e3639f46a68dcf0cb242f48b68b6317da2a0c8c58b9717d2457410d8223070e2b4c1ac83a9065a0cfc595825f0e060e4401a859923a543961c286f506b142f65b38be7151230148c58b9d1d2a2b642a791e313313a561d4838316620cd474a4eb18d662c3274ac39106be05bc11f8f1d144939f637d814e9c7b22ac5b44e398f52195c6e7c5f30d6219e2333c6670e1d35365f98be314832fd407088aa924312e494d47a985e21ea4386868126151ea61788921054e085c10a86b10f521bec32b492192421e8e37d87a2924324843768eef0ce12486142870f0e2619c437a90a915c210fc5b7409d813a138a48bc42f0aed241637b906e91cb23941cd92e091cb19fc25187170ce91e0e87489050de6128c0a887830b5d1fc65f787f1180d234e38e8dce9143005c2b392cf006522762e2892290eb258c111899890c31be4426c0171cf920fe99b8bee90571ac4958480b802e3a523ffc5f925a50566142815882ff1ac438c414f8d021c3a067c71b02fe4522033c7190d220e3c373865e80cb17cc358883f0ce5018e93d81ae80c317cc340928d0cf1005e0678061070e01840a785b5002e22741ad401780ca018403380630b1a053c2da85890a9a005c3ff88a123c6)) (q (ReplayFast.packedGroup 6 0x9bc42d848d02da15347388bfa87271c7444b437f806a08c43f8921e8603194409b419f8e3a1a8c14f80670e3104de01a813717da0c045f78be514422e5c0ee899303ea067c56981391be638fc1bf8b2a86032f945f6803517de1bec38d8c17087e2f520cfc33d03b20e342748a82826f04dc5cd8301142a260c0ed813b252617542a6854f0b6a2e64775819e860304dc5d18301006a2e6c37d871b182e10fc5ca41378a9604dc1c983008b3f068c04685d50ae615bc8df85b507f215341d784df165a128c24d849f27190e4e01a81f50726167c4b1814110460ebc4bb459f83b204ec0cf81a302da02342cf8a79237e401c9498ad50b6a15342d6459f83b22b5c4118b2f06fe4b7a1c9c9ef14f224ea09bc54b060200d41c98c0514562ffc867899f027604dc09d833d0e361bec6cd85d5252605b42da854d073e2c3437c8dbf108504de09b857287270c0401a859f072617744cb865d12a117760ec838d1ff22a1a2cfc54b060200d45118393071a277a2a5c301006a152c2cf8adf14f2267a2cfc99f0bba498a2a5c3010df600d438d8c170a961a542cf86a504621a5a352cad115023c4c1d78b288b3f1a5418086fb006a1c6c60b854b0b3e2b4453c89908b3f00d43cb86a50d5e29e42cf46af9dee18ea352c82b075e2ccc4cd919f15b51a5e204843f04de2fc234ac30123fe00d22f3c5f921fd167e77b899c8a971bec01a871b182e30145fe8bd90a4242744cc43c3881226421c9c33d09d10c065d28c0707260c0401a8c11180228b40ee92650786152c570883f0da246fc0b6858590de2fea2a5c1dd067a0e34547868d1de60a7c14291ed181d0f0e35f83c287272e941808c1117c228b41e08c0086032e9460380350a96002c29c8c110602300218ed12b04360d9c357915e860300d41188bfb0a9e0e4c570830100461c0419e831d1c0a4a8c8f490248a9700d41188c0718222f843f88c0117f6148445587e12202302c248808d181e283c2c2440f909a220a1e0c1dd14f50e4e2b683f90d2a2a3c789837b875e2ce2180c33d238e0c045478303071a0d740e8821b1eb606ba180c0ab063a49c44269186806b00d4070c6510b25033e380914e806b167c01a837b019e4b441d583a90e36157c2e291df10aa21bc35d862325b5033e1bd84b70b3e1c6c37d80e1019e103c45d88b717462ffc8678a2b1f4a2a342ec83c10baa0c0417e84ef1c8a06ec6208392881f0dec2cf871b0df600d42078b9d1f4a29c43208b9f004a1e545d0440f8b3e1c6c01a840f006a167c1bd80cf0bce1a9434b89df03ba49942ea85130b6a2c348a28641151622ac1fc854b23be1aea352c71b081e2a1a34bcbfd144a2a2432ec3031a7d179e1bd83110b3d177653c838515bd033e01a859f06f61c6c37d855f0b8a1e548ef8855019e451435d86230c3a452a1bdc0350b8a0dec2cf80350bba157c58686fb1ba517762af83ad07522c3484592cb1d1605843328edb0b110dee2cf80350bba179c5f681370cba267c53c85730ada2b7c2b5837b0436155232ec5c50e3621542af9149039207342d993b30b11179e01a85c50b3e2c3434885e717aa3fa45f245e781c217742f38b95111a2e6c2048f9110e229ec2b685730fc203ec0db86e90ad613d4978838e8bcf00d407085dd2316179c54080350abe03842cf85e7161a1a4438d86fb0b561c3c2468681203a2f722f3c4090ada15343748eeb072117762cf80350b8a2f646028b0d0d223fa45fe459f81c200d4603859f0bce17142ee83ff0cb9177637790e90b5619842ee8c0e8bcf2e942e28c010bce1976547855f0f2a16ac607848d05163dba2f3cbef0bce2ce4437816d07221ba42b683f90cb91a568af9017247919761da865d0ccf3fe4516465d802e02ac8af923d2546412c0d645e7978643b22eec691091a40722cfcc11006a2f843f88c010fc20c1624692ca81c303843288b6e81c32dbc5b3803516da03842cf8b61060a2adc2d28a6d04463cac3038b6b07f2152c46387ef20ad16963468e8a860b167c5b0871b238e36fc33f83048b3f2d9421fc87121123fa2070cb6d16de2d8c01a8b5b01c2167c21f8ab68b3f29e44be443f8e3636fc536840f90ae3dc2070cb6716de2d8c5b084090c8238f201ac0350ca20382205c6f5067e3f3c65a42bd8d0a102c7ed403597de00d40708b6f057a301c342871d238e2b8476e8a8e857b2dbc070803502e20af45fd440b802e3acc35186850e3a1bb418d8719196a1a9437081cf05e242d21aac31b06ce21e4104924b002e1c747d2831b1a8221e437686850d461a9414c86e120fa1c6215ec54f04de0fe40b98ae106623834516417381564a8c0d6848d1f7d05c6342871d238d038601a80e102e205cc5b183a916560cd41888a83236e4b445f5417382e2038401a817316da0c4454683a9166e0cd496891b7181905ce15e803501c205c42078173087e102c56a8a85132a0cc409e822306a911be33f9324881700d40708171057a103c0b9843f25a20ea4205895110ea473c4ce440b8a9e102c19a91e514be46dc31d440ba3c62ac20b9c03501c205c415e840f087e1c6c0b98a8508de102c5fb446f8bbe0a2c32f86930c822fd20b9c383075211bc0b98a03066a167c33f838f06b60d7c14286f5043619cc8ae86b1144d167e19a879f13be46dc514446f87061c6c1d484e104de) (q (ReplayFast.packedGroup 6 0x24d67858934846f090411b4a1d85a60b643ce92e4892f28740f08a4a817f221c24b81b10dea02fa4a1c94318ae2e245df43f19b960fc2545c6f715150b3e34282ce8a6303fc298483f81da2b32009c4ef00251d6607a8758846f20fc8e18236963b0bac87b4b1b80fe37ba56fc3972299156e2ad8e0688d711ac339425181e209420fbc0f703ed293e2018a4e8fd7157c3f5462988c218a2350c2fb0d41001e0db8006802706dc0094a198d024d6224bc813092d27de1478f532545250e50c894303c2291a49ac93513ed2b6e28f8f9c907f470c41f4ad98d1a028c6d14ad38dea2b4c42142af85b20b5c18782ae95ab101c20289a29443039451049598e0225647024ad388aa18c2447c88f0fed2b462a484de958308fc1af4ab78dee381c5454ab1a38629a420c88ae952f1fdc1af4a8d867a1c04702823f22212a2e21588428d2b0ecc1d886948493172c44f417387f205ca11bc8b30aee092411b4a89835a47d44904a878de61bd40e6812e950b165c8624a83830e073c2d74a81944617148a44a71a0a60d6a536c427082a210a341c6830dfa42da534c35f047e297a531ca230abe422c5dd4a5f90860d6a357c181035a0e7c0d4809f07a247d4357454b963a0b6211bc2370a9527be37f89ee8b8f155c2d585b10a7e171c94548eb8b8a23aa2b3c5670b5529062af906e945746c47fa8546938b286c0ec81dd138928a60ee91ca944f14f429a80e8944b155c2c44a238abe1fa210bc2170ce9288688d92fd100128560f781a88a7f1bfc2ac86f88a6f14dc29f80e8941f0ed40744a0385360b4a1b8c6f706e2162246cc13903b238fa447c18320d917d62b085f48b0b0e04931443f814a10d21cac5f31ab50cd68e188d8855b46d41564233811e068a067cdb91fa1018638e86a30cf6018201ac2330ca2033c1d28034859f0ca47fb4035859e2a3c5b78c07019e08cc38e80350dfe350c8a78be1181e10fc1458335072a05b48f3858480cf1a8c37f85570cc24c1403340cf819e268224cc4990dfe223a167c2330e3a126401a40cf819e47345d240cf819e00d411982cf0e3a12642ab8a0f14062c245704a0f94e22c245604a039ff62a1a167cb9d1ff62ff2067c233006a28b438e86ff019e225c38780230d0a0b3c2ab857725ee27ee928891080c301840334233806a1634119443f87522ce2119c23313f62dbc21f83a9167243b40b6816f0b0927ee1d2843e93df155c2fa4233846628b221fc0350b1a08cc21f8ba493bf17146e849bf861e0c6407449778dfe1be45d8857509b9090e2e580e88467090c1d28977046525f64be899d933a12ec25c8e10933b3dec25f8e1492fb385c7c584bd1ef9157616e8f32846700d412182330dfe1c7c387867f238615742bb84db099e06b40d792cb03de07b493d8d6f0df23fbc44f86658b961b6a2aec6ff0e3e1c3c2ac855d00c6136c436406380c606b2119c243006a1bfc38f870f04661a3c38f86ff0e1e155c2bb92fb12224944965866510a908ce12180350dfe1c7c3878681059e00d491c8233035a06bc97b927a846708cc12180350dfe029421a83a925e908ce12180350dfe1c7c387868104660b3e96588550a16329a119c03504861c7c16781ad035e06fc93d8d6f0466221a167c03504861bfc38f870f059e40ea121c0350b1a30445d28243134230044df8a8e84872e9412183af133a25f418e8b38933b090c570833d2151266e97a8434826f1c6c5869145026e4522121c24312ef163401a4243a0e6090c2da8ba51802403c4d04243848600d4603897d0aae10ac70387ff12ed25f65d28c1113422f848598c00848700d42ab897d071200d437f857725ea266c01a857704860ee406982f505d6074c141499b841a01541258033086a457c055899b23ea4e4c0d6499b930616224cac0d12371260e43e92ec92fb00d412188d9205a0ee406980e70aee1bfc82c81f910fa06bc2c4805307de1b3c7e849778dfe15dc37c83f912a3176c300493ba3fa06ba121c1c9212108ce8e186ff1f4a090c1199179002d04de07286ba806b00d41d2813686034cd444f4137826e19441808bee86ff0414059430186022e9409b865106fd005e00b91129127005c4494921802e38722b3c0170acd23be00b904291b3005c81348c9802e39ca3f5c0170fd50c9e00b832683d3005c0f44497802e125a13dc01704f517d600b85f48197005c06548c7802e3f8245dc0172099001600b8004916f005c8b748b1802e4b32007c017001d161e00b8586915b005c83b48a5802e3ab2451c0171d71227e00b928e911b005c4774883802e4a4243ac0171635219e00b922c90b7005c9274857802e49ba421c017242d20fe00b920c902f005c8d247ff802e48023fbc01714c51fbe00b90688fcf005c7ae47a9802e1fda357c01711b11a9600b919a8d2f005c8be4695802e2322333c0171a8d0c8600b83208c7b005c79845dd802e3c522cfc0171d2503a600b80e88067005c019454b802e3e7a1bfc37f026e00d46008ae10bba152c516883f03ba49946cd851302da208c2cf45dd806a1fc42b9826f107e08c45fd454b802e1a141d893350e3a305c11886f10dda3c6c1d980e90a7a028480284e307ce12d421b8cb50736238a1bfc37f026e1c743808035182e10fe3338c0086ff04dc1bf8c0707262a3c6008be10fe228b431e89e51412) (ReplayFast.packedGroup 6 0x15b24caca6908a317e422884a0889b11340b08995035d02be05782d29087210c4cf8c4494bf210c52cd15d231a31f2515c67f1aea2e54338499f8806101c6124843880a101c60c44a59f2a267a1c1c55b07064be42528ca69023076c0ec8bc68e4f27240ee898e889b07045bb40cf8af6033a1fbc45f1e01081e19e884308a2081a10bc45923f2451c0738216870700bc4da438181c60344195422f938a262a03cc3a900f10526380917080f3204481d8079045e08fc12080670e02052401988430ac61be43218fee82930e0440883ad0e3e40ec120821b00ce1954017844d0ac205842c481490b6a0c8c1fb83d8822b1acc5d74079870220441d2903b045e08e411f8fcf00f2081c1ad407987020d6c81d8727047208fc05a838100ce20443298241074a195411780791f9e086c1d6871f0dee0d04421838302c2113444f8a2b0b120c8c08a85b507ef074432185d507ee27568ae8c6a840f1bd4250884280f301e41388207113d1c9e11c8381074a20441178fcf047e0eb40338a69005e17e4226856102c2162438b8726936b12ac97c479f96b22974631879f172526a65178c1f0f3e2dc24acc1bd1da924b637b88b9839e3782393c4a10e4e494478e44a1894235d2454d15d13a112a62548ec690bb295c4e98c49252a3172270c409189d113e5118bad10e9111e52e8c4f18c64a544ec43f78baa31ba1c1c6f50d661984284867886ef11cc2c44149913e113c2e5858880cf0e04033407585a20b6434093ac80cf02dc1bb806707021ff2033c38106b6217437b844709c2019c1c08a690b260e0c0f681ef16ee0fdc0a4807487ef1c8c37a86f7113e43246e583f690bb0cf41a084e100ce0e044578a5f17760524488887d144a072c96582128b0b30dc2018c20849b10142038c1480eb09242c4406780ea194445480670b0a277a033c0750c960e0403a858d1152019c2d2824d15820d7c4ac8a8d045e09cc1968b9b0706081c0e88cef0d7600d433085b510ba175445c8b8490bb2174496838e90bb175442e492d851626d44ea48b9970223c45ba485d92aa2a5454d929513c509361c080751152019c1d583ad049a0e0c10389cd0c7a137c8a3885c9153190403ac37700e9225e042808b019a036c568447b8cfe14e4426407580ea164a0bcc45508f501d6033838110222a2c436406786ee019c0bc889720760e042bf85830b1a1504380864b0c8209cc11c8431228e0e0c7968fd908b236e4829803500ea22a44d288b9232d225e0bc858d00ce1504325843110bb0e045d146c98d1e3a2a23dcb671ab60d0454b444784e640ea0bcc59300ce0e0442e81790cad081e7ec892c82f30d7c11f881104ca0d6c421834104c22f52033c651064a019a0a4cac10d9d019e1d485930ad21c941c083d9038607cc0668fd921a633bc31e83bb0e022ddc0338ac1128a225c8a7817906be498c1ad8ca7006a464c53886cf0c7e4c3c10386c9088e2db423d834f00ea2e645cf8ba708c205240dc8ece88f701d42308e9c888f2c6c2238db300ea35c44d48da0888f352c6b18d6b1a7235646b98d6080cf164c2ab870100ce08445d0406787021c941d28a710b260f640e18cef10de2ddc2ab8fd921a618f435e83bb0c920a0c01a823900ce16a4439857f1152111c23d8f3e888f2db403a8447232e0b7c45c8a58915322a403a4bd9807a18a25bbd29902c116a62d4802f096529462c98ab706b9187e30f8dda8cdf134416a866f16ed146e52a8c5b252a31120b3ca5102ce35fc0b1851a8beb3a6c2fa8032829304640a487dc82cf05940b38bd88a37146c6ab4bd99c82117c721416782d2059c712845f1c4d2f5e017843697ab2b4c22a871714492eee8e18a8a9763143c330499f98222f842908c00932f350c21a4991933e2644290899694bf2b0404583e714bd26a60dc9010934b26a44e3851f13492eb625280e897332e646c84ba788c22e7c0b28e9c974318fc12f447b9e763d0423d8d9094a3359c5288ba089c3361c2704ba390e600d25d0ce631ad126a628e852513512e7e72c8e5326f239825cdc431086e0f9c33f861b0bf219dc1798b9a973b1a047434b9ba4c60a9a5cccf3d08c23d025cac2f3054d0e0e1c1872307b1296607b830b214e01ba4eac9d514b2312c94a8c5e9713140481f4b6d807200dc0014a5188c6117c755487390e629449248dae951710645454b6b83fe04cc9a24b698dea0fda5b3c6f506b52d8e1458a9896c314746154a51a46e11746d445478222151a4e6cfd91cf526d6320864b139a26d451b8c3b16b62faa4e6c035139a101c52888bf9c5a22fc8044a51915631b24e6cc67139a29445adc52517152cde45685f18ffe356a028d35d1bd210a43448f4b1862014400b85f1015a035408384b51fcd0ba61b3828f05d24eb259ad2cb10de127c0c1803296672e9c2048bac950308c45404b31830a4b62597d35d085217c4123801682e705cc1374b2d8112021416b4b2b8d0e0224042936505a92ca617d8e9891673b0c190932101d1204e7a588b3085e205a193c3270dc10916214911a817f204c12280bf222a2c8e7a5842f1085280e018831b11921a1c5014a8b95160d6a53bc1db14ed17ae2f58d5a959b076424b49399c7638fa394c9390e522612335c3dd0c510bb633582ed136d292e38e925684871734121446582d2119219ac3350aed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c040c1864b0ca21c6c8b8435fa28a1aea1adc0cd00f5060e816835906ee086c120818313aa0a0452f89ce83070ddc11f8241016e02fc457885d122211340c18b6286b302fc3fe80bf016e0d6c1af833f068208fc1ac91c30b8a22821fac51b077d0d661ad835f047e2d9a05bc0bf24c602da0a4c8430fe102de05b80bf0ff902de05f80790e0202dc38e933500c205242e2855f14e216bc76d91a907ea162458a8bde829302dc32980b702920382140c6530069052605f8fff016e1c0403086510c92162c14040b786b21c6c32580b702910d6605b83590836275410d8376883719341ac859286ef02fc1af43598b1602dc4ef80bf06b20cec6ad85db06ee106c01a88dd1856308c6138fb318510dde120855486b3277c05b80bf06b20a06140841a86b322142ab824106b22c8c2bb40b7816e02fc7ff40b7817e267c88280b70caa01e41bb91c90abe0d6c1af834113690dde2238840816f01e405f91050cae1c6c05b85c5229229c41ad892d228e16ba05bc0bf016e01e44cf80bf220a063c0fa8431006a1504380835b06be1bdc37a8f2d260a21cc8a385830cf2388c34889a50d820dda4cfc99f0b1a2fc24cfc5ed133e4d6c5f644e189c230aa4eac9d514b245749b349d598f231ec63b89a92161106e6128c79171a295462d89a902de106a4e7cc79171a2d444298aa693532da463c49498de617e4498c4350aed237e33b86710d6a464a442c92b105e222c42588d7110a23ea1bbc1f51bae0ddc4a448a994a6310c62c9295139d21ae76d8a629023284c40b8811078921762ab858b1bb121065e68ba9176a45b45de46ab8ac63fca28dc51b03c22754637451b9152274a223c9a9088d0a061408034894f2a1c097858122910e3e715922086ef37ec75d42ad91562a5a140cb1b11ba35ec2ef8c7c82cf2f4c5e68ba7179d02fe1c78277017e059c6ef8adf06b9059e05f8167070a08ce329859282cf02fc329827706ba0d0484288eb017e09dc1c7835d06824214888828104fa0e1403c925102ce244419a4167a0324cd43248653006a0ddc15681f50c92194c01a823311be02d40b3801f10810dde80c803510d608cc156c98f1392252c51489aa8467204c53f8a1f17522eec355823281b344cc1f485fc817f09dc8888379070a01e406c835d0dee0d0405f84a71306164c1bb85c50b9a0ab410981a8894f036405f827706ba1bdc1c29111094e01e41c2851b131e205e4e48ff91295146e06c8079070a02fc2c9864d0a362fe4409cbdd077d02fe13b835d0dee0e1405f92a50cad036613b9111071e0de41c2807901b20d741a08a6d1306102c37b85930c9a0ddc2da8b1b1026175443881e117a5204e6358c731dee30f2156c6f721de49ec8b286571ed60dda06cc27722220e1403c835d0dee036415684a797ea164a205c98112ba25ec42989d6855b111c42e91650815036613b911113be01e40fa838f0e020de413b835d0dee4444156838504fa16a406c881317e1036606c80db105e203c44d884b125624c435d802088172ccc5d1438f88160e4c1c2827d04ee102c1bc835d071e2e6c14c91d50182027c34086f5014a205c25380e900f22fdc13b835d071e0e141a08a6d17b5068e50981a317ba2e52509ca131e1a282a5d0ca1f16be2ef45dd9002871f09dc205835d04fa2e6c220838500f20cb4142838f1741264e2af8bf48817264c13b8379070a44441ae86f70682102c5ff87e914da05845ed86570b8a0dda5ffc27722220d7420586f713260e145ff8bf50cad264e13b911113252e8e5488a990f2e2a9a4d4d18b17460efa4c9c9930e022fac1c2807904ee0d7437b834114da2f6c32b89a917fb1734109905897b70e148b24b67a3862d9a536c23714da195a599d18b17f9264e1c2870117d62ffc32b8c03088e01e41bc83850e022fac5ff827706ba0d0432b8c030dee264c4d4d08506ed264e2da885d13262f6c5d088ab22ba26a44388b331aa22a92601c27706ba1bdc9524bff84ee19349ad83851026164a5fecbcd17f32f3c5d487971769063e0e4818e97472e8c4ae4a898d624ca40adcefb0be61ac413586311f6a44bc2e2815b0b590c3e1878a89035d2fde2e686f70cae260c1bb44a7894e1acc3384bf58b8a240c1bb4991934a26421fdc03b07f52fb63808b231c6112ae5f68e0883d300cc25581e897e7043414149b5936a1fda5f1c1e117c52fc62c58656966b472459a4bed8de64a224cac07920e626525ecc3dd17b1060e0c188eb14db470c19a841514da1fdc1ae49df8b16277a030c71d0d46234c0304beb8e3a1a8c030c0610e312fa63808be78e3a453a5f1c1d913c52f760f081d91499107e20f833497b72c9c4bd8ffb16952f564088bbb03c229325ddc98f1022287a5d7cc0f17c212445fd4bad96f63c3459f4ba797a2009453f4ba383b227a25d0ca13130247345af4b9fa28e45443384b9b8d024d5a355c6ab02ca34f2393c72712952e560ee89c89327250c1df8bcc8787264c1e18998970b275c47689d096ef013c03d4b7590fa16044004b69971a0a2c55344e59b261392510ced1098628846534b1b96362dc25b1cb6300c50fde6be83f71dfd2d9e1a08063040e3c745b1c0b101a2084a58dcb3b1522214c6144ad1a5064a0254bc8ed18f92a366268b6316f52a2e37b8b689197084c465499f8482015a2b5c5730ad6) (ReplayFast.packedGroup 6 0x22064f4813912b921ae0b78b0090870d1c9434841954a25740ed89e8906f238c2bb44a5894a31d45b08c10815f46d405745858b0a00ca409c8ed0c0e22ac31d82231551204636b84e28a2b0a7428a480b8ac63a3a401c089010a0b523fec0a506f117d638e86a30bea1c640e78a268fef013c21b422d845a08ec00b479fa11e34da05fc67f017e3eac3cf40bf830a02fa28ad08b0a2914ee29d90048a6702ac29981ae8c0723cc30145c98b924a5a3d3c7a700f51fc63f889591ce91fc60dc81bb1d451b6e2e486da84931c7c12487188a6707bc0f6868d01560c5c7438879053203a424e92a323ba14cc446861b10b11e9e08690048f3f128c8374783a2664bdc00246cf87a206a235cc78703510eb61d683ab0b0d1ad633f829f078e02a405184a1010a1fbc51a869502ce127433a45f1843617c2167c6a3059e0c02274c4a302a61bcc27446afa2664b7233cc71d0beb19ec8de45f1a00211022dfc9a71362100c4cc43c395aa0f0a228c5ff08a1113e015844e8b0b00a4501446f8be611ba2b5c6ff22510b3e39282ce894317e4250453f8a7e25da291c07f0a45159e01091548aab03f47db451b8776271228acf77114113a64728782894f06e47f6446b8b961982234ca1905de006c00f911b08d21bd46db90f888d3054c87084ac88af23dc31d4451880a00d2226c725229d09361268584888f4d7c8f4442390b6159a20fc5cb137d102e89681ae87eb475c8608691255d0e4e9ad80570bda10bc20e85f0870b10bc20e8b3686f3006c03143778bea00cc37b84550b110da61d0924a86bb1bf491543598e3e247a1a0c7ef0d5e00ca19fc2a510cd0cf608582d8866b19f4577430f853e11aa177ca1900a60f1a156c48d0d22213a122c1bd160d090695d884f054e039c8f8423f853a11aa11cc3b7141d081e4e08491135507c68a391f90ce9068e5d48bd109222ef20bcc20d1c5105c62df8f1c82cf1ad435980e882bf4b2c2e2886a82bb1a1c459415ba36a492a09bc48d0a2902fe25192e10b5e1bcc388846880a309140284079987a10246114021804247cc93140218042190405f8079239204da03cc021017e0cec380807906f224040ad907314d1056e05f83790676008412e83750326057c1b48079026e022404580cd105e212c445889b101e23ec6e781f103b205bc8e8892a826f008419d870106f209741ba890102ba202a05fc021017e04dc98e85c5239200840bc8b75144904de010931d017e04dc3fe802100f2162c01a863f089a2ac419a885d15822d8c48840bf80424c740b385c52392157c01080792236248c5ba83e70b12115c0b880bf15022adc3858ca702b601920b8c16710de09dc829835c82cf008431f816702e1060e64d803482e34c740104167804201e40b3823906ba221c0c191c3066a260c031809f014a068c36786b902e1060e01081670c72060c2c580350f3e081c417880f16b62432103c23906ba155c55b8f950d8e1b0417d86910346081c11bc0530aed081e56f8802834708e41ae802104d62b4a0c1c23906ba00840188837156d059e13b8079026e162c01a844d23860cd44438a5113f504de31c8020817f223c1ae40b780a60aba018c6811511008603c870102ce0e14010907314d200c419e90ff09d202fa018c167070a008403c80b720e629a40188369132a1e9c19d86510c961c0432a8035076a0fa46dc826504f20dd42c08b0d0d761414439403182ce0e140108079016e41cc534801f005e00c4328864b0e02195438d8035166a471c89481370b9a15fc1dc80d31f7a01ec0c188ca804300848ff81668043059c1c28fff02ce0e143fe807903ea163432a864b006a194411b821b047e09cc13c8207203204dc2da85c50b9a16042bf83b91c46034c7de887307f210dc1f381a305f20084454856b136d00860fa8607128636940104207846e08fc0b383850ffa1c6c32a8651016e01e4380867f08a21e540c785390fee081c2b184a70df108de89b81668347261c804898c8043291c63389c300422a7a0c1c4db10e505c61218a2482cf05c40b3827724c505c68888167816e060c156902d02ce090403c821b05dd059e1208079046e02dc0c1817103460d74196833f0816059c59a8a8114463f043858593084607e20b3c167077e07845a58c6f18e643d440c4237816e060c03c9073055a0904177821b046e0d72177c3f505dd090605b818300f241cc120864d14a10ab603c823915b202ac1878366846f19fc38086f70dea0d041039153014e128c03141a3816e060c20f823702e2195a0c1c0b703461c746df81831ffe068c5f483770c92194c4e78359006a101c156437783462df405b435996f62cfc5468f9a8347060c3fe81a285df0bbc5e641a38346164c4c981a300f2111a0d1cbf1016e09041ac418386ee0e4c05b87010a36060c3ca855f10de07246ee418380f20ddc05b868d04720de42aa81a30306205c509813b175915565f8851b86ee02dc11c835883472e8440881a308370bec440437784ee02dc3808f2106ee146c05b8079088e1e5420d8166888f111c50f8b5f17762ef40c190028a370ddc03c80b70b1600d45be844d8836287c4c78bc716b62f4a20dc813102d0dde05b8359a6ba45920c1ca1f131e04ec5da40bf8bf2008a05bc0b7017e060c19e91591b0e29a438085e70045060e05f87fd06b2)) (q (ReplayFast.packedGroup 6 0x19b446d84cf15be187431c853f1c09010602781011c02042c79b81131e8213b402f80eb01aa034c67e84bb07c209e478b80411aba0ae43a290a10f820b7424a8f330cb21aec56f863923b20fa42ba4113820e04347008d911562044c7b341e5822e3cf2089c1111dd213ec7a28a8d01d6144c0898f37020e38040868d911562393439f87810e761d1c39c8059033a1dcc69d81e703ca20fc78b82b105fa3ccc49385d100ee3cfa558c10d02222432555c57f1e852aa62c187b895430e6c7994a9f812a024c15a819523423cca27dc1111dd213ec546c1b714af06d47a1893d8b023a2227dc93d1e7a13ec0898f3705c204346c881071c0200dc03e811101d6243484f49fd886a274e25b89af91fe393249ec1131e6e0b840868d91020e380401b807d02223ba4075857f0b063d0c3dc84fd036e427a492cd911e822e6423187511e7524367748d91117b05a472648a5935e077449e48a19e9e2c32410c6fb0e36305a28dc65515ad14563208c38892f06b41428afa885b06148c440bf817e008a210c68105b244fc05285148837125c6eb422f8a3608ba1e3ce1f163d0a2e8af864908420c44597828b1576164a145c90d0c9a2562116c28b179e08b452b8ff918dd0aee0ee83c508363b62152c5711142379a116c22d05162f3c54f8c7f23162aaa116c2a518ee08b415d8ab918f90aee15d80ab05162a345c78bcf053e400484642bb85760f1c63e42bb98de2a7c63f8c270a4208b41fc8a8d10422e3a116ca9f18fe31bc5468b8f045a309c15d8521085a31f4410c4c70fc20234248910f18b910b611683c78576309c54f8c7f18de2a345c78925085a054c1e38a02885b12343f0422d80422c6411689d3189108b61168c7d054a31dc187c5df13ed08b65468b8f124a08b435a42bb854a31dc6138821080a27f2152cc6f153e31fc2168c270a420c3c5468b8f054a008c15d828518fa22941188c5c914b12448d58edf0cc510b65468b8f054a008c1458bcf00422c641d7831d16a50c3e5468b8f054a10b215dc28b05760ef45e742bb951a2e3c15280230d162ca2152ca9f18fe0a2c6378a8d171e2f3c4688aab06060a9495d8691057622f461342bb854a4aec38990d8854b0a145468b8f054a0a2c5e78a9f18fe234455583030bda1bf44928aa1184e02fc7b882bb0d22086c30d830f11492a8654f8c7f151a2e3c4688aab05162f3c7c98c6e953f2a345c7871d093231240108b1913a729e44e94a978dea0e5c65a4a8d951a295c0108b1906620d4c09c89d2951b0a2c5e7802116322a1e20683be913b1c2c04f933b0d59113617d88bc881b074420641e9852e0b520c4c18903d10a2e145871f0e420a2c2268c49113a1a041ac489d950e31dc63e8a8d18fe227462e828b0e3e22546138491218e27f62c58c0a913b0a2c63b8a8d0e3e225463f8c7d0ab222742468c270bbe0a2c6378663050a27f4814821b011a476a546cdc305170ea45a9828b00422c6452b8df313a50a2e1458a87989211360108b1907522d4c8cf89d285172aac0108b1907522d4c54686ff0516113463f802116322a1c61383a916a619f42f6912b0436015c32683f907ea302a145caab00422c645438c2718de0ea45a98c7d00462e3c145891d02da3c4c63b8649035231fc0e88a7a950f2aac54383a916a61d4c546cf1318ed2a261be915a950f008458c4a818b1e019a538c4c90a8129b632280348e97183c21845e98b4e4b4a143c19b007e046c03f805f09f60b843ab9095207a1d1c0bb80930b2a12dc256421d8e9613d404180ef1a761d5c0f2821d050e17a415d462b87be12f43158aa1012529a6565896f03c22c122bac575086d298e34d849491af25f446b4a5f83de03a23a9c6fd0e3e1d4a216c23d00450c3e216805722190bbe4c68c1082a31a2c2f688d1053e015c187815105dd29660fa8e3e86b704e40ed9002848f00641ad4235848e08d4019485796da01c23e3c85702c1082e10587c694a32db40374a3580be020c279906094370b7c933451b9436146c0ed8bc0892f125c0ed8acd178902de02a80b68557008c1554a19810a022c2714a139b5a36c42cb8d70941f0824010824a93ef23b48e783f9043627da501d0f90dea054a4fdc42500ad2756378839e939f2bec8dd48ef8aae107421788ee938b1bf427485ed053e39ac25087ef21f228d47d086f8936b088c4da49b784463db24dac021156926c64ae828b1301269e25f8fbb0251269606980d10771267e0789040933313ac25c9082932b043408084de87330e641a64993873235ba4c6c64b006913e63b387b509f24d843b7498785320b5a459c1af116606b24bbc01b17ad25668fa8e7a925b034c7b0492b9c8e36140b28e7e91b32e9451689a111b22b82099c2df0265228e11488a2921b0c5c11e8366826704cc9334901a662257247dc02d0036092a47bcf3d09f23d0a479c1d30aed086614d821891cb4d544ec435f86be2c32465cdfb1d7637ec6f88e36916706fc6fc48af91920b42454c2852161202e1a3880a816702cc4ae48a187f2086c02b40b3935637dc05991271295226e2f1865e911f289c271488d8a9e09bc2e8859b07f2402a032c6b1233245ec0328dcf08aa4b52434c60910d1222e51389f2910f296c0a08c4c910b2a640a089e889cb13942a0484d8afa367a1e3c5f90302213446480a5078d) (q (ReplayFast.packedGroup 6 0x34406980d502263d042e78ee90c7a38040848d9104a21e7c3f2400d82263d042e78ee9021e3cdc06880d301aa18f470081091b2213bc12883e1001a450c9b58748801b044c7a084bb04a2034c15882b9056a3c5c799890f0cb2125441f87c480033d0c0008f3d001a380404b8ee9021207ec2ba8f3e83f704246c8803703f6044c7a084ef04a2363c149c10f1e6e04246c8807d00be044c7a084ef04a203ac06a80d1019a33f425b84bf0c3a403479d8f3307ce47c416e84af0cb20a4c3d0906b21361cf484a91eb07f606ec74480551d7e04943e34293856a0b7402f829322ce07f478b88b1107e267c0dd81bd1d7e0494744409783f601f402f81131e8213bc12880eb01aa06dc04b800720c242543e484cf20d614ac6c884b7097612fc0858f3f1e763cdc02784830a7d025e0fd81131e8213bc12885551b22042c79b82dd1e6616f43e687cb20be1d1c04b92bf1e7d025e0898f4101d6034c336861d1aba3c5c104890f0c4a0ac41cd87d9012d187625b84bf20ea0f9c79d45bd84a2044c7a080eb19fa14ac25b84bb0ea23cfa2aac1b702263d04277825101d6035426787cd0fae14ac25b84bb097e3cfc79d908723e1133e03481d104a21cf44868d7683f7017c0898f4109de09440758f4503f63cdc0878ee9099e3cfc1f084bb0a5641743e687cb0c3a1f0c53144cf9e8a07ec79b810b021e3ba402f825102263d042aa85bd1a5a133c3e445bd83f63cdc0878ee9036e044c7a084ef04a203ac06a8699134e3cec30e87cd0fae14ac2de84b70b2a47c230ec25120be4dfa2aacd911dd201f40898f4104a2001c39c88bd1aed07ee03e805f02263d04277825101d6035467e82e10d7e14c42aa87cd0f961f24774873d0e8e1f7c831810907f606f475f8d910aea3a2401b8f3f024a2a7c25b84bf1e764c4c10688b0801b000479e8f43001a3cfc0808d9102263d047a182510c3a07ec79d461d89de00f475741fb9e7e0f840818ee9036e041479b805f02263d04277825101d6187479981fb208118760298f3f0202044c7a0861d07f60b1c30fc60f141d0fee6c883fb1e2d18761f081131e8213bc1289230801b040c77481b7020a3cdc02f81131e8213bc12880eb001a1ce43a1873d0f6a1f44820861f0a5614c479983db096e41d47a2400d82063ba40db81051e6e017c0898f4109de09440758cfd0c3a14ac29884b71e8a1d4479982dd2082003482f861e8ea347a483a400d820a3cdc02f80eb01aa00341ee90951e7641ac029847f0a7d187e12881131e8213bc221461d82063ba402f81131e8213bc12887cd0f92417c30e8c85000d18760828f3701aa33f417082dd1e8a3ccc336861d23d212ba30ec1011b22044c3a88f408003044c7a08f4309de000430e8f3f07da1dcc7008101020a364479b82e105ba187c7a28f330f9a41d439e875189a21d423b9cf430002187479f81131e8213bc3e987490e9e1cf43e8861f1e6e043c08587731b211f4e7a180010c3a3cfc1f687d31b22042c0848f371dd20b8416e8f451e66274c83a47d38c3a3cfc0898f4109de249479b810f0fa52496128861f0f9a20fe39e8d368fa7187479f80c502263d04277825101d61dcc39c87430fa61f449c247d983323afa3b9c06904a21f6230ec1131e8213bc128861d0f9a1f2c39e87470ee63cdc082810f021638046c887d9955235da3b9c25102263d0417087731c0212ec69b8d91021226bc7744773820236447a281131e82045c3a8c0bd1e75187612881131e8203ac29584bb0972380479d81051e6e0b8430e400182263d047a184ef04a213ec7008101020a040c6c88f37000214c430f8f451e7e045c4cc8f3a8003364477481131e8209440758aa90001187e12881131e8203ac29584b70c3d000602c87cd0f921cf4003800100e1187e7da825102263d0467e85311e8a40342a844fb82263d047a184ef04a203ac03e85831d12016c0de84fa8c3b045c7a245759b2200dc0898f4109de094499c44fb8fbe49ac3e485950a5612dc25d8fb51e7d094627d845b02263d0406a8251022e188c2bf8925228e3d0c08581010212267479b8e011dd20bf43a284cf8fa6004a128c4fb08b6044c7a080eb01aa33f47a285751e86187479d875107ca184c30f85831d12016c0de84cf04a23cdc082810f1c023ba43dc85cf1c9a067481887f28d3b034406980cd0d39094606880d3019a094470080530d3b1fbc3ff911684a3044c7a08f450d7e0b847a181bd00b613c4075807d23d61f6434e865915be094479944cf82263d0427880eb021604040848f371c023ba4170807d20ca133a30ec5751e86044c7a084f101d6118c6c8810b0202042479b8e011dd21afc25f82fd0b9e38822bac57f09f7116c0898f4101d62e6479e810b0202042402f84ed08ba3cdc7008ee91e7601f426787450e8e01047a282e1212a001c52b404189f6042c79b81011c02013c0898f4102123ba4267874520fe15d43a787d109da03ac2e781b70a5e1af4020457582263d0406a84b709763cfc29fc3e720ea12bc21a8f330cb2183c8b38f16899f013c17e84bb1e7e0f9c2678e4c85fb357413c8f168083044c7a084ed00be010417e8f3e89f71c5c7a144cf93fa1dcc3078f1685fb013c0808e0100fa0424774810b1e6e09e478b82b905fa1d1469d8e4c85fb0f9c08980eb19fa1f7c16e8f3320ea) (ReplayFast.packedGroup 6 0x150439184ff035a305c75e8212821707cc82880a78ca221b2026c00d1e820254774804d0216029c08f8fc91b21047e0068f410216136404a8ee91c9a33f40b28e891a8a365a085c00d1e8233f4085810f9cda1502085c00d090a3d02026c0951dd200040f9804d1b22025477481c12469013600688091e81003600680951dd200040e181f2801b013479e84ed00be003404a8ee9000206947268ebf021636440b28e89038207e408f810f1e760f7401c8628823f06ec089c5811e85043e1dd8d9101f233f46a280530002440c26d8f1723720b341648f3725e23cca085c36300190136006804d08ee47f2026ce4d009a3642062c00103a500360628e890002003479d81d30985031606280951aca3ba2062c00d1e7600040e9800d1e760a0c30780551b22031470080951dd2000423f8e4d02ca3a240e0810b096e12ec1fd8434821700dc9c3873b0e8e03cc8798092818b144c00081d31b222e64726804d82ca13ea006ce0101e6000425f800d08b611742318f3d1b2209e403d827f1e2e007c79b82b91aba1fb43a68f450f5a0b84184400d9c0212fc02183f90a260134085800d018a022c79f84df07be10440108851027a3932062cd91097e03cc04a8ee9018a02f439d87430e8e1f443f2852d05621af458e400d809a364470087b30019042e0268d911e6e380441f84bf0e921f143e687e51aba371c15882b51e2e3d147998209124e0bcc1548f3f0cb24e6a026ce010216007c0268f17097e122c13f8f371aba1d243a7905f0fa2371c7a287ed1b823cf2085c0012245031627884ef1e8a220c7a14095812a0a4c7444095917a364404a8f410002074c79d8583091609e413f8f3d23fa3c5c79b8e0105720f4a04ac095010e22f46c88001091209e48fe827f1e2e39347008f3700fa03bc0ce902f0e8a160c2c087911e7a3d0c47b8f4500be06dc36a4095917a364400080950036448a04ac48b0b023d0c726800103a63cec0238ebf032e33f48c791fd1e2e3804077862b1e7e09fc79b902f0e8a07340b08583109a3cf447b8dc900be418c1708f4480830f748668442801b1d0c69b4001801a02547008101121a025470081011b2201640828f3700823d0c0068ee9036e044c7a085cf018a13bc000825101d6034485287390e7e1d0c3c087d1132607ac6968ebf05fe418a04ace4d02263d040208f43001a3ba42e784ef04a203ac01f819d09d63cec04a81210125025606281131e82035425b84bb23e23cfa006c0411e86000406a80d101a618f40878e011e6e39340068777012a0ac415a81e51e663afc0dd8215054e066c08d8f18812b00343a480d101a6035431e8e010212364401b80c502263d0407587992286025479d8f3f096e47c2006ce4d01a2034c06a863d1c0204246c880411e86094482f873d1aee059474485831e7a003495f81fa818b010400086f70b2a16b4062819520a60002062c04104a2042c70084cf1dd204246c880c5001a3cf42aa85831d1215d408f855d1d7d15d641f87768abb043c79b81091b2209440f2923312291556020800d1e7a3d0c0de84fb8b063a22062c4cf1dd204240858e0100823d0c2aa80c509f615d479e81fb83f63cfa2aac1131e8209440208f4309de042c70084cf1dd204246c885bb107e1f5a267c1131e8201047a184ef000203442e781b7099e3a242dd87d7209214fe3f98e4c89d712fc0908d4882170004068810b099f049c1b781608217044c7a080411e86040c77485cf020203ac74487b90eaa1dfc39e810a87f70f9c79f41e580021bd437b80d319fa0ac415a83fa808301040f242fd8afe3cf2020c0411e76040417e8e0083cb010479d81131e8236442bf8bd91e7901060898f41008213c427681e51e890fee8ba8f328217364412890a4808300040898f4101a215fc2c08f3d1d12133c0208d911b063f4c1fd4041899e3cf412880eb021604242408f371dd206d409182e10081133e261810905263ba2261d2331b210fee89d91771d7d0a4e0b18e4c819f13ac79f400180020fec7008293019e0bf479d4483a0be370217ec1131e8212fc0858f3704a21c5c7a28dc70f961d1c17e42878a563ee46e040cf85260424774810b1e6e0fec700807d02263d040678f3d09da017c00080eb01aa120c25b84bb1e7e0f9c98485e90b2a3afc0d98e4d19720a1c81e8f450eae18742ae4483852612040858f3707f638040898f41019e3cf412884831e2e35743a787d11b8e01060208f4489070a4c000825119fa12042bc86f90c1600d2149c3fb1c02033c79e80011b220a4c24181131e8213b42da825101d634dc3a187d10baa14aa241c3fb1b223804128883f096e00041fd8e0102263d0425d8f3f097e3cec1f385e91d7e130c2d180cd01aa034c0678f3d05263ba43528f3709da017c67e85810df23a2433481b91b023d12149cd9102260a4c7a043fb82263d0400080cf1e7a04046c881031dd20a4e2c087591d11033e2bf800181aa33f4000800d1e7a025e23980ce801b034406980d502263d047a185cf1dd218f470081091b2200dc0878f3704a2003479f80970a420a4c7a282e1244a3d0425f8f3b1e6e0ac415c82b51e2e3ccc02a861e812f003479f80d101a603540898f410b9e3ba431e8e01021236440878f3709de025c15882b9056a3c5c7998927121e3d1432c82e10d7e35b42f287ce812f)))) (q (q (ReplayFast.packedGroup 6 0x393401c845b00223cfc00984f5036e020c00680010a2e427c39c82db0f8203a42498505096e3d142a082e10dba3cda03bcd911c9a004479f8a85002501060918ebf010e04a40e380cf00223cfc0098e4d001a000402c803901ea01c439c87b500ee0b6c0748501008104a6726800d1d123ec46c8803901ea1d7a091c01300223cfc72685970e5e033e7d88d90809b06540678f2e80273d0c2bf804d0026048c04a8b9923fa3802091cf43009a031e0008cfd0a064862009c0131e850256726819d0189004e2bf8f3d00223cfc0098e4c809b15fc79e80111e7e393422d80138b024afc1208e888023004404a8aaa8023004c700804d1dd239340ce80c509fe004479d8047001a11dc25b84bf1b22207c0fd4095809a3ba40098e011c9a067406284ff000211b40ba87690e8e0fea009c0c7099a3d040268ee902463d0c04a8f3d02ea1dc43ed801282470bf404ac04d1dd2031c2668f41096e39340088f3b001a048c75f807f023606cc0cb812904ae0254045800105b6073c074412988ba13b41ee805f01fa011c3ef906120661d743d8905f028a104c094822122b9048e12b8095018e13347a080111e761174276804d1dd203f4045800d0002072c07482db0b023a240da812284af031c2668f4100223cec22e84ed009a3ba407e84b71e86173c1434095818e13347a080111e761174276804d1dd203f425b8e4d001a142424d8f43012a06dc2e781e70a5606540cb87c91d7e13e470d8e88818f11dc7a0804d1dd2004479d8e4d018e15fc2c08f3d1d1213b422e8e0f04833f543f940c7809a3ba423b8f4101fa004479d800d1e8606dc2e7809503ce06544038d912542031c39c4095818e1dea026c04d1c02025427f84cd090a434a04acf4100223cec00680c70e724a8404a8d90818f004479d87b50ece370479e857f02ea3d0a04ac04d06c63802026c0111c9a013404a80c5032a066c12b8ebe812b13fc24380a71cf50136046807d1c9a00340008d9101da01340cd8ebf012a141c1f6857f0b0624847a18e8905b604640de902b09fa27847a240959b22004479d8e4d001a3cf440f88570e721ed43b38e0f018e23dc3ee893c809b36440768e4d00223cec023800d018a013440f81fb090a0252026c0c51c9a004479d8047161e15fc25b8f430482024a008c04d0022380207dc0f501f60f6a1fdc3fb0a850f6e6c883d384fe3cda128d34d00e1051e0768eb6818b3d040798e4d007e00340628d91028e3cfc88f9182828f00440a340c5818a051e7a08f3b001a34c46c88251028e3cf2128cd4909061d220a3c0f31c9a00fc00684750afe160c7a18e8902ea04643b487472042352404981471e7612dc2b4804f226909063a4904902eb3934006858307a504866c88f17001a1e3479b404d89a2003423f87830c924d2c026401188fe39340068001002204842bf85831e863a240de87dd1fa61cfc6bb8250802300447a084c908ed004600884331b21004607983db1e7a13b4726803f07ce00346c180710ec640f439c873b0e861ed43a387d1088600442338e890b023d0c23e8ebf0376066c6af91ef012624540ba85690b2a12dc158838b1da2114c2189013048111f61f38f3d07b603cc0068e4d007e01c43a187d109da1ce43da84430022119c744857d10fa33f46cf86090069119e0068d831fa613b404580010eb244ec3b78ee91d7e3d0c13d85e90b3e0bac25b8f4521a23cda219c00116ed0f6e289800103a62e62122d0490fe504862bf845b00023d0c1228b770241091622d850700020f6c7da8595048a150c7a042459c9a003400084ef0b063a2412285270b9e147410a8ee91c02069479743db8a0e12dc26484d11e82380407984ef09f6085603e8e4d001a000408c81bd20561f7416d876912421d1c47f8ee8824336442bf845b1c9a00e40068ebf07b612dc26484d11e82085470080f31d12066c090809287b7451c0008fb51002119c2188f410c6a18cc252421d836a393408c805b033a00fc041800d00021fcc3b490491fa61d1c810877f11fe051c0a284b7097a15a479d804f08fa10cc8fd83db1e86087439844bf890e393400084cd07f638043a4874700fa03bc3b090490a92133c75f84bf0b06130a267ce4d090e00346af856901c112fe72684bf0b02130e3f98e88897f3cf402f8e4d001a00047a188f7036e42543ee82db1d12071c45d447789fe000424285428823145c72643fb9c9a12dc26688ff1c010f4e9608e888613165c0bb42cd896e12ec21980531c010a4e95090ab133106660cc862a84a3074c6c840cf896e1344067852a842b160c5cc42099e8a0b8479b41fb9aee03b46de41e58a2203a2090cf112275042e6c8800d2241025600084b7097a233449688bb1e7d01364c88f4080834afc79e400d809a38040858d91001a3d0404a8ee90002048487381e508b611b423c8f3d11ee010479d41e5812a3ba4000800d1e8204840f981f519fa233461f905082430254774800d1e82042c6c88cfd1c9a05947448d97024211e40f290d3187e39ea0f2c0951dd2042c6c88e4d02ca3a240e0804d001a3d0428184ff1d7a06b40928213074221f2090c0951dd2042c6c88e4d02ca3a240068f41009a000467e8485023f21b408f81250359042e026800d1e820254774800119fa3ec42438fc90036042c436811f8ca225647de854920a2) (ReplayFast.packedGroup 6 0x4c77484711f32029c7d6403f80263ba40008cfd007e0104025804d1f62121c404811e809b012c0098ee9007e070467e8d91009a207c3b5805b09aa351202dccfd0082012c6c8804d103e016c700845b032a1d6c36986dd0db2247c3a5812080b7135c736875a809b393401c80111e7e3cf4006934e8097012c02080131dd206540628e01034a116c5cc87351fad012e7a0804b01f203fc1ed404b80223cfc79e92bf0f7e1d0c7a08e4d001a000490e8d91009612e40e98f3a8097004c774803f00223cfc79e92bf008206540628e010f6e1f0c0d28ebf250a044a020c0131dd200fc0e0800103e500fe02580411c9a3a2408c80111e7e3cf41f084f300be004c774808300b64afc02687690f861d1c24984950b2a196404a8f430b2e3afc0568195034a380401f809301e202643958f37056207f414490551e6502b60098ee9037e116c0c6801b1fad025638b8f3d00223cfc1f084f31d12010402d844b009a1da43e184950bc6124c0258e4d0232017c0418f45103a185c13c8f17008a1cac101809521be3afa04ac05f00223cfc0418e4d02320f84022872b03fa13cc3e184950cb201c61cd924a809b004479f8f3d1d1201041f084f30096393408c805f00263ba4041800d19fa055c3b7913b06c23d0c75f82791e2e011402684950f8a1cb40fe82011e6610f48b182f1073645841e683d100ea0b24387404d8002021c2cf801119fa1964026405b9c9a04640088f3f07c213cc006800119fa1edc3dd87c31fa612543b7913b0cb23d0c75f80870b3e013640e843d0736056a025ce891e7a004479f8e4d001a364401c804b00b64afa025ce4d1b2200e40208e890232004479f8f3d07c213cc02f80131dd2020c006845b173209d47a280c71e8606f43b78f750ed21dc40fe87c30f7e12542258659103a1a6c81580f701da3cdc70082c520a901067268e8900223cfc79e84f3001a01047a0804d1e7612f4700804b1b22207c0238e0f00b71eec3df8fd30e8602e43ee404b80263ba40258fc8809b3a240208f41096e33f423c810e808312dc0088f3f00263ba400084bb0972380479d805315ba46e40a581951d7e010407c8f991b2101060dc8e4d02323cf40098ee900223cfc020876920921dd451a817705b6165c7a181c50c7a14447a282e105ca3cdc1628f32808306e4726800d0fb9004e0068001002606dc0208f41012a03f42e78e0100e23cec02d84b71e5e06540f3877f01be004c0db80411e82173c00680fd012a38040388f3b0002016c25b8f2f032a079c3bf904900a602c402680850b6a07440088f3f1c9a0f94166843512461c840d484c3032604943f78341046a086202dc041012a380402680ad00b2016a056c01300823d042e780fd00223cfc27a81b70106393400680bb20c2425483d906b032a065c75f80df008201c479d8f4101fa004479f801309ea06dc0418e4d001a0f9405692131d1102b60008041012a38040388f3b00a602b41588085024a3a7c019838b073607f41488f328177010404a8e0100e23cec0098f410b9e03f40088f3f09ea06dc00680bb1d12033c06f81171e8a0b841728f371e66030c1f586bd032a14bc3c281e681bf013402080951c023cf406f91fd1731037e0088f3f07c2417c02080df1e81033e02080951c0201c479d8053010a004c7a085cf01fa06dc2da80111e7e393400680010efe1f340f381eb1f8606540cb82ff015a3afc79b82c50596049470d8423240a16aa05dc04100263d042e780fd036e003405d853f20921dfc85c40c385b6010404a8e0100e23cec029800119fa0b9479991a3058a136c1e7832a8177393400980411e82173c07e80111e7e13d405d852f048a1f3205dce4d0232004c0208f410b9e03f40db800d05fe07ac3bf90490edd01c60268041012a38040098f410b9e004479f800d0526016e8fe8d90809b004c0208f410b9e004479f800d00b63cf40268f3b052611d46c8405b88b6016c0268f3a80b7004479f83e1002601047a085cf01fa13d425c852b0f9a417c06f404d88b6010404a8e0100263d042e780fd036e0034000848102161dfc3e6804d03cd010600981b700223cfc726800d00823cec02380bb00b6116c243846d1b223cf407a80710e7a28d202dc0411e76004c0088f3f1c9a016c70084bd11fe1d243a39049018605d479e405b8082016c79e80cf1012207a02dc0bb00223cfc0208f3b07be3934023801309ea06dc041800d000214042c181751d121da47e9805b02321f0c3ab87310ba603d479b8d9102520c542a440cf8176004c0db80111e7e03ec9b58a34818702ec0088f3f002613d40db808300be03ec84a40bb817639340208f3b008e004479f800d01863a240678d910b063cf440f8250819f030c74483d300020b741708f331e8a02243c840c381860b6c0088f3f00823cec1ef8e4d008e004c27a81b70106003408c87f31eea1da43e180cf1b22087470081291e6e01dc0914129809607f40088f3f04e23c5c1008f33058a468c15484b70cb21252091c00105c23d1428287e2819f3f4c39f841080ef1b743668208808339340208e890fe63f4c39f8fb10a2e3642020c0111e7e004c27a81b7010639340068fb11b2200e407a80771d7e071c02085950326427c043800105b603a42828f4505ca2a82020c5831e7a01047d88d9100ee3afc0e3808701ea)) (q (ReplayFast.packedGroup 6 0x22740bb87ea805304b41a3834506861bd4340855700522cb4019858b2472216c1f286710cee0a64160802f123e227443a8063058a08a40d4825503ca0f541b8828284ab3dac6f1905884530d1c1a182551bc6084a017c12d068a0d1c3408029165a00cc91c83e50b1a1bd442d86710b160e4c1a18021005e0ea40fa8297051e1a0411482c124861c1c150cefb054108a6114854a85430a8432b42c1a3fa0cf403d42a18dfe18ba10ac215145d05ee8fe83f6805304b437a80210052162c0bd4029a6b600a20bdc12d068a0d1c37a86810dfe163491c838510b619c40a7871d1ddd05ce1a88122825b0ebc150858b0582356c2fc85ed0bf60e5401086810aae15dc02a81570f2a003c096880b00662cac23d400f8aae15dc055907322be003c0bd876b1bf205cc27142a18b160b046ad85f90bda0e5434085570dfe2cb41508861101648e421a83af0f2a04b48af836702f637e2150cd5b0aae15dc340858d0b16014c15082d885830e546ad85ed0b1a162c34089070cad0a8618d8252852f2fec0c98ae116de30041ad8a2c8527420401242919bee38fa147cbd50e4d0a269659250850f373416a4271847a2cb212bcdf706ad094657b908116f509360118df71045033606880d3019a0ca429b867883d307a444f424b99661c3a122c88114cd07960e281e48483492c16a423fa102073a110c0d3213102e64af80b9140a04f44f5421d824e3a6a10cc4d50a8108564d58ae9183e39945b842099356209c57441999fba03f2021c0430331081e0e1876a8407070c97541fd9b964e020fdc1fb1266253c0ee895483f72f8c53b89dc83e722944c241eb80aa159a061c185018507a606a80db0d6609220f3c2dd040246120e7c0fd130219540f3897f13021c6c0e7413b8d0204ea0f3c6511301073e579819283974a6c42741c78ca20d7a0dfc021071106e63248034833b0ef484082fb04363b941694193931a26820c8ca810049063675982ce81e703cc8c1418982560e620bbc681130d01962f98064805f156401741759bd22cba0b9c68d0cdd059e044833e82b31a0411f41578bda2522096cfaf025905467bb8422805f00bc1c14145a5760a147cb413f8076185450d413b91ba10142ed83f48253231435a412585162712091cb0b0a362c2c2c680111936192c58141219f2e05647b8411f84460c0c1608357033a0e3208cd35f0bcd044e6ce83c517a5043e4dc826f138103f65c3865501f9042e3838e5c81fb2e1c3258b8716ca2e043208b830b1a064400840fb8862446207cc95d14ce04f454c40f78e5227b2076cb1f1fd22c2a063c167081d02665808a451be62d1204ac0c714d501de09c8a4c80bf14345d8402580be25b44ba80250131017e3258974804b25d404a89750c8225bc32a89631af6259402f802512ea1c6c2b5402592ea01dc31d8693004a03b44a64095812a026445f896a81db18ec8e7821b11da177c32f90470d860a144b282fb0f49037e52d8a45092228ba067c20713ad032e0108ae0818b17bc308409d93564bfc4a5403f8e3a00fc0628685094612ac3bc84490cea06240c386a70196289c04e40c5818a4b2a063c9b516a10316342803f238e04fc2d389d51d2d00fe06284a30d0a031c519849b011200fc38786f11d52073c1508a270e2e0c9a063c5a70e1e1c0409f40c58d0a1c3c377839b0b6100fe34280c5007e2a0c38e89451b7e2cac18d80c705b20b4c05182971126289c37040c7807e1a1438e870f128a36fc5958a83018a031c14b82c7111d031e18d86f116561a1416a80a30b3e1b8429a8694807f031434285a7093600fc06380cf0e1d031e378831b039e0e7c34b80a30a7a031a067c31b007e127c0458685119202a616c92e701520a6c019403f818a127c24d85a701161a141a581cf073e1a5c190829701460b64445871d00362514329803e818b03145a68f770b561bbc2b280cf01521612067ca830d0a138c40881e9144d031e34282d505b227cc14d88b0818b13a4010813e818724141cf40bb9bee000a05cc13b02722aca058c23d02a102b63f78550813319444b9405f80be258203bc64112dd017e4b589670132259402f896312ea193c03b409992ea10ec03bc97312d6259c32a89631b4a01dc49a40958caa258a03bc96300be259464d896d0516253489e864512e5017e20187f5149e2014137854d091a16d42d5896880b7015421a8591087101362a78172809702ac24b828e805300a404480190116092c3408676808303dc8b3803b220d00fe4cb8858802330f428a8c3d00420044576401383864c62008c0110c9630da008ca65115630f437d8223152a17fc38d865517ca3e94126400d93e242045064001800211cc01f40018026364401f80111e7e020c726800d0002010479d804b1e8613d402684631e82160c2808e890a9204640de80770dba40ac07b8f36809b012c7a18e4d0026364401c803f001a11140ba404b8afe00fa020ce4d0026364401c803f001a01047a080f90afe3d0c8848174808300fc0008ef5007e12dc27d8001007e0104700850100223cfc08b8f4509ee012c0638f428097004c6c880ed1c9a00e400681bd042a1f7475f876903364cf2020c4d71de9004e020803f00263ba40088e4d001a000423a8f9923fa38044be84df004203144b281950336050475f89a3037e46044794041807e) (q (ReplayFast.packedGroup 6 0x1ac49938d89072a17cc861828505860b14019821d025606fc0fa82c11c4620f40e78f9b126d02de2c5800500a200b437f8be70b1a155c010801d00360d3405b40af8dfe3a94016409b80420462028c02d0d020d64016829f10561a042c580050aae1bfc028856b0f2a1ad42508be7041a1b7c0f8853910ce1c5404d8a2480a300b4028858b169e163441588d10cad0146016882b0b1a162c00285570dfe11a4028819f015e02de12986f8815f1bfc2ab820d005a1bd41a58153116215da04dce1b21f20d2c1d9816080a32dd4475402d8b1a00a600285570dfe00a4016815f046210ac174820d166900b60148b4f0b1600142ab802d037e01448fa8959013612942d480b70aee260c7cc826281371a3405584e3247a106425a4051805201440148005005a06fc5a7858b0aae457c25285a901ae02dc7c581a303c231cc62a8491184501465a7858b22be1502016c0290dfe0ffc1ae80210b1600142ab83a50ffa00b2027c5cd083d00a62ab802900a2013c37f815b0aae08dc2ab83170dbe0b42028c3a50051013e01483a50dfe00142c5802100521c7c44a855702b61cdc016c99b0aed00a62c58005037e07d41478029169e035a014c005037e07d41478029009e021c2c585570dfe1a342ad8f21005a014401986cb221648e410691b512e20b5a028c55b10fa155c37f812b031e477c7e892a8805b00842ad808703ea0a3c2ab86ff0fde1be4028802d11b238fc88582670bfa369409180772645014637f85570df227bc4568656809f162c5a7804f01ad00a614781f5000a06fc010855710de3ad40288e3f0856026c2d480291e06037c09c812e8137014400c886f051e07d400281bf0b16155c21585a901ae3c0c343933507660ec406f83210b0e026c41e405190de0a3c0fa8005037e162c2ab80af00a203643f7834b0ab616a40148f030766037c0b0929d107903660108005037e02bc028886f051e07d475a858b1c7e03648fe812d025e04e41df898e825f21ac55f412d837e252c711812704c1036641e83bf143d02be0fa8085107a20ba028c6ff0aae1be443780050b1604b40578f2100a2195a057c28f03ea06fc2d480d71e061a1c5d780df0c920364057883d1b7205ea096c9ef0c7e162c2f58035000a06fc0fa828f01ae04b428980210aae38fc0978267029a160c292925502d64c8a096c1bf03ea0a3c782923909ae20f42ec8a4c81af15042528f0480e3425c16c4063804a3f740e74029837e07d4067828f1e05003601987ef263500162c580d7000a16340314005800a08ec002800d04ba00a2006c0710d1a003437f89ef1432200c36b853880e3155c00686ff22d6035c498402984ee210a002c58b025a035c00685570dfe45ac002868d0aee10d40298029062e0e841d380748053155c2bb800d01ae0fe46ad85db0b1a18040144005825a00342ab86ff22d6035c2c68b2d000a0b5c1698317029601c421f8576829700346ad86210aae1bfc91c842b0f5209f44214071851e0efc5e38ba523962ea2002cb2d025a00346ad85db0aae1bfc2fb80d70b1a00140a589ef085601c441b8369051e0efc0148fe30c01052e038880a825b003406b858d000a195c343831b05a6155c37f8d5b236a2d242fe40d7801a21a46ad40b7a596033c7c540af8bfa05e400e80ae801b003491c4063969e195a006c3a9001900a606b8034801b2d3c05b8345068e00340428033082a106404683f906760cb4014858d094a131c1048a2e805302dc1a28347001a021401983e50686155c0148a2317fa378a014c00d013e02dc1a28347010a00cc20c838507ca10541a186f50052084c2c68151089e16d412d8657094a18c4348806281af2f346358c2511822742031c6c10ba231d2014c029035100361a28347016e216c014834306761bd400285570b1616340d785c70d96035c096800d2216156c3ff8539224a200a006c6ff016e162c2c68029035e0d141a3885b06861bd42e380050aae1b2c06b812d0e1e1c741a28347016e216c1a186f5005206bc2e3858b0b1a00142ab86cb01ae086c1fc854106860cec25288cb00c60032096c21b00520cec196870b0d1a1a1c54484a5051e17640b940d787f20abc189868d0432035a05bc3f900520d1c1a283430dea00142ab8e69009e01542138053016e0c4c2c68219035e28842e386cb01af12944658a2f00c7293452e80df0fc100a61a28343000a00a491c805500a6492c0e18dff05a1013e2ab842a80530ea46f2804f0752035c343802923ea00142ab86ff00c60d1c1a286f50e321aec6cf837680c70ea40fa91f5068e0d0c0e2863d0b8a018a06bc04f123d00a604480290e6e013c44a80db005238bc2a3858d0056162c21a808b010a0df446b404f8e16013c3ff880307ae00a2027c70b0dfe3f6c0fa870b068600142ab855b07de09540e1814b03f237e40698286805341cc06b4005825a0d1c1a283430dea1a04014802f009e08a42e3911b10f600142bf82d723422002114c04f0d0204b437a8557005210ac7da8671003e2782027c029047600a42ab8237009d05de3398ecb0ced013e014812d068600bc5ce81f50052155c2bb804f004210ac0968343005e16340bb858b052e1bd4734801f0d020a3c11482a10ce108a6969862d24220d949214177825a0d0c014802f12064aa2017c0190d02247c052837910f6) (ReplayFast.packedGroup 6 0xc3c40b403f807e0142031c03f13b2029c4eb864912ba00840128f2b13a100fe05389d70042009401f89d1016e018c4ae89010606047c911894b0046260205bc03f014e054a031c0630042029c4eb803f13a202dc6fb858b11da0fe443640b7807e2744053830f13ad018e010802500c6208c1d7897a807f008401280b7007e0a2c4a580d706ae086c34582bb1391035e14581751bed00fe05389d7007e033c05640b792ba029c4eb86390dd608b2056c87f01bd029e087822d014e26ac06b80ad13a2195c3cb80b6815b029c4d580d713b202b44c080b10c9a257456d8192821f055c05380d713b2008401285ff1356190c53281930276240206bc63f045a02b44c080a71356043c05889d11af6035a087c0a70c9225740108025135627446bd89b71342102405bc58b137102b605680b681af194c4d040ad80420094056803f014e4204480868104363c344bd825d23323ed477d40b78042009405389ab015a27448408901045a1e5c09040ad814e26ac2f6867d021e086c02b83f90c9227641fa80d6814f02dc4a580ad13b2029c0e7803f1382008401283bb13920a3c74189b90b16369c0c94121801e26e205bc3bb016e02ac090821b11660d9a090c0a7039e043e0108292816f029c0e78021004a054405381cf007e008401280b72102086c02b83f9021d02de2f68021004a478487d40ad8c92029c0e78021004a02b41aa8150815b008401281cf066200fc4e0894b02de0e42053c021004a029c4ec864913a202b414f890114c902b605389d9196a1bb479040a7814e02b48c5895d015621e417d8f47035d02b614f918b12b9029e0108025129602b44ec80b7045a029c4e8811f22ba17c44ae40a7815a276405389b9101e17b409290fb12ba086c09040b7816e055e31c89d0816f02b44ec80211296009408f882b12b902b605389b90dfe00840128a4b12ba19245aa89d0814f252c0108025014e27447a6895d0be2379a053c021004a050415240518c92276201fc0510f2a014401f89b9014e2604010802502b6252c041ce0d0dd239ba01fc0a71302014401f89d90462003c0ab895c80a3029c4c0805113a2203c04180ad016e23bc88d40b79662252c4d589c925b205b400789e512b902b64d580831392029c4c0805113a202b405b8b31129628a406bc64d134102b601080250106029c4c0805113a20eec37b832d06860d4c1a8897b1bee086c12692150e421fa444e81f88107029c4c0805113a200841dd85ed015a02dc1a181bf0462020a05bc05113a21bf42a840ad814e260402889d10bda1bf44078559122e3d2c05640a780a2274406b89c922360fe42128429032626ac965851d091a1302028c021004a203c2ff80a7135602040ac89b9081215c46fb817100a2086c05b890082e30eec010802501020ebc0c2842d037e24040b889111e4505660ac85ff004200940078231120208fa0acc0a7135617fc4e483bb051e162c8e58034814f008401280a70ab22c24007895c814f029c3ca89d6814f17fc01080250cb205640ad81cf014e086c025890082b7008401283af00460c744bd415980420eec6fb808300c60ebc0df415787760a3c1c641538042020401241519202420206fc6390459036632489d081af00840128a871372008401283311c1a252a041c1f5051e0a42040c9ab13a2275c0408ef7137102064e889d713560d3c2ef800f12021814202858b134101fe26d81ae80fb008441a87a301ae2264040882d00fe01f40d081d91019020606f80d901be020443b88cf075e2222040c0df01b2037c48581531092037c041808102ae24a47b7891905162354827815082af037c4678889065e2344216891911f220ac412870323a622ac2a6854f07f215dc473415381ae037c44c807d01023c4c470891902a31924497414b827a0042038c071116104b687c834b0766031a06fc71b0df6037c38741198812131206fc02110690366010886281af008406b8863074a233c44440d78df6008438f88350e1d02de2e28a23095226fc21040af997632c435f8cbe814f0d5c028d081130204f45bd404f8ca619443929369229d00ce1d48651006618fc3298649064a1c942c9886d1a86370c89986af0f5d00ce86d86530212074c053402f8332048a016cf090245009e1c7892a801f162c00286ff005a1a04028809b004e0d64007803310fa22cc01780ab058a055c99388eb02ed00ce013802d0d020d64856400f804e00b43408359215a155c2bb800f004e00b4340835920e61bfc0028051013600842c5802f02ae266c6ad812b069a08d414e913e801f009c016868106b241cc37f800500a2026c2ab879506ce10ac055820d006606b4095800f0df1009e91c802d009e0e5405b80050b16163437f8051013602bc01391d50be61ac48618033043a04ac43780d70d023b847da857f0d3a07d40df84d105b220f48c78e231295035e340932705321ac47709199242209949698ad90485013e02889df005a009c8ea80b7000a1bfc5f3809b0b1a1a042c582531ab6013c019812724722e7c38792110b961c4433884ad0852195a027c6ff005a155c06c9238804f0014028802d0dfe2f9c2c680210b16155c91c80d713be03641298d5b069a009c01686810b16356c5cf8127009e484206cc20d0bf6056206bc0b7015e1bfc002802d00a2026c2c686810b16))))) (q (q (q (ReplayFast.packedGroup 6 0xa0c9968262833f4d6c0f4409d902a02746fe8e0a814307bc05081ae83331bf401084470a1612bc80690750cfa1ac42a881f104164aa20afc3a902bd065e18186bd0d8e19342524193832e2ecc5da819903262e5a0ccc6551769065e3288bb4832706ac008418f8dd215ba0bdc0112452048a066c41d018900fe181803e80c301845da86e300422bdc31f8649045a17846224061856223a40bd830101a60ca40c783a50bea033460c80610c7e2fbc37e822d1af631120bdc17b031f0e94626802115ee2dec19891b682f700846278af7074a2dec1288223188a008457b83310bda19f4326836b17de1a44716801080fb01f47f2417980fa07da003c07d000d05de03e903282eb01f4857417380fa47aa00ac07d002905c603e901482b7435457341458a4241c40288691043605120acceed00a1055e38d86fb03f90556328811e82a7192c57c41518c9626f2090c11f0c96316208fc11f010616340908011135a455c022412199360112041c58d0106047c022802102422eac5628a75080e3c9a090c02102422bac54986410bc230ba090c045004222fc0a88123008a04845634151808a22fc4dd4121808a22fc1118a9a8107020c08fc02115fe01142c689568107163408f8083008a2eac203864111562ee2041c58d0bfe0ea40908083074a2dca090c045080e16342ff845b06220e1c60d854108623df208fc04500422b1405bc8bf0245011602280b718c6195417740b7816e0a0208ccffb137902de3238a6d17f502d63248280808b02d402280b7074a2dfa06bc0210752026604c8030816f02d405b8bfb06620d4c2c58c35027a00c2022c0b517f6035c05b804501b3036410d8681177a04640ce8b7e8233193462d882b045a1ad460f8797021d011602280d681b3420489580d8808b02d463080b717f6011462d8119183e3bdc08ec00f1869046663085df13ee29142c58c3513f239dc06ccb7f075e2d12022c07d18c223d415885ff0c7208b485880d916fe21fc1d78b45065e44ac4118819008a0804115811d07c61cca06cc639045a318485882850d261a2c840821b02320a2c06c8c1e823329144fc810f8b1630d206cc2d3089a315201fc3fd007d035e05b80b517f6193462d8a9d04464574067c643045902de05a8021160102d632a898c816702cc15b82b91a1502ce67382b519d1027640a86a1056e3c7a04bc1e10021020e61a8a73185a30d41c38641185e1784549831722ba086c22d8a1d0d1a304c0088723210229ec11181d115260e1c8ad40638a02025a018c09d060a00fc4c7871f016600c44eb806313b20084041809d0dfe21fc11686db074a4b2c1d48447095d02764e4806313b202cc47289ab0062275c041803f131e033c38f902910fe08b41d580290cca027425880230b160aac4d885411ebd018e03180b3807e263c3a98021007e263c04186ff07fe2744012895d00623cac4eb40838042029c4a589b901060092053c0b30062275c01189b1039e008401280a7091a26e448e816d237627042cb80b503a220ea05ac021004a00c44eb80b30046073c4d889c9123a029c246816d237627042cb85d4816700fc4c780a7006202cc14580cf0e421cdc14280b71302061436740b3816602ac053848d1c6a0fe40188b84816702cc4ec89d1056200fc053848d137200c44eb8021004a26ac47280cf081202d405b8a41130102de053848d0042273c01240b58bbe065424682850cb6030c0e7828d0c0a131c1138d8d0d8902ce4e8803f131e0c7c053848d137200c44eb8ef7135602ac1b381551c69029e05382850062275c05989d90c9202da059c0a7050a00c44eb8f6f2162037c4e840a7807e263c05389b90166086c6a980b513a20c5c3d282d1135623940469100816b00fc4c78737014d02ce05380b3007e1cdc4c740b3807e263c05389d1062e00c44eb89b90042009441c89ab06ae21e46fb40a78062275c010802512ba029c05a89b1056e02ca05ac03113ae008405a89010cc6178c06f40b58042009405a823e816f3dbc4e840a792ba00c44eb80a7043602dc4d882be816f086c05ac03100420094059c02304ad029e010802512ba00c44eb803f131e029c01189b10166324c3a989d0816726e44e4803f131e26ac81489d90d0604644e840a792ba00c40108df7017602dc05380b3016a0dfc06a801f095e392c1598e54814f00846fb803f131e035c26980a715de240205bc0210176257405b80d709a6134415f803113ae00846f6890081af00846fb8e4b22ca240205bc0211bee00c405980b501a6035400e801f055212bc72840a780420d5c012408186623b9c028c52100ae0fe43f082ad0d8100c601889d10cfa1bf401f8fdb131d00c601f898f00620e944c04031810225ec018894b007e263c38f805113b2029c0bf80d7016e26aa06bc0a700420094772846e816f16d40108025139214842eb8fdd032e43b2053c22d0042009401f898f101e17848ae895d04362e7400781e91372028c3cb89aa810300fc1d4898e806300fc4c783a9007e263c38f880f00622b940f44031807e263c38f85ff101e02044ae8681123e14cc018822d22ba086c74681e8810325ec0108f130049018e4d5864913a2194c0c9863f1af608b2028c0d9007e263c39282330dfe053c4ae8021004a18fc2f0822c807f008401280a713ae00fc4e880630102) (ReplayFast.packedGroup 6 0x2c7c37e8c7b0192036478980ca81b300e492d40c98dfa1bec8ae8c7a817b1c24386932b049501f6641932b022a325c05e8c910192325425c83df0e1a1374028803b1912323c13b80db190e320c0ff805d0dfa1bec37f870100fa4d4c571407d8df600c409e813100f9032608a8c970e1a014400b80410c861afc64c88db19164d0c64382b3015a0b4c64186fb0dfe1c0407c40bd80a211fc00b405180a24d0c22d803b015a1bfc7e5828280a3116c020803b022a02b437e86fb26a2014468280bd1a4e117c69786570c26347c13b858319e6333c9a390390e72428c0b28cba817b0454028845b017a09dc68f40bd8dfa1bec08a86570c2602f4697803b1a0a0104679934716d61e6c65487bf2682366469940bd8dfa1bfc218811500763414020870d07ca447442c8d35195233cc3098b6a80a3116c020803b0dfa1bfc231846100a233fc6808431223a3a0408b84b71942339468482e10d7e3cd2028c46108c6014413b8d190dfe3a0468d405180820b7c231845b0076045405686fd0df60a0c32b805102ae33b488e81170afe160c64f8cf719ea330c65684f1037a0cca028c61305be118423180ad26a2116c9a387932072407c3a387392146014492f86230b0634ac2bf8cc909e205cc69440518dfa1bfc2188977096e35740288cb702ca42146654051a23a000c2c181651939010601d8115015a1bf437d86ff1a2a323467d935100821ce481c805108b6118c2308d111a263a0408b865719d2345c9774051815a045468a8c8d26a2005c02886fb00610146020873b0e8e02b46878cb102d2059466f8cc50f0e43f40568cd9196232940cd8d4908fe3442020c0ad008201cc01c8cb0808302b405e8d1108b61184689911d196229442c18165198900ee08a803b04d6347a01dc26b04ca02b408a812d26a2014437e86fb0cae116c01d879d0192343c6758d0d03063a1402082dd1a461ce43a0865905ee41fc3d686bb03ce4d240728e4e819302b41328051025a04549a8803b0f3a33ac68782b31a1900ee37e86fb0cae1bec1168ceb015a343c12c845b0dfa1c0406483a900760c0c0788bcc807702b468786bf1a46116c6758e850e721f0401d80d90e2e066469084ef02e906663be8717198e06f469040d9815a343c35f8d230df61bfc38086ef05ba0bfc6868a7f03262b3c1d7871711b6492c2d58d1d0cb203646e2826e81933a143a187d100761bf437d86ff0e022c7c6278c7b0446489406487970a59014609681150c4e01420c1c03b0df61c0435f8b1f05c21bf4912817d844631ea028c64304d601420abc97919e501460288016816702b40598ca5193e0acc651412d84d6323a08ac48503a903c61118ace81b700f46488049190d032e16f9023256500f601e803b19d9031e25b88fe815b02b437d864326d102b637e86fb015a195c139827d04fe33ac647803b0177121423f84731a36347c3358d18815b09fc13e86fd0dfe1c3464786dd0ca6347c00b846308c2346468d8431040a447427140519a3e118468d4017931a005a01ac15b0245005e0658035002e2e94063868b00a206745b7405183720bbc0288a2d018e02ec4688c0f015a01441188a2c815b2ebc05640c7951e02ec00b8ba50372065c17740bb802e06e41778051145a00d41458a8f23162e92028c0bb0662014205dcb6f01760dea028c05106a5005e0338ae1002e28b41d48b39017737cc0184051827200c200bc017074a2dba00bc1b905de005c547803500a2303c04fc54501bd01460338ae1006a06e41778c0107522ce40ac875317c1005e0338ae103720bbc60088c3062e420404f821b181e012c5ce913f17c2129404680a5053a014426383f9002e052204fc1b905de00d431c8737115208b204dc0f105720c1a043cc450caa00d40088c45010e194462140878356311203ac087004201d40c98c4d146e00440ee894703ea3fc2043c0210c7601d459e8947104501d6010863b00ea296c4438829004218ec7ee83af172101d62ff86550305016e14f868100ea0b5c85f83190476016c501808b0259016e14f868100ea0b5c11d90bf0632021c02d4075810a027c052812d00b706040be80c6806f0c843438ea70b0d00761d2801d0c8215fc328875b070e070c37d83a900b60c5c1d5871708d615e431e807504f200da02dc0330ca2192c37d868f1a89007658683c904ea0ea48c88641006619441af850f006e1904019865106be035406d864b0caa0ea48c88a4900f6007400d801f249622bc36440378c96195401a86fb004221cc89992f500b61eba019c0330c8200c4019871f0d620e946c483cd02fe0eac2ee86790b6a0ea40e88021022a07bc04d802103a200dc42a8214806f19e405d802103a2215495c8036822b1ac46c481e880670f24019410990462cea05dcb591be6297204dcb1f02464ae4574407780ee048a01bcc5501fa048c7328a4c80671c7c08a809b0212008401986570a8e122c23f84730b1600dc0f480850116235a01bc02103de040c6fb80bb1a9e396472b8e5d006e19aa084c09b0e3e194432a83a5006a1d6c2c681150862055c4398109048e07a20abc02102ae11641d4935e82232e341118abe8137193432583a90c9217b433e86fd0e3e0084018819f01a60344191810903de040c08884a5074a36ec04d82170346015c43988df052e066496b41a38c1e)) (q (ReplayFast.packedGroup 6 0x3114338822d0a9e176c7604153a3162f320a8cf7f1ef6165c76640b99c7602e4789895280a321c47f48f9109fa0b840284007800e111a0a7c00703d5018e0038062827f001c3de413b800e132a098c007029d04b600386aa8243001c5f5411f800e47a208ec0072411046e0038a4a8233001c1e54117800e179a08ac00707fd043e0038ddc8207001c89440ff800e305a07dc007116d03ce0038dda81e3001c97a40db800e4c2a06cc0072569035e0038e048197001c8b940c9800e1f9a063c007042102ee0038e6c816b001c1f440b1800e3f6a057c0070e1d01f600386f880cf001c36f856680a321c453d8051036e05c2022c747018d00be017864b008a01f40588bb6808b02d425b802f015e005c2c680670a3a01142a080bb0bfe101407d40bb805e163405a80af002e02ec201864b185902ee022802f0b1a02d425b80af070e02ea033c02f0b1a032405a80af00ce005c0918011027a100c2b940c9819200bc2c689ac819302d425b802f015e005c2b48403070e038405dc64b086202d425b80af002e15047be851d0a3e314a05ac0bb008a02d401780af0c964b4400b80c91866317c4788c58819300bc32580af0e46005c08f8af318a102f64398016816b02ec01780af002e304c64d80b48177163401740b58c963072059c41d085e1ffa058c155005d01f6017815500fa046462840af8caa00ba03ec64b005d0116328802f815e01f40228c1f005e316c0588409023902c60588017005e316c45580ce816302c40178c5b18c6011460f840500fa23b409d8c608163086c03e868706360b640468045183e00bc62d8405233a3152057c0af168a00848958b00815f00845809081075e2dfa03ec0211602011460f802f18b62a7411183510dce18142028409021e005a017c02f0d16011460f807d18c217b4326901b0c92005c1fc83f518c501f603e802f0c7208b411e868b0d26029e44d828510620b4a017c02116022a740178b7f0c92318c0228c1f18aa027c0408c60805f0e940178023153a19246318bbd008a307c0a28c54808b01140568c62808b029c022800f153901160228c5b00422b0c580404598aa0114017828b0ea62a7489e8bbc814f00bc0108b01014e29e461a40ad800e3c82041c51f002d01ce2038016805f01cc328802e80e701cc5de8c551ff2291202ccfcd23a500be059802f00e6020c5de402f805e0164522802f015e01666d38044805f01644dd8021024628f409c802e80b301640588fdf023e02c202cc059016a02ec0584083810602b205dc073004202ec7fc8ac4817701cc1978ff91c1a16340c940b580b20ebc0398b251ff22d02058c0b100e6008402c83af168a2c0463180b5065e2a747068029186902c602c8c6300e62ef402280b118b6315429286c705f60c0c54e882b0882231411640b198aa0774058838d15390166522811f00b102d65de865d18a902ce0908c62815f055402c40ad8c962eda04cc0071f4901ce06b80af0b1a19443258655002e026403980ac8133290c6198dd518b101ce039858d015e026432a80170c960e840598c5116b628fa059cc9b1fba2dca057c02113ea048c01281db0caa005c6d2865115fd02b64de89ad1baa24fa04cc139027a28c2039c02100e6026204dc64d002d02166bd80b480fb1924631407382aa05440aa802102a6055402c864b1be62d0a02cc64b147d014607f81df0bb101060868ccc807b00447018122800f001c0ea403b821a141487540078916001c05a86fb0dfe48ba003c0bb017a045403e8051008200ec37d803d000e016404d8ce280b302b49a8803900e61ce402c86fb0dfe1c0435f80af19ba0b7c6fb86b901920212057c6fb013705a40184007817609dc01e80bd022a01f40288041007632bc65d80ad26a2016416f80af195632b47428739000e1c5c65e40859982334c003871719a100f60208115007600f468280bb00fa014437d8277019633ca01ec051002e190c02080bd0d7e02ec08a807d00a2005c01d86fb04ee00f40428d09019633da042c0ad26a201cc39d87470e72438c0428caf19ca02b437d86ff0e1a1c043fd809b032a40bc6508103034a335c08d80b319f20b4c15980f881670bcc46d81e51a06341c0dd830881371bec37f87011bed0216056935100e61ce402c86fb0dfe1c0416f809b01b2327c6568df70206021481c81a519aa02cc67382f311b607946788cf50376469a059c6fb0166416a06cc6fb019704fc059c361079206fa04dc2df00e61d043d6873b0e8e1bec059813f01360d841dd81be81671bec37f8701195a02cc0ca8df68167023404880f30166236c67840bb80fa014405d80168193059401840bb8e121c341258039017502f605e80c9015a44c467080cb0df62f4a064c0bd0df61c0458f80ad022a01f49a88051008200ec06482df01b20eec1be830b16b21eac39e8e8500e600e455e40d98082045401d805100fa02f406486fb22820d8409f80d901962f4a06cc27719b5032e37d803103c231d2064c0ad26a2341466e80c900e61d043a187ad0fa234b468387171a120b8427885311af2075c0ba40c9807232ba05ec1d1015a045403e935100a2005c020803b017a032401e80730e821eb41df830c807b11fc01e40c98dfa1bec38082b1019631ec63880c881971bec3808b1f0dfa05f467240bd84ee02f2064c6fb0e02) (q (ReplayFast.packedGroup 6 0x234401f8649051630ac34980a6805f1a2c38a891e801b1c8438a80cf040a045c017808b0de60fcc006420990361a4c1de8bd2814f0a2c324868b185618e411e80a704590036345800d046a238c3084205819e03420ffc823167d01d603a85be83fb353c0ea8e5881072c7c0418ae882732ba409c8a2e83f3385c7b482b91e5107de09c8f131415058e75081631e0907c67c685971da507ae4538a008307299c440818282270bec18d83170225079e5748ac31521079631b800683bb02a4050416f9402021458f816f159e077457483c1024505be0ee816f15d2021458f81230242077e50b866082df00a455f8a0102de1c7c0ee8ae9001e2bdc098845683bb04540afc12314022b3c0ee815e802f117400b41d98a32005a0eac45f002d074e2308016838b118c00b406d80da005a035c06b002d06f62928016830b165425941358b2a084a017c5ad005d04be2d9802e8253126c0174125894600ba076c5c3005d033e0c2802e8153157c017404381de010a01dc489007501d62ff83c28053219401480750132171496591df10de2d3424f80a8816f093c116407f90fe033a03ac02f016e2bdc2a780751bee15ba03ac029024601fc08a8acf007e0a2c00380ab0d1a01d4046d09d006101d62898ab909cd00a603f808500ea001c091808d00522ba401f802f163e14849a991aa811b0e94567808502462ba40468b1e81870f04500408d878208c4500407581be1a2c5748085163e01fc01f80b715ee08f40918521013600bc43f90b1091a0a1406182d71402023403a409b8ff2026a05bc02900ff02dc03f869115d2021407640b790ca20ac11681250d6a2314003407f905608b481a800702522ba44558d7b00fe4d4a00ac0b7037a00543ca802e802b2c7c0918015002e44f445f8ace802b08b408d858b15ee06f458f812322ba22ac112821f07f210042c58af70a9e2afc2ca8659096e217c8df81c5140204bc2ce81351eaa16dc45a8014838b162c57b867f10be2194446853b0b6e07a45678f9d1066144c29484dd0a4643c205bc643163e048c00b80b7227a2b3a05bc017016e2c7a0decabf007e06f41d48853156906f658f918b159d06ee56783030b1644e400b41b98a422ba2016c02d2666048a0d5c34f1ff2276a03acdf5220201d208dc64d000d02b65848006810b1944056811b0c92001c010863f045a02140d1cae90bc22a42042c649000e18fc042822c83431c1c7804199804206620cfc9431dba07ea0cdc13f08b106660788436831b04fc8fc40f9953203e42b9418786620cbc590418394ce05f64118a6a82eb2ba41118a9082e300440c98ff91475057e1df8ace82af001c0a488ec82a7306453c8ae88153061c34688c9137e02a203ac09b000d00fe01f8bd100ea0e945c840758062008431d833102a6209c52d403f807e0ebc010863b02a6296c5ab80751cee313203acb5718e600a4010863b155a055c19791af000d00fe6398b91004218ec0a98a5b03ba00fc6268e830da22f0c017403f80ea00fc0148aac80eb008431d8b910662001c03a91af155901d600383bb02a600a403a415382be2f44010863b02e2054a0afc17d02be00a4626415f82ea008431d803123ca057c017417d955a008431d8171172205f4640864902e505f60ba8c731852008431d81711722103453d41758e3e05c45c880210c761d4c04c8aad02e73b740034171846200bc01180210c76003c62691e5006105760b681ad035202340e890290b2e4ae20abcaad007f192401f8c8082ab29e40184153950e2e42090c5c5005d045e845802e821f0d0c03e40518a42427402840d98f1200ba068c5af005d02fe24680a18b5600ba047c801005d00de64d80168067100c00b4007806231ac0038ffb1799001e1d28007006e1c7c0198a55020626a40578b8d00422c4c0b8891d02da3be491c4037806e001e1d28c6b00422c4c5c68331000e028405f811514aa023c0aa40a1805e0084589800f11fa3112027c71f026100de0198a550776054c08b8b8d009e31aa019c02100622c4c1d48df316a1001e019800711a606341d2812080670c7c343891b000e19e415e803311220eb408382770181001e63c83bb0cb2246c99a830101a603441d28b8d000e02840a98037206e0572003c0211626295432c8007005e05bc93a80d9154d001e48d830101a24cd401080bf0abe17141d283a90d52043c8dd8007235105567068c44817f02fc5e68021162608c45438b8c817f02fc010855f00622c4c0078c45027a05540c290dd20de0e8c733827b242902fe01881570ab205cc5c680bf030a20dc78e4173806231ac0ab804f0ab21724050891b113d013e02789d102ae2f3461288c100ff162c00b404f984a0e2c1dd81530042013c5898c7b13a201fc0ab8173005d054e5e6871f015e054c48d868f060228544e8815f02ae2174928408f98f63094047817382e61234578892282e71f841fc911a811f3094017816f02e6023c0078aa682e706840ed89d082e3055c4e8416590de00ba0abcc45004229e458941559fba2e3203fcb8d13a20d6c52a833123ca31141a985570b1615dc00b83f900fe16d43b28c7b1b4a1494232407f93a2403c2ea8805179a0744612807f06b1054e011811780b62a9c1d28231005e0084589815318f61c7454b8765075e02b433d86a30932045c9698b510c7e) (ReplayFast.packedGroup 6 0x141a78df680b330640a08a2e801f00841d2815e800b003c08c80050aae019a002c58d0232001c2c5800500b20214010800f0166020c4238f13037a2d62059caaf037a2a92041c123037a2c7a02cc0210176040c0418059000a16340df8119000e162c4ac828f1dc6003c05940bb81760162081c10300b204dc91c80590106040c26b83f9023216340028e87000e02cc303408382060164041813706b1020e02c8103010604de26a9238819f048405040838aae040c21580590b16020c7d887a6810700142c681bf0b16046402c8103001e02140188083000e25640678ee31b1605a4724410380b2162c2a0858d0232003c003858b028a11440f340b38062060c111813880b3163402c8021023202cc38f8167000e0e94081813702b9059e02c80b30b1a008408c8007001e020c04283590cfe057400a8c71154a0596360869114c219820aed1cf007d04e60918b8b140104de2c68119000e00140078015030502ce2c68021023200140df8f29026e020c05941378b1a04640038031001e033e00a8aa5213a29fa00ac0850446005202cc0210232016442e858d010600142c585570aee44cc1a683f9000e23b40678395007d01662c68119001e001c2c5800502720164228815c80b3016409b925b03d62ba209cc0310272091422881f703d505760ba860315d1051631f80ce823316342c5910b0c9212942a080050aae15dc3078609006204640df800f018e47f47cc827f03f23c1455281e114fd04662c680310aae15dc3068609085e162c8858649094a15040028119001e2444568887d018e49b40134119828a155c2bb860d023105162c680310aae15dc304860f0b16442c32484a50a82001406391fd1f3209fc7828dbb03f22102063ce5d04c636bc08e8169024e4112059c1bf03ea0a3c78240958192008a03bc0c705050016002864b0752001403b90730aae15dc059886900f901de0028021012a442c0fa828f0c9200c42a084a51c8e04e403b8a7b04cd02b67be8daf03aa3e1204ac64d00090166552925b024501460de85d8800b16340428095000a001c2ab858b0aee008401883f9015a299c4258845154a06f409b805914de420402881750856156c3ff895100f904de0188b8b13d102b62ab857707f2162c0038095004200140568123037a04dc4a8810e826f001c55f811b15d2131c7c882b90c0d02b62ab80ac812b00140038557155e008404a411f82362ba458f8a6706063e44091411b94ce0e2c00a40f981ba2bdc504811a81bb2bdc019856c819b021458f8af70d02048c0ae8f55091a3bec11687970136001a064c0830cfa00ba061c0c3159d02260448122818b00c4042802123ca42ea052c03304dd020e0178021001a008c33d800b074a001c02c808300c2029498e822c814b1e5c0d140838aae162c041409596122c7a044c1b9163d002e005802e81072c2458f8acf01063e7202cc00d005e002c54880230cfa001c01080591532102407c4059801a2a94017800b1522008c33e8007010a0a5438585d10b6a05fc116858b08a222aa024c1ed14bd00be06280b1001a008c044848d00b200bc06483af01ba08b40428021109e19c400385db014a047c066915d012a3b240248a66823f29fc2f08ace811302240068059005e008c2d0816d073e1bd433980dd8e2602ba044c02100b20034017859b0b4205b404483a5019208b41d78023010a02bc389884f0ce2001c2ed80a5019a2c9c7608ace819b001c11680dd22ba033404a8ec114cd03765ac8b1f18e244aa066c38d0b9e3e72052caa50bc2048a044c3a5001a008c151808907660e5c08f80a5093a3d4407440a5814a0372064c00d00b2031401780231df612342d0816d074a42b2017c54f005d0166006802306b201649938efb001a008c2f990731ab6155c91c834b073a238c1f380c880b3003401183af010a08b40b280cd14d60cbc3818137000e01644554137954a2abc885815915210336006802306b20ebc0428177000e060488580cd16b22c9c0a28b3a819b0034011835902ca02140bb8007030217b40c2912b0c9a086c88580cd0c22129461583f9085e13040b38136830b00340118185001a008c8858159175106168958f9d043627ec0de418198ea2f1c181864d2216129436341778bfe02145f84165801a00841ac808514ce2c7c0dd8122809308b4381808500422c7c181885f000e474c455915d0b360f147b88339066e0f7c02484f703c6075c34c8176819f08b44558006805f018454c400d875e033c017800d061e001a067c00f001a00bc0108029010a016c062c0cf02c902968fa81a880b7001c02d8b3b18320cbc2a78819045a190c0a4826e811710243f0405b80b601e4476405b8922407402d84e104de313a02dc6930fc208b43218450805f016c01f400d8d1602c41d781bf047a1924006802f01161a2c14580210052234401f820505b2029410481b1018a22b40c281810c9a07c2104c649001a00bc11e88d1004200fc014868b040a0b4c1458209016a0f9c20b839d03e315040f842098c920034045823d11a2008401f80290d16081410482d9014a0a2c7d342098d160b6405282d30536247c0668340840b0a2c17d8639045a082459d832f1032153c0078c1883e31294053c1f11f15022e3458270805f00bc06f86490b6a234401f808b092221fc8bf8c4e8117)))) (q (q (ReplayFast.packedGroup 6 0x1c32a8007009207bc0f680850e4615047de854901fe140427f81dd009e06b426c8e8a809f04d42b18afc8097017c05e4049800e1c8c1ec827f000e02140168049000a192c21885410096388c2c180bc80971504002899100ea3df2024c0070c961c8c572864101fe470c96883d905d606a412180070e460f6417581c901d2012409a80a902520282024c12b025900d63258006805b19540034013800e195400280210246004c0de80b1005a1a1457a8689162201cc33f88ed0c7500b600380210caa004c3288034804f353c0e98e58802702c40038027070e19043258013032219540168323039a0ea4865803303d205847f780c6805b009c0098007070e154c0e086410c9615f401083a9003a00b40b085a511f5009e0038387002605340c8806904fe009c2a981d102d5009e003802103220e1c136800104f209fc32a91fd02460eec0138e171ed23ca45c590d6804f001c32a91fd0095004e0038013032219543918387009247141ec827f0066009a026cf2921ae3da2024c1d1004217640914013800e06441c380070caa004c7118a4904fe154c024804b9f62043432884e48093001c0b1810a8027001c00286550026098c07089cc8087052c091403f94a627fc76e8a108067228c0034031800e137c864889e805f3e047c780171f11003e0078150805b01dc3d7402383ea106c71f40158326025c0f9400f9426075405d400d800e1c1c0978a1302a207540068f831f0e384c0218ece801b35f400381c503aa3c1403181a080171904003c0050016001c00a86bd0042003408d8067157d002e00581150019002e005808500420034003816f0046003c55f400b801a002c010802d000e2afa016c085005a1a340038022805b00840428007159e2bdc01180ab024600c404683fd201e013428982fb0b6a045c8ee923d00e20d9a011c021023500560428021163e001e0188a790042018454c80071bee3f745bd83af03fd001e006828b000e0034010802316f6420410d801500962a62006c021010a003458f8005189e00cc016835d0062001c09e84e10ae50036019802d0e3e04c402b8005007e0034474802e801b0164006402f805e015c002804f005a0ea402d8b3f006237cc51d8fe90d2211ac12483ab00921ab202dc05700b6001c77b804f800a013c006405b86ba00b202bc02115d200bc578802f00422ba40ef802c80670084017802d010a00cc58f8ae903be00840428b1f15d22bc4017404f80b23062019c00d000a00cc02c8a9880670034002805900c100b6002802d0042054c018402d80ae013c019802d007e124403f402d80f2018454c805b001a026c016407980b60034017802d06620d4c02b804f0a4200cc03c803f0102001c8d7808b0d022a1c442405b805e015c02785210066064c02d803f00f346ac248840910fe033a02dc193001a00bc0169081009e0204003808b04461a0453f40598b7200c202bc05900ae05c202cc121005e013c02c816d01a212342cc4059801a4aac016405782aa00b6010802d26a6001c3268032805b00340178021005a02140448ae9009e1f842468057235600fc066805a80af0084574812101f215340504033804200bc027805715d22bdc06e80a50066153409080bf0fc1015e02b803f02ae0034017804f010a129402b803f00b201e40c9809f15321a2c0ce4079814a00cc53d88710ae624243f084c70ada06dc07785b50286123424785c10a9a1f54097874702da49d404840599832023c12780de80af00341988085094a013c03c8c1906a6420402c821b011e015c0e5408f800e05243724057805e021425285d903a2102c02b4079805e013c0068081005e0214006804f02921f8432b848d1dca373a027c021010a2c7c0278155189d013e0178085009e16d42c584a50ba1013e0278021010a2c7c006808f00cb05b4955404f805e021400280c5189d00be0428c75005e00fc042804f11da001403c404f800e18e411686930c9a0192017c02f009e00345e380210246026e340819c80cb1294360404f809e00be0068065154a05cc19a802e80cb0084091402f805e003402dc021010a047c567402f954a2f1c0178007044617847cb912b045a0a145a5825d00c900be0cb8aa4805303b4050400d801a019c014402d810a008458f80c315d100a65b8800d14de008455f8085172603f42908029030e2c841a8811102b200fc06f869321620acc3624029810a2e4c1d4918b16bd0036017800d16e2021401f80fd1726148405b803f0c72001c4768409019100361d28005075e00340108029007e016c0428109005a026c24681130232208c5ac83c1164d04664118a0a822700340108029010a0f1c0d587e110fe28ec0198409019f0794116409b8152033a02dc03f001a0084014805b000e0ebc084800d013605c2016c0210059016e04285ff075e016a084c0590211022e20487970fc23bf4116402f805e19340028592805f001c0178b71011608b43cb80c9800a2dea045c681000e00bc5b880fd010a2e4c77d848d000a022c5bd402f8d0200bc01083af0052001c532821b088211a417d81130192208c59d8f91169503269998f9100b1008e064800d0045040e0538a1303a602ee7c38ecf0b2e3e0a059c0951b52074c7bc4095802e07146d5408383fa395a033c095075e019c007817d000a36540304067801e) (ReplayFast.packedGroup 6 0x4400b80bd0a82018409d800910860ebc01d80850022005c05e803d0a92041c01381d124ee2a2c14492a70b02003200bc01100060184042800906c200841f88dcb0b0615ec2bf802f01e6043c065802b07da0db411c8289000204bc3f881511426011c0e28039015e2e240838e231e0e069c41e8941017e16dc0bc83bc8023000c03080850012091c02080390022372c01783ed047226540118990802309e413f91fd00be010401c8011002e010a008c041007202140088f231ec6065400d404380120d847b28f250266384a001c04304f209fc8fe826d0005010e03080850012020c6a78e5707e2372c2bd857f005e071408780cb1cbe022c040845507da00e435d8e5b0512150471980d8805f00bc311857f010100f62e585050101000e0018000807700242be8912806300840388030804700840218541019200e409e8056803f00b40028095037a030c4aa401b85be00b48fe800906c2499c3c98747205e384c7088017240600e401d8e18800700241b08e53000604cc7244011805a00140108023007a395a007c8ab00e2008434f801e801302140308035001221f42c08583005a0014008800b003605840938977017a150408e8fef01b204ec007401b839a0022008c00910fa0d8c0168005011a069c011801b007206f441e8010803700b4828878f00360582008c021024600444a0919f140d00c60488938804f02f40528058801300d4004401f816e38fa004c005010a00b40188009003e009c01180ab13223fec0264027804206f40918011006e031c4e180431045007e03080850072150402080a50156008c71180990d8e0c0c4aa92651265002600480b1038601d2004c02d0062012c028804f0042002c0138049003e0024017c0611e710026010801f04da000412391fd04f209fc01c809b00f6002417c82f10036038c017809d115e04d430c81a7015a3c02004c085014e01d438b800901ca072404b8023107a06f48c580c113c5007e00f813f0ac201ec45c80d300e9009e01680510072013c005802100aa388c013802480ab008407382eb05ea066c14180b300aa0662013c03900c2021401080a7031a02cc01391f712ee066412f801900aa014c141806701ca024c09886ba80cf018404781350b96069c4df80b880a302140169051044201d2027c02d0016018401080a9024202042c4914707e203cc0c6812f06920622026c02118d2013c4e34041810a010401d8080809700b4005804b000a26cc01b89ca8097001404280310016012c0088c4703c20142025c04b1ff63192025c085004201cc9148123013e03142ec403180160084002802d00fe0214018806d00ce01a40399228806300140378021000a01fc018807700f201ac0de813d0072150402680910095013605585b9009900c6018807e80df01fc018806e804700840028022819300842a0815b0071031e01b8b46818b048c0de8b16818700840bd403d837a00f200ac549207e2fca009c013002902fe00980f68177004c0cf40b7802608ba003ceb1000d02c60098de4815f004c10340ad802607ea055c821000d029e00988a1000d02960098958813f004c534409b8026269204bc1c7000d024e00983808123004c4a1408f80264522046c0131b69022e8a28006811343240034081961a001a03fc013032501e60098bca80ef004c5df407580260ee2038c01303e901be009898880db004c565406b80262b22034c0131315019e0098bc880c7004c53e40618e0a001a026c01316b9011638380068073001c32a8013008a07d4003864b000e013400280391efa01d4022864100c2018c05e4061a28e15fc03084de80c7004c1018044807301140028e5d1f3236bc01c80071f3236bc0ca804d0e0a192c21884b700ce051c70b4061834a0182022c00700263c140028e5d0042013402281f300c63df4039864b1c75018e1fc80070026192c3208943115608ba022c93b00c63c140028e5d009a36bc0348e17000e03d401c864b00de10c4022873a80d3018c00387050c960014218806789b602ba031cf051cba24ec6d780ad0b0634947504061814e0342026c061009a098a030c0070026018478281c11bca47d431e8e171bf23da40028063032a01346d7802d00d601b42be8583015a0fe43828035086212dc07f80990126053c06d87490e8a3ca40fc8f570f1641fc100916711da08aa030c04d00c236ba031c013009a36bc0fa8f0500c305a472e404d800e008402d8f051cba00142c7804323fa076c0f08e1704da09e413f804d0001017e136800080b7004c1014059800e1c1c0d08ed703aa3bfa027c01100e605ea025c01314b1008e00982ed0045004e00383870025012607887f6807f00fc4f3401d9cba397c2bf802680270084002801d010a01241768005010a01241d2804b16f23f74009404b8026013c0a0818f002638340274049800e012432a804a809f001c01a8005010a00740108655009e294c51c82ed00b1013e024804b837a0592024c0070c96195400283a501fa007400880210092291c039803d0ae50126002801113f2004a018c073115500760038049003a0c4439190d925a200c402581ef2386227c014c007219215b4137854d0051012e0038021000a021c32088128063001c32a8007009200748e181ef009e0fe40188a490096227a02cc0730ae5015e7b98fc6809f)) (q (ReplayFast.packedGroup 4 0xed4132826904da0ebc0308f4923ee10c4042820f0af20a9c03e809d0bfa19fc00c86748037000c002800906da035c029800b076a0994134826d075e01847a4801723ee10c404287170d76162410786f3054e28ac04e801994e200e400f8aa312b63fec03140178b96005a009c05d00120d8400c8013036606d473a401980120d847488ec51eb20b9c25340178112001c06880810a0a039406a88c70112000c5bb810280270b8c83c401180120d8473c8ef10eda3ad2003c003000a25dc21883f900c2004400980ed0102001c35b8099002e00a404340178042204a009c1c9000600144bb800900260ebc0c540138026000c002843112ee00448fb806101fe026400b80a10de6002c5158096802f000c0028431002625dc00881250016025a009c003000a10c44bb81210023072409a80ab260d00360018019005600d400284368007001404280090042004400b802703a2000c1d783731c4600940e7800d00ca202a006c0090022021400b80bd007a40fc2a4810700060ebc010802703a20dcc71181cf004a006c1328289006a083c0d380ba8007002442183af010a004400b80bd0a82225c01e8549020e40fc01381d10166000c010800d00360a240d3883d05da004c05f8f9d006e254c048868b046a0b6200dc0850a82018409d400d810a) (q (ReplayFast.packedGroup 3 0x144bb91f7001a0dbc07d4007801200040e680030042005c003800d07f2021433382eb006626fc0748039075e04140d3883d007e06f40918a471e4e278a000c017000e000c00291f7001a018404280090042002c7a483b7075e08e4075801906ea48442da87170036005401c800f050600740008667137e04146f581d9034e00fa007c01700060024005800d047200141fc805b020206bc0078030800300041418667137e49a471180130021006e00180610012002c7a4801906ea484438b8017001a08e41d7800523ee10c401092dd04e6216434680a30c36090200cc01b0102000c002800906da035c02980b50016) (ReplayFast.packedGroup 0 0x45005a00d4001800f0002002400383730505000e00480010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35028 : (runProg 6 (evenMask 217) (s35028,get4 s35028 0) p35028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h74 h76 h84 h94 h95 h107 h108 h110 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s35028 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4006 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4950 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1720,(R (R Z5691 u60 60) u112 112),Z1720,Z1720⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z6961 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4399,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5247,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u108 Z1859 108),(R Z5869 u60 60),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z2807 126),Z7203,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4651 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1196,(R Z5395 u60 60),Z1196,Z1196⟩,⟨(R u71 Z2010 71),Z6422,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7446 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z631,(R (R Z4824 u60 60) u76 76),Z631,Z631⟩,⟨(R u84 Z1431 84),(R Z5566 u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6786,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3472,(R Z7747 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4098,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z4992,Z873,Z873⟩,⟨Z1750,(R Z5732 u112 112),Z1750,Z1750⟩,⟨(R u116 Z2643 116),Z7022,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z288,Z4474,Z288,Z288⟩,⟨Z1060,(R Z5294 u112 112),Z1060,Z1060⟩,⟨Z1903,Z6050,Z1903,Z1903⟩,⟨Z2852,(R Z7252 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z401 1),(R Z4702 u60 60),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1224,(R Z5429 u60 60),Z1224,Z1224⟩,⟨Z2044,(R Z6558 u28 28),Z2044,Z2044⟩,⟨(R u126 Z3301 126),Z7516,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z4847 u60 60) u76 76),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u95 Z1580 95),Z5594,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6829 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4239,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z905 84),Z5032,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1771,Z5775,Z1771,Z1771⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7074 u74 74),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4507 u60 60),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5340,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6174,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7325,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z459,(R (R Z4744 u76 76) u112 112),Z459,Z459⟩,⟨(R u121 Z1271 121),(R Z5481 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2077 u112 112),Z6720,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3357,(R Z7592 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4881 u60 60) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R Z5633 u112 112),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6885 u74 74),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4306 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z997 84),Z5198,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1825,(R Z5833 u60 60),Z1825,Z1825⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7136 u28 28) u74 74),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z329 71),Z4571,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R Z5361 u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1973,(R Z6310 u28 28),Z1973,Z1973⟩,⟨Z2928,Z7387,Z2928,Z2928⟩⟩,⟨⟨(R Z540 u76 76),(R Z4786 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1341,Z5521,Z1341,Z1341⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6752,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3415,Z7675,Z3415,Z3415⟩⟩,⟨⟨Z777,Z4927,Z777,Z777⟩,⟨(R u1 Z1672 1),(R Z5661 u60 60),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2515 57),(R Z6907 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4038 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z4962,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,Z5698,Z1729,Z1729⟩,⟨(R u116 Z2589 116),Z6976,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4415 u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1030,Z5252,Z1030,Z1030⟩,⟨(R u116 Z1863 116),Z5978,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 Z2815 126),(R Z7217 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4666 u60 60) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1205 u20 20),(R Z5400 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2018 71),Z6446,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3200 126),Z7461,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z644,(R Z4832 u76 76),Z644,Z644⟩,⟨(R Z1443 u76 76),Z5572,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6795,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3489,(R Z7753 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4112,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z885 u20 20),Z4998,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1755,(R Z5748 u60 60),Z1755,Z1755⟩,⟨Z2651,(R Z7047 u74 74),Z2651,Z2651⟩⟩,⟨⟨Z292,(R Z4486 u112 112),Z292,Z292⟩,⟨Z1072,Z5303,Z1072,Z1072⟩,⟨Z1911,Z6082,Z1911,Z1911⟩,⟨(R u127 Z2856 127),Z7272,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4715 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1228,Z5443,Z1228,Z1228⟩,⟨Z2050,Z6618,Z2050,Z2050⟩,⟨Z3318,(R Z7526 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z4856 u76 76),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z5606 u60 60),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2339,(R Z6840 u28 28),Z2339,Z2339⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4247 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z910,(R Z5037 u112 112),Z910,Z910⟩,⟨(R Z1790 u43 43),(R Z5781 u60 60),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z7085 u28 28) u74 74),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4530,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1112,Z5346,Z1112,Z1112⟩,⟨Z1951,Z6202,Z1951,Z1951⟩,⟨(R u116 Z2905 116),Z7346,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z464,(R Z4748 u76 76),Z464,Z464⟩,⟨(R u121 Z1279 121),(R Z5490 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2081 u112 112),Z6726,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3375,Z7613,Z3375,Z3375⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R (R Z4887 u60 60) u76 76) u112 112),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u95 Z1638 95),Z5638,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u127 Z2441 127),(R Z6889 u74 74),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3689⟩⟩,⟨⟨⟨Z141,Z4322,Z141,Z141⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5210,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u108 Z1846 108),(R Z5840 u112 112),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2757,(R Z7153 u74 74),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z333 71),(R Z4584 u60 60),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R Z5371 u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,Z6358,Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z7413 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z557,(R Z4791 u76 76),Z557,Z557⟩,⟨(R u95 Z1373 95),Z5527,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2136,Z6757,Z2136,Z2136⟩,⟨Z3424,(R Z7692 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z782,(R Z4935 u60 60),Z782,Z782⟩,⟨(R u65 Z1694 65),Z5667,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2525 57),Z6920,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4056,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),Z4976,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1734,(R Z5705 u60 60),Z1734,Z1734⟩,⟨Z2611,(R Z6993 u28 28),Z2611,Z2611⟩⟩,⟨⟨Z268,Z4427,Z268,Z268⟩,⟨Z1044,(R Z5266 u60 60),Z1044,Z1044⟩,⟨Z1879,Z5998,Z1879,Z1879⟩,⟨Z2825,(R Z7228 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z369 71),Z4679,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1210,Z5405,Z1210,Z1210⟩,⟨(R u71 Z2023 71),Z6502,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z3245 127),Z7474,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z650,(R Z4838 u76 76),Z650,Z650⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R Z5582 u60 60),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u108 Z2282 108),(R Z6808 u28 28),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3498,Z7800,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4200,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z894 84),Z5013,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1759,Z5764,Z1759,Z1759⟩,⟨(R Z2665 u123 123),(R Z7056 u74 74),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z296,Z4491,Z296,Z296⟩,⟨Z1076,Z5315,Z1076,Z1076⟩,⟨Z1921,(R Z6126 u74 74),Z1921,Z1921⟩,⟨(R u127 Z2862 127),Z7293,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z443,(R Z4724 u60 60),Z443,Z443⟩,⟨(R u57 Z1242 57),Z5448,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2055,Z6650,Z2055,Z2055⟩,⟨Z3323,Z7554,Z3323,Z3323⟩⟩,⟨⟨Z705,(R Z4862 u76 76),Z705,Z705⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5613,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6845 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4272,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z938 u20 20),Z5043,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u107 Z1799 107),(R Z5817 u112 112),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7112 u74 74),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4543,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),Z5352,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1957,Z6222,Z1957,Z1957⟩,⟨Z2914,(R Z7356 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z499,(R Z4772 u76 76),Z499,Z499⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5497 u60 60),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2091 57),(R Z6740 u74 74),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3382,(R Z7644 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z758,(R (R Z4892 u60 60) u76 76),Z758,Z758⟩,⟨(R u95 Z1642 95),(R Z5648 u60 60),(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z6894 u74 74),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,Z3696⟩⟩,⟨⟨⟨Z163,(R Z4344 u112 112),Z163,Z163⟩,⟨(R u84 Z1008 84),Z5235,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1851,(R Z5847 u112 112),Z1851,Z1851⟩,⟨(R Z2766 u125 125),Z7174,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4636,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5377,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u7 Z1987 7),Z6378,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),(R Z7424 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z615,(R Z4795 u76 76),Z615,Z615⟩,⟨Z1381,(R Z5540 u60 60),Z1381,Z1381⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6769 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3430,Z7713,Z3430,Z3430⟩⟩,⟨⟨(R Z805 u76 76),Z4941,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1701 65),(R Z5680 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z6927,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4080,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,Z4985,Z859,Z859⟩,⟨Z1743,(R Z5715 u60 60),Z1743,Z1743⟩,⟨Z2632,(R Z7000 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z272,(R Z4463 u60 60),Z272,Z272⟩,⟨Z1053,(R Z5275 u60 60),Z1053,Z1053⟩,⟨Z1897,Z6026,Z1897,Z1897⟩,⟨Z2832,Z7243,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z389 1),(R Z4687 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),(R Z5410 u60 60),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2036,(R Z6538 u28 28),Z2036,Z2036⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7495,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z654,(R Z4843 u76 76),Z654,Z654⟩,⟨(R u95 Z1485 95),Z5590,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2313,Z6818,Z2313,Z2313⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4226 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z901 84),Z5018,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1763,(R Z5769 u112 112),Z1763,Z1763⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7069 u74 74),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4502,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,Z5330,Z1088,Z1088⟩,⟨Z1925,(R Z6146 u74 74),Z1925,Z1925⟩,⟨(R u127 Z2869 127),Z7301,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z452,(R Z4738 u76 76),Z452,Z452⟩,⟨(R u57 Z1251 57),(R Z5452 u60 60),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2068,Z6714,Z2068,Z2068⟩,⟨Z3351,Z7582,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4866 u60 60) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u95 Z1600 95),Z5627,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2405,Z6869,Z2405,Z2405⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4295,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z945 84),Z5051,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1814,Z5825,Z1814,Z1814⟩,⟨Z2719,(R (R Z7130 u28 28) u74 74),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z325 71),Z4560,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1128 u94 94),Z5357,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1966,Z6250,Z1966,Z1966⟩,⟨(R u116 Z2921 116),Z7377,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4780 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1336 u94 94),(R Z5506 u60 60),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u121 Z2115 121),Z6748,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3388,(R Z7651 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z770,(R (R Z4901 u60 60) u76 76),Z770,Z770⟩,⟨(R Z1658 u94 94),Z5657,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R Z6900 u74 74),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,Z3754⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4364 u60 60),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5241,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u108 Z1855 108),(R Z5858 u60 60),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2771 u125 125),(R Z7192 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4643 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5391,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u7 Z1995 7),Z6402,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7437,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z625,(R Z4803 u76 76),Z625,Z625⟩,⟨(R u84 Z1422 84),Z5548,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6780,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3446,(R Z7741 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z4946,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1712,Z5684,Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z6940,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z3984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4012 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z819 1),Z4954,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1723,Z5694,Z1723,Z1723⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6964,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4403,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1017 84),Z5248,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 Z1860 116),(R Z5958 u74 74),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z2809 126),Z7204,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4655 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1197,(R Z5397 u112 112),Z1197,Z1197⟩,⟨(R u71 Z2012 71),Z6426,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),(R Z7447 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z632,(R Z4826 u76 76),Z632,Z632⟩,⟨Z1433,(R Z5567 u112 112),Z1433,Z1433⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6787,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3473,(R Z7748 u28 28),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4100,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,(R Z4995 u112 112),Z882,Z882⟩,⟨Z1751,(R (R Z5736 u60 60) u112 112),Z1751,Z1751⟩,⟨(R u116 Z2645 116),(R (R Z7043 u28 28) u74 74),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z289,Z4475,Z289,Z289⟩,⟨Z1064,(R Z5295 u112 112),Z1064,Z1064⟩,⟨Z1905,Z6054,Z1905,Z1905⟩,⟨(R u127 Z2853 127),(R Z7254 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4703 u60 60),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1225 84),Z5431,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2046,(R Z6566 u28 28),Z2046,Z2046⟩,⟨(R u126 Z3303 126),(R Z7523 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4849 u76 76),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u95 Z1581 95),Z5595,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2332,Z6832,Z2332,Z2332⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4243,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z907,Z5033,Z907,Z907⟩,⟨(R Z1787 u43 43),Z5776,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7075 u74 74),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4508 u60 60),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1103,Z5342,Z1103,Z1103⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6178,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7326,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z460,(R Z4745 u76 76),Z460,Z460⟩,⟨(R u121 Z1274 121),Z5482,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2078 u112 112),(R Z6721 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3359,(R Z7594 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4883 u76 76) u112 112),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R Z5634 u112 112),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160)⟩,⟨(R u107 Z2438 107),(R Z6886 u74 74),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4307 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z998 84),Z5202,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1831,(R Z5835 u60 60),Z1831,Z1831⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7145 u74 74),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z330 71),Z4578,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),Z5367,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1974 u110 110),Z6330,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2939 57),(R Z7401 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z547,(R Z4787 u76 76),Z547,Z547⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),Z5522,(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6753,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3417,(R Z7689 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z778,(R Z4930 u112 112),Z778,Z778⟩,⟨(R u1 Z1677 1),Z5664,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2518 57),Z6910,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4042 u60 60) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z4964 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1730,(R Z5700 u60 60),Z1730,Z1730⟩,⟨Z2596,(R Z6982 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4416 u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,Z5253,Z1032,Z1032⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5982,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u126 Z2816 126),Z7220,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4667 u60 60) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1207 u20 20),(R (R Z5401 u60 60) u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2019 71),Z6450,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3201 126),Z7463,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z646,(R Z4833 u76 76),Z646,Z646⟩,⟨Z1447,Z5574,Z1447,Z1447⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6796 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3491,(R Z7754 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4114 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z887 u20 20),Z4999,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1756,(R Z5750 u60 60),Z1756,Z1756⟩,⟨Z2652,(R Z7048 u74 74),Z2652,Z2652⟩⟩,⟨⟨Z293,(R Z4488 u112 112),Z293,Z293⟩,⟨Z1073,(R Z5305 u60 60),Z1073,Z1073⟩,⟨Z1914,(R Z6110 u74 74),Z1914,Z1914⟩,⟨Z2858,Z7273,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z430 65),(R Z4716 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1232,Z5444,Z1232,Z1232⟩,⟨Z2052,Z6626,Z2052,Z2052⟩,⟨Z3319,Z7546,Z3319,Z3319⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4857 u60 60) u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5609,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6841 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4248 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z915,(R Z5039 u112 112),Z915,Z915⟩,⟨(R Z1791 u43 43),Z5783,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7089 u74 74),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4531,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,Z5347,Z1114,Z1114⟩,⟨Z1953,Z6206,Z1953,Z1953⟩,⟨(R u116 Z2909 116),Z7347,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z465,(R (R Z4749 u60 60) u76 76),Z465,Z465⟩,⟨(R u121 Z1280 121),(R (R Z5492 u60 60) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2082 u112 112),(R Z6731 u74 74),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3376,(R Z7633 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z746 71),(R Z4889 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u95 Z1639 95),Z5640,(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6890 u74 74),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3690⟩⟩,⟨⟨⟨Z156,Z4332,Z156,Z156⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5220 u60 60),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u116 Z1847 116),(R (R Z5841 u60 60) u112 112),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2758,(R Z7158 u74 74),Z2758,Z2758⟩⟩,⟨⟨Z334,(R Z4624 u112 112),Z334,Z334⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5374,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u7 Z1981 7),(R Z6362 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7416,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z4792 u76 76) u112 112),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z1375,Z5528,Z1375,Z1375⟩,⟨Z2145,Z6758,Z2145,Z2145⟩,⟨Z3425,(R Z7694 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z783,Z4937,Z783,Z783⟩,⟨(R u65 Z1695 65),Z5668,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),(R Z6922 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4060,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z4977 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1735,Z5709,Z1735,Z1735⟩,⟨Z2613,(R Z6994 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z269,Z4447,Z269,Z269⟩,⟨Z1046,Z5269,Z1046,Z1046⟩,⟨Z1893,Z6002,Z1893,Z1893⟩,⟨Z2826,Z7232,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z370 71),Z4682,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1212,(R Z5406 u60 60),Z1212,Z1212⟩,⟨Z2030,Z6506,Z2030,Z2030⟩,⟨(R u127 (R u95 Z3246 95) 127),Z7476,(R u127 (R u95 Z3246 95) 127),(R u127 (R u95 Z3246 95) 127)⟩⟩,⟨⟨Z651,(R Z4839 u76 76),Z651,Z651⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R Z5584 u60 60),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u112 112),Z6811,(R (R u108 (R Z2294 u76 76) 108) u112 112),(R (R u108 (R Z2294 u76 76) 108) u112 112)⟩,⟨Z3500,Z7822,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4210,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z895,Z5015,Z895,Z895⟩,⟨Z1760,Z5765,Z1760,Z1760⟩,⟨(R u116 Z2693 116),(R (R Z7058 u28 28) u74 74),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z297,Z4494,Z297,Z297⟩,⟨Z1077,Z5317,Z1077,Z1077⟩,⟨Z1922,(R (R Z6130 u28 28) u74 74),Z1922,Z1922⟩,⟨(R u127 Z2865 127),Z7295,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z446,(R Z4734 u76 76),Z446,Z446⟩,⟨(R u57 Z1245 57),Z5449,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2057,Z6654,Z2057,Z2057⟩,⟨Z3325,(R Z7568 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z707 7),(R Z4863 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5614,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R Z2347 u125 125),(R Z6847 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4276,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),Z5044,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u107 Z1802 107),(R Z5820 u112 112),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z7118 u28 28) u74 74),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4546 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1124 u94 94),Z5353,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1960,Z6230,Z1960,Z1960⟩,⟨(R u116 Z2916 116),(R Z7357 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z514,(R Z4774 u76 76),Z514,Z514⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5501 u60 60),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2093 57),(R Z6741 u74 74),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3384,(R Z7645 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z761,(R (R Z4896 u60 60) u76 76),Z761,Z761⟩,⟨Z1649,(R Z5650 u60 60),Z1649,Z1649⟩,⟨(R (R (R Z2476 u44 44) u46 46) u176 176),(R Z6895 u74 74),(R (R (R Z2476 u44 44) u46 46) u176 176),(R (R (R Z2476 u44 44) u46 46) u176 176)⟩,Z3750⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4358,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5237,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z5848 u60 60) u112 112),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R Z2767 u125 125),Z7176,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4640,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z5378,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),Z6382,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z7427,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z618,(R Z4796 u76 76),Z618,Z618⟩,⟨(R u95 Z1384 95),Z5543,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z6772,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3441,Z7718,Z3441,Z3441⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z4942,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u65 Z1703 65),Z5681,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),Z6934,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z3947 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4084,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,Z4986,Z864,Z864⟩,⟨Z1744,(R Z5725 u112 112),Z1744,Z1744⟩,⟨Z2633,Z7010,Z2633,Z2633⟩⟩,⟨⟨Z285,(R Z4464 u60 60),Z285,Z285⟩,⟨Z1054,(R Z5285 u112 112),Z1054,Z1054⟩,⟨Z1899,(R Z6030 u74 74),Z1899,Z1899⟩,⟨Z2838,(R Z7249 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u1 Z392 1),(R Z4688 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1221 84),Z5412,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2038,(R Z6542 u28 28),Z2038,Z2038⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7502 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z657,(R Z4844 u76 76),Z657,Z657⟩,⟨(R u95 Z1487 95),(R Z5591 u112 112),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6819 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4227 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z902 84),(R Z5019 u60 60),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1764,(R Z5770 u112 112),Z1764,Z1764⟩,⟨(R u116 Z2697 116),(R Z7070 u74 74),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4503,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5334,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1928,(R Z6150 u74 74),Z1928,Z1928⟩,⟨Z2874,Z7302,Z2874,Z2874⟩⟩,⟨⟨Z453,(R Z4739 u76 76),Z453,Z453⟩,⟨(R u121 Z1265 121),(R Z5462 u60 60),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2069,Z6716,Z2069,Z2069⟩,⟨Z3352,(R Z7589 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4876 u76 76) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,Z5628,Z1606,Z1606⟩,⟨(R Z2423 u43 43),Z6871,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4299,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z948 84),(R Z5052 u60 60),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1818,(R Z5826 u60 60),Z1818,Z1818⟩,⟨Z2735,(R (R Z7131 u28 28) u74 74),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z326 71),(R Z4562 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,Z5358,Z1129,Z1129⟩,⟨Z1969,Z6294,Z1969,Z1969⟩,⟨(R u116 Z2922 116),Z7378,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4781 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5509,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u121 Z2117 121),Z6749,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3390,Z7667,Z3390,Z3390⟩⟩,⟨⟨Z771,Z4921,Z771,Z771⟩,⟨Z1659,Z5658,Z1659,Z1659⟩,⟨Z2507,Z6903,Z2507,Z2507⟩,Z3756⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4376,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1013 84),Z5243,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 Z1856 116),(R Z5860 u60 60),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u126 Z2800 126),Z7195,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4644 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,Z5392,Z1182,Z1182⟩,⟨(R u7 Z1996 7),Z6406,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7438,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z626,(R (R Z4811 u60 60) u76 76),Z626,Z626⟩,⟨Z1424,(R Z5549 u60 60),Z1424,Z1424⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6782,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3469,(R Z7742 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4947,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1714,(R Z5685 u60 60),Z1714,Z1714⟩,⟨(R u121 Z2551 121),Z6941,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z3988 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4020 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z4956,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,Z5695,Z1724,Z1724⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6965,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4408,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,Z5250,Z1023,Z1023⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5962,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u126 Z2812 126),Z7209,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4659 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1202,(R Z5398 u112 112),Z1202,Z1202⟩,⟨(R u71 Z2013 71),Z6430,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R Z7448 u28 28),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨Z635,(R Z4828 u76 76),Z635,Z635⟩,⟨(R u84 Z1435 84),(R Z5568 u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2226 107),Z6788,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3475,(R Z7749 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4103,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,Z4996,Z883,Z883⟩,⟨Z1752,(R Z5741 u60 60),Z1752,Z1752⟩,⟨(R u116 Z2646 116),(R Z7045 u74 74),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z290,Z4476,Z290,Z290⟩,⟨Z1067,(R (R Z5296 u60 60) u112 112),Z1067,Z1067⟩,⟨Z1908,Z6058,Z1908,Z1908⟩,⟨Z2854,Z7265,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z424 65),(R Z4704 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1226 84),Z5435,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2047,Z6602,Z2047,Z2047⟩,⟨(R u126 Z3305 126),(R Z7524 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z680,(R (R Z4852 u76 76) u112 112),Z680,Z680⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5596 u60 60),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2334,Z6833,Z2334,Z2334⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4245 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z908,(R Z5034 u60 60),Z908,Z908⟩,⟨Z1788,(R Z5777 u60 60),Z1788,Z1788⟩,⟨(R u116 Z2703 116),(R Z7076 u74 74),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4514,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,Z5344,Z1105,Z1105⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6190,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7333 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z461,(R Z4746 u76 76),Z461,Z461⟩,⟨(R u121 Z1276 121),(R Z5486 u60 60),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2079,Z6724,Z2079,Z2079⟩,⟨Z3372,(R Z7596 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4884 u76 76) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5635 u112 112),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6887 u74 74),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4308 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5204,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z5838 u112 112),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z1844 u44 44) u52 52) u164 164)⟩,⟨Z2748,(R Z7147 u74 74),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z331 71),(R Z4582 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),Z5369,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1975 u110 110),Z6350,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2945 57),Z7404,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z548,(R Z4788 u76 76),Z548,Z548⟩,⟨Z1370,(R Z5525 u112 112),Z1370,Z1370⟩,⟨(R u121 Z2126 121),(R Z6754 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3418,(R Z7690 u28 28),Z3418,Z3418⟩⟩,⟨⟨Z779,Z4933,Z779,Z779⟩,⟨(R u65 Z1689 65),(R Z5665 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2521 57),Z6911,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4043 u60 60) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),Z4968,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1731,Z5702,Z1731,Z1731⟩,⟨(R u116 Z2598 116),Z6985,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z247,Z4421,Z247,Z247⟩,⟨Z1038,Z5255,Z1038,Z1038⟩,⟨Z1871,Z5986,Z1871,Z1871⟩,⟨(R u126 Z2818 126),Z7222,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4668 u60 60) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1208 u20 20),Z5403,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2021 71),(R Z6454 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3204 126),Z7468,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z647,(R Z4835 u76 76),Z647,Z647⟩,⟨Z1464,(R Z5575 u60 60),Z1464,Z1464⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6800,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3493,(R Z7760 u28 28),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4115 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z891 84),(R Z5000 u60 60),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1757,Z5762,Z1757,Z1757⟩,⟨Z2655,(R Z7053 u74 74),Z2655,Z2655⟩⟩,⟨⟨Z294,Z4489,Z294,Z294⟩,⟨Z1074,(R Z5308 u60 60),Z1074,Z1074⟩,⟨Z1919,(R Z6114 u74 74),Z1919,Z1919⟩,⟨(R u127 Z2859 127),Z7278,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4722 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,Z5446,Z1235,Z1235⟩,⟨Z2053,Z6630,Z2053,Z2053⟩,⟨Z3321,Z7547,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R Z4860 u76 76),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5610 u112 112),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6842 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4266,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,(R (R Z5040 u60 60) u112 112),Z932,Z932⟩,⟨(R u107 Z1793 107),(R Z5784 u60 60),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z7097 u28 28) u74 74),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4535,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,Z5348,Z1118,Z1118⟩,⟨Z1954,Z6210,Z1954,Z1954⟩,⟨(R u116 Z2910 116),(R Z7354 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z493,(R Z4768 u76 76),Z493,Z493⟩,⟨Z1282,Z5494,Z1282,Z1282⟩,⟨Z2083,(R Z6733 u74 74),Z2083,Z2083⟩,⟨Z3378,Z7636,Z3378,Z3378⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4890 u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u95 Z1640 95),(R Z5641 u60 60),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R (R Z6891 u28 28) u74 74),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3691⟩⟩,⟨⟨⟨Z159,Z4340,Z159,Z159⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5223,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u108 Z1849 108),(R Z5843 u112 112),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2761,(R Z7160 u74 74),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z335 7),Z4628,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),(R Z5375 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),Z6370,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),Z7417,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z599,(R Z4793 u76 76),Z599,Z599⟩,⟨(R u95 Z1378 95),Z5529,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6759,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3427,Z7706,Z3427,Z3427⟩⟩,⟨⟨Z787,Z4939,Z787,Z787⟩,⟨(R u65 Z1698 65),Z5669,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2538 121),Z6925,(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4064,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z4979,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1740,(R Z5710 u112 112),Z1740,Z1740⟩,⟨Z2629,(R Z6995 u28 28),Z2629,Z2629⟩⟩,⟨⟨Z270,Z4451,Z270,Z270⟩,⟨Z1049,(R Z5270 u112 112),Z1049,Z1049⟩,⟨Z1894,Z6006,Z1894,Z1894⟩,⟨Z2828,Z7241,Z2828,Z2828⟩⟩,⟨⟨Z386,Z4683,Z386,Z386⟩,⟨(R u84 Z1215 84),Z5408,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2033,Z6514,Z2033,Z2033⟩,⟨(R u127 (R u95 Z3247 95) 127),Z7478,(R u127 (R u95 Z3247 95) 127),(R u127 (R u95 Z3247 95) 127)⟩⟩,⟨⟨Z652,(R Z4841 u76 76),Z652,Z652⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5587,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2295,Z6812,Z2295,Z2295⟩,Z3501⟩⟩,⟨⟨⟨Z35,Z4211,Z35,Z35⟩,⟨Z897,Z5016,Z897,Z897⟩,⟨Z1761,(R Z5766 u60 60),Z1761,Z1761⟩,⟨(R u116 Z2694 116),(R Z7062 u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z298,Z4498,Z298,Z298⟩,⟨Z1079,(R Z5325 u60 60),Z1079,Z1079⟩,⟨Z1923,(R Z6138 u74 74),Z1923,Z1923⟩,⟨(R u127 Z2866 127),(R Z7297 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z447,(R Z4735 u76 76),Z447,Z447⟩,⟨(R u57 Z1248 57),Z5450,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2059,Z6662,Z2059,Z2059⟩,⟨Z3326,Z7572,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z710 7),(R Z4864 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5615 u60 60),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2401,Z6863,Z2401,Z2401⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4287 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z942 u20 20),(R Z5045 u60 60),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u107 Z1805 107),(R (R Z5821 u60 60) u112 112),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7122 u74 74),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4547 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1126 u94 94),Z5355,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1962,Z6238,Z1962,Z1962⟩,⟨(R u116 Z2917 116),(R Z7359 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4777 u76 76) u112 112),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5503,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u57 Z2100 57),(R Z6742 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3385,(R Z7646 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z765,(R Z4898 u76 76),Z765,Z765⟩,⟨Z1651,Z5653,Z1651,Z1651⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z6896 u74 74),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,Z3752⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4362 u60 60),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1010 84),Z5239,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u108 Z1853 108),(R (R Z5850 u60 60) u112 112),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2769 u125 125),(R Z7178 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4641 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5379,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u7 Z1992 7),Z6390,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z7428,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z620,(R (R Z4797 u60 60) u76 76),Z620,Z620⟩,⟨(R Z1391 u123 123),(R Z5544 u112 112),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u108 Z2164 108),Z6773,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3443,Z7720,Z3443,Z3443⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z4944,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R u65 Z1704 65),Z5682,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),(R Z6936 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z869,Z4988,Z869,Z869⟩,⟨Z1746,Z5726,Z1746,Z1746⟩,⟨(R u116 Z2640 116),Z7016,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z286,Z4470,Z286,Z286⟩,⟨Z1056,(R Z5290 u60 60),Z1056,Z1056⟩,⟨Z1900,Z6034,Z1900,Z1900⟩,⟨Z2848,(R Z7250 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u1 Z396 1),Z4695,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1222,(R Z5413 u60 60),Z1222,Z1222⟩,⟨Z2041,(R Z6546 u28 28),Z2041,Z2041⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7506,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z663,(R Z4845 u76 76),Z663,Z663⟩,⟨Z1490,Z5592,Z1490,Z1490⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6822,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4228 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z903 84),(R Z5029 u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1765,(R (R Z5772 u60 60) u112 112),Z1765,Z1765⟩,⟨(R u116 Z2698 116),(R Z7071 u74 74),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4505 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5336,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1931,(R Z6158 u74 74),Z1931,Z1931⟩,⟨Z2878,Z7314,Z2878,Z2878⟩⟩,⟨⟨Z456,(R Z4741 u76 76),Z456,Z456⟩,⟨(R u121 Z1268 121),Z5469,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2072,Z6717,Z2072,Z2072⟩,⟨Z3353,(R Z7590 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),(R Z4877 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z5630 u60 60),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R Z2425 u63 63),Z6873,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4303,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z952 84),(R Z5054 u60 60),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1819,(R Z5830 u60 60),Z1819,Z1819⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7132 u28 28) u74 74),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4564 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z5359,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1971 u110 110),Z6298,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u116 Z2923 116),Z7383,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4782 u60 60) u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5515,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u121 Z2119 121),Z6750,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3412,Z7668,Z3412,Z3412⟩⟩,⟨⟨Z774,Z4924,Z774,Z774⟩,⟨(R u1 Z1663 1),Z5659,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6905,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4379,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5244,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1857,(R Z5864 u60 60),Z1857,Z1857⟩,⟨(R u126 Z2803 126),Z7196,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4649 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1184,Z5393,Z1184,Z1184⟩,⟨(R u7 Z1997 7),(R Z6410 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7443,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z628,(R Z4814 u76 76),Z628,Z628⟩,⟨(R u84 Z1425 84),Z5562,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6783 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3470,(R Z7743 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z811,Z4948,Z811,Z811⟩,⟨Z1717,(R Z5687 u112 112),Z1717,Z1717⟩,⟨Z2556,(R Z6949 u28 28),Z2556,Z2556⟩,(R Z3992 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4022 u76 76) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R Z4959 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,(R Z5696 u60 60),Z1726,Z1726⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z6972 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4412,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1024,(R Z5251 u112 112),Z1024,Z1024⟩,⟨(R u108 Z1862 108),Z5974,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u126 Z2813 126),Z7210,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4662 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1203 u20 20),(R Z5399 u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2016 71),Z6438,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7450 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z641,(R (R Z4831 u76 76) u112 112),Z641,Z641⟩,⟨(R u84 Z1438 84),(R (R Z5570 u60 60) u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2233 107),Z6794,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3488,(R Z7751 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4108,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z884,Z4997,Z884,Z884⟩,⟨Z1753,(R Z5745 u60 60),Z1753,Z1753⟩,⟨(R u116 Z2649 116),(R Z7046 u74 74),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z291,Z4484,Z291,Z291⟩,⟨Z1070,(R Z5301 u60 60),Z1070,Z1070⟩,⟨Z1909,Z6074,Z1909,Z1909⟩,⟨Z2855,Z7267,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z427 65),Z4711,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1227 84),(R Z5441 u60 60),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2048,Z6610,Z2048,Z2048⟩,⟨Z3317,(R Z7525 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4853 u76 76),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u95 Z1584 95),(R Z5601 u112 112),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2336,Z6834,Z2336,Z2336⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4246 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z909,(R Z5036 u112 112),Z909,Z909⟩,⟨(R Z1789 u43 43),Z5780,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2704 116),(R Z7077 u74 74),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4528 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,(R Z5345 u112 112),Z1108,Z1108⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6194 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7337,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z462,(R Z4747 u76 76),Z462,Z462⟩,⟨(R u121 Z1277 121),(R Z5488 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2080 u112 112),Z6725,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3373,Z7605,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4886 u76 76) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u95 Z1637 95),(R (R Z5636 u60 60) u112 112),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u107 Z2440 107),(R Z6888 u74 74),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4321,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1001 84),(R Z5206 u60 60),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1845,(R Z5839 u112 112),Z1845,Z1845⟩,⟨Z2749,(R Z7152 u74 74),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z332 71),(R Z4583 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),Z5370,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1976 u110 110),Z6354,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2946 57),Z7405,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z551,(R Z4789 u76 76),Z551,Z551⟩,⟨(R u95 Z1372 95),Z5526,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u121 Z2128 121),Z6756,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3422,(R Z7691 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z780,Z4934,Z780,Z780⟩,⟨(R u65 Z1692 65),Z5666,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2524 57),Z6912,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4044 u60 60) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z4975,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1732,(R Z5703 u60 60),Z1732,Z1732⟩,⟨(R u116 Z2602 116),Z6986,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z267,Z4422,Z267,Z267⟩,⟨Z1041,(R Z5256 u60 60),Z1041,Z1041⟩,⟨Z1874,(R Z5990 u28 28),Z1874,Z1874⟩,⟨Z2821,Z7227,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z368 71),Z4675,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1209 84),Z5404,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2022 71),(R Z6494 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7469,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z649,(R (R Z4836 u60 60) u76 76),Z649,Z649⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R Z5579 u60 60),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6801,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3495,(R Z7762 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4116 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z892 84),(R Z5010 u60 60),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1758,Z5763,Z1758,Z1758⟩,⟨Z2658,(R Z7054 u74 74),Z2658,Z2658⟩⟩,⟨⟨Z295,Z4490,Z295,Z295⟩,⟨Z1075,(R Z5310 u60 60),Z1075,Z1075⟩,⟨Z1920,(R Z6118 u74 74),Z1920,Z1920⟩,⟨(R u127 Z2860 127),Z7284,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4723 u60 60),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u57 Z1239 57),(R Z5447 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2054,Z6634,Z2054,Z2054⟩,⟨Z3322,Z7552,Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R (R Z4861 u76 76) u112 112),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5611,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6843 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4271,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z935,Z5042,Z935,Z935⟩,⟨(R u107 Z1796 107),(R Z5786 u60 60),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u116 Z2709 116),(R Z7101 u74 74),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4539,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1121,(R Z5350 u60 60),Z1121,Z1121⟩,⟨Z1956,Z6214,Z1956,Z1956⟩,⟨(R u116 Z2911 116),(R Z7355 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z496,(R Z4771 u76 76),Z496,Z496⟩,⟨Z1288,Z5495,Z1288,Z1288⟩,⟨(R u57 Z2089 57),(R (R Z6738 u28 28) u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3380,Z7637,Z3380,Z3380⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4891 u76 76),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u95 Z1641 95),(R Z5645 u60 60),(R u95 Z1641 95),(R u95 Z1641 95)⟩,⟨Z2463,(R Z6893 u74 74),Z2463,Z2463⟩,Z3694⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4342 u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1007 84),(R Z5233 u60 60),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u116 Z1850 116),(R (R Z5845 u60 60) u112 112),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2764,(R Z7162 u74 74),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z336 7),Z4631,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z5376,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),Z6374,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),Z7423,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z609,(R Z4794 u76 76),Z609,Z609⟩,⟨(R u95 Z1379 95),(R Z5530 u60 60),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6763,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3428,Z7712,Z3428,Z3428⟩⟩,⟨⟨Z798,Z4940,Z798,Z798⟩,⟨(R u65 Z1700 65),(R Z5670 u60 60),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z6926,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4076,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z4981,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1741,Z5714,Z1741,Z1741⟩,⟨Z2630,(R Z6996 u28 28),Z2630,Z2630⟩⟩,⟨⟨Z271,(R Z4462 u60 60),Z271,Z271⟩,⟨Z1051,Z5273,Z1051,Z1051⟩,⟨Z1895,Z6010,Z1895,Z1895⟩,⟨Z2829,Z7242,Z2829,Z2829⟩⟩,⟨⟨Z387,(R Z4686 u60 60),Z387,Z387⟩,⟨(R u84 Z1219 84),Z5409,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2035,Z6530,Z2035,Z2035⟩,⟨(R u127 (R u95 Z3257 95) 127),(R Z7491 u28 28),(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨Z653,(R (R Z4842 u76 76) u112 112),Z653,Z653⟩,⟨(R u95 Z1484 95),Z5588,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2310,Z6813,Z2310,Z2310⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4224,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z899,Z5017,Z899,Z899⟩,⟨Z1762,(R Z5768 u112 112),Z1762,Z1762⟩,⟨(R u116 Z2695 116),(R Z7063 u74 74),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4501,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1082,Z5328,Z1082,Z1082⟩,⟨Z1924,(R Z6142 u74 74),Z1924,Z1924⟩,⟨(R u127 Z2868 127),Z7300,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z450,(R Z4736 u76 76),Z450,Z450⟩,⟨(R u57 Z1250 57),Z5451,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2062,(R Z6713 u74 74),Z2062,Z2062⟩,⟨Z3327,(R Z7578 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z714 7),(R Z4865 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5626,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2403,Z6864,Z2403,Z2403⟩,Z3644⟩⟩,⟨⟨⟨Z88,Z4291,Z88,Z88⟩,⟨Z943,(R Z5049 u60 60),Z943,Z943⟩,⟨(R u107 Z1808 107),Z5823,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u116 Z2713 116),(R (R Z7129 u28 28) u74 74),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4548 u60 60),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1127 u94 94),(R Z5356 u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1963,Z6242,Z1963,Z1963⟩,⟨Z2920,Z7370,Z2920,Z2920⟩⟩,⟨⟨(R Z517 u43 43),(R Z4778 u76 76),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5504 u60 60),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6743 u74 74),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3386,(R Z7647 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z768,(R (R Z4899 u60 60) u76 76),Z768,Z768⟩,⟨Z1652,Z5655,Z1652,Z1652⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6898 u74 74),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3753⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4363 u60 60),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5240 u112 112),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 Z1854 116),(R Z5855 u60 60),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2770 u125 125),Z7181,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4642 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R Z5380 u60 60),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),Z6398,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R Z7434 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z621,(R Z4801 u76 76),Z621,Z621⟩,⟨Z1421,Z5547,Z1421,Z1421⟩,⟨(R (R Z2187 u74 74) u110 110),Z6779,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3445,Z7722,Z3445,Z3445⟩⟩,⟨⟨(R Z808 u112 112),(R Z4945 u112 112),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1706,Z5683,Z1706,Z1706⟩,⟨(R u121 Z2548 121),Z6939,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4096 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z871,(R Z4989 u60 60),Z871,Z871⟩,⟨Z1749,(R Z5730 u60 60),Z1749,Z1749⟩,⟨(R u116 Z2642 116),Z7017,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z287,Z4473,Z287,Z287⟩,⟨Z1058,(R Z5292 u112 112),Z1058,Z1058⟩,⟨Z1902,Z6046,Z1902,Z1902⟩,⟨(R Z2849 u63 63),(R Z7251 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4699,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1223,(R Z5415 u60 60),Z1223,Z1223⟩,⟨Z2042,(R Z6550 u28 28),Z2042,Z2042⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7512 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4846 u76 76),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5593,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6823,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4231,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z904 84),Z5030,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1768,Z5774,Z1768,Z1768⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z7072 u28 28) u74 74),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4506 u60 60),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5338 u60 60),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1937,(R Z6166 u74 74),Z1937,Z1937⟩,⟨Z2888,(R Z7322 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z457,(R Z4743 u76 76),Z457,Z457⟩,⟨(R u121 Z1270 121),(R Z5471 u60 60),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2075,Z6719,Z2075,Z2075⟩,⟨Z3355,(R Z7591 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z733 71),(R Z4880 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z5632 u112 112),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6884 u74 74),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4305 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,Z5196,Z969,Z969⟩,⟨Z1822,Z5832,Z1822,Z1822⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7134 u28 28) u74 74),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z328 71),Z4566,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z5360,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1972 u110 110),Z6306,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2924,Z7385,Z2924,Z2924⟩⟩,⟨⟨(R u107 Z538 107),(R Z4784 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5519 u60 60),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6751,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3413,Z7673,Z3413,Z3413⟩⟩,⟨⟨Z776,Z4925,Z776,Z776⟩,⟨(R u1 Z1666 1),Z5660,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z6906,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4396 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5245 u60 60),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5866 u60 60),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u126 Z2806 126),Z7197,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4650 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1191,Z5394,Z1191,Z1191⟩,⟨(R u71 Z2007 71),Z6418,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7445 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z629,(R Z4823 u76 76),Z629,Z629⟩,⟨(R u84 Z1429 84),(R Z5564 u60 60),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6785,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3471,(R Z7745 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z814 1),Z4949,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1718,(R Z5690 u112 112),Z1718,Z1718⟩,⟨Z2560,Z6953,Z2560,Z2560⟩,(R Z4002 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35028 ok35028)
