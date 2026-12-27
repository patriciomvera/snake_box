import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s32573 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9328721944) (lf 936849888703545382) (lf 90117)) (node (lf 55528894341157) (lf 774704900767711256) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416071) (lf 1116987273641525292) (lf 5436416071) (lf 5436416071)) (node (lf 893005) (lf 999913474740699216) (lf 893005) (lf 893005))) (node (node (lf 7527046280383705464964) (lf 126452897726504) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 119852807929880) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 8486340043499488362550) (lf 1712209) (lf 1712209)) (node (lf 141303956299993) (lf 96768029491236) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 47830836387863) (lf 981884780365135883) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642841255) (lf 1116978477548503068) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 8412634137495366893632) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473693) (lf 7010438364923710062604) (lf 3473693) (lf 3473693))) (node (node (lf 846763051944411276) (lf 8456306699) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 1026926274868150312) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 1117012562409111638) (lf 15504007331) (lf 15504007331)) (node (lf 3391835) (lf 7305658333195195957270) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335443) (lf 9060728856) (lf 7969930285327948841008) (lf 1335443)) (node (lf 819750800901554310) (lf 125351036780568) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698537163) (lf 9150620983040286703660) (lf 14698537163) (lf 14698537163)) (node (lf 69826438291503) (lf 84672327663636) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1302663) (lf 94567328825388) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 125352782102552) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 8486421108292781178934) (lf 1728595) (lf 1728595)) (node (lf 1711434936395595868) (lf 118758396592166) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1261056275853262868) (lf 102260353220619) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1531963) (lf 1008892086894460956) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 112155958018120) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522861) (lf 6272640659568023879692) (lf 3522861) (lf 3522861))) (node (node (lf 12819095707) (lf 119856096297046) (lf 12819095707) (lf 12819095707)) (node (lf 106115557105825) (lf 1117004865827602472) (lf 106115557105825) (lf 106115557105825)) (node (lf 6912794663) (lf 1026940570264436826) (lf 6912794663) (lf 6912794663)) (node (lf 3457393) (lf 828750302701420570) (lf 3457393) (lf 3457393)))) (node (node (node (lf 188423) (lf 85771235688476) (lf 8191291221909447508030) (lf 188423)) (node (lf 12550774955) (lf 126450682724376) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323595) (lf 105561572507700) (lf 130306155323595) (lf 130306155323595)) (node (lf 974931) (lf 96767089967126) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 102263909990452) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 7084324429206577840156) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775721031) (lf 864793387868880954) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 13289062470) (lf 3318163) (lf 3318163))) (node (node (lf 120409073868947) (lf 918839882200645643) (lf 120409073868947) (lf 120409073868947)) (node (lf 846779546229620890) (lf 105557411659816) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690018385) (lf 1117012562409111624) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506491) (lf 7305766414088694906892) (lf 3506491) (lf 3506491))) (node (node (lf 123705863954589) (lf 1026940568519524363) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235326147) (lf 123153758814248) (lf 15235326147) (lf 15235326147)) (node (lf 6913040457) (lf 792710508485935116) (lf 6913040457) (lf 6913040457)) (node (lf 3391869) (lf 7969885237237047148570) (lf 3391869) (lf 3391869)))) (node (node (node (lf 42334217707533) (lf 85770362912779) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068532859376786292772) (lf 1026926274868150296) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5302214727) (lf 8456421428) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 111061009776666) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 126453166161972) (lf 12013723795) (lf 12013723795)) (node (lf 11363716796102272647188) (lf 837755297430192156) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769417) (lf 8412697184591615311930) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195157) (lf 114362497499206) (lf 3195157) (lf 3195157))) (node (node (lf 10478164982626875817996) (lf 9060401224) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 96111964126363120197550110) (lf 1026920777309929512) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709622460577) (lf 8265123241897275113548) (lf 123709622460577) (lf 123709622460577)) (node (lf 3342663) (lf 828747003763834900) (lf 3342663) (lf 3342663))) (node (node (lf 3422904355) (lf 1035953265466703883) (lf 3422904355) (lf 3422904355)) (node (lf 1026932878448541828) (lf 8043600165833586163756) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 598057) (lf 765696607303057434) (lf 598057) (lf 598057)) (node (lf 85770966892568) (lf 8191246169420499304480) (lf 85770966892568) (lf 85770966892568))))) (node (node (node (node (lf 1106053) (lf 119855827861528) (lf 8781505954281794551846) (lf 1106053)) (node (lf 125355869642914) (lf 981870486713761816) (lf 125355869642914) (lf 125355869642914)) (node (lf 5973286981) (lf 981879282807259180) (lf 5973286981) (lf 5973286981)) (node (lf 7315497005) (lf 84671790792716) (lf 7315497005) (lf 7315497005))) (node (node (lf 90119) (lf 136348770959400) (lf 90119) (lf 90119)) (node (lf 4228259887) (lf 8456421400) (lf 4228259887) (lf 4228259887)) (node (lf 6510223437) (lf 8486367065097252634678) (lf 6510223437) (lf 6510223437)) (node (lf 140754200477912) (lf 108862657576996) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 84023517438318590189256710) (lf 1026920779927552054) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 8412634117704157593628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489179290) (lf 8412697187890150195264) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211553) (lf 8781325796003048243212) (lf 3211553) (lf 3211553))) (node (node (lf 2214846487) (lf 981896878281670732) (lf 2214846487) (lf 2214846487)) (node (lf 175926222913568) (lf 112155286896680) (lf 175926222913568) (lf 175926222913568)) (node (lf 107598678076771388835266596) (lf 1117015860944044118) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3539291) (lf 828759098526138390) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409392645) (lf 85764591550475) (lf 999903583229689918) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 94561490010136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 1008906378532012084) (lf 44535388921925) (lf 44535388921925)) (node (lf 909421) (lf 96766955749396) (lf 909421) (lf 909421))) (node (node (lf 1695903) (lf 1008900883859898412) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 774704900767809564) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 1116992771199778870) (lf 1728659) (lf 1728659)) (node (lf 17181802684) (lf 12349423658) (lf 17181802684) (lf 17181802684))) (node (node (lf 50031738724379) (lf 1026922976333217803) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751532957843482) (lf 94561490010152) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364418639) (lf 1035940071326974024) (lf 69825364418639) (lf 69825364418639)) (node (lf 3424565) (lf 828755799320117260) (lf 3424565) (lf 3424565))) (node (node (lf 14966841503) (lf 125353386082390) (lf 14966841503) (lf 14966841503)) (node (lf 141300197630113) (lf 125351037157416) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805726941383) (lf 1026943868799320160) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391859) (lf 6493992588950267789338) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1368199) (lf 85771235803164) (lf 8191327257303536304202) (lf 1368199)) (node (lf 6862972516324592599178) (lf 864791188308672536) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 123151745351732) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 108861718052886) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 4832264203) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 8412490002516081475612) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 9150449853951027707962) (lf 47834326425623) (lf 47834326425623)) (node (lf 3547567) (lf 14899675230) (lf 3547567) (lf 3547567))) (node (node (lf 8043618171440365453450) (lf 981890281211904064) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 119852807651368) (lf 12685107357) (lf 12685107357)) (node (lf 12986944728738600517712) (lf 1117015860944044104) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309887) (lf 8191246158425383026700) (lf 3309887) (lf 3309887))) (node (node (lf 123708011454621) (lf 1117012562409111563) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161633475) (lf 1117019159478976552) (lf 14161633475) (lf 14161633475)) (node (lf 843817) (lf 909804098797781004) (lf 843817) (lf 843817)) (node (lf 3506557) (lf 8191093047033168429088) (lf 3506557) (lf 3506557)))) (node (node (node (lf 81000834017446539126980612) (lf 9328558120) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 112155286896664) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1117012562409111604) (lf 7449731143) (lf 7449731143)) (node (lf 8523800679) (lf 91270202834976) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 8456142859) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 864776896133988380) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950553) (lf 1008908579568877626) (lf 16711950553) (lf 16711950553)) (node (lf 3277079) (lf 114362765934666) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397517) (lf 123154362794056) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405487) (lf 864793387331960872) (lf 106115691405487) (lf 106115691405487)) (node (lf 1013431976446263456) (lf 8412724216084984234060) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375437) (lf 7969732111551181389844) (lf 3375437) (lf 3375437))) (node (node (lf 15235063971) (lf 125353386295396) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 864785691287486508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906463915) (lf 999883787524096026) (lf 15906463915) (lf 15906463915)) (node (lf 2684551179) (lf 8781587015776552484896) (lf 2684551179) (lf 2684551179))))) (node (node (node (node (lf 1597573) (lf 123151744958475) (lf 909828291207708714) (lf 1597573)) (node (lf 1368103) (lf 85770362912792) (lf 1368103) (lf 1368103)) (node (lf 12175202411205714526218) (lf 8412697176895033917484) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15906676941) (lf 93467883945996) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187979) (lf 94561490010123) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 1117012562409111576) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 981884780365283382) (lf 123709085573325) (lf 123709085573325)) (node (lf 140754200232120) (lf 93469628776486) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 100065692762246) (lf 100064618856502) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653868811560468630) (lf 1008892084881113116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 8486511185782886891584) (lf 6241869853) (lf 6241869853)) (node (lf 3227943) (lf 7010456379322219577356) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 1026932874555457612) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 125351037042728) (lf 106115691389105) (lf 106115691389105)) (node (lf 129757741858980) (lf 126452293746774) (lf 129757741858980) (lf 129757741858980)) (node (lf 3408225) (lf 7969849206241004863510) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630683653) (lf 85771235524636) (lf 1071965575314260038) (lf 4630683653)) (node (lf 3288670245) (lf 1008900880973791256) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 102259413696564) (lf 44535388872717) (lf 44535388872717)) (node (lf 909361) (lf 111060607123476) (lf 909361) (lf 909361))) (node (node (lf 2214731789) (lf 1116987273641295883) (lf 2214731789) (lf 2214731789)) (node (lf 4362477609) (lf 85766739132444) (lf 4362477609) (lf 4362477609)) (node (lf 14564352149) (lf 9150566945342316298294) (lf 14564352149) (lf 14564352149)) (node (lf 14093884496544902398014) (lf 118758665027626) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 87421711769747) (lf 1035930178205564986) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916399648923) (lf 94563771711528) (lf 103916399648923) (lf 103916399648923)) (node (lf 123160269373646) (lf 123151745466440) (lf 123160269373646) (lf 123160269373646)) (node (lf 3359031) (lf 7969759128750899150860) (lf 3359031) (lf 3359031))) (node (node (lf 53328528777241) (lf 126453166162006) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602264933327044768) (lf 1008926169741606952) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1108016365720846534) (lf 9150621013826612281444) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408249) (lf 7010528444612839030810) (lf 3408249) (lf 3408249)))) (node (node (node (lf 221195) (lf 1008892087766876188) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 100064014286872) (lf 24741897609229) (lf 24741897609229)) (node (lf 936861435992506508) (lf 8456306740) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023603) (lf 122055857782806) (lf 2023603) (lf 2023603))) (node (node (lf 5570207763) (lf 9328836660) (lf 5570207763) (lf 5570207763)) (node (lf 12550856883) (lf 918820090991247388) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 1035930175722291258) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326221) (lf 118760007204926) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236557) (lf 1035933474257109003) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 136347495333928) (lf 1564735) (lf 1564735)) (node (lf 12986944727638820388896) (lf 1117019159478976584) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440961) (lf 5682272796012252938260) (lf 3440961) (lf 3440961))) (node (node (lf 1008911880453079196) (lf 119856096591962) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 55530505183301) (lf 837764092583641132) (lf 55530505183301) (lf 55530505183301)) (node (lf 991333) (lf 999876090942701580) (lf 991333) (lf 991333)) (node (lf 3408255) (lf 7969786161343779700768) (lf 3408255) (lf 3408255)))) (node (node (node (lf 112710479126669) (lf 105557411561483) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577765) (lf 125351037042712) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 123153758814260) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 107762877497376) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004497941) (lf 837769595577647158) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 8486367050803601473564) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 918839882200711232) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490073) (lf 122060286967896) (lf 3490073) (lf 3490073))) (node (node (lf 103914386186381) (lf 125353654517832) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015911309487) (lf 1008908577555300392) (lf 105015911309487) (lf 105015911309487)) (node (lf 1859683) (lf 8486529206778466173004) (lf 1859683) (lf 1859683)) (node (lf 3539277) (lf 7674755343157132083220) (lf 3539277) (lf 3539277))) (node (node (lf 12013887651) (lf 1117019159478976523) (lf 12013887651) (lf 12013887651)) (node (lf 113263053914246) (lf 8486367059599694495788) (lf 113263053914246) (lf 113263053914246)) (node (lf 15235375275) (lf 936836691678330912) (lf 15235375275) (lf 15235375275)) (node (lf 9328558104) (lf 7010528450110397169700) (lf 9328558104) (lf 9328558104))))) (node (node (node (node (lf 1597575) (lf 126450682494987) (lf 936849889374634032) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 4832165912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 8486511174787770613804) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523735143) (lf 108861046964236) (lf 8523735143) (lf 8523735143))) (node (node (lf 1695889) (lf 837764092583575563) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 1117015860944044056) (lf 12819243183) (lf 12819243183)) (node (lf 114912791199888) (lf 1116992771199664182) (lf 114912791199888) (lf 114912791199888)) (node (lf 1007725) (lf 107763280150566) (lf 1007725) (lf 1007725))) (node (node (lf 48929945346069) (lf 102259413696523) (lf 48929945346069) (lf 48929945346069)) (node (lf 136352328261814) (lf 9150566931048665137180) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 1026926276613275712) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 6272613637970259607564) (lf 3391789) (lf 3391789))) (node (node (lf 10805829783) (lf 1117004867103031372) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744817) (lf 981896874993221672) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892455) (lf 9150593986731289870426) (lf 1892455) (lf 1892455)) (node (lf 3539297) (lf 8191291199919214952470) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074183301) (lf 837755296490422283) (lf 1071971072872398928) (lf 11074183301)) (node (lf 102816082665643) (lf 112155286732824) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344827939109294114947084) (lf 105557948629044) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1657385143260282928) (lf 84672461881366) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 5436088337) (lf 100064618266676) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 1035913683047612444) (lf 106114751766673) (lf 106114751766673)) (node (lf 14497235092) (lf 8486529194683838267446) (lf 14497235092) (lf 14497235092)) (node (lf 17248821441) (lf 118759067680816) (lf 17248821441) (lf 17248821441))) (node (node (lf 120407060603027) (lf 102263037575179) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816351084699) (lf 1035922479140667432) (lf 102816351084699) (lf 102816351084699)) (node (lf 123160269275294) (lf 8456421448) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359035) (lf 882806691430170636) (lf 3359035) (lf 3359035))) (node (node (lf 87046200935750735069642768) (lf 8456421387) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6644392003) (lf 119855223881768) (lf 6644392003) (lf 6644392003)) (node (lf 1108016365720617126) (lf 14899126366) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539321) (lf 7674638252865355120666) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1269899) (lf 1116978477548142599) (lf 1269899) (lf 1269899)) (node (lf 59926672416805) (lf 105557948629016) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 119852807929908) (lf 1695823) (lf 1695823)) (node (lf 135255098540210) (lf 12349292570) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10403094675) (lf 125351036878859) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 1116978477548339228) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348761) (lf 8412634134196832010298) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260687) (lf 114362363281476) (lf 3260687) (lf 3260687))) (node (node (lf 51129505521677) (lf 105562176995392) (lf 51129505521677) (lf 51129505521677)) (node (lf 69823350956087) (lf 100060390408232) (lf 69823350956087) (lf 69823350956087)) (node (lf 141302345490641) (lf 1008918473160179788) (lf 141302345490641) (lf 141302345490641)) (node (lf 3547567) (lf 7010438369321756573716) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 123154363039840) (lf 2617548835) (lf 2617548835)) (node (lf 15369609413) (lf 1008900880973856812) (lf 15369609413) (lf 15369609413)) (node (lf 8120999977) (lf 909809595953266710) (lf 8120999977) (lf 8120999977)) (node (lf 9059893259) (lf 7674701306558673305632) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 112711552835717) (lf 9060401192) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 981896874993221656) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 136347898544180) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 118757993938976) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 918834388870463542) (lf 10537312389) (lf 10537312389)) (node (lf 135802505339063) (lf 85767678918684) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584816600607743361050) (lf 1026926274868215872) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293467) (lf 7231790286609372577804) (lf 3293467) (lf 3293467))) (node (node (lf 103914386137229) (lf 136347495497739) (lf 103914386137229) (lf 103914386137229)) (node (lf 864796144299327646) (lf 105557948629032) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15369789635) (lf 1117004866230616140) (lf 15369789635) (lf 15369789635)) (node (lf 3424599) (lf 7969714098252183502870) (lf 3424599) (lf 3424599))) (node (node (lf 55528894275619) (lf 126453166358630) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453701) (lf 94563771940908) (lf 44535120453701) (lf 44535120453701)) (node (lf 129757540335786) (lf 936857581996605510) (lf 129757540335786) (lf 129757540335786)) (node (lf 102258473893899) (lf 8191147092427720228900) (lf 102258473893899) (lf 102258473893899)))))) (node (node (node (node (node (lf 155659) (lf 112155286503435) (lf 999900283486847014) (lf 155659)) (node (lf 125905692565667) (lf 85765396856856) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286983) (lf 94566456295468) (lf 5973286983) (lf 5973286983)) (node (lf 892973) (lf 1071971068376105040) (lf 892973) (lf 892973))) (node (node (lf 7527046286980976582794) (lf 126450682626059) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709974640019669132) (lf 123151745466392) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465225) (lf 9150422830154240180278) (lf 5436465225) (lf 5436465225)) (node (lf 141303956299961) (lf 12349374500) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 47832447000599) (lf 981884783653765174) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 85770363273244) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 9150503900445091135552) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490077) (lf 7674521151578461880332) (lf 3490077) (lf 3490077))) (node (node (lf 846764701413179532) (lf 9329164360) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 175926223028272) (lf 1035933474257109032) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859779) (lf 119855223881814) (lf 1859779) (lf 1859779)) (node (lf 3440987) (lf 8191102048734865047574) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 8455913483) (lf 8191327243009885143088) (lf 1597587)) (node (lf 1035923583015338118) (lf 126450682626072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698504387) (lf 1116987274044571692) (lf 14698504387) (lf 14698504387)) (node (lf 16040911055) (lf 87970862596116) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433735) (lf 981879282806915083) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 1117019159478976536) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 9150503894947532996662) (lf 6107619411) (lf 6107619411)) (node (lf 2105581) (lf 122056931524646) (lf 2105581) (lf 2105581))) (node (node (lf 1261056276323049494) (lf 102263910219834) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 34638576050203) (lf 8486529180390187106332) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701903) (lf 981896874993221704) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211569) (lf 7305658327697637818380) (lf 3211569) (lf 3211569))) (node (node (lf 14966579355) (lf 123154362794070) (lf 14966579355) (lf 14966579355)) (node (lf 106115288670369) (lf 112158642372648) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808136231) (lf 9150621008329054142554) (lf 61029808136231) (lf 61029808136231)) (node (lf 3482023) (lf 7674566195271317061658) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 918820090991050763) (lf 8191327250706466537534) (lf 319495)) (node (lf 11745452195) (lf 136347495333912) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082829) (lf 112155286896692) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 12349259798) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 105557411659787) (lf 14026940557) (lf 14026940557)) (node (lf 105564995960976) (lf 774704902646890524) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232775720983) (lf 8043645209526441345082) (lf 52232775720983) (lf 52232775720983)) (node (lf 3449251) (lf 13557497930) (lf 3449251) (lf 3449251))) (node (node (lf 6862900449933387776138) (lf 105562176667712) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855786745484361882) (lf 4832264232) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690018337) (lf 119855223881800) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522875) (lf 8191210129628363997196) (lf 3522875) (lf 3522875))) (node (node (lf 123708011454623) (lf 1026940571136852058) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624729795) (lf 1035953265466703912) (lf 13624729795) (lf 13624729795)) (node (lf 6913040425) (lf 101164466003980) (lf 6913040425) (lf 6913040425)) (node (lf 3416479) (lf 7674755346455666966554) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42334217805837) (lf 94560953106443) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532859376786292748) (lf 1035933474257109016) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6375989323) (lf 1008926169741606964) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 114359544709146) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161207443) (lf 136347495333899) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461588500) (lf 8043618171436002656284) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332287234073) (lf 9150566947541339553850) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227925) (lf 118760544075846) (lf 3227925) (lf 3227925))) (node (node (lf 10478164980977407000588) (lf 5771952139) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 96114251527134608588390430) (lf 1035927976698888232) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 141302345441441) (lf 8412697194487219961932) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195211) (lf 6493974571253223391252) (lf 3195211) (lf 3195211))) (node (node (lf 11208532131) (lf 1035953267949748324) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 8412535047308448284716) (lf 1630279) (lf 1630279)) (node (lf 8120770601) (lf 909811794976522266) (lf 8120770601) (lf 8120770601)) (node (lf 85763786211339) (lf 7674755349754201849888) (lf 85763786211339) (lf 85763786211339))))) (node (node (node (node (lf 1138821) (lf 119852807421963) (lf 8191246172719034187814) (lf 1138821)) (node (lf 125355399856260) (lf 1026906483658555416) (lf 125355399856260) (lf 125355399856260)) (node (lf 5973352521) (lf 1008900880974135340) (lf 5973352521) (lf 5973352521)) (node (lf 1941733) (lf 87970325725196) (lf 1941733) (lf 1941733))) (node (node (lf 253963) (lf 9060728872) (lf 253963) (lf 253963)) (node (lf 3154468903) (lf 1008926169741606936) (lf 3154468903) (lf 3154468903)) (node (lf 6510223433) (lf 9150449851752004452406) (lf 6510223433) (lf 6510223433)) (node (lf 140754200477880) (lf 114360215797796) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 84023517546408279781031942) (lf 1035927976698888203) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 8486421093999130017820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410617757850) (lf 8486484164185122619456) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244321) (lf 6051225687487578062860) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 1008918473160097803) (lf 6375612447) (lf 6375612447)) (node (lf 106115691421881) (lf 5771952168) (lf 106115691421881) (lf 106115691421881)) (node (lf 125909316706469) (lf 123153758814294) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 7969786155846221561878) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 774704900767711243) (lf 1071961177267748926) (lf 2483134469)) (node (lf 26940786663461) (lf 864785690750451736) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 1026920777309929524) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449976913) (lf 12349243412) (lf 7449976913) (lf 7449976913))) (node (node (lf 1695919) (lf 1026915282369413164) (lf 1695919) (lf 1695919)) (node (lf 35737416605737) (lf 85765396955164) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569923) (lf 8265123229802647207990) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 104465013653546) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85231410240267290920763402) (lf 1026922978950807610) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104749883086422042) (lf 819749693805658152) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105784551419033653416149022) (lf 1117004865827602504) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473717) (lf 7010528436916257636364) (lf 3473717) (lf 3473717))) (node (node (lf 1318945) (lf 125353654517846) (lf 1318945) (lf 1318945)) (node (lf 7121298999747529801888) (lf 126450683002920) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 135805726941351) (lf 9150621011627589025888) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506547) (lf 828752501724708890) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1630343) (lf 981870486713761803) (lf 8191327260602071187536) (lf 1630343)) (node (lf 1417261) (lf 100060390408216) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 125351037042740) (lf 130306155323533) (lf 130306155323533)) (node (lf 111830139851395718072385586) (lf 111060741341206) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 112155286732811) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 9150359765465805717532) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 102260353335354) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 15973417070) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539877081226) (lf 1008911876090232843) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559213) (lf 123151745187880) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517664) (lf 123153758814280) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3350935) (lf 8781541968785162420236) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454609) (lf 1117012563684425818) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235375299) (lf 126452293746728) (lf 15235375299) (lf 15235375299)) (node (lf 8121016393) (lf 936825696159399948) (lf 8121016393) (lf 8121016393)) (node (lf 3539325) (lf 8191102054232423186464) (lf 3539325) (lf 3539325)))) (node (node (node (lf 86321394720901) (lf 100064618266664) (lf 86321394720901) (lf 86321394720901)) (node (lf 95119232770189) (lf 5771952152) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 119855223881780) (lf 7449862223) (lf 7449862223)) (node (lf 8523800663) (lf 96767761055776) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 9329164340) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 8043645193033766928412) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16644833497) (lf 9150620990736868098106) (lf 16644833497) (lf 16644833497)) (node (lf 3326231) (lf 118760812511306) (lf 3326231) (lf 3326231))) (node (node (lf 103914654638235) (lf 123154631229512) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691405471) (lf 102259413696552) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564909216) (lf 8486511192379956658252) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3391821) (lf 7453367392674450538516) (lf 3391821) (lf 3391821))) (node (node (lf 11476983971) (lf 125352782102539) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 8043645201829859950636) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040878283) (lf 101165808181280) (lf 16040878283) (lf 16040878283)) (node (lf 94560952975371) (lf 8191327234213792120864) (lf 94560952975371) (lf 94560952975371))))) (node (node (node (node (lf 1138823) (lf 125353386082328) (lf 936849888971980842) (lf 1138823)) (node (lf 56628540153895) (lf 94560953106456) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175256455500754599946) (lf 8486484153190006341676) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676909) (lf 96766418878476) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187975) (lf 94567328546860) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 119855223881752) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 1008906378532159542) (lf 123709085556881) (lf 123709085556881)) (node (lf 1040507) (lf 96768163708966) (lf 1040507) (lf 1040507))) (node (node (lf 100066162565254) (lf 100064014286859) (lf 100066162565254) (lf 100066162565254)) (node (lf 136902151184567) (lf 1116978477548617756) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321741) (lf 9150593972437638709312) (lf 6510321741) (lf 6510321741)) (node (lf 3309863) (lf 7453178237092054122508) (lf 3309863) (lf 3309863))) (node (node (lf 6375596055) (lf 1035940071326973963) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 126450682888232) (lf 106115691389089) (lf 106115691389089)) (node (lf 125909249589412) (lf 136347898544214) (lf 125909249589412) (lf 125909249589412)) (node (lf 3440993) (lf 7674737329858134196246) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000375941) (lf 819740903148535836) (lf 936859785516154954) (lf 10000375941)) (node (lf 1400875) (lf 1026915279751708696) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 981886979388424244) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449747505) (lf 114359142055956) (lf 7449747505) (lf 7449747505))) (node (node (lf 3288473613) (lf 1116987274916986924) (lf 3288473613) (lf 3288473613)) (node (lf 4362477585) (lf 981870486713860124) (lf 4362477585) (lf 4362477585)) (node (lf 14161584277) (lf 8486511180285328752694) (lf 14161584277) (lf 14161584277)) (node (lf 14093884496544365527102) (lf 12349472816) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 102815008792731) (lf 1116994970222805003) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399583387) (lf 981879282806915112) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008928926708908190) (lf 125351037157448) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408183) (lf 8191120057635816423436) (lf 3408183) (lf 3408183))) (node (node (lf 53328528777233) (lf 136348502523990) (lf 53328528777233) (lf 53328528777233)) (node (lf 9445602263833815416992) (lf 1026940568519524392) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1108016365720846502) (lf 1035953267077333092) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424633) (lf 7453250302382673575962) (lf 3424633) (lf 3424633)))) (node (node (node (lf 352267) (lf 1026906483658555403) (lf 352267) (lf 352267)) (node (lf 59926403964965) (lf 864793387331960856) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062963875027697804) (lf 1008918473160097844) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859795) (lf 87971265249306) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 119852807651339) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 981870486713958428) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 1116994970222919738) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 122058542137406) (lf 3162383) (lf 3162383))) (node (node (lf 15944730714125) (lf 1035933476740448320) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 8456142888) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025179345) (lf 126452293746760) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473729) (lf 5903633724897170210836) (lf 3473729) (lf 3473729))) (node (node (lf 8265006124671624773776) (lf 1026943867054456843) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13758931139) (lf 864785690750517292) (lf 13758931139) (lf 13758931139)) (node (lf 827465) (lf 1071933685383413772) (lf 827465) (lf 827465)) (node (lf 3441023) (lf 8781442900588476366880) (lf 3441023) (lf 3441023)))) (node (node (node (lf 112711552868493) (lf 105562444922920) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511117) (lf 126450682888216) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730831) (lf 1117018059967332404) (lf 16040730831) (lf 16040730831)) (node (lf 7986667575) (lf 108862389141536) (lf 7986667575) (lf 7986667575))) (node (node (lf 29138736029701) (lf 100064618414134) (lf 29138736029701) (lf 29138736029701)) (node (lf 101717107957911) (lf 9150449837458353291292) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961290) (lf 105558888218688) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162395) (lf 130856380121176) (lf 3162395) (lf 3162395))) (node (node (lf 88521223348365) (lf 126452897726536) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309471) (lf 1026922976333217832) (lf 105015911309471) (lf 105015911309471)) (node (lf 6913040483) (lf 9150611993433217990732) (lf 6913040483) (lf 6913040483)) (node (lf 3178833) (lf 6272586621870053474326) (lf 3178833) (lf 3178833))) (node (node (lf 15235113123) (lf 1117019160754192486) (lf 15235113123) (lf 15235113123)) (node (lf 126457193447558) (lf 9150449846254446313516) (lf 126457193447558) (lf 126457193447558)) (node (lf 130857723248842) (lf 972867687720615972) (lf 130857723248842) (lf 130857723248842)) (node (lf 100064618266648) (lf 828759099465662500) (lf 100064618266648) (lf 100064618266648))))) (node (node (node (node (lf 1204363) (lf 126453166161944) (lf 999900284157935664) (lf 1204363)) (node (lf 100617059360931) (lf 112155286634520) (lf 100617059360931) (lf 100617059360931)) (node (lf 13758980291) (lf 9150593961442522431532) (lf 13758980291) (lf 13758980291)) (node (lf 8523735119) (lf 111060070252556) (lf 8523735119) (lf 8523735119))) (node (node (lf 1302667) (lf 864785690750451723) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 123153758814232) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 100064014434358) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007709) (lf 108862791794726) (lf 1007709) (lf 1007709))) (node (node (lf 48930482233367) (lf 102263910105146) (lf 48930482233367) (lf 48930482233367)) (node (lf 16644513974) (lf 8412724189696705167388) (lf 16644513974) (lf 16644513974)) (node (lf 53332690034775) (lf 9150620994035402981440) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440941) (lf 828750301761896460) (lf 3440941) (lf 3440941))) (node (node (lf 12819112095) (lf 112158642372619) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744801) (lf 1008918473160097832) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913024039) (lf 1008926171754922074) (lf 6913024039) (lf 6913024039)) (node (lf 3424613) (lf 8191327228716233981974) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221666949) (lf 837755301926486044) (lf 999917876880851032) (lf 13221666949)) (node (lf 11745468587) (lf 5771788312) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939107644646129676) (lf 981890277923356724) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958547) (lf 87970996813846) (lf 958547) (lf 958547))) (node (node (lf 5436219409) (lf 100059182432267) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912544912) (lf 1116978477548240924) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 118761350267028) (lf 9150620988537844842550) (lf 118761350267028) (lf 118761350267028)) (node (lf 141303889002688) (lf 122057602613296) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 120409073885339) (lf 102263910547514) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844221098) (lf 1116987273641295912) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610177917086) (lf 1008926169741606984) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391803) (lf 909828289194442764) (lf 3391803) (lf 3391803))) (node (node (lf 87046201075363972919787536) (lf 9329164374) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13356277955) (lf 1026943867054456872) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 675616918174089228) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3187075) (lf 999900282681540634) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1400971) (lf 1116978477548142603) (lf 1400971) (lf 1400971)) (node (lf 59926672416781) (lf 105558888153112) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465223) (lf 123151745466420) (lf 5436465223) (lf 5436465223)) (node (lf 991349) (lf 104463939911706) (lf 991349) (lf 991349))) (node (node (lf 12013707411) (lf 125353654517812) (lf 12013707411) (lf 12013707411)) (node (lf 837769598262853778) (lf 819740898920677404) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426882121) (lf 9150503897146556252218) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 118760409858116) (lf 3293455) (lf 3293455))) (node (node (lf 51129237020685) (lf 105561572507659) (lf 51129237020685) (lf 51129237020685)) (node (lf 69823216705591) (lf 918834384642424872) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025113761) (lf 1026932871938097228) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211591) (lf 7674521155976508391444) (lf 3211591) (lf 3211591))) (node (node (lf 2885984291) (lf 123153758814219) (lf 2885984291) (lf 2885984291)) (node (lf 13758931077) (lf 1116987273641361452) (lf 13758931077) (lf 13758931077)) (node (lf 6778593321) (lf 936831193717538838) (lf 6778593321) (lf 6778593321)) (node (lf 85770966892555) (lf 7969849211738563002400) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 112711552966797) (lf 119852807553035) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 1008918473160097816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972615) (lf 837769591081353270) (lf 14966972615) (lf 14966972615)) (node (lf 136356019617974) (lf 122056528871456) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 85771907383428) (lf 100064618528822) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107859607) (lf 1008892084880998428) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825607806998102042) (lf 1035933474257174592) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3375389) (lf 7453151215494289850380) (lf 3375389) (lf 3375389))) (node (node (lf 720662262378037388) (lf 136348770959432) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 864796144299262110) (lf 105558888153128) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789603) (lf 1008926169741606998) (lf 15369789603) (lf 15369789603)) (node (lf 3490135) (lf 6272631657866327261206) (lf 3490135) (lf 3490135))) (node (node (lf 29140078370853) (lf 136347898544139) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964805) (lf 981879282807144492) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857051963562) (lf 936857582399258694) (lf 130857051963562) (lf 130857051963562)) (node (lf 102263909990424) (lf 828759099599880230) (lf 102263909990424) (lf 102263909990424)))))) (node (node (node (node (node (lf 286739) (lf 9060401176) (lf 1071957877524906022) (lf 286739)) (node (lf 125905692565637) (lf 85766739034136) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 8043699245025388494892) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693645) (lf 81373255860236) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046286980775231620) (lf 126453166161960) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488437388) (lf 125351037157400) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395977) (lf 864791188845625398) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775325369) (lf 104464611000356) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 47832447049751) (lf 1008906378532012043) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322647) (lf 8043699236229295472668) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489244874) (lf 981890277923536960) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522845) (lf 7969669056758351577100) (lf 3522845) (lf 3522845))) (node (node (lf 1302559) (lf 112155958018059) (lf 1302559) (lf 1302559)) (node (lf 175926223028256) (lf 1116998268757737512) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859747) (lf 1026943867054456918) (lf 1859747) (lf 1859747)) (node (lf 3473755) (lf 7674611229068567592982) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597603) (lf 9329164312) (lf 891817192172601406) (lf 1597603)) (node (lf 1035927981061849222) (lf 136347495235608) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043708269824413548682) (lf 100060390408244) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 90169885884436) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695879) (lf 981879286095626284) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 126452293746712) (lf 16040452263) (lf 16040452263)) (node (lf 1794259) (lf 981884780365398070) (lf 1794259) (lf 1794259)) (node (lf 2105533) (lf 130853024677926) (lf 2105533) (lf 2105533))) (node (node (lf 1261056276323049492) (lf 981886979388424203) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 11585104751532957909034) (lf 9150620974244193681436) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451415) (lf 1008918473160097864) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375413) (lf 8191102043237306908684) (lf 3375413) (lf 3375413))) (node (node (lf 12819095703) (lf 123151745466379) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695665) (lf 119852807929896) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526567) (lf 1035947769519194202) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539313) (lf 8191075029336124031002) (lf 3539313) (lf 3539313)))) (node (node (node (lf 581639) (lf 85770967367708) (lf 8191327255104513048646) (lf 581639)) (node (lf 12550791339) (lf 8456142872) (lf 12550791339) (lf 12550791339)) (node (lf 112713566560397) (lf 5771952180) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007667) (lf 104463671476246) (lf 1007667) (lf 1007667))) (node (node (lf 11879587985) (lf 105562444922932) (lf 11879587985) (lf 11879587985)) (node (lf 105564995944592) (lf 8043555121041219354652) (lf 105564995944592) (lf 105564995944592)) (node (lf 48934106488855) (lf 8265006138411358617658) (lf 48934106488855) (lf 48934106488855)) (node (lf 3482023) (lf 13960151120) (lf 3482023) (lf 3482023))) (node (node (lf 8043492070650799079562) (lf 105558888153099) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559227) (lf 112155286732840) (lf 12953559227) (lf 12953559227)) (node (lf 53332689952801) (lf 1026943867054456904) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244351) (lf 8191237151226128269324) (lf 3244351) (lf 3244351))) (node (node (lf 106113677893777) (lf 1035947770123173978) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161600707) (lf 1117018059967332392) (lf 14161600707) (lf 14161600707)) (node (lf 991335) (lf 855760903269236748) (lf 991335) (lf 991335)) (node (lf 3441021) (lf 8781587012478017601562) (lf 3441021) (lf 3441021)))) (node (node (node (lf 80999653353768227677749252) (lf 94567328481320) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532857727317475340) (lf 1116998268757737496) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731147) (lf 1026940568519524404) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 118757591285786) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 136348770959412) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 9150422815860589019164) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 981886981804605498) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211543) (lf 122059079008326) (lf 3211543) (lf 3211543))) (node (node (lf 10478164982626875768844) (lf 9328836680) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 96114251522628260181950494) (lf 1116992771199516712) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 141302345375905) (lf 8486484170782192386124) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260747) (lf 828750302298767380) (lf 3260747) (lf 3260747))) (node (node (lf 11476967587) (lf 1117018059967332363) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 9150404810258172526636) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040960227) (lf 909811795379175450) (lf 16040960227) (lf 16040960227)) (node (lf 85771235328024) (lf 7969930276531855818784) (lf 85771235328024) (lf 85771235328024))))) (node (node (node (node (lf 1204357) (lf 119856096296984) (lf 8191327237512327004198) (lf 1204357)) (node (lf 1026915284114751620) (lf 1035913683047514136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 1116987273641639980) (lf 1663051) (lf 1663051)) (node (lf 1941709) (lf 90169349013516) (lf 1941709) (lf 1941709))) (node (node (lf 385035) (lf 8456044555) (lf 385035) (lf 385035)) (node (lf 4228243499) (lf 1026940568519524376) (lf 4228243499) (lf 4228243499)) (node (lf 53331750363153) (lf 918834384642572342) (lf 53331750363153) (lf 53331750363153)) (node (lf 1153058410315055288) (lf 118758262374436) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 819742003734659206) (lf 1035927979182309430) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 9150503880653881835548) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321755) (lf 9150566950839874437184) (lf 6510321755) (lf 6510321755)) (node (lf 3277089) (lf 6272586616372495335436) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 1008918476045942860) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421873) (lf 119852807815208) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307497435301) (lf 125352782102614) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342687) (lf 855785094336987158) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630618117) (lf 774704907143184412) (lf 909834889216999492) (lf 4630618117)) (node (lf 2751782949) (lf 94562832187416) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 1035927976698888244) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976881) (lf 107762072190996) (lf 7449976881) (lf 7449976881))) (node (node (lf 7600842271574581133446) (lf 1035922479140667403) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288703017) (lf 819740897712603164) (lf 3288703017) (lf 3288703017)) (node (lf 14698569875) (lf 8412697182392592056374) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529118) (lf 108863060230186) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 85232590831888008332066826) (lf 1035930177937129530) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559979) (lf 864785690750451752) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025195727) (lf 112158642372680) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506485) (lf 7305676342096147333132) (lf 3506485) (lf 3506485))) (node (node (lf 53328528793629) (lf 126452897726550) (lf 53328528793629) (lf 53328528793629)) (node (lf 9445602264933595545760) (lf 136347495612456) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143297191) (lf 1035951068054077536) (lf 131407143297191) (lf 131407143297191)) (node (lf 3252619) (lf 828753601236353050) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1138699) (lf 981870490002604060) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 981884780365135896) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 126450682888244) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 114359276273686) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 9060401204) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 864776894657495068) (lf 3557187603) (lf 3557187603)) (node (lf 65426780905495) (lf 1008908577555415098) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178765) (lf 108864402407486) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 1026926274868150283) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 125351036878888) (lf 12953559197) (lf 12953559197)) (node (lf 12986944728738600452128) (lf 1117018059967332424) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3375425) (lf 8191327223218675843084) (lf 3375425) (lf 3375425))) (node (node (lf 864779649745649808) (lf 119855828156506) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8338874188302428700867) (lf 136347898544168) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121016361) (lf 936825696562053132) (lf 8121016361) (lf 8121016361)) (node (lf 3359103) (lf 828755800662294560) (lf 3359103) (lf 3359103)))) (node (node (node (lf 95117487743109) (lf 102258474024971) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460059277) (lf 119852807815192) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448523) (lf 1026943867054456884) (lf 14027448523) (lf 14027448523)) (node (lf 8523800631) (lf 12349341728) (lf 8523800631) (lf 8523800631))) (node (node (lf 29138736029715) (lf 837769595309211702) (lf 29138736029715) (lf 29138736029715)) (node (lf 11437512780695877238806) (lf 8265006121918684200988) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 1035930177333149754) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 118761215164496) (lf 3408153) (lf 3408153))) (node (node (lf 86322065875085) (lf 125353386082376) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372719) (lf 102260353220648) (lf 106115691372719) (lf 106115691372719)) (node (lf 1153045214564843680) (lf 9150593979034708475980) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3457357) (lf 7674728321559367811092) (lf 3457357) (lf 3457357))) (node (node (lf 12013854883) (lf 125353654730852) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 8265006130714777223212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040878251) (lf 909815093511405600) (lf 16040878251) (lf 16040878251)) (node (lf 94567328481304) (lf 6272640672762163413028) (lf 94567328481304) (lf 94567328481304))))) (node (node (node (node (lf 1204359) (lf 125353654517784) (lf 999900283755282474) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 3489988632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 9150566939844758159404) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 12349177868) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302673) (lf 819749693805658123) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 1026943867054456856) (lf 11879702699) (lf 11879702699)) (node (lf 123159329751244) (lf 1026920777310076982) (lf 123159329751244) (lf 123159329751244)) (node (lf 1007707) (lf 12349390886) (lf 1007707) (lf 1007707))) (node (node (lf 819742003734659206) (lf 864793387331960843) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12886417590) (lf 85770363387932) (lf 12886417590) (lf 12886417590)) (node (lf 6510321693) (lf 1008911878103760960) (lf 6510321693) (lf 6510321693)) (node (lf 3195179) (lf 8191048000041778364428) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 1035940073810214988) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744825) (lf 136347495497768) (lf 141300197744825) (lf 141300197744825)) (node (lf 1062975421309026468) (lf 8412724223781565628506) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490145) (lf 7969885235038023893014) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074117765) (lf 819740897712504843) (lf 972891881070067792) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 1116987273641295896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114947140) (lf 1026922976333217844) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893009) (lf 118757188632596) (lf 893009) (lf 893009))) (node (node (lf 5435957261) (lf 94567060717612) (lf 5435957261) (lf 5435957261)) (node (lf 91880723694654925561987088) (lf 1008892084880736284) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564237461) (lf 9150593966940080570422) (lf 14564237461) (lf 14564237461)) (node (lf 17249018081) (lf 104465416306736) (lf 17249018081) (lf 17249018081))) (node (node (lf 120407194837147) (lf 1116994971498381370) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276699) (lf 1008900880973791272) (lf 105015911276699) (lf 105015911276699)) (node (lf 123160269373598) (lf 126450683002952) (lf 123160269373598) (lf 123160269373598)) (node (lf 3424567) (lf 8781415867995595816972) (lf 3424567) (lf 3424567))) (node (node (lf 53330676293661) (lf 136347495612427) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 1035947767908483112) (lf 4765294659) (lf 4765294659)) (node (lf 1071983720075411622) (lf 1117018060370149476) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3449251) (lf 7674611231267590848538) (lf 3449251) (lf 3449251)))) (node (node (node (lf 614411) (lf 1026906486276390940) (lf 614411) (lf 614411)) (node (lf 59926403964941) (lf 102259413696536) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062962225558880396) (lf 1026932871938015284) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859763) (lf 90170288537626) (lf 1859763) (lf 1859763))) (node (node (lf 3422740499) (lf 119856096297012) (lf 3422740499) (lf 3422740499)) (node (lf 12282388627) (lf 1008892084880834588) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348809) (lf 102263037689914) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211535) (lf 108864805060676) (lf 3211535) (lf 3211535))) (node (node (lf 18143888187405) (lf 1116998269764829248) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956091) (lf 837769590141796392) (lf 69823350956091) (lf 69823350956091)) (node (lf 141302345490649) (lf 136347898544200) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506497) (lf 6051207677487115059220) (lf 3506497) (lf 3506497))) (node (node (lf 1008911880453079184) (lf 1035951066443415563) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840311491) (lf 94562832252972) (lf 125907840311491) (lf 125907840311491)) (node (lf 827433) (lf 909808496441638932) (lf 827433) (lf 827433)) (node (lf 3506559) (lf 936849888300892192) (lf 3506559) (lf 3506559)))) (node (node (node (lf 95118293049477) (lf 9060286504) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 136347495497752) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 125352782102580) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 111061412429856) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182728842672787832836) (lf 100064886849590) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015777091751) (lf 864776898818342940) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961242) (lf 981890277923422272) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195163) (lf 5534689831825006821388) (lf 3195163) (lf 3195163))) (node (node (lf 103914654638229) (lf 126450682888203) (lf 103914654638229) (lf 103914654638229)) (node (lf 7084410014100092207262) (lf 1116994970222805032) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504023779) (lf 1026932873683042380) (lf 15504023779) (lf 15504023779)) (node (lf 3359063) (lf 828747003898052630) (lf 3359063) (lf 3359063))) (node (node (lf 8338730055520019054755) (lf 126452897923174) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126457663250566) (lf 864785694911365164) (lf 126457663250566) (lf 126457663250566)) (node (lf 130857723248810) (lf 909820591472197674) (lf 130857723248810) (lf 130857723248810)) (node (lf 100064886702104) (lf 7305703376888051138596) (lf 100064886702104) (lf 100064886702104))))) (node (node (node (node (lf 1335435) (lf 136348502523928) (lf 1071957878195994672) (lf 1335435)) (node (lf 127005875298467) (lf 5771690008) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698520779) (lf 9150611975841031946284) (lf 14698520779) (lf 14698520779)) (node (lf 8523735087) (lf 118756651761676) (lf 8523735087) (lf 8523735087))) (node (node (lf 1433739) (lf 918828887084204043) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 1035953265466703896) (lf 11745452199) (lf 11745452199)) (node (lf 123159329751184) (lf 8043699250522946633782) (lf 123159329751184) (lf 123159329751184)) (node (lf 958557) (lf 111061815083046) (lf 958557) (lf 958557))) (node (node (lf 48930482233365) (lf 918836583665713163) (lf 48930482233365) (lf 48930482233365)) (node (lf 136352328261814) (lf 8486511165991677591580) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701915) (lf 1035933475868033088) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457325) (lf 828752500785184780) (lf 3457325) (lf 3457325))) (node (node (lf 14966595743) (lf 119855827861590) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171377) (lf 1026932871938015272) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449927751) (lf 8486529214475047567450) (lf 7449927751) (lf 7449927751)) (node (lf 3285391) (lf 6051252716781923729434) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 864776894657298443) (lf 8781541996272953114686) (lf 13221798021)) (node (lf 102815948431523) (lf 123151745187864) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939109294114897932) (lf 1026926274868150324) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 958515) (lf 90170020102166) (lf 958515) (lf 958515))) (node (node (lf 10035389090458612408332) (lf 100064886702132) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 105564995961004) (lf 85770363011100) (lf 105564995961004) (lf 105564995961004)) (node (lf 14094467220) (lf 1035927978309894198) (lf 14094467220) (lf 14094467220)) (node (lf 3195139) (lf 12752191550) (lf 3195139) (lf 3195139))) (node (node (lf 120407194820755) (lf 105562176553024) (lf 120407194820755) (lf 120407194820755)) (node (lf 855787295844221082) (lf 94566456066088) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1843297) (lf 1026940568519524424) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 936849886958714892) (lf 3440955) (lf 3440955))) (node (node (lf 87046201075363972785569808) (lf 1008926169741606923) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 13624713411) (lf 1035951066443415592) (lf 13624713411) (lf 13624713411)) (node (lf 843877) (lf 693631316280950796) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 7674701303260138422298) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1663115) (lf 1116978478823964700) (lf 1663115) (lf 1663115)) (node (lf 59926403915789) (lf 981890277923356696) (lf 59926403915789) (lf 59926403915789)) (node (lf 6376005711) (lf 125351037157428) (lf 6376005711) (lf 6376005711)) (node (lf 958565) (lf 107762474844186) (lf 958565) (lf 958565))) (node (node (lf 14161191059) (lf 126452897726516) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461703204) (lf 8043600157037493141532) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 48934106505241) (lf 1116994970223034426) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326223) (lf 122058944790596) (lf 3326223) (lf 3326223))) (node (node (lf 10477894764999764770828) (lf 112155286896651) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823216705567) (lf 981884780365135912) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345490593) (lf 1117004865827684428) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227975) (lf 7969669061156398088212) (lf 3227975) (lf 3227975))) (node (node (lf 2886000675) (lf 123154631475296) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 94566456131628) (lf 125907840311429) (lf 125907840311429)) (node (lf 991305) (lf 936831194120192022) (lf 991305) (lf 991305)) (node (lf 102263641554955) (lf 8191210140623480274976) (lf 102263641554955) (lf 102263641554955)))) (node (node (node (lf 6346382602072256233604) (lf 123151745089547) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 1026932871938015256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714439) (lf 8043618185729653817398) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 91270471270436) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 100064886964278) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 1026906483658915868) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066955) (lf 1116998268757803072) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391773) (lf 7674512144379207122956) (lf 3391773) (lf 3391773))) (node (node (lf 846764701413228692) (lf 8456306695) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 864796144030826654) (lf 981890277923356712) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892579) (lf 1026940568519524438) (lf 1892579) (lf 1892579)) (node (lf 3539287) (lf 6493992586751244533782) (lf 3539287) (lf 3539287))) (node (node (lf 55528357437477) (lf 136348771008632) (lf 55528357437477) (lf 55528357437477)) (node (lf 4899528773) (lf 1026915279751938092) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 936859781019861066) (lf 1941613) (lf 1941613)) (node (lf 105557411430411) (lf 855785095410728998) (lf 105557411430411) (lf 105557411430411)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 5771558923) (lf 7305766428382346068006) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 85767678558232) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436416069) (lf 9150503889449974857772) (lf 5436416069) (lf 5436416069)) (node (lf 7315693613) (lf 82472767504396) (lf 7315693613) (lf 7315693613))) (node (node (lf 139275) (lf 136347495235595) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 136347495612440) (lf 3288719399) (lf 3288719399)) (node (lf 5436448841) (lf 8265006136212335362102) (lf 5436448841) (lf 5436448841)) (node (lf 141303956054201) (lf 107763145932836) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 84022336846697872777953286) (lf 1008906381418037302) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 8265060165114212745244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489244826) (lf 8265123235300205346880) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178785) (lf 8191029985643268849676) (lf 3178785) (lf 3178785))) (node (node (lf 2214846491) (lf 981896874993221643) (lf 2214846491) (lf 2214846491)) (node (lf 1441187619047604256) (lf 105561572507688) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1876069) (lf 1035951066443415638) (lf 1876069) (lf 1876069)) (node (lf 3490139) (lf 8191120063133374562326) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7158066364012550996100) (lf 85764591550471) (lf 936853188446388286) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 8456044568) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 981884780365135924) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 91269397528596) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433759) (lf 1008900880973791243) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 136347898544152) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 1008906378532274230) (lf 1728707) (lf 1728707)) (node (lf 1941693) (lf 96768432144426) (lf 1941693) (lf 1941693))) (node (node (lf 1269787) (lf 981886982677020730) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909018) (lf 1116978477951549468) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364451407) (lf 1026932871938015304) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391797) (lf 8781397853597086302220) (lf 3391797) (lf 3391797))) (node (node (lf 14966579351) (lf 123154631229526) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695649) (lf 123151745466408) (lf 141300197695649) (lf 141300197695649)) (node (lf 127008828350631) (lf 1117012562812010586) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359091) (lf 6272631660065350516762) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1237127) (lf 85767678558219) (lf 8191291228506517274698) (lf 1237127)) (node (lf 12550758563) (lf 837769590141796376) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323589) (lf 119852807815220) (lf 130306155323589) (lf 130306155323589)) (node (lf 811059) (lf 107762206408726) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 9060286516) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 8264916049926136627228) (lf 1466419) (lf 1466419)) (node (lf 52232641470487) (lf 8486367067296275890234) (lf 52232641470487) (lf 52232641470487)) (node (lf 3514795) (lf 14497022040) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539944263818) (lf 981890277923356683) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107373) (lf 5771788328) (lf 12685107373) (lf 12685107373)) (node (lf 53332287299617) (lf 1035951066443415624) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277119) (lf 7969885229540465754124) (lf 3277119) (lf 3277119))) (node (node (lf 123705863938193) (lf 1035947767908483083) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235342531) (lf 125352782102568) (lf 15235342531) (lf 15235342531)) (node (lf 843849) (lf 891789700288266252) (lf 843849) (lf 843849)) (node (lf 3473789) (lf 7453223284083444187168) (lf 3473789) (lf 3473789)))) (node (node (node (lf 81000833945388945089052676) (lf 3489988619) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532859376786243596) (lf 105561572507672) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989319) (lf 1035947767908483124) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 90170691190816) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 9060728884) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 864776895194464284) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426767385) (lf 8412724206189379584058) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227927) (lf 130855172161606) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397525) (lf 119852807815179) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691405495) (lf 100064014286888) (lf 106115691405495) (lf 106115691405495)) (node (lf 1153045214564909264) (lf 9150566957436944203852) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3342667) (lf 7305649324896429572116) (lf 3342667) (lf 3342667))) (node (node (lf 12013838499) (lf 1117018061242564708) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 9150422824656682041388) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040960171) (lf 936833392740794394) (lf 16040960171) (lf 16040960171)) (node (lf 9060024344) (lf 8191291205416773091360) (lf 9060024344) (lf 9060024344))))) (node (node (node (node (lf 1335429) (lf 123154362794008) (lf 828759099868315690) (lf 1335429)) (node (lf 125355869642884) (lf 1116978477548142616) (lf 125355869642884) (lf 125355869642884)) (node (lf 99739700883462732043010058) (lf 8265123224305089069100) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941677) (lf 91268860657676) (lf 1941677) (lf 1941677))) (node (node (lf 81605370723245044590002182) (lf 9329164328) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 1035947767908483096) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 100061330079798) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905708208312) (lf 122056797306916) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 86871553228934) (lf 1116992771199516683) (lf 86871553228934) (lf 86871553228934)) (node (lf 9076653869361651826838) (lf 981870486714236956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869901) (lf 8412724209487914467392) (lf 6241869901) (lf 6241869901)) (node (lf 3211559) (lf 828747003226963980) (lf 3211559) (lf 3211559))) (node (node (lf 4228112411) (lf 1026932871938015243) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421857) (lf 123151745351720) (lf 106115691421857) (lf 106115691421857)) (node (lf 129757741859012) (lf 1117019159478976598) (lf 129757741859012) (lf 129757741859012)) (node (lf 3375457) (lf 999900282413105174) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483200005) (lf 85765396856843) (lf 936856486981271620) (lf 2483200005)) (node (lf 3288670247) (lf 981879282806915096) (lf 3288670247) (lf 3288670247)) (node (lf 59928820162629) (lf 1116992771199516724) (lf 59928820162629) (lf 59928820162629)) (node (lf 909393) (lf 108861583835156) (lf 909393) (lf 909393))) (node (node (lf 1187857) (lf 1035922481624170540) (lf 1187857) (lf 1187857)) (node (lf 4362477613) (lf 864776894657396764) (lf 4362477613) (lf 4362477613)) (node (lf 14564352197) (lf 8486484158687564480566) (lf 14564352197) (lf 14564352197)) (node (lf 14093884496544902529086) (lf 114360618450986) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85232590957989897410068490) (lf 1035930175722176523) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105016045559963) (lf 94562832187432) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195679) (lf 119852807929928) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522869) (lf 7453250294686092181516) (lf 3522869) (lf 3522869))) (node (node (lf 35736342732825) (lf 126450683002891) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602264933595480224) (lf 8456421416) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135805189808295) (lf 1117015861346893920) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375481) (lf 828755800259641370) (lf 3375481) (lf 3375481)))) (node (node (node (lf 106507) (lf 1008892084880637963) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 1008906378532012056) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062963875027697860) (lf 136347495497780) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023635) (lf 118757322850326) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 5771788299) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 85766739230748) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 1026922976333332538) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195149) (lf 114361960628286) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 1026926277485690944) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 126450682724392) (lf 12684992669) (lf 12684992669)) (node (lf 12986944728738332016672) (lf 125352782102600) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3408193) (lf 8781650055176219508748) (lf 3408193) (lf 3408193))) (node (node (lf 1008894837821505680) (lf 119855223881739) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1613893) (lf 819749693805723692) (lf 1613893) (lf 1613893)) (node (lf 6912811049) (lf 972854493581082636) (lf 6912811049) (lf 6912811049)) (node (lf 3383707) (lf 7674638256163890004000) (lf 3383707) (lf 3383707)))) (node (node (node (lf 95118293082253) (lf 102263909990440) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 123151745351704) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448519) (lf 1117015860944044084) (lf 14027448519) (lf 14027448519)) (node (lf 7986798679) (lf 104464342564896) (lf 7986798679) (lf 7986798679))) (node (node (lf 29139004465171) (lf 837769590141796363) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091763) (lf 8412580074508629049372) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 1116994970625966138) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424537) (lf 122059750096976) (lf 3424537) (lf 3424537))) (node (node (lf 103914386186389) (lf 125351037042699) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691372703) (lf 981886979388424232) (lf 106115691372703) (lf 106115691372703)) (node (lf 1153045214162190496) (lf 1008918475173527628) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3490125) (lf 7969885233938512265236) (lf 3490125) (lf 3490125))) (node (node (lf 15235080355) (lf 1117019160485757030) (lf 15235080355) (lf 15235080355)) (node (lf 127007486173379) (lf 8412580083304722071596) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040681643) (lf 936836691275677728) (lf 16040681643) (lf 16040681643)) (node (lf 9060122648) (lf 828755800930730020) (lf 9060122648) (lf 9060122648))))) (node (node (node (node (lf 1335431) (lf 126452897726488) (lf 855785096081817648) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 105557411561496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893214411) (lf 8412724198492798189612) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 104463000387596) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 819749699509993516) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 1035951066443415576) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 1035927976699035702) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007675) (lf 104464745218086) (lf 1007675) (lf 1007675))) (node (node (lf 18143619768341) (lf 102263641669690) (lf 18143619768341) (lf 18143619768341)) (node (lf 136352328261814) (lf 8265123215508996046876) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241755165) (lf 8486529200181396406336) (lf 6241755165) (lf 6241755165)) (node (lf 3375405) (lf 8781343810401557757964) (lf 3375405) (lf 3375405))) (node (node (lf 10805829787) (lf 1117004865827602443) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 8456306728) (lf 106115691323553) (lf 106115691323553)) (node (lf 129757741613220) (lf 8486511200076538052698) (lf 129757741613220) (lf 129757741613220)) (node (lf 3514795) (lf 7674755344256643710998) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 819740903416971292) (lf 999913478834339920) (lf 13221601413)) (node (lf 10994466657705893576714) (lf 4832264216) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 100344237589254090412032012) (lf 1116994970222805044) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 663601) (lf 122055723565076) (lf 663601) (lf 663601))) (node (node (lf 3288604689) (lf 94566456066059) (lf 3288604689) (lf 3288604689)) (node (lf 106114751783085) (lf 1026906483658653724) (lf 106114751783085) (lf 106114751783085)) (node (lf 14497235140) (lf 1008906380545622070) (lf 14497235140) (lf 14497235140)) (node (lf 17249018049) (lf 108863462883376) (lf 17249018049) (lf 17249018049))) (node (node (lf 102814874558611) (lf 102263642112058) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 1026915279751708712) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926708908190) (lf 136347495612488) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522871) (lf 828759097855049740) (lf 3522871) (lf 3522871))) (node (node (lf 53330676293657) (lf 9060728918) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033746499) (lf 1117012562409111592) (lf 5033746499) (lf 5033746499)) (node (lf 1108012517094375590) (lf 1117019159881777254) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506553) (lf 8191120065332397817882) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1155211) (lf 1035913683047514123) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 102263037575192) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027648652) (lf 1117004865827602484) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1728691) (lf 91269800181786) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 123154631229492) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 1026906483658752028) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 8043699252721969889338) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244303) (lf 111063828348996) (lf 3244303) (lf 3244303))) (node (node (lf 51129505521685) (lf 1116998268757737483) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738356211743) (lf 864791188308672552) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025179297) (lf 981896874993303628) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522881) (lf 6272568606372032331796) (lf 3522881) (lf 3522881))) (node (node (lf 1008911880453062800) (lf 1117015860944044043) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15369543875) (lf 981879282806980652) (lf 15369543875) (lf 15369543875)) (node (lf 8121000009) (lf 936830094205911060) (lf 8121000009) (lf 8121000009)) (node (lf 3539327) (lf 999900283084193824) (lf 3539327) (lf 3539327)))) (node (node (node (lf 112710479093893) (lf 9328721960) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460010125) (lf 8456306712) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 1117019159478976564) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 114359947362336) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 918834384642424843) (lf 10537312403) (lf 10537312403)) (node (lf 105015777091735) (lf 918820090991411228) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357895706) (lf 1008911876090298432) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277083) (lf 828743704692031500) (lf 3277083) (lf 3277083))) (node (node (lf 103914654638221) (lf 136348502523976) (lf 103914654638221) (lf 103914654638221)) (node (lf 864796144299327662) (lf 102263037575208) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1876195) (lf 9150621000632472748108) (lf 1876195) (lf 1876195)) (node (lf 3408215) (lf 7674539171474529533974) (lf 3408215) (lf 3408215))) (node (node (lf 1351717) (lf 126452293746699) (lf 1351717) (lf 1351717)) (node (lf 1035941177349128326) (lf 918828887084433452) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857723052202) (lf 936853183950094398) (lf 130857723052202) (lf 130857723052202)) (node (lf 102263641554968) (lf 7969786163542802956324) (lf 102263641554968) (lf 102263641554968))))) (node (node (node (node (lf 1597579) (lf 136347495104523) (lf 7305766433879904206896) (lf 1597579)) (node (lf 127005875364007) (lf 123151745089560) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198019) (lf 1026915281496997932) (lf 13893198019) (lf 13893198019)) (node (lf 69826438291535) (lf 82473304375316) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695883) (lf 94563771711499) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 1117018059967332376) (lf 12819226795) (lf 12819226795)) (node (lf 123159329734800) (lf 8265060179407863906358) (lf 123159329734800) (lf 123159329734800)) (node (lf 893021) (lf 114360350015526) (lf 893021) (lf 893021))) (node (node (lf 10330573015638421454868) (lf 102263641784378) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 16644571321) (lf 9150593952646429409308) (lf 16644571321) (lf 16644571321)) (node (lf 53332690001999) (lf 1116998269160849472) (lf 53332690001999) (lf 53332690001999)) (node (lf 3506477) (lf 7453223273088327909388) (lf 3506477) (lf 3506477))) (node (node (lf 10671579287) (lf 119852807929867) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171361) (lf 1035940071326973992) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449927719) (lf 9150612001129799385178) (lf 7449927719) (lf 7449927719)) (node (lf 3408241) (lf 6272613645666841002010) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1105927) (lf 85766739034123) (lf 7969930293024530235454) (lf 1105927)) (node (lf 11611234467) (lf 125351036878872) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082885) (lf 1116998268757737524) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007735) (lf 91269531746326) (lf 1007735) (lf 1007735))) (node (node (lf 10805715085) (lf 102258474123275) (lf 10805715085) (lf 10805715085)) (node (lf 97318457409680) (lf 774704901304713244) (lf 97318457409680) (lf 97318457409680)) (node (lf 14497120404) (lf 1116992771602710582) (lf 14497120404) (lf 14497120404)) (node (lf 3293443) (lf 13154844740) (lf 3293443) (lf 3293443))) (node (node (lf 120409073901723) (lf 105562444988480) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844155546) (lf 100059182432296) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690051153) (lf 1035947767908483144) (lf 53332690051153) (lf 53332690051153)) (node (lf 3473723) (lf 999900281742016524) (lf 3473723) (lf 3473723))) (node (node (lf 106113677910173) (lf 1008926172627337306) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161584323) (lf 1117015860944044072) (lf 14161584323) (lf 14161584323)) (node (lf 8121016421) (lf 693631316683603980) (lf 8121016421) (lf 8121016421)) (node (lf 3375485) (lf 7674737332057157451802) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1155085) (lf 85770967695388) (lf 1155085) (lf 1155085)) (node (lf 11068262641749675245580) (lf 1008911876090232856) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449747535) (lf 136347495612468) (lf 7449747535) (lf 7449747535)) (node (lf 958517) (lf 108861986488346) (lf 958517) (lf 958517))) (node (node (lf 10403111059) (lf 126450682724363) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461703188) (lf 9150404801462079504412) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526426882073) (lf 102263037804602) (lf 66526426882073) (lf 66526426882073)) (node (lf 3457297) (lf 111063962566726) (lf 3457297) (lf 3457297))) (node (node (lf 10478164982626875818004) (lf 5771952135) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 69823216672815) (lf 1008906378532012072) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345441489) (lf 112158642454604) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260743) (lf 6125012668180596998164) (lf 3260743) (lf 3260743))) (node (node (lf 6644097059) (lf 1035953267681312868) (lf 6644097059) (lf 6644097059)) (node (lf 15369543813) (lf 819749695013699628) (lf 15369543813) (lf 15369543813)) (node (lf 991273) (lf 765696606900404250) (lf 991273) (lf 991273)) (node (lf 9060401163) (lf 8191237162221244547104) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 7526974222789667537028) (lf 125353654517800) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707655931444491223180) (lf 1117004865827602456) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040845519) (lf 8264979114614571089974) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583256) (lf 93469494558756) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 47830433718291) (lf 981884783385329718) (lf 47830433718291) (lf 47830433718291)) (node (lf 135802102669463) (lf 1035913683047874588) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066907) (lf 105561572573248) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440925) (lf 6272568601973985820684) (lf 3440925) (lf 3440925))) (node (node (lf 846764701413228684) (lf 9060728904) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 860289795624386718) (lf 1008911876090232872) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007363) (lf 1035947767908483158) (lf 15504007363) (lf 15504007363)) (node (lf 3359067) (lf 7969732112650693017622) (lf 3359067) (lf 3359067))) (node (node (lf 55528894308389) (lf 85764591550488) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933703852103) (lf 1035922479140896812) (lf 48933703852103) (lf 48933703852103)) (node (lf 893029) (lf 999913474338046032) (lf 893029) (lf 893029)) (node (lf 9060286488) (lf 891813892429758502) (lf 9060286488) (lf 9060286488)))))))
set_option maxRecDepth 524288 in
private def p32573 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ba890c65f2241451634a91448d631a4c358507f809641fa846c0c72119109602e8424810b015c042408180ae0202110c049044108a60248228844b012411242238092088a113c049044d092602d8248a0df016c8374115808e045203fc05700fd01f602b807c8107015c041410f808e043a82dc05920b5051602c8144828701640a1414980b205221f9c04b07e50fd602583f4a1230f0c8485055809241528bfc6110d5104ae02880cf029e04aa8bec583004d45ee2248498a2f31cac38ec7a30e3945d605f805700fe01f40e691750c2a0d2c13e51778332044a8bac0bf00ae01fc03e81cf039a185413b9080a2e71ae48b8c34b20cd45be0ce8557039d0fde02583f6a2db067429d516b8aae45a60ce85388e8b426c29c4711818e12621d8c7110f5a1d121d5c3b10d4a0eaa8b3c52118111d9e3a587668de71eec3795165819a045c08351638506458606082c28ebb01640d1875ca2bf025404c853a8db311ec2dd408f8db2023a3aec0c908e202b2034c75d00d1457614d82c2a1ef0a2c87b47638f7a1d8a8adc05b052a02b2881c08f220604228aac18f00a245528acc09901560afa8abc4710a75455606982e7222d454e04c82c28e271c4c04746dd8dba023a8a8c6ab06c9453e04a80a7057d1b4e369808e841f083c10b47a98f861ea4325514d86aa2d528a5c03901f51d1e3ce87468223011c0885149815612723c5c047034e043a1b0c18f00a20d823b0c1e505011d260238199021d1be63a5876086c30d8409587490f161be23aec75d011d43ee0f282068ee70c8c04790fb0255123e047848f0ee61b4a8a3d131071108d61918234a28b1434251851b09e9450e28d8da8a283068414c837aa26b029c89a513f80a608d289ec2ab071144ee1aa8382a2731f4439dc7c30e7544de373870aa26b02541615133818a0b0a1f8c04b08de0eec1f851318f661d42897c297044144b635087b10f861f02895c3d90b2944a602380d70221449e3e887818f861e02892c2b107051ece3da87b28db71b6c04751238ef61e5c3ea50d98cbe0b2c16f4739a1b21ce2358c66b0a421ac2890c2cb05b9447e0d0837ea23b0b3c1ad8326a1ff02fc87f47cd8f9e1f34871511588e602b23d0c1e3040d1c5604a809b0f411b5632f86d4821b011c0d2810c8dab0b2c88a4237846e023c36a8714a2371eb43885119834a0bdc089c0470225445e020808f2206042a88ac2dd21920c9a889c7cf0e711b3e3de86cea0e3192c35090710f4d444687786b08d971b2c3e68728a217014c02181dd221608dc387c70f0f7a1c52887c1c907654436021910a8ebb1b4c3dd86cc8daf1b5c04743e9811e0fa436b87ad0eb9442e0ee8216a21305cc0e65107876e132c1f6472381a6440215ac065056a1b3c3de8722a20b017423680aca203440404746e78f5a1b9a881c6e70f5a1b5a880c6d90dd2041a87fc05702e61e8237bc79d0ded1bd63de86f4a1fb023c87dc6f50dab1ef436a47658dee1e743b247078e0e06e2389c7130db5051e02c8146a1f30dfc14c83b28dc31ef43704713842a1b063608712821b0bdc086420f8e26023c36086da84130824007820e829701640a550f783ba08520a5c0df02951e86019807c8d8b1b143d050f580960eec1f950f38022009410350f18d5e43be3e686cb0f7f1efc35050ed80b2052a1bcc47b0acd0dde1bc80a706ed1cde054837a8d931b2439b50c9a1921ce20f7c1ed03de1962875c1031c9d43a628a81b10a95439e0388456a1cb04a40af50e38cc61ca2393c7c30e4d438625284b8a1bf06a4868837aa19f1a842a690cf0f81437633b86b706261a32363c7950d8e1d541c250dba126009a86cc6cb0e99435e33686b0a1ab06dc1c250d38e9a1cc63e78730a1a302ac29c50cf8f861e42866c1b507091ca634986b08d871ca41c286c30ea1432e3e690c98f9e1c92863c2df212b1a8484a87288cff196c33f50c582060baa3bfc77f0f9e1bea861c0e50cb11bc636386f0a183137472750bf8f0e1e5c3a050bd8f9e1dfa85dc1c90add42e6361873505d51dd63e78774a16f1bfc85ac7b50e5142ce33984d92163040c26850af8c220f6422750ad89d242ae35a8688a153183420e844e893f15243d987b50f25125624a8099093d429e336835905d1079e0f381e5068142161e19084a147428c77684011dc5429635a8690a147102c2018ee0a14303ec010820aa13f0d1c1a0509d86961aa284dc0990152073a84cc04b07e11d7e3af86e98f3a1ba284bc09f014a009a84ac7b50f89424e0f381e90cb14246025847507e1423e23f80ac8d1f067429941d78cea1a3a0e8c1d7012a0742846c55b211711c424e5089818a0e8c16147738f761dca843c29b0c4d421602e8475084915962b286a8a107156435450818d721aa229ac05d077a4202298c535015214c2840c43f08da109283fc46f07e141f635083830f821f0c3a7507b8cce139433f50798c2a41de1a786a8a0eb0d34354507389e61a843bf90718f9e1efa837c1eb049141b634a850f0c1241ae13090698d421c743d187c6a0cf185435450658a1a13d2831c0dd01ce05f2830c7af20bf1f3c3e6505d8cb6199426f867ea0b7039c0a250598cb6199c33f5057894e12a4013505583d60a7411450538a1a1a5428d84a309e5414630085130869413e157860304c14136243848b1ad9) (ReplayFast.packedGroup 6 0x489c39587250e3a444c90388ad0c0607ec1325227a1b20b8c49781fb244d3c7e78f83d9242727842e98974a40b181c8fd42e18c0e013c029820104ca1c6c85a879505c2191c2c44f1f9e9a48744f8804f00a6264c259860124d2144c287851713aa271c42b86b511be49b44568f1f240a1c5c9095205a43a27c435a9113240a49be30586a89e3f22b446f803b00aa013c4f083e1040200941de820d0a1605b478f526d869e49ae30786a8a40348044f051fb809e014c8fd5269879e013c02a89930c0210ec3b689f70d26237c933c65f0f4d499621f84949e9b3d344ba52638562220a930c0c3010142ae164872f05b941260d5856a9e9b43844e389f700aa013c25f84b924a226bc3c085250f22498485589d50a6214342a490491e9a12142228992a157193c90e90ab13e1498626e8818a4bf14342a5525193ee014402a84a1094a49444e344fb8a4a13ea906c4a509794816902920ca4bb24bc92dc355065148ee0278053244110de02a804f24b248ec25e83cf07b225d44c98485086d49662868513138e264c252925787b212f292ac6b90acd494e164835905d5494627d8525135d493e39e90b521b14936120909ea49715dc2f9520580a2014c902524983920eb2923c41d0a09491638187c0a4871e442a452418276141a91fc62f0d5948f628e84f6a477014402a84a1094a13e44e352398c920caa91bc29f06f548d624492338c0210e2918c0f9097948be2bd8579004d47de28a91f6a45b1294282522b827648a62528506a40f01440298347240d489e1a388aca44b071c0e080aca447013c029834d069e25444569221855e098a90fc3470d5148762ef8882a4371dc43908264a43309042fa52178f0e13e290ac6a10c7e19fa909c26503f6220a908c7bf0596444c195520f868a1aa2906c349125d482e120833aa4131db43c25207925e481646f920385960caa8fcc055009e47e2900c65d0f4d47fe28991fd8c1a264a8fdc26503fa220a896d12d0cfd47e62448438a3ef014402791f5836a05828f8d14523e21e0a8f9c1ab075947c63d9867ea23f0a7c19b911ea3df015c05f80aca3db003410351eb806e01fa8f4c03904151d7e02084cb08c61d7c085406582aa01928f3c57d0be547960cf80df0285478e30a8454a3c313fc82d51df813215f48ba51dd85320afa8edc19105ce041a8ccc60b2331473e0a1814701ce1412884c2bf01561262389c0c5239e4422021c05100860a3c0c78712a3b3158c354517d8b0a45f28ebc4ed0a6547562388538a3a713b429d51d1894a142a8e7d0ff04ea0e828e6c3c7078a19623b9c053051a1dca8e5c037097d472614c839123890e861d483a10d51471e23783f6a38b032416151c3808e069405651c18f4646fe01080faa37b0e7435451bb8c1a17e28dcd0d3070546de3069074a36b15dc2c751a786f60df41a491a6a367143436f51b1814e07328d7c0c9093146b60628498a35709d435451a986fa469e1688340a34b0dac056508f8352423a8d1c627234315f42fc519f821e008c84c46cf8d9e1c228cec47f22e9423e153908ea33711ec1fa51998aee17e28cbc57d0b6d46561dd919388f642628c8c2cb0649463e1f080250415463616e87270e9e0e0a8c5c50b0a7509e604b809506f509de13c82770d51462688987bea30f0eec84c5185804a0f820f4c60d03d144de2a184c3037244dc08447078996042a369c6d30e0d460e0f38206a303053407d5175854e189a371c6e3037145960d48532a2ab005c103511d8d5218441045111812a0dfa885d093041903d60a680f484ff183c13e427b84fe1a9c13d41e9840e07a42fc51078bfe1daa87bc2a706f5435e30686a88dc71b8c385464b8ef6192a850c1a50225419606184490101414630782808dc71b8c07a47cf8d421f2e3ab838487830f041df8658856b0a9c1be40b38f821e342a4402b816600ac12b82b48f93031c24b47c78ede1f023e2c0d7021d0c3e019817322e90c1e1838651061d0ad602782b480d3013c034420f8086083a3e1c693222108d602982348f7b0a3c8aa446388c6441a3ddc03921411ed60c491648f5b0a2c88546d58d2e1b523d5c69722391e8e01c82068f3b1a4c86b44fb8d2a13ea27bc69509ed13ce34a84f28b1319742c4421580860852096c051025904be028812e80cb013c032441180aa10421f6c04507d90fae02283ea8433010c10c42178086085a085c041021504260208108820f0104083440f80aa103a033c04f00cd1e6e244905085c3197c17042df8cbe0b7a171c65f05c50b7632f82dc8827015420946ad8d261ab2192c697064913e634a84f889eb1a5427a47978d2a4192195c69706550ca634b8328864f1a5c19346af8d261aba359c6930d651de63da87788e6b1ed439a46ef8f6a1bba3cac7b50f351dae3e187aa8eb31f0c3b547198f861c6237ec7c30df91b8e3d686e28da71eec36947578eb21d5a3a1c7590e851cbe3ac872e8e431d6439047058eb21c123c6c7970f291e1e3cb87868ef71e5c3bd476f8f2e1dba381c7970e0502f63d180bc8edb1e8c3b646bf8f9e1afa3a5c74b0f191c363ce870c8d7b1ef435e46a18f961a823e0c7c90d411eae3e086a08f4f1f1c35046df8f8a1a82325c7ab0c951afe3d3864a817b1b7c05e40078d7e001a35ec6bd000d061e02190f68257061c095512f8092)) (q (ReplayFast.packedGroup 6 0x20c486c872f0d424a64286890291e34a6440680f111a9236e84a912091a3468c2fb48c1813e026c02e80590a7214223fdc7fb0635214642881fb040221fa428c86903fa236a420c1c902fd20ee02e805b0c0e26423fdd189013a0174005805b003a1adc11087fb069a3e9c1d18393039220ec42088c110d22144103889311a207f48cc88da91a3016c468485187460d3402d885113c121061a68fa703921adc02b805925321aa40c080eb10812146005801d252e184c10548418bfa0b2432f82df0e5e42d4420869510a21a82468cf0b11a20c8c74248d19fe23dec1738fec90a3143c286860d131921062fe865f124e26fc34b86df0a2618344c4483b91e222f4483865f059620c416f872f0d2e4a6435489030bfa3ea2418c05700b203ac0c047fb813a00741109189106220ec3fd87f501e222f23fdd29910a21fec40681291082015c02c8e571c120b9c0aa8e5b0726394a428d29901e2230446a81291082040c468484180b238e241dc8370fca2144424810321822102418c01b001603ec8c4805b00b2248c41b883b0fca20c416782df0e4a1cc442482cf1ea1214694c884d013e026c27488490a662144081851b1ca1248e94c801b001603ec04e801d044246247a9892325361fea491cf530036002c07d91891dea248c0818e1e9deb3d4c00d800b01f602448c4809b00ae016c02c8ef502063d5c0e78e230362269a7abcf530036002c07d8de31ebd3d4e00d800b01f6462402b805b00b223c43fa88bd1dea0b2c16f872d0de21c0c7a985110a2a240c6f189069ea73d4c09281b1120e13a471a4f5389a6046c870815f0252240a77acf571dea0e4c7ac4f518ce6040c7ab82ea9deb3d4477a81511ea53d7e8c4809d003a088494d82cf00b6016494f82df0e4a4a747ab810305ce26840948f5e9eaf3d5c1918f50a53f016446a88d10252040c7a8529d859e1cc4889832702522684862c67321894a6e16780590fe2203416f81290e4a3d447af911305ce0c9a94cc05d00b247427d4c50d0d413e9e02b805902fd3c2e02b805b00b23c2c7d3824f1f514a5e1a6805700b6016413d83a302fd4a562ea8888a313026c00d81149bbf1a5c02d80590656377c8c452938502027404882c2a523002c00e820aa51f1e9c3628638a51b017402d86010bfe26468cc8990a5171a5c3b550b9a1721f4a484c05d00b6181c4845289893a114a943c2cb218d24268cc8908a50b0a740f58222a4ff0a5c93f5283806e020212ec65f0e4e1dac12e82e283e307c40f98658a5031e043c8854aa4ff078c111527da4c20d3c03f527b8a72025424d527987460aea93bc5430a8e3bba93ac033018209a4040527383420cdc0a152718cd21aba937c0c524d3066c05652638a0e14d292ec19d0159496623e83f4a4a30a5415f522783ca092280fc3a30726407a3e6c7cd0f5d3be621584291df1488e157907ca43b449c27a52138f1a1f02903c05b053e02b2900c60d0be947fe1518220a3fb039487651038082440a89fc03d004d076e0ed8251227d47ee2bf83b18cf219621b1c28d03ba0b9c10c83b106c547ce15c834b0c2a01cc1404fb3833e037c08a497588ea25d27a6c35113ef08cc19d42c584ea030404042bd858a025c15e49f1a16a1d424f0c27d04ee0a024eac36705a20cea4e3c07b030526be4d78b510baa31ca4d7c5df0ba22d324c9c35123e5254630c9004925f152c441c78d0fa9215e35b86a8903303640a142e1925e0b8442b921d13e227dc028804f1106134c27489d5135e206429081b121d2058437e8790925f0b8442b921d13e214544ea84e911050b8617088829217194c2c742e185c2271c90e89f113ee014402a84d3125e25441a686b713262754286851d247a1e0c3c387810ef21f543c8854b035626bc40c84a30d6242cc1a8890b06260eb24c9d21d09d227c2497d21d13e224bc27489d4925f27dc269805100aa143428e923d0f021e442a581b710310b8690e89f113260b8435486b513aa1adc4a8888313c224bc09d868700a21294283850b103211dc29c81b7033a3e824f0c9f700a2014c1aa83290e861f5c35889ae91bf090478648ad853e0df2170c2e10c162782170c60f05c110de25284b685c322b432e85fd13ee264c21b80eb243a27c43498f4d0e421a848ff89d509d2129425b88df079e0b827a6c8ad0bfa47ea4c9c05100a60d3c1a488ad11be24bc165832b0e7e1c743019222886f10dc7a689d524b2484a21bd21d13e227dc028805313261aa435b843712a206040c1813b035624bc1aa83290e761d3c9318386932717f44c98f4d13aa47e48fe4f4da43a27c46f1c4e921c1264e2fe89f70d261db43059200886f48744f889f700a2014c35a86b713aa254421b88ad00f6264c30091f90ed2444c6f1813b24b910de90e89f10d6e254435a89d513ee1a4c02780530c060abc13187170e3e1c8485e876f0d42197421b89e09bc7014402a80531bc61074306850b0a123ecc32985f3054211fc3134de393ee14f4349805100aa013c4c98601091210e43b787c11bce378c2368f1f8186126a4bac3c307ed220e4ba921d13e2220c35a89d509163c7c4fb84b7094a49444e389af0f02143428e84d52485220e4418f4d1159481630986a89107220c9354f4d9e3e3d344f084b724a21e1438e92049e9b49bc441cf4d01d6013c029888311be) (ReplayFast.packedGroup 6 0x277e1fe8ed88baf15d42c845cb8b96175c4ef52e1869a0c7a2dcc72705c516d62dc864d0b694b7e050809303a94b760bc807ca5b70cd416d52d98cc61ab296bc41d0be509ce13982baa5ab185403d8456a5a70d241bd52d1814602841c5837ca59f1ec4729c72705b938867058e231c0a05447104e0ba59e382c0a98e52a59f05540a78e08a59b1b0c86c52c180961004760515180961004717507b814241ec04981d5014a454429c8e7aa2a34a8483d9150a543028495080a50a724b02965c04b008e100472451898692462283dd07b25424af43ff52c98a1a1f0a963c5ff0fc941ee83d92c58cee0c4c40a507ba54241ec200886b8bc2012c023886b1c914b0602584011dc941ee479804720f601249608e3ea587481410552c1918e011c004801710ea084c4b986751f0e25b410592bf83fe38f295ec48b101d4aee71f811b1cd14636164918ca5730ac41c452b784563ae295ac35106214ace72081191c514ac602480471c7e012408c8e269ff73fec95889a309c62582958c4d909ba25a27fdc80f0ffe135440247e78fce3fec3f952af8096011c7788e51098a3b92956c2b112854aae05280a10a714aa6763811b1c854a8605280a10a724a82953ce6d1c56011c952c1171c854a8e72681171c654a867b38eeea53f011c7288e7b022e38da94ec04b009219d48cb529b8c321ab294bc3590f3a4a461c191a18eae1f5a4e3c34f138d462609d817c9ed33da4859515192d21ffc0db893ca13b42d43c9507b820625827fdc213102d204e40b8f8710253fc61178e809fdb39a41178e6a9f5f028c04982c29f5b0d141d74fab80963b027d4c8170ffe0f9c402486b90f2040c4354f8990ea23cc10989729f0f012c0248f7b8aea16da7bac009002e082a7b4c7750f1d3d9e052809309393d962f785f10b61083e143820e9ec3434c1c24f5f81ca036c0be4f59868e0cf27abc19f021d12ee0088019003e009482b84ba9eab02a404c81d49ea7188c77bc57d0b613bd62228e5b877a10926f4c0cf02a604b227fc4ff21d9377e0f7822093bb0d2435449d589de04ba4e8c195052645424ddc393073e0cea1e5c3cb0cb126ae0498091077a00ec013410b8322042a4d3c3df007216524d0c16f103126460e584930ad924261a7817f030603648764907a44a15b2481c345067923f61a289d491f33d9c7b484c51ea91dfe3bf816091e31ae484e48db8336481a46bc17f02fa00cc04048bd883a1152452c7a70eda10f2450c0f70305225e286851d09e5217628987c70f3521561a7861500f60a02426c3590709212601b80849083017402d91a09077197c46d48378bbe177443b48258cea205635b868a84ab1b7c85a82dc83d307a412a899112691fd67c48ffb05ce405a12ac7fb0d6e1fd434541e98ff607a435c82550fda1fd604f809d00ba016c326867511511fb6274868c84ab07a442082550ff622cc42e87ed00ba016c8cc860d13ce17e42be897b0b8227ca3f6c05700b226640319299139604a4787439784ae3ca20f4c7fb03d21fd43f6834d013e026c02b805b00b24a640bf88a10a663cfc7dd90150646093c814839720351fb63fa81e90ff64a64424809f013601644d085330fd91fd694c81e91342269c28e89ba83d307a428c87f5101b017402c850883d307a43fd9189013e027404d837f0a72016c02c8fbb20520d6c191882502063e1a3fac7f5137e14844e847f58a3614944ee47f182063e3a3f6c1291f751e8604e801d044107a60f48ef5120e225c484869700ae016428687a1106e0d340bf88fd0356146c3fa88bd09b2197c3f2d2130a951e8609489070a1a13b444b89090d2e027c04d80590a6623f48a2851b0f0e37a43e041e98ff63bd44208837025207a444b42558ff61fb43f287f104aa20dc94c8903025207a602e80570016016c02c8faf1e1e018c12888f903d23eaa12ad1890ff61fb43f287f1102a1e8412a86032532235402e8057101a396c22a83d90ba2270a406c65b0d2e1a8439788f121b1095632d809d00ae016c00e80590a2204a416786971f5e3c3c7ba82550d421d0c19382e704423eb23d0c7ed0fca46243fd87f1102a0b3c32d869700ae002c02c85fd101a144409486a11bbe3c3c7ba874304a20c9c7d582e70f423eb2406d1890ff64a6440689a11063040c721481580ba016c2e8883a8fe321041a6805d00ae016c02c818101d6235c86c872f0f72466440a47e58fda229441892990cb61a5c02e805b0fe221343f2850d20f61ec43b586071077466442a47f1a53214f432d869700ae01641a6818101d626ac286883b0d421dac39787b120f643643f8483b813e024402e80570bfa1824944883a9357196c40688d51ea641ea418c53d106e0d3441848a58fda196c34b8515114a24243df9299217a240c094914511f922963f685d1114922a631385fa914b199c28a865b0d2e017402d86030ed61ec433f84d7233226aa449c6030ed520b67b28f6102a23bda3f6c8970ff6462494c88a500b21fb4449882d02523dd408188a09127196c02b8059069a21040c088a901d641ec4498f538f621c9c86c4f5185be3c2e39787b90cfd3bd694c89029cb7145c288898893c3015c02d828104f6184c94848158ba2205482e89aa9323177c4374927859203c416f492385920b7a420c34d00ae016442048318d2e196c48488bd120e))) (q (q (ReplayFast.packedGroup 6 0x62408486e70e160fb41878ee1025602c405b8e191d6e4bb497083a504e504ae29e804b008e39240c48117037204ac0aa92ed1c310c3e29e804b008e39240c480cd022e0424373870b0dd61d2c0508093002a002405c81b9025605340aa814f1c32397c03f807d028a185427686a90aaa3b9422e852a80cf0554033428b80a6077435e40678162019a10cc04b030e3b8c0238e49019a0a2c10c8f671dc1086696f804b008e39241c98ecd0322012474d83a31d6e0a1c17382190176120c88b87bd009e397c0b48e188517012c0c38ee3008e392427480cd0432072418f42198092012c74d80471c920284049916f039a073c77283a3072615840c98eb71d9a3b8414380bb05ce11743ef9116830f012c0238e4902322012080c02d0096011c72481011dc6130c77280eb014a028497141018096156477083ed005a011c72480cd1d82006400488130206045c0808e730ac6155c77284e907161aa40c386150c260f84187418788ba01240258e9b0146024c10c8187050e0a3c75b901f0581061e145804900963a6c051803f002e023c36b86f70e8e446c0c38ead04920c842f485e71dbe3b9c4ea89d11cbe0cdc766428b8096014c02a8ead0bd23b7a10cc0a30126012c05d92791d6d061e0ee828b030e173c10c438b873e0c7a197c3cf241904ae02580471c92062406680491d36028c050803f0e2606e438587090dce1bd43da91db05ca3b341c5837506420cbc0958e5e8e27012c0aa8e190142024c0258015001205340a792f500f915661f6804b008e392401680eb0e2639cc08b85591027012c76085dd103a1a142e385d31025156602580471c923b8c26184db1dca20742ac89a18d1221ae32784b88e27012c0238e490ab6158477284c31dc51b462c784118ca612f21f6c04b005a3b0402580471c9202840498ffb1dc613ac83d8f671dc20fb473981d5062621ac95e43ed822e1514407402d814a024c016849d08220c3a1cece711cee0fe4739430f809601a64ef8ed5080e3b82016c411073a268405180a10096011c01f8e9907da1b443898ed51ce63924717856122a2064c770830f08ba386401680b50862422475b828700d218cc1278ee70bce3ab2389c3fd1ce215844ef430f8e2643fc137830e8da30fb4208839d00963b0475f8e6d07f2158476243ed9d3210441ce89a10096062c8d68e2b1d823afc23383f9076a3b141f686d11c2a4b7497646d18da20294049803f002a013c058802d0dba0a3c14584991d7a3aa42138067029a05449398e5887db012c76080471c86132c23380a501461be41f685990b46189c76551ad88220e7402592e91daa46b471752ed8abe4b8435452dda6024b728d6c04b080e3b842af92ed235a1aa2976c0a501264bfa974c39d08222684274927723b14b860528093089612624efc40113bd476602383fd1c8d46b68d692ec9d33104402580491d360ff474c51ad89d24b828a8d2fd23b138c62b08f668ec715d42c7475b89962012208c39d13424ba420884b5014a024c0238e1f22a2132c719849709d246b2208c39d096a1042231c0470316064c71d441193424ba4984930b084e119c024803f1c66389c21f85a11c62118c1db875b0ec61042985c0471c3d46f67d783a5874a46f2984c40125d14c161c88faea5d30e7425a92e8a5f70d240a252f98e5e0b8a97bc50909de2672956c6650cfd0e761ce93029c6f028c05086b906f90e76025804725f20e747608e431d8e0fec75f92f11ece4bdc00a800925f615921cecf671342012c71b8ee3008e393c26580491d420e7475c822f10f138de4d0851925f24c141ce8e3726124bc498584c113464ab2985c04b008e392435484c30d6a46b2984c04b260f100c2048ed4a60b1a9497e856aa5f30e744d085190096011c7148e2f1c56387c71a84cb07f638b497892f9255b4ab443c52f9814a024c24e89a38d721aa41cf856a873b26844d1930525f20e747d753058d4a1a9c28c80a50146024c24e856b074247124d1c0a50126012c02389a325f23b047218ec707f63afc24e92f10aca4bda981c04b2145268e4d089a3074a3eba93bc4cb235b17744d949a38a3246b42b58f6724ee3fec0238e791dda393c2a284cb134549de7b385190096011c7398ee324ee392426189a2a35b1aa405280a30142024c1d181d50ace46b430a82c0a6030054004834f01f5076e14581daa5ff183424c510d85164432978c0a501264bc2976c015001203ea4d0d2ed0096268485152fd802a002497dc17501f54be60258ec11d8e0ffc76252f7a5ce39b24d0c0a50126268424c52f59cbe462e1a3814293434bb497a89a123154b76049800925b94a861ba8ecc841f08ac107518b814a0284841c4b7094a14ea71bc04b25ed268671b92a125da4bd42239083002a00248c58e3725424bb497a843f088e268297bceb708063ae28c5c34901f5268684180a113420294259918aa5eb012c77884031dc94bc62238498a5db4a8471b804b25da154c77283fd096a3b72976ce3725e24bb2979c13b05a20cf2978c40107fa4bbe25a8ed8a5db38dc0258ee1080e12d476a4f0b9e164362975c727124538de71b92e9809638ba971d0e10a7538de71b92e320f63fec2758e34a5c7011c70f92e31c464b9c71a855322a238ca973c11b25cb131440252e38aae156c71a83ff1c6522064f785e31101) (ReplayFast.packedGroup 6 0x10ec27b870d079e228c38984368eb7182c2fe86950d2e203c451813b0eb51ef628c865f0bfa014402a87170e421c7485e86a10f7a13dc349880f139e206609d8938901f014402a80531bca17a46f047df8cbe17f4307860b10321c744ad87b58d261e9a3b2c7650dd51dc63b8876d0e421ed23b2c6f70d4617f402a804f0fbe1d944074819809e014c44d874b12991f663b8876d0e421f62409c6930d2a273a407c43909021c4c2b347df8e1a17f437b91f90ecb1db43b887210ec91f6632f87a70ebf1a4c3af47b58c1e1ed23dec65f0d2e1e9a3dac65f0bfa1e9c34b860b0eb51d9632f85fd0f4e1a4c307860b0ebf013c02988b70e9627aa3adc04f00a624a444c874b84020992389c4e90c161c4c2e985d112f11c4e4b785dd13c91c3637b85fd00aa013c029860f0c16229c4e9820104ca1c6c38b871f216a42f43b7843b079e1c3425e80eb05c51c3602880550942129427c89bc8e17078c11046f78c161bda384d06904c51bde37b860d131d1bde384860f0ded1c262fe8053009e0804132871b216a1c8432f82dd0c8a1a8237bc60d11391bd625b86f38c9e1a22375c8670c16175446c46e7852e089a372c021001a082a370c2f104491b5e1d181d28d9b078c11246bd8caa16da2e5c5770c1616422afc6570619156e06180828ab311fc8b244ff8cde19943358db6899b0324062856888b7174c22d44c18cf215d42d844678b8a177c5c9446388b635342ef8b9088b717842ee8bc4842b039c27f41d983b20a3c10a440f834620621f6c51121c90e2e32c83c105171604013427386fe0df40c3c345068104b6073850321d904ae0b3905a821b11dc28085368213037c08641018c1a160c20d85f2819f033c0808abf03fe2b22080c1fb03fa2b5a067caa9156e080455540bb834a0df205cc24104f9019601b807c80630b24838402d805a00c408080470806393a016c031008e00b40808f6708023932016c0b90aa615840238031020200b471d8e5108c609cc07a80cf0176019470340cf88ce011c0498009071649f40c38e47084e110c71c83b51c96033c0a784ef081e1d940964065808e00c405c810104e603d42b085531ca2118c71d802d0142005401480b107fa391c084824b069e0d1c03281430d9a12bc71c86f324c637a42778e4a821300c402380491c7e04042d0846707da028c049812b1c7a083c0848e4084e74bc48ec40b98062011c9658e4c806309cc018802d0202116c08b80b8850f0fe477740b993be38c405c4273851600c41f68101005a03ac05280930092130422d84cd04e60a1c7348e770b4227bc2e583d9092e154c4d684cb253d0a1e0248e311d3e16844404273899a09cc2ad92f11cee13ac2ab92771ddd09ce05280930ab20a1c139455b899a028404980490032005400486a90ab60f847c3867925a20c641cf834d068a39a4737807f02860b9c70588328ab71aa426680cd01d6012c02491970b3219e427592d10ab60e7c18c455b809239a473b8e6f087e154c0c882e71cea1d7c94f45598abe158c73b44cd8d0a13a483d84cb099a26a42ed8878899b0294049804907b23e1c24b89ad0b423a7a22dc0310202116c27484cc88b700c422d84ea898300c4260853d09d6130429e802d022e0404266c75b20f513060168117101e116e01884d30202012c02484e9100a3ea440e84cb099a16d430b882107cb1ab4830867e841f0764107428b88020402143c3a725bd09ce24e8e768377484c2a841b98a020512083c189016e440a07ac55f0d5102ee028804f00a6028c0508015002e02ec7048e11066609241a781428177014402a80930012061c93e84431cc102e61fe8e70806300b4018810102324b92018c10104e600c41f28804806309cc01680bb0fb239e40248ea107da040401882e505ce3b4405c8eed0916203c71b856e817306240248ea1014a024c01f91c91d720a1c05b808f0e1a127405180a10a7a06ea018c7d90312012475080cd0146024c01f87b50dca03d488080b9016202dc7768e1d1d720e2c76d83b500620a2c7588269057d03d60248ea1050e0a3c75c93051da102ee13983ed020200b42608eed07f2116c76d86bd037202ec2ac80cd007e041c88086e5009e015400086e11c3a3bac22280f48177028c05d855a8ab300b407580a50142064c9718ef0837304042608eed07da00b4066827308b615640248ea101420b941738ed1056a06e436b8eb8837306e41f646d78c663bca35ec0491d42028c143855ba1123ae22acc0491d4200fc1d183931d723b4414380bb05ce06443ec9100898309cc08080a50126130424e452b87121544261c78d0ea913062ad875b1de109ce016827301d612fa241c64f0cae0c42139c101005a03ac1f681171cf24c0c050809304e64bc47758f670ab6159477889a3099607340b592f71cc90fb601683ed0906130408c8ec68983011c721448387da00b407592a71c624b0476243ed82020fb42008ec4837706ec1c0837c87db0294049849d07da04042b0855b1d8e3b24260880487db011c72181011cda4b9c4028ec70996154c764438b814a024c8bd430f887e126207ac093001203d403f4273a1c214d210cc2af071106e61d18fae830f02840498015001205c48c5807c825700248aa4109874a0aea080c04b005a028c04980471d8239240668101030e3b8c10c8e73022e)) (q (ReplayFast.packedGroup 6 0x1364622537f89c6135451d4c6ba08631ac28d8c60a087148428e8c58a0830d249bc833d207f066c0be4fd98bba177c5a14a6b867a0cfc02d937c8a8f016402d833e89c3139426b84e114d5150e048809b03aa3e9a26dc4db09be139c69844db94de136c54145418a8241042a38fdc8a83150c2a08fd89fb73f6c81f854520854df616b82d9004d1bde28986f6a6f71f6409550c78cbe431a9bcc17d030202fc0ea52158f7248529bbc5130a1a32729bac45526e7030c24e5371867617b432c536f8912144c059536d8cc63d429b5c51b2112414a391c0410e454ba627192e8a5b3148426b917b25b14da60e283aea6cf0b1c16e53658c9e12bc3445363a5221aba9b0c1fb05b929860758a6093ef0b444fb535f843a4d762db85b326b711f484c53598c2227728d6c4a323594d5e30883d90ec54d5671c871aa6a7413c38e875307054d460fd92a6a69f1dac9a6c74f07114d2e0da933d02c910e6244806308714d2629090e8a68f095c171534583621f929a1c7830ef242ca9a0c7790f052b5e56b863f0c8a3d4299fc03300f9057e0d8815ea67b197c37f8705216a1a8432282dea677128c27951518a3a454299cc5130a1a358a99bc20103fe2cd274cc0f1035e3a6299ac6790b021962999c20103fe2cea998c4a31b1d4cbe292851d1b114cb69968d990a222c7a996c50d0a2a2c6298fc6530c9e4c7a995c07726530f6c22b532782da12f256bc65b15ad4c962428548a64735a42878d949b07198c6c1532184022cca6c1c6651b052bb6575850d15d94c7e10e85baa63b195419d470d859203c43868162a637129425b90e1077a44b601d83e095af44b436f864315ad4c6684885b4a62f07ec5dd531583fa2d2a989c2d106e20cea988d311161a144c58f53118a2e14546b64b09a622144c28a8b08a62335a428b8b1a98a706d44264ad195a2314c28b8ad495a3144c28a8ad0a61f00f401c84bca157197c855530d86b241f2985c2ab20f94c2616886770cb14c1685a92a6a6070b441a1530186b24632965c2a925954bfe0ff918c965b08040ff8b2ca5fb14946c252f9836a3a6297bc0bf00f946a60a291a9067d095632f8254a5eb07fc59e52f18a421ab2976c26702b20e22974c1b703754b9e16892e58cf20c32971c75125c31bbc09252dd8a061962909d21320b14b463039094a59f07ec17152cb83560e22960c1b5035e28f295ec201254f0b2416e476586921d921e5c3c907954a7e97c86a0a5370d1442b528780c610ea855d0ab0d4149f61a282d106ce0cf293dd06904c949e603187c10ede10ea93bc03500fd498e1649262a4e706d43e75271855209f28fac46d0acd3a661ac8e98870f1c143ab81b5068e427c19d812706a247d41c3805f05520a02937c3510705498e0fb82dca49712b40a08506a25b197c896524585a247ea921c5210fc948f6055837c8f971f2c3eb51a9828a46a291dc2d106e60cea918d09f24370cec0d08144a4270b24967521180f20a028fcc46d0939478633a85baa3b706d40d78a948b7316e433f51d980ba415c25b84b9077a03dc01351c98c5615228d6c52509e5462e33585250f8545ee4418548a2cb1a4c0dd49df93be2bba8aac0a906f945462908d7ca28f0f6c91851378696215a88dc0d901f5445e32d865d18e54396016897e92ef00b44bb493d805a24f2864c29f218306841bd44c389860e22844c781248541c635a86a8a0df451c33f501f8c920b727d7c66d06b21aba7d4c0eb024e06027b3d0c923213d5e34b865f250d3c4e1de858e9dd70c2c758c19f01be0512754c0c709393a6636189229ceb15d47254e6f836a0592732d24502c93986334929a9c9719d42d84e39a16a0b8a71bc103218116e62dc87b09b0f14946c34e3193e20e2270ed0bd0f1d3856008820a9c17065c1d74e0985720a12703c0a703a937d690190c922411f363e6867e9bd30f9c7b74de5807a115a6f0c3dd1b9308142ca4ad7a16a0b7a564c61924e12afe1ee845694c307dc1714a0386aa1b524f7c5ff0d41231e01688c693d70a5416149df836229824eac1b71405274689c86ae93531a5c908496f836a06ea3b9c18b226d0d8e0c78772832306441b1494d88e249ea36bc0c50dad02e630780b891b30a6493744fb894613ea370c50d24790a3630091f8846b0a3411a41b983da1b82086c1a30219019e0d181b8805300a4033488181be3d5a433c3590f3920ce0d482b49033182c925421583460852407c1a323c11f7e14e906e8fb3143428989868f7b145c4c54771827614223b2c13b0ebf141c32b83408eb7014402992028e2711fc15080ac8e1b42dc16f46f789121522095c7650dd61c4c34a812b0dd61d94389880f0d2e1a4c307875b0dee109c35386a300aa013c0298501103237d46e4870d01061dc405f80c1066e0eba095c60b0c1e17f4027805311462704100921b02551c4e375865f0bfa1f1c386c6eb0eca04ae02a804f0bfa1bdc21c848108760f3c8fc870d0c1e1a8c02880530e2615bc25f84b7033a43fc252812b1e2617a4786475b8cbe17f4028804f0fbe1d6c307875f0d421c14390923b105605840d787ea8ebf17f437b875b0c1e182c0288055009e1a4c40781a323c21f6421d83cf0ebe1c7c381886102c603ac25e475b8c1e1f7c28c86f70cbe17f40288055009e1ef491d875b0f4e1efc3b690bd23f2) (q (ReplayFast.packedGroup 6 0x88a074c13102fa066407452538cda494aa1eccef06a632faa1dc355070950e69c689f1224150de2118818a86b0ff4771543381ee04dc8205431805a138443a542f8c9e4d72645c67928461962641cc83191550b61aa8c7aa8431824133514d96ce2ddc1a98b8696d307ec6fa4b5796d245345ab44e1a8423a0a26dc4e109b550ae0fd9120a8530c34a13c0e30cb150962bb85f921f61642a11c2d32845502602480a32811419601b9064a843508475941c7838e17d2a11c2d5004d3aee751822f1d752da61ac835b16d144e60168874a0c30a941114f878cc641821f2c66307c933267c39378991733241ad8c8a86530d543949139065150861158e9493b327644e6851b136d507e82b802701ee12e2a0ec07b08a5506e32b830893a30d544e88328a83318044d4c65f1351505e1aa832494af0d4c52b53cfa79e2a2c2928a8295272a4ca0ac51b1511504e290851d1749320e1ac83551905504639a87d2a00319dc800540f81b6037432c53ed8cc64fb28c6c6750b6d400616a83089e273c4c7594f87833a05f27b3d12106aa3d9a7afc2cb059231fa3d6c1d502f5071e30785770b22080c2c7803d0bf20ef40e3847900ba0d3c8c690010d521aec3d685770cea18947c38659004e036c7af80e50302141c0ce91ee8f5b071c30785770bf2163c2c8803d040646341de900108f2017431380a3014e009c09c87aca81b0ac494b518d877a11e402e834f084a3bd442a829b0586024c0628027138e03640bf47ad8a72141a3afc3551591071e2bb860f0bf211e402e8019069e1aa43d68203040a071c3af858f077a1094a0686790c4a3e1c8c6540d8b1e0ef423c84252002017431380a3004e04e4283855523b1502e287918aa813011c050837b060d46361a79225004e463409c940380de05fa8c6d18d01594c9e2439232a31b04d4297802722bb12b42834909863e4e1a0e3c07b10aa107414d82c3012a071c48447ad869e0a0c13e806f22b91d7e00c860f069e1aa483885770bf211e402e81f7040608142c783bd084a40043af87ad0c4a3f648c68977264d46362ee85df16d62d645bc835323194c9e0139225027203dc0be4fd99fb22d442f08c4ea00311e402e864f095a009c0518f870c4d1eb61a7860f05520a0403785770bf211e412590710d52080c102858f077a109418b875f0b3218941108f13093218dc80087ad20253c4e1178e948ebf11e402e86270146009c09c85070aba19ec7af865880330d3c2bb860f048217d400c8f1302761d7c19f82a70352469a955c48b0912348a789c5770c1e09042fa85f908f24aac7898424a55700642bb860f048217e402e85f5069e01ec6f0885508360a0c14d82030586024c0628027026e05fa00cc5770c1e09042fa85f900ba50149558019048215dc30785f90bea11e4a0094030ca201746f0885508364df47c39086803309042bb860f0bf217d423c94012806195c1a7805d084a00641de91a5067e04cc05682b7264e0a028d2c36923494aaea00834f02761d7c19f92ab211d501e099833ea80b183c478540380ba0d3c84f833b026604ec1b480ad003210949ac839910a950061a7806f05720a025fdcc0917f6137451753ff88821aa29fec13b0a154fee25383d3096d4fe63348d8ea7ef025c04a837ca7eb30841008c76a56b19ac95a50b18a4a42c29f9c29906f94fc633c85b2a163128c858501f8e5e407a9f7d3b30f7d4fb6335866d19514fae8d086aea43b19ac29284a3243a1ab29f4c35921de2b22249c493092202b2365c5190d954f9e7a68382851715fc14552b58eea417c251852509a21ca407e92b4a7cb04ec19e53e387a612f2891c66b0206219c89184d08c8f181c32347cda7b245123cac6630f99191e32e82010dbe16263ca90b505c60b7407586470b1212f28f8c4d723e1442e01e910a8e331c643a75131870a44c482e53e1a7661c929efd36901594f1625193c509e94c561009314a7bb19ac2518525243a1ca26accd590a4a35ba6cdccab06b2366a9edcb9b0a1e2ec297ac20125e94c860ff9320a60b080498253d9824e05f2497c92f0e514bd697a8bdca7af19043cb41bb891206ea9eac76b27a71d3c10c4589879e16229e8c4d90a1a451428d81b72501459e28e9166a197219c86592a6a79f14742908a80a79b0b249e4535584024d541324709855e1c229e5c1fd14294f2686a93c793e20b7a376c7270dd94f169a084d08a6711dc29953c3827647429a1c4a30a364d0c8a253c1a39a0fda9dfc2a51bbd418633f90610d5d47c633291f0a77b02a424b53bb836e28ba9dcc0e302213da67b48548a76f4d0482953b5855e0ab45be50898a1a4224279528f855e4a3a9d9d0bd09e94ec60db87e4a75f148473053ad85622cca9d5d393275300dc0c053a78946146c85953a585ea0cea9d1d3810a1522b61a088ad06794e862928d58a73f1dac3e886ac893f122424f46b38ed61f44359539d854a08829cdc2c9218d4e662ba8592a72f0b241755395836e0e2224fc49f0cfd4e4e0be8181017e02021d8c57507614e465ca81fb18012afe3088077157d4e3e1568260a71b0aac1c1528980ae0174048809f25111ffe01687fe802701640098a6aa7174df419d53898d764d629c2c50d27094e1e0878306988712242458c42a70b451428d9088a70713ac25b538188ee14e29bfd37f146e) (ReplayFast.packedGroup 6 0x217201fc0a5014214e401f8969011e267483d80ff119a26cc08588fb059a03ac87192eb0fa10b3608588fb09ca23b2085c66301d60124023810b06a20c44168891f09ca3c2a085c4e50f2903fe047899d014a028429c92ae811f029405085390fde4abc83d84a501d623344d980ff011e2014165936c81ff00540049180807f25a407f803f09a60b3433e907b0cee042c4ce949521c2526c07584d9136e23343d793cc859b00fc402897683b34684a1d403f81fe00fc3f780a5014214e483d810b12d2024c40e81d5036e0c7c7eb410b92d22554085907a807f03fc01f85b512d2042e4a1852112b100fe2da899d0cc225a4404867f0f621cec2da851901fe193c2838127007e06dc0da810b03b2023c1a988b883b303fc2da88090c9e14642838127007e25a40db81b502160b9433e80a301420c643f0924106ea1fdc1a988b4821725a428c86610cfe1ec439d872703b214843f9864f10be4904085940883b3193c0ec88b9011d00fe32785b50a3225a440486610cfe1ec437e873b0fb603fc01f41d98c9e26dc1aa808e82171edc445408f908a490448f403f92d2198433f87b90eae0e24158803f0a3e21e201fc9690cfe1ee43ab838905660ac41c28289032a1ec4393802d00960124023803f011e1b7436d86e90e8e1be4360870721b23d442dc82c9059a0d940ec85210b8a042c1f58f808e0f00fc0ca808f0dd206540258049008e4b7c71d8e731cd20b9c06687068fb747dc3ed48098b6a20244b448b58096011c7c684cb204920264ec88cc8fe3144c3b547b78c9e490449b8507224250ac09381f703fe22d490189e9069e184c11991bd04f91ebe4a1835911f516d607f80a10cfa029429c85b506323b222dac5b5014203fc33e8049002a1e541a889088b6b03fc04980a103aa25a4052804b009216d433c89f512b214e441081b71f9616847f045b581fe024c05081d50cfa25a4052831912b214e441081b71fad0f961a4833c81ff19844b494990b6a1fbc4738ffb01fe26dc4e688210a1a128c82e91f10f621ebc3db81270e4e1dd43c690b309a2152c488811724fa436449b40ff9ff6239c05280a10a721fbc2da8969293219f407f84eb125903fe33e83810cc2202482e879507ca1ebc1498775120619e43f890b101fd1fc602387f111fd240e3ca83e5052619f41c086610cf60b9407f8619138903fe82e87b70f1a43a43d787750f621c9c28684a323e2152c26880ff022e43641b048098ca2202448186790b8a205a481c7f30f2a47c41a8835b024e240c3fb492d8096012480690450b4226b433c88fb11da1e52402c80512d1239e4b4949911ce201626b84e589ca2012473c8e721c923b60248047201a0b9c7cd48e7a93224b43f786610cfe1e543d8872711ce526433e80a5014214e43f7804711da0d6c48f87f70fe30c6c3f848ed9f0623b2473c0a5014214e432794990cfa005400488e6925b029405085390c9e526433e8661002a002433c867f0f621ebc393905f125a239e92080fb11cd24b63f78f831cc224b27c1c5b5293219f432790d901d6239e27584b891bb1cec45c47dd825245123edc7db0eb649043ee48b985960c9a3f7d49712d116d64b488cd014a0284025853911ce14847728969119a239c29080a5014214e4a4c84d70092011c2da8f83119a239c29084d70fde040c45c83e50cf2167446e45b5809601242d088dd0b6a185c1f249d98a42239a4cec96913b2148428e899ca92f00b4a4b549b90421484402549992d200b44bb907b292f2584290897ea92b23ec2908910a927012402386550c9a0c3235fc69705961afaa48c67928da1954188520b868e482a8c6c575009601248c6548f8c2610442ca5467a432090498e52198c1e48624b4c02d12d1478e03d91e29bc318546f0512b8c2244aa05cc347017122f630688bc851b144c146534d8c26519a672c69319c9445e32f91168063197c01852c78cba4b1a880c04122014d1e12d93469c6338c486c425b8d32096c12e934ca68f1dac36f874f216a4d1c1c4548d8a92220c394548b85720adc05654898a1e1b7aa43c3ed216f42dc86c53c7a78e50eaa42c1b50a2a152aa41c51d0f3938260378e08a90300dc01d817aa8ff17d43ef85baa8fb015c02e8454a8f7016402e850aa86b50d476d547985f219623d6c05900ae024404d87ac80270d2402c805b013602748d38012a8ef15e41eb858ea8eb045c72054738caa193418544ff8cc613fa2d5c5ab0cb151c61a681c90305291e1aa8a46a8df06a41bd546d8cf216daa19d37d286551ae25284a921d951a691b819b034205faa19d433004d519e2bd82030b21519604b8e06a8c7065c876543da87a347aa30c19b02f5517e013813714d5517629080b2a8b71464824d04907094a9673692a51c555166165944aa87307eca1c536b8a1a4daa672c6950d2e3392a2bc3d7094e12f2a2ac233232109e60cd827903a9514e02c805b068151461aa9438a01f1a940c14397a01e0e5c7f7544180ba5102a27c537021a51360d4833ca8970d541935449a3aa1422a23c091013a0aea8aec13922b90a5614a829b0be94ef604a93bca84b15dc2c89425288b00f42c75443834243b28f6c02123d951061de80269c6b38d472793f9822e39e21e4c3c90849071e2bb81c69b034cbc6c085211b311b0e36182dc89ff13fc9fc543f8546))))) (q (q (q (ReplayFast.packedGroup 6 0x6c0ee809d013608340c389f313f224c4962837b12a60d5404e800b003a088c442820b1d2e08b47424187841a006c0ee81870b420d8c2e18889013a026c00e92c506f6088c447886f06463a5a1b1c09d013600744f389ed12564b141bd894f06aa088c74b420d803607740c3809d0016016c00e805905a2427c10683630b4211844558851044639f2230c1870b42002c00e820d03ba170c04e801d044621a443282011cf90d8e005801d00b60164168909f041a23f404e809113c6238445782010446221415d80619fe239f200dc1dd030e026c00d800b003a01842d0890d10360454442820b0f42040c1168e3c84e70d6c3e14061813a027c313809d003a08a402e8e9d08c2015c70780591cae016c748804501363a942ce85f70bf6183c3068655115e265413984e500c601841b18e968f4316844d844e580b2395c04d801b01a6045471f427b813e027402e805b1151077604e809b00b6016427281dd0ca219e413941dd9dee465c272809d003a3c2c13d809f013a017402d91a30d461a2c0ee44e583ba139433a87a1232d139602c805b26064b14272887f064624ac43785db12350c8e005801d0416016c02c8355129e2314191887290ff002c00e820b00b601644f6893b111e23ac191c1ff06451396005801d0416016c02b8e171d563a1412884e51d0a0274048823105863ad2272c09d01220b0c27243239caa0c8c73f470f80b6016411ac345067d077694a89e683b7384473f82571d4d061e43f81871d8207740ed947b013e026c29d41db813a026c02d80590c9e194c32b85b7046a016472f805b1d5a3b341a181da84f7027404d805b00b208d617a827283bb016472f805d126d076e1918934830f19d40c3868b0d4621020c3c057013a0244005805b003a061c962820b1d12076c161827a83b7015c70c805b1d5a0944a23886504623ada0c3c6750b32027402d801d00b208842db865503b6061c3fd41db813a00741108e9b00164a4402d8ead045a076c387910c83b7016c75681dd00b2397c02b8e19013a026c12881db046a0c84950487fa55e16f42e4887e926f142449b89caa55f221404e800b003a088c74d822d2523082c744525f804a008c16d523f8c22163a78fc5751e3d10461ec8411225548f601184ab23eb142c4738504a3e31aec29c8677247946f61a3826905320d040d080aca01b0d3c8064aed95da14542888d06a35f0d1c8d7823d271546be013814114d5105620a852d0a0946162bb802304820b6490c9199213e11e40a08424a303016c02e91989b93184c1ef8dc8a1cb09041a380b90506030403f50e38af6080c89550b986aa4faca1d50b38a2a1daa858c2a70be941ee23c917498db122c6224bd9969631b40fe8bd8a08b4cdc98b8c16a04b04ec93e500da9164f7a7fec1c90ad53fee12088fc889311248f54fe1818a0a127edc5ff0c02356a549d3cf15262a6a7ebc67906213e863078f9b8afa17d27c1c339101e4dc27c0c69720f93c7e14e85ba9e370c2418681a52852043a207c50b081e1412786c00f23093c2e18082209a3b00cc0424cc78066009c07b8084991318441ec858e98e7184c2c84c2b87b212da3b8c41d0ee12f8e23f847723cd2e7e0d1944c96431a9c0bf4b1d804a007400b800f06924e2a371c1e323d1062606681890dc52bd601d84b695d30d6c1678324938b4b741a040678c1e090419f833b0caa039403385f88d9f2ba436789c495e318442cb40dd81b203742834ae982aa271252dd0250b423ff2508c64f2835283668e8cc706b63222503c46f07e927d628e905f217a4f5c35649e9a34221324ecc567018e15aa4e6d1970c4d271678d814f1e1d1b3e0a98fa081631b3c0588bc50b7a2f224dbcbc516a2080459d49b383f607f463946cf8bbe17442e28bc2837b06f461581fb17c506f60ff81fd179d02c62ea85c91b6100a6058815500521b3c0de49ad9c82046c75c499d9d1a046c71e42fd844e088c17e81ee92d3007c1f042438c4a090c2fa4959869a05fa4aac1f10491250e0d08337239d24de77284ef1dbd24b62a981a7097212a4087491f89da0512488c3e1004603ea481c56b08e246ba47fc6030bfe2ff247dc0950152126243cc00d10f123b6167832691cf068c0a148dd834e044a466d4751c5122d65cf806316711ec601e802707ae1ec2445c05300a23c3243cc02307c1217e1a7860f20e1217658e8a0d036e2bc2422c5d315fd207635a856e8a8315047ed429d83d60a741104809a6f206640be480595920ac494847f78fee06dc0da8a068fef296c0d88ae88fe71fcc68a8a6703622bd23f9c7f3164206bc54d47f3836e06d450843758c160dd23f7c41d0a151f8615282268fb714b48fa85048f6f146c92f47b1807a08323d7c6a30ec51e5630688568e8f108c2824707807a510237cc4431e3d1ba63c887d1247e152236dc04714d6037c013467f8cda42e43ce46638c1a27722dac16d0289147e0f7822489cb016c02b827b10c907ce12481f30be50e3e1cd838f0d510fae061846d088601fc008842486eb15dc2fa436591ba1d3a18cc6651e150b36075920c821715f490c403f807e13ac4b4949720f503fe33590b90d6100fe085803f014a028429c80ff1de1042e40290e5007e02940508539059a042c4d942cd92d21484957410ba0f603fe870899c807f00fc872408f8c02) (ReplayFast.packedGroup 6 0xd24a2f52158cb6485221cc51508714a3e301928ea85f12aca17474b8c0e1d2a9aac60726a94fe608c93f88027002c00952358a2648d299ac2d32669264635c899094930eec52453eb88de4faa697cd2f1a86148469d54bfa1220fc422954bd868a29aa86dc03921b53f3607d803b086d0e6601b83bd088a0f821c6c38d07321aa23b9c11b0ee5157e327855e93c73f344f183ff07f63b627e6cfcd1daa101477054bb89d21ad42b354b98c9a195470e54b781f203dc14542a38546089aa5ac237065514ae0da852aa91b1484a4654b386a65252a58c2b1098552be2909496a95b220ca4254ab85624d3aa54c8ed024e48a2908c615067248449be42738a4209caa53c1032931529628e948ca94719d473a8f7b0bae0a9438554a18c660e22a4fd08b08e2527604a8538a93706743a2549986b60b3c07f5497836a21a2a4ac2cf218951d63358355227651868d08728a8a713a425c544d89d2043c06b80e30971511e288812927dd4f6607593d8a87b15d4895542d8c2a487aa14c6030dbd4e3e301938ea84f276424c8566a83b11cc24e506980c6145c8348266a83717e42f982a10c4d05d60ba839f03a108de0298236a7d715843e453e9818a07529efd25f23994f5e158874f22754f3e9e78b2e823f040c08f53cf8b9617545fe53458a2a4d129e6c30b061a0a8c0f753c78a3248a2852c4e921494e3686982e894cf182c533537986b62f9a9b8c69327d14c7e72b86530fdd4c5e52985b2a5a7135c95651df86aa1ac210ac2a703524b4c23f821506fd27362e985d11aa908564e69317054e06a4969931f069a016423f8367042a3a4435c919d0d5219e48ef865906020bbc1d9948b0c160824962893b08b6118c9b6c5d117294c962899324939b0a9c0d489cd25a50dfe29d813b06fd27368ce804b009206a4153847f0a7604ec1bf867913994cde26f8960a63f0a9c0d492d308fe0dec09d853aa5a705fc4ac92d2a62f06a4153847f211e481c02c8959234d4c0e252841d081e12f272ac5771cae184453388bd006a09ac72a4149828605240d18504849f017c1278396a5f7473484c51b1812e46c205fc0bf01054bae35c920ea5bf0d4c1ad8cfea5bb11b421252d782fe00cc0be52af807200d40c05231868e09048c2801924614aa63079136a54303640cb814480ff00cc03f411f81e2047c37689229c3b47341f9454b90fe3142279c54b1c3a13ca940c50d0a3a4a0427a52958a1a14744fa878f0a9531b66368c5a9deb17e414184791de94a466c08dae97272e4c2de85c717212e4e5c985d3178549ee30692d6a4f3161472b52738c1e09041a38282a4d3197c83e49319262399c74785451d1524c6498822d1d46151474f525d87b612f2924c1af01e238c2911c34f02f944fe97d833aa22b008c00880faa21b306c2448c069c87017423b925c9ac718042ff8d629aff35fc2908d969c573b1c72181191c5542a6327865706153fc683085f49de71ae41a692489da33bc477986ab1da13f364f18ee29f0319dc7b8c88106153db630a8498990301246404f6388f63a42785d2a91cd93bf630492789df71824031851724f53be612f917905b93bde30985949d5b185c1ba4eaba12a4d4274ec3491d393a9e2758c2a9d4b07dc2e54e9da4824ff45cf93809d2f185c749c40d10313a460d485389d03183c12085f89cfb22f41e98e69804e16141238e57883a46ea72ac07d018642a270cc07707b6115270bc6152839294e32a864d0611263615392688b6b03642da490d921a26341ac835b14a5384e1a683ae99db0684a304cc58c4e11e42fc4cbd882e321e30691e6990711149414c8183c627fa187c46d061d31fe24c917309392abe30b881883df07bc1114a678aee1652528c60f05091d9e0648a508dbb039407385aa88270edc20986dc8b5f15f432c45ab8b4e16bc32c45a58b4a16aa209c7670825295e169931f2669294614d911494930f1425e4a4781c2509a506d1cd20fd27fe1e0913e93f3025c04c862693db493c45c49e9869e01bc0c149e7a71a27c49b049e39db60fe477649e18a8a3f32416c6cf1059272e5068ced06a632f24d8ca0d06b20d54640498d921a295c533490d921a29424c4cc83287925be643835b198924de1a3893692a73be47b6494f929e3dc42168efc929f10c42148efa819b0334880452b8a2a14aa49dce95045a3a0a49bd09f03420cea486ca471491230648688c0926b399c498c22d1cd124ae1aa835918fd246e1ad948c921b24340db81b1155d24365bf81af1569230650f8a17036a27fa29bc537118202b2457c8af1c5123ae0728142915f08bc7134061915e0182470c359285923165a08b2d170122be118822d1d2522ae25184ce91531a4c34b8cd4898706dc261854a911f0d547c043ed836a0fb2444c513037520de02e805b00b20d0c32b850a803720dc00d48738c2221ca442c05700b2256243fc0f115ad21ce1ec947c90df21bc4c6850d131121be2878513137d21a64f4886690cb1a942a1401b813e007c84c801a90a30d14a29481b8c1e21023d0d0bf09f11af632886550b61170e301922289cb145493941e986960d140f4446185964f1a1b1c2c313c10c8e0d780f11ec5083630988f083bb016c02c82d1213d076e0ed81dd1c1a093470941dd849e094474041878a2a25ba00dd1810035007632886bc8037)) (q (ReplayFast.packedGroup 6 0xef49e1850b11d60cdc1e094e90cea4672196c60b0aee4bac838930910660cb41ba43958d261a546a1838f0d6a129427487da871f0e3c3498d551a72137c53b438f8d2635541a888a90d361a6443f8d4b18a223cc24f8b030c7e353c3058577128633fc1b3838f241e0e3464d8395242637ac0fb8ad702aa299c89580b91092370a4a1c69b0d3243343ab92148c7f1a4c4e6449f8d261a546a18d4b0a321294454869b0c7e04ec3f7849f1a5924f623f853890ff1a4c6aa869b0d3223cc628887f0d261a546a188a90d361a6456b80eb06330c6487048f38d26355434a8d4311521a6c34c8c51245621fe581887f14ed231e1a4813b067d21d620e8e57128614223a3c0092a121d1c01347dba48e1f6a410c00907c21fbc0a08e68902f19643ffc00922f91f9e31883828ecb0abc59746c78c1e487a2afd4e529c10aee1198eac818b13a42b540a58d8e1542051c0090eca490411e95088097518c0c140498d2a41ca023c0090c1e53d41208e810bee195449b8766807f03144f5402d843a4fc200bca47021d00562be860f0bf61f7c8f040098ffe012c01f8049008e005400480a501f607242af92bb01460aec01f804b0012005449e80a501f6296c0e4802d002e011c8c68875118e25b40ff868d933a399a2afc04b127a028c52d802d0626011c4b090eb11e50296016896114b6028c016804b127a0c4c052855f11e5029605192b1014a0aee016804b127a0c4c7c440a5805a012c49e8313002e011c8c68875118e23cc4b68103257d028e52d80a3057600fa051c93d00961adc34686750146029431390dd0092208440b87e712a1296e01f84e91279005e025893d0d6e005a49ec93d227125de35c834d221d24f62ef89768abf040c2af40178012005c49e8206935b183c2fa493d80960d2c0048017258521ae1a5926a8abf011c72742bb809600240238e2b002a3c2c0e480fa812738fc1158e3c8097005c004804b2272012404980a30576081c03040a1a15a13a4435404b809244e4051809305861ffc025893d008e0ac47ba831f01423fb452d89ac8143028404981d50abe07327bad1390092028c04982c31eea01827c3c34925e53de627684249ea3184c83b454f836e153a4bfc1031ef125ce80485a12079245e34a94888f730d3c03d86150509157e1a7861320e10c662ab91888097231c3dc804b12ee1ffc2af80eb005a01240238f0b1d2a3eac26989610cca0c647a88917059223cc18392e706a225cc4bf85a31f0d1ee60258977005a24f40d587ff226223cc463933720b21ee43ab9213071207dc154929ca263011c024830706a200b489889608abf011c95287fe80970124023804b0abe524c9849408a53b0124a184a5b89d200fa025c0a301420df449e802d253a012c02488f312fe25b41ac918d14b625ca94ed29d005a16f44b9551da4f6194c9235403838a500aa8dc24706814ea601d93a8aa330904926833f0caa0b440d482b52431545e252905aaa2b196419c8954a08f195432886570b6e4efc35e4c29859e0b2c61446d18c220f643685045a1222062635d40f0966436a631c57921e60f5c2ca457b8af6078c2c84bd9a08a2f6262dcc6b18b6318a232c4650ba2118a232c45b08c617545ca445f88be11ac23290469e3b093478e472380a21c8a27ec4fd08ee0f22a89c12927b954461a3833aaa1f014c02780551e5d543682b84bc876b0ed41f4c04508d20fa2a85c6592a1312b42558026a03318c480c4b8596760abc5c25507a38a02aca7355058ade06742b355038aee4f84a0d55019d0211e490c54ff806a082aa7ed05b0cb153ee349869719dd527604c949ca9f3183c2c2823f0be953de2a98494a9eb0d1c1209050a27f44fc1a1471380b61c4a475c1a1066a23aa638c0950152127262dcc710a4a316a97ed2fd1b5153ce28e851b1a7153c61a2833aa9df1e2c18854ed8d2642aa97ad2f516a607f40ff8bdca9d7349c28b8afca9d3160c21185fa9b6b36dc2de8db4a8f3508ca3c54e781921272a72c4db1a92136453a4f2d80a6013c79654e384820dd23e5c7cb1591538626d8a871a6e138c6c454df8ca219542d954dd88a6019422754db8c021efaa6cc41d190d535e1a78abb0bc22c029c6cc2b0ca644aa1b2c12706c942fe9c6838487db03c41f643278e761e0419386490f2d42de85f86e087db42dc1f646ed836203c486c81258dda138c09252ff85624bfa66ac3bb096d25a64708cd48017002c4b447a98ae21ea21b2c3650709535623c84249c3f046c70f43798d4a11bc1bc54d38c0217fc6ba49d98ad606644ec53e18c4a479a9e6c12927c243624ecc9d9039a15aa815c0f129a53fa61aa86930f7e1f0c889864328953f4e5e682b11a3d3f3e7e98fcf0c623fa27e9c6370c5e3f4a813c655279918ce81390170c6640aaa69c1af08c141868308310a9a30d5440254ada95a219aa67c5ff14f953362f8865885df0bbc1bb542783ee280a3edc7db284d532e0a7943a899f128c29284cea9930d6c3ce54c7a7da19cc65f54c59b02369aa61c48b090e3582978c66b25e148f620c923c80cf0d1c0335369869a4da2704c34d1c1150be329942ea9830324a0e4ffd8d723ff237cc47b22d5090e2c08242803f11b437c4013803e004a950c167254146d630591b49117013c445414b833e052a224c0c30891513e23b944ea8bf) (ReplayFast.packedGroup 6 0x37142c752f390ba06bc0da8a96a5bf12bc32c50f7834243da96cd2770501165e00d85970b224b361ef8dc492170f644858c2aa153146c6d641d3813202a40e947f1a93a53722e6c6050fe116fe2df85cc9b6742a40f745d9a5fa36522e6cbc70b9a36ca2dfc5bf0bb22f2a965c4a5081d4b269908b48a58700dc0c152bf894a196295dc96119154ac60198284a53b0dc41b980aca4bf14e40d1850aa497194c6f584b899ab19e49ae946d094e3352920c27d29fe0a0257acaf5097148be6fd84bc9dd70b441b38eeb24f94896a308384a42b128c90a50698c1241a290ac511279948462889512a3df19e48f752078afa503a8f7c29905364c5a4f8d12113e244ea1f4c601122d0ede1db83e88cfb19f423251dd8a5a108428251d991020c428dec21d28d946be2be8c8a911303dc01346298a42196c31446e98c022222314c6e90c521daa31ac69321e118a631a862925b146961b780aca33b0d1ca33518d8a2a312224fc49f245545f65358dc2a2c72bf48adc92714e144e6120833e8313045c0c44319863248aa193c35b2906147409483270fa144c621185f2a21f34bc28e85251a6144161a790fd80f605fa875c103059e0d6c87590c4a1b70d6c82f911321b61e7207fc10301fd43ae399867f0e76436e28c94a8a19b1474964508f8206149433f50598252144482c50738d72072470950598f7e444c3d550578c461894056503f91c2321447092df198125a63118f5308ea479a470c96906a6238464d48eb91d6479a819d033156140f6140909329fd40ce5ac8b431432047c5c5502f90f2399a3bfc77f09f1047e0d884d9023d40b64b084b881bb03747e64f3b95b6145464941cd813202a40e64f398c0217fc6934dc182663702218d0e1097212a4025442d83f607f4625442ba3ba0eb2214c42d086210ac2148f38886340b42188f3a885b3cf4819842d205d012e02581809eeb3dd45a1500d89d612fa804d31b27853eae28d90ce9f1310749e14f838a1a348a7bac201165d3d861a981b71ec2525273ec513171139a64e392cb0f7134fe6a3850d1a7d11a61a78468920f458c13e480991022022419d25f25f5066e04d80a7015206840cd8833120e112c5904c6b834240fa004c00918d5399e004950c8e2700243894e438012542a700c0092a1137ee00490da9be30024a3c4deb801252da6eec0092421374e0048e42920f0024483428b80120a2a6e7c009220927fe00489fe8e0f0024383476780121d9a4c6c0091319373600491bc9b8f00248064c8b8012322a6e2c009245d14de0048536998f002466347b180121ec26e1c00927153706004948a9b7f0024a2f4dbb801250ca56bc009288129ae00491a494b70024a0f44938012124a523c009284527ae004937c939b00248ec438b80120e2a46dc00911b5269e004915a933b002490348d9801223624c0c00923dd25f6004922492db0024847475d80121d72056c0090159009e004802692c3002482b4951836a4ae24a1c1af071123ce3ff921891d742442dd48a9835e03c4966487f8e62525243ad1cf0a1120ce00480a911f6241a3a2c38304660aa442a45a98c2a44da2a5c57d28fd14061a6879488d3185403d8282872b0ac45c8434381861262196c3472a310b06120931d1d01063e2f8834080cf1a4c34a8d4311520cb425283950c1615dc31f869b00ce04be1ec8e5480cf002434988a90d2a350c19684a5072a182c2bb863f0d362c0c4c0898312fa1a5c696854b00ce300c04280631b8a0f3421084230a024df4a5e8dbf068633fc0c79099048e09142f782af1b8e009c6e98dc1019611a414982c1025e02bc87e43cd8012129430585770c7e1a6c8cc88190a16091c12283331f0611fc0a080270c4e16a41eb83cc8d3700241a4813b2786108c535454b8d2634b434a8d43094a0e5430585770c7e0cb44c188a924961414915874708462c0c16b82470a9653c4601808519fe018c15782bd1b8118fe1ef89a70979152e0048dc9235d0e5634986951a86129419689831152353c1ca841d248e1fbc9e1814100ce152c31f87450ffe00cc92e454b801239f41ed88bc872b002434986951a860cb44c188a91a5a152c6a5849509120e5434d834902764f0c9f2842108464c6c9be916b25ad1a6e3498d2d0d2a350c252832d1152019c5818c0300c6373434cc085109200cc25e43958a9612543498d2d1a96122434a8d43094a22a4925850524520e54700454b80121a4c69686951a86129419689831152152c2978d39093e019c5818c0300c61a642748de3289a4c6c25b850b1e1a212401d81411b9e36ec01384c50776371a34cc693139a353a24fc4a5069204ec9e1849f0bd20cfa2a5c6930d2a350c25288a90d361a64282922b26362c0c26984e914ee152c6aa47db810a212401a8a668e8b1fbc20e91bb24f60914a8a847f0cea189a24fc009069204ec9fe89dd0846157496b8a6a865b1a4c34a8d431152127c252832d09bf137c19b87ee865b1a4c24f81a9065a352c696849509121a4c6a586951a8622a429c8a7708424f0c5818745036237c226fc60d083a395c2fb857d2339127e349832d1a961a546a188a9071e34b424a84891c0248a4916924b072b04fc3498d392122043c6fd84cb1bb90e3e92387710ca621d2196c38f0d261a546a1898311520e5425284e91bc612dc01d832d1042))) (q (q (ReplayFast.packedGroup 6 0x4a642528c8aa3b30b448ec833ca8c7518c2b75521802e0c2a39bc0ab0e6d37163298dc50979409e32990269d6323f493e92851d61547e25c8af52235547600680f900953ac67588306aa331ae48af5515834e48a210dc21b0541236e4f58a5b004e12d446d548f848e36ea9becdc926f93bde77b8dc5291d506e34b8b769adf122c6a584871add21d620e927b1d02506c23f80a910e93bd61a382411de9543611f94f92332188c212550b9b8600dc9395509883a49eca0d89f908e65372943c517250d4e9694293a4a69313649a44ea39d1e08b475154e99b262c4c66e832719512e16a748b8486c71ffc048836283eb19640fa89609d6f3a6c1158eb691d715f447554e9856253a238cc4170159097e38c825ea9ff24dc0a254f38baa2e82325c6730c95530e3008d68a7b7530c9ed54e9855a2fcaa72c6010bfe3402a70c233299f10348cc54cba9962c642878b0ca997145c2888d66a98f194c2f9464b8c964e9aa62c60b0af60892a61c50d0a262e62a5ec6030c02301a837c2b120dd524e24984529f9b121c7e6546d964a145c6bb4b078916121c5834e6b9b8600cc93948cd919a39aa898ca7b28d940c6818833c996f47fc02d87ff2262009a4b7c1b712dd061e244818692df06bc563492b996e24ac4b74d9b9b36341a532d49314ca06dc58f4da78d261a546d34a6594ca524c57954b98a32185ca8e54b78afa48043ef85b2a8f30cec1be833b03420d02662d4b919894e7e0558228a52301e40134aa79b262a9c0818cbe9533180c2ff8c1c941f2a6450745e58b0a17921bcc37907e947e67d988dd24511fc68ea87f084f709ec25e516ba3f211522f2c7ff0bca016c8ff5155901a38042835097827612ac211850aa00f02ac8aa4d159eaa45aa674c59f0b3a401a65bcce91a2a0d4c65b45e58ffe17b42f2809d212d4136349939e9aff35fc94842498c1a46ec12485f29b6b4134a3c45bf8b7e36d2a54c60d08ad524e0d881af1a25522e30085ff1ae509ee329827b12c12a6654c81b514c952266db8dab0a42363aa1ac601299d508628a8d60949f135452753a380464e8a531d2f314c5450e8a18da0a747108c8fa50978b0647fc84b8626a60f106c8dd4da58b0617ea6c8d3a30a0d35fe6bf8da50a363642948cd7f1b5936066c09291298a146c6c94d5f8a36357a7b5c41b23313b6e30692890ffd240e481856e852f0a5c6ef440b80c65082204cedb0812102c76c4953a60e50d24a7c94f12a63daaa3fce250456389a5cdc48b090e2e6a0cdc1a90335157e2af8b8e9db73b6c2038eeca8f334ac2448d48a8db29a42448a6ea74307f4834503191020c1a53dc48b090e29ea662d0911989157e2908b9689b7136c2af4a87896e21cc4b044db89b62a1a802d4c309164e827ffcfff0b3e16848184fff9ffe16748024cc5a4b217ea150ccc50be90a1e76e82871dc909261508248a8cf47fc8438cc50b06425a8ffc5f50bee01743ff512fa25e47fc1d752b79d424adc7465003a0523e3c1739002a21f025c05381ce9a5f443c69794f31a95518e238856aa213032488454619d8a101c75f545f9d82517c7624a87a8c2138c26a8a86a8c32a6426e8d88a8bf0fe475f544d87be03e490654478a26143c28b8b16a88325f496b54338a22143c583543189d64382a12d45929964362132c1f704c94a4e02d805725250cbe075832e90df10441ec90e3040a399a1abd29910dd0bae30986bb20ed04161ab810505d546368c68acea8135024228540384662ba29f1c1f701d610425f6c1b117d94b063dc803f08d1476e208912b1b8b03e407b8dc497a74b5456b8e16965b2cb446281fd17a53f362458d68930346c44c049d5a5822752074c111022603840744a0b9f9a2c124efca0b23b6277c68751ef852e47ba35fc65f0d7d028e40680a2a68f0d2ca0146658cca531a267c66b099d42ee35c90ba805b160401642c1868e0b0291fc579247d47c625393e29f03197c9a34ef59dea17d26eec3131f010e1e28a838686630cc46ee44f38a1a13ca77ec5171df9373602b8dcc849f0aa412750e5835247c26e1c60f21c9331e02b8cc68db7151c36d483b8d2e20ea58dc60b2849071e30781c68873182421c4aef8a8e370a56ac8fb0225282e5778a0b036e2c6a4eac9d515a94c8e99c9322a84712cc32c541f8d461a9413e540f822244a425484b8a2a3128c2929446921718444854fcd8a1a2c1a6c3c0d91f99272e32b86511bbe537a2ecd1510bb104fe09f89cb0a12195c5cf49cb827e142a4d8c9b1139535fe6bf851d1b0d5026008807ca2fb0d148be48db869e04dc6df8181213e05f4037856307363d5446d53f19a8e144c694522f87b248ba96cd2d904f94b2e96590e0a2bf457c2b653e586363bca9e6c359172d4df61eb8a5aa5bf15d400d947726fa163a2c5c58b25bd48fe1ea923ea7174a149c540e381c60c2a99bc0350072060a98ec5751ef60eec9ae531787ae4c72314c5150c5148be30886d115e203dc91750ef8a2643bc9784cd58d7241d2233c4670cfa006c2ba860b236a3354a3b9317095e322a66ac5750036182c8da9477266e33529c5c223052e09f2233c5dd08cd4aee2ba867900364e641ef83d726be4aea9bed35d266f087498ec57507be4aea98dc3d909294c5e00683df0b2f165c917d4770036163c329864d245d3fc69428ff0a5fb) (ReplayFast.packedGroup 6 0x46d28b6c4a70c9e194c9ae84a90cae1a2425f86a31902175a2b3c09f00ba016c252865322da566435a84e90ace46ec3885599813602440ea54258eae1cbc3a19424a6f3355467e835519a5490e1a382412351471e1028203004d3dd618a8677063d384e29094749a234de45f24bef8cb2424c0728706965b0d6ca4648c597b206dc59688c5187a07ec5f7485d8d6e384a391c85d0e4606c46884ec39bd612f272cd2431ee907ae52d81eb263138d67618ec909de39622ecce350bb236324a9c409238e254aacbce7107fa39caa84c60d10ea54225cfcb9f0a75538e92686551d014fe615889f0a5e71f5c8ef5227a3324bcc9134eb79d6e413a94fc65f03f64a7a8a6c3470aee538c1208de1106e2bbc4f582a72a71450e35c917e9fe307dc41d4eb783ee1642419c83321313ad632f929e9c83069c00b421ba50a086c7f84e3b866a47f271ac5d92285388e15682b1145522be4578e2304563adc2628e3e9c473a242628e3c9c0f3d544fc8e070c4d387e71a8e1f27f2047471d4e1f9c3e388a457c8af098a3902742c7f715052d5e5ab914c942f3a1475a4a0da5f6283450b5595a77212e2742c2311d09454e05591528f933d543e4558b8306562c0c05593a1461a2483286b5119a060a81cd3e9014e44ca7fac3cb08493fb65af8103174d23367aa8ea8915f3adc7fa422f919a22bc7f6822f022e38fa802d57107e535be24a85311d8a3b2469790051add18de31b90389e37193c78d46d988fe1b6259bc2b1055e2cda50bc47b0ad9284e50982af142d56461f380631e8d563e28c84fea87f188c1ba5005890e401201fc283007e0a12583d285287e0cea57dcb0715f556363298dc912c1562e0cb93e89f9b3f342448d269f571a547d540e381c61962ac4c975140e43d422747ed8cee1fb2ac3c6110aee5422ac2c60b19a9560e34a851b101956063018bdaaaff15dc15051f5883a47d2abec40d26754b361ec8af09cc315dc93d48838a4215244418e609b431a4c34a8da09b8b4b346e2557b835e2c4295fc4a50c1615dc95f93070c7e291a7b8c2d11ee20cf2abcc65f169955de1ea83dd148d519e14a9466aaeb28945df8bcd15764d245d6557383fe2f22a6cc4a300914c862ea8aba8b9b19742e652c98482482c1c383510fae1ac2775cbbf0a2a2aea758ceb10cf23baa3f6c6b50fd9490e0ff81fd17a9264e290866b0d26490c4c987c297af4b2499081fd17ad506e349941aa2d745ac24a53878c2e53626d9c6771b660c1a514d387142607fc5145571a22a2922ab7c7c5101155b656580f11469377616883671bba49f2ab5d11523e155a660d8a3503622b2aab3c6a30d4e0eca27fc4ff0e51559607b8816aac703e49d484bcaac314c46c084951b6a136c275904aaabb1834aae9446aabf36ac2898d76aabb1fbc09c85e49e37194c32b8f1aaa2b2204a8a9420a3c7106c8f1555b8cba17fc3375559a28e36ea52dd3fb14b60f6c07c84bea8bb1a4ca2e552185a2482a337c66f0c325482a5fd091297e1152a90c5212099511e923927b1cae1fbca4e81a30e25282ea238a0aa84312946c853cb9b5e144c6bc538784024f2a82cc2d106ce23f493e8133026e4e1c94286790afa5482505ca0b20b25082596c5871659555e82b9200931b47fc2fc8479131955563c69348aaa708fcaa35551847a2c72a8ec0752a393e867d085f90c460f22a3dc09f21311056a3d84150159553e30683d30836113aa47c349002627aca479478aa9b1f44aa5c7270e764f626f2c0771bc9552611f8468a58312d40c1477180f60d3c30692c108d21ee44e3817f047608fc8e280d90586114c4d58456827f0d243b88653027d551e8ae84deaa8b183420b8473089d43e687c83acaa87111c66a5383894e0f4c9c1554192c2205a9fec45102e612f268ecd1d29e924f60809201048e009a38cd0570e311dc620e93fc8e33183490085f3048a1c6209fc41d24f61dc409f893c9c2b009470a553fa80229aa9ecd0d927b222e2a9bd5371b7d1a6e09d869b01f24ea490641159f66045416c83e4aa7b0824a95553b883a4b2a6e6c347048202e4939883700ae01e44f58aef200e3732a5ccfaf2972219aa9cc24128f154de1238aee865708cc19555358c2e042aa99c41d1d020b04329838eaa630904905950123e629aaa97c60d25d51896120810b0c4a51e256bcad71d01225e2068896aa5b103411985f8aa0713b484254178466505aa19c2d1257d4e8e34986dea6df17fc9b753a1855a4e829b7c60118a9244625c8af5122212da983c4a52745282ea238a0a950f0f6454352f38c16540a82cc50d286520de2c193068c5319ac31443cd906e0f32406c60126dd1dfe34b905884e719ac13947478a221dfa12dc69f04b51c8e1c092f283371a8c0cd44df901a1d1a00ac01523cd0e3e26f838e831b063439155038156540aa46c66b29190cc602c83309b9b03046e640dd81ba4382a7fc1cb22dd39ae15690689c13183c05c92731c12015c03a8d1d14d6540432a87ff026e49326e1c2411b86542c735800d00224834a8c865529fe4932a8cce812a0210926e0c0971b8144465cf85389b8344441d74d1d84820b0411a919d08f237022add09123cd020e424855b017e3474041920d2a3154ae2e5867caa530ab4133552784022ce2a86c5751b920f5ca91950d262d549699a9316aa47)) (q (ReplayFast.packedGroup 6 0x2f1427a850f135635da699c0eb064a0d340e494710d7201ac6758c7705961e0c3c490b50e864f641a883af17924d848d58c20978b14946db4325864a35dc300806b19d631dc165946d164a1a5c5e24c6f9b621f7e2ea8bc8864b0c941a58c7718de36c43068b2500d633ac2ff8b072ae620ea192c06b19d631dc1658c6f1b622c9461093f50c0e448439291131a6608cc3ef8df5064a049c09483511b4610743f785090c9e195c25694ee9a6718340358ceb1a66368c93c931f1cae107409391e50caa19342fb86d506a24182699c06b19d62c94288883a98df1834592806b19d631dc637834b160e363c1ec8b2514ce39540fb8da3224204a425187251bea42f411994cf09f131be0358c2117922c9467589f318ee07eca158725222631bc11992851bea464409381291b46395420e87ef2aee142432784ad06a253ba637cbc9184231dca158725217a15dc8cc8e57081a368c2888129266213e260ec1fb271d2f1686380f115452c1e28a90811b5526ae35c91b68fa71a4c98647b3a0a64d0426746f78cbe4a2a2a7cbbb175214842a78ab70dee288487487930f1e1ecc82f89ab17024aa482e8bc48def2eec5838ba88a9f2eec5d48b0717762ea42a787930f1e1ecc82f89ab17024aa49568bc48a9f2eec5d485210a9e1bdc5ce87d325e24ebc30b8bc3190e103420e8bb3094618bc84447d3978a2ea45dd87d30f664b4a2a7cbbb175214842a78b9d0dee2c1e26c8a208a9f2eec5d48bc70a422e4426a90790d6e2e0424589ab0faa1e342a78a2093574bc435891df0c2e0d448ce8b72861f10fc29a830f092a3c3443c89ab1bc52a466e08498946b210482b49b7a79a2d62457c8af256d26ce290917b25e1258e1f980230222393a3b3c1b10a2a154238cc00f237d1c5673984011ced115e276853086cf1834a6e42bf838a02b20a2c9b3136d01ae1a288fd048e0b440358b071ff60d9c6ee814512c6193c32682bf08ad18fe2e585e7a66e081a22bc0b10b9618fc10342bf80d6377430580b0828b0d9c1a282d1206101ae7fd806b08ae54f47fd8b1a80d7377469a84570afa19e447e824705a221447fd927d057e1a8c35c865900d6051427bc0f912c1051625980e7028a1c5422a956080d749f4168857d0cf20afc32c84570d72377469a8da711fa08cc7fd836700d63ac4407932d074e2c6c104911715321dac35087910e4255d46c089b31f924e3cab4406ba4fa0b442be86790cb2115c35191e711fa091c42883450266415c0e2818300d6258215fc34506ce49f47fd8d331a6a15f433c82d129fa0d9c7fd8d3511fa091427b907303920afc064915e89ef0d141b3927d1ff634cc22b857d05a2214427b860d190e1c649b480710ece114a27bcddd1a6a558222bc8fd068a17a435488fd0bde17a42068d350afa19e493e8127048e0b444288ffb1bba1ae432c83cb0942039c0138c1d028a02a41e484671b024cb422b8c6f1836366432f86030091115e27b8457006a50f488b8a99009113de60a8c6916322a4430180f1267a057a22bc4f7146a03ac2f383db09a6115c2409088946b1e243828783216a28d40af8ad915964b3c55d4a35946a290c9678a24983b49f4168857d0cf2196407388fd048e21441e580270d72377482c80f9074e403c01b900c936730744d9933317b534d62be8679286534ce8a78e0a983b2f144d98c1c9a630dd440c90851e3d179e2f384b8933b06a44ce4d21853a0dd2312c5771bc20d1ca99824124323a047b58aef13d641ec9269531126e189482d91ae99e7149405a467f8206431433f87350a321d448244ccb83921ad485d8ffd120611c447d915710ba29ac09d80c312b1323e29080b4988b19d43454bf98c2615dc00c824114ce3bd472b950a8f3b03fc05a42e98cda0ba4a08879c97170b241ac93c895f30d6c07f4965a1aa4684358470b8aea19d49ae870b01560a9484c8e7483b307648ef4963868a123a4afc0f10362521a29fc60b20e902d605a8d350b922e2a247c2d1274a476222ec3512a4110ce70a9518832b07fc9fc40b5971634cc2ba819517f2184c9a6858f016a259498b41959a722e2c05a8603188a197c33c8067055a07ec2ef8d37258a33cc4f88ccb05a24d5c6908e6b15f20d240ca835f8b863d3483541958a2642b469840b59cb2185c4b1895f00ce323c7548bf90c062e2c1568c450cbe07ec9a8872b0e4a1cbc38e86c520be099c69c866d0d5e1ab4350863906be065422e84330a7e02d42474ea99716184c2ba8e590b1e4d342ef8d370cea4e7498e4e599cb234dc2ef8b8a9cb32e2c3478d338baa34ca6b7c29d11d51a3e8228e748bcf12a432984bf07b624f22b3c65d0cbe312a0f5ce8d1d160ffc74440c789ba3a32025d5990ace129c25484a50cae194c32790ad1eaa0744347804b0d1212fc35186a508620604099812703aa4fa404b80c729ea07ac30b85e7084a17e412389ff25f6564c6978e8f17b2396499c8d4f1a7a487469945e78c9e1a2435190ad094e194c9958a5b26ba0874a4741eb8c9e1a2435184a50ca6392c2fa91e703d64212025c64f215a3d5425384a50cae194c257935d25f616c40258f5526ba07447548457084a17e42f3834f06921f7a2f3c4570d521a1c6b7404b854a193c856865703a212a425286a30d4e1a2c0c0804b032e179c89f82f528f156662b3916d095e) (q (ReplayFast.packedGroup 6 0x14446d1958728d90ade5e4822f1a36028c5928c2105560adc4a18aa2856f308463b865f0e9e1c9c9b086451125028e637822f014636ac0178ceb0692346c00c860b0aee308430182af06d20adc8cc8375081a185c27f8d77091218e43cf87a50e4e1d643ab879b07060f3c1a88595067607dc9b38c7689ff00bc67580a3045e4e221b4c0a3178a36aa15bc23318ee197c1178d1b005e33ac00c8c21055e180c2bb860b06920adc3a987a707061a541a8869b1b450ade38e8eb6850f1564a2785f6814731dc0178ceb069208bc68d80a306a20da46d18db706b232ec168833d067604dc15b850f1aee31bc0178ceb069227cc9ac86111b8a0f648958d8f03ca149452d80f50aaa3544ac48286856f00bc67582b70c0617fc3a28c20856f00bc67580a306a20d241178d1b1b6e0d6465d82d1067a049c1b48da30d2a197c3df90bd26620adc27a436986a200bc675822f1a363e1c65d83591b6d028e1178d1b0cbe00bc675834906d21f346d1813b1356170c61084ff1aee18043e781ab23124b5c07580a3218e190c32f85190f8636da3e6c695045e346c1b484ff1aee1f346d8860524d20ac45e447cd8d2a08bc68d865f005e33ac2e18019184113fe1b4865f005e33ac1178d1b0b86308427f85ff0e8b00646d844ff8cbe1f3c93486a103560aa439789c714c21ee21b4c369184236dc1178d1b055e0e0c3a6905f005e33ac3a28da31b1e149427f4745ab1e48aa1b4c3691aee01ec34f822f1a3600bc6758db7003236c4a7a9273055249fc0fb9301070632ec3a88589063e3c6a1b4c22f005e33ac2878da306cb04ec196922a805f00bc6db43318d460d3c0378fe113d10c9e19380eb21b21c9439391130e9e1d148c8432780f60d3c4e3818103560d92129d0d927c64482017c02f18ed093625291f4805f08bc68d835504a60aa401791211ece1b5439290b50466049c82f83691aee0c9c42a824c805f094c1178d1b064e00bc126c2af184100be1178d1b06aa09348c887430e761d3c3ef8253287602dc0d5873d216a436401780eb222607dc154865f0d2e0c840a6834f0f7205f46bb94db0a1e06246d18331026a04e491b810f1c8909360fb825304660934610832708d20cc2129c22f1a360d541c1875704a50cc61178d1b06aa0c9c1a787cd06621d5c3a1943b03564f62198c327069e094c154827e84a71f5c32f822f1a360d5434b838313e21d3c0fb87270e7643648c888b901d608cc09383310d42094c61089171aee18146d881c7064d245e2348326866308cc0fb822f1a360d54193833108d24fd42088db0866335dc28783308fbf08bc68d87d723be363a3e6cd77045e346c1aa8c770e4a42d482f91131172049c1b4cc770cbe180448b83319b464f1c27f4327845e346c1aa8c77164a22a455142c186aa01ec160874f0e4e1cec86c8fa911710b06a1d913b03560aa487e87b9024e509a15bc5251b1d08be1b4832719d61f34117834b241609048ce82c1106e0cfc23c9087066108be4d58c77056e197c6bb946d0c02425415b8b2518ee08bc6c08cba856f0da41938ceb0f9a0d2c3ef8239056e0cfc583816920a12c1e1b487cd0fbe0adc1938ceb04720d2c58e83af0d4609f499b801904151f7e1b4832719d61f34307920b048219541504369864e33ac3e683690fbe36c43f2c613048255fa193c7cd0fca34dc309834b1b822c945838697045e32ec6db866d06b60c9c87886a10c2e1d0ca018374864f36dc6e08b250f9a1f94309834b045e32ec3008d770aee21d46d18327228636aa6e0cdc11b6d382e28694a49b831f94ac28dab045e32ec1ad82cf154603fc6c747e59b6e36c42ff87e51b4619743e6822f1976369ca028daa8fcb1f346d8865d0d2e08bc65d94051b5636dc2ff8dc10fca2c926e0cdb10f9a17fc3078db7094a501432e8697045e32ec86d87bf2abe107470c955c9b4f19b41ad90cc8fcb145419387bf21b6368a3e6c7cd164a30841178cbb0fca35dc0318c77179234d63018d349b331a4c32e93a08fcb1f943e68b251b5608bc65d8d391b6226ac63b865d1842180c28a86df216a36064938aa29a730f648da4d378cbe31da3f2c7e5016134d69a881fb0e561c74a9447e58c164bac6758c770f9a08bc65d8d8f15462c9449387250e621f94a4a47cd8f9a31da699c73521891f366998d8f1b6208bc65d82c90f9a308455192bd0e4a1cc4862835127c934ceac287cc93571a4c6db47cd984231dc32f87cd1aee1824aaf822f197636dc34986df216a4d445e447cd98421f343018c770cbe36ac1178cbb1b6e1a4c4d586df19d61de409f8da315464e9c6c749ab84e6363a3f2c35b1b6d1f366d5850d13550c9683c8494845f1f946d587cd045e01ac675832518ee0b2c34b90c7178b1434aaf89ab9b4612948a3955c8fcb31bcac283248f9b0c942fe87cd19aa36aa3e6caa30f9a13646c747cd8a7a36dc34f822f00d633ac63b90d90e4a1cb482f878d1b1e52248e492f0845f2a8c192834d00d633ac34b80eb18ee197c1178dab1356368c6c784d90a361f345e2900c8f9b146c28687c10fca1e1c0d587cc978b2f146bb83d90bfe36c25e2c06b19d61a5c40649ab81d650c4117c32501d62a8c1a686b9039251c40be88811a6626ac6d186a9241a00dc2268bc9058a4a9411782f520e526ae192834d039205f40938d8f0946) (ReplayFast.packedGroup 6 0x1c2c879861328ed1d165168a590e8a28624b8ccfd055e300247fc73b282d23d6301860118020e74695479d8c06300a363cd491aaa334c5808cfd0cfb06d40ec441986920cea193c2cf16b20c9c2ef8c98864f292c5ac8067064e106433e86c70a022b6c078917117be197ca1481fb1c711b1e2808f3b09d2242a33ecb5914960c9c20c8315188a172464b44198cbe019c35b86b5190a324c0db92b90e9e10643b5922f1e75106664d88f50c062f7c2e580a303ee4fe463d432794962d6432f8067191a180419386b70d6a321464981b70a2652aa193cc8d0c02292c32f8067064e2b6c07885170dbe42d475282e2864f326c6468b5911ea3d445ef81fb055a106419390ad214a13a42878f751922332c5214327864e139607580a088332f7c300865f00ce324c24485130f6a41ac36282331d5a18e2193cc8d0cbe019c171872f0d4218247a88bde859f0c9c64a84e5064e325416792c519f10c9e6a7832719e6106457e8a71064e14646a7922b199e159e87580b488330c9c28c867d1a9a353c0a68567083229049144567864e33cc6a74419991e3512193c2cf19f20c9c33e8d4d0ace019c20c8ccf068a1b1c39787951e7253ac35046c7a2c6312a20ccc4b064e2bf46a794c90fa21c9c8ad43278cfa35341678cf91896353c1a683271a8a07241ca8ccf06b65534a64439589d23ff485d847103920d34975837f027604cc8ab43279a9e0c9c667835b18960b246a7879d14e10c9e29e82cf19f219f46a686b70cc63ce46938fcd0a260c9c53884d901690c9e2b3806701650b3e5c882cf1a8a0c9c64a8d4f191e5032167cc4b064e19f46a686b51a9e32541ac82cf05922e444f386c717f90c9e69b8326859f0b3c667839508322bf21caca711a9e333c1aa88a918950b3e66782cf1a8a02d46a783951c250b3e6678465192a0b3c6a783550d6a02d4274867f14e1106620c84e588ce353220ccd4f064e217c5fe8b91085a4fe462543279896353c193869f11fe3ce420c8ce7199d10666a782d12a6654849268d3d06a2049c9ee80b4864f35142b3838100ce0c9c16884190f8235dc3c384e5036a2bf47c383e51a7a049c8a280b489cb159c033876b0e9e4ae45c8441985a235144b8850d0a2a144c69e8afd1a4e3e1c09d922b094a4f0c1a4866321ca451c20c834103e236ea193cd451896159c6a78067199e0d542728afd19d6144c693832717fa0abc6c0ce13016933ae6a7856719d5339e1aa832719ce2bf26bbc35100ce312c1ca92689aa30b247d7886729da429c235818b041d34de2338d4d1a3719dc8564cf399e634f2675c88f1721339e4548a70989315dc8c08e810e0e45348c247a182521e8492d4b4b969617846244ccd89ee06024d5c3472a7122f633a860b12d226aa303c675263a164a293cefb2a5a3bf2133c4a5241a22f4981816d0fdd08de2ff94c283c31a5435087431fd2512c92d852703c208da0adc65f0c061f020accccd0c0e080415782670cbe0564171815502b64f520acc72f0e4e1a843a781590431333610086070cbe1c6c390871d216a1d4c17182dd043219140ab86a098df27cc5fc4b71855a0abc5c34b238ac22332509ce2314251d963b28b78934f454c89a80c9238a269c9894a91999a17845b84a45999a339c2ed8b709487129425b86b920ea42ec0e4834d23ba111c4818a909483378c2748d86908b171c4228b22930305a44c04a3f8e4e1d3c95c8bb6947b080441d4a3ba76e4e9a51cc617136528de50a8c6f1485285650a8a3f147228dc2e38a40942b175450a488f8562223a51cc675215a28dc9ab8a39147a12149bf8513147629143acc759136532ee0b787ee98ef0a548b04c6f8bba28da179c2f3022130867398c1f822e39225e4d4450b212f161168e0e8af315e42ca4b258a2e2c1e30486de95470dac7d64a63837a2cfc595820116c128a697a8bc7183e07ec63a47e594521f92530cd1f1b5e06d45934a33a2524ee425e40e9a2524ee407447cda0ae042a1bfc17f25ae030c3e641a983520dfa4ffc50320b527ce2bb8e81040608148c28423004d00ce01980d902da03ea4d5c5750b1e250e8c394a2922f00f41f0428180ea0a0245cc61726c5224e32f8eaa90df0d649b147e5946628fc0fd8a208fbf322c6ef442b8d4e1a8c21595668f9b112c7b692608f4b198c24a479fa4be14c23a4c0df0e911e6e00682d9249a01f229ac4ed0a6913f6a5484fc8ebb15ec9ce47598c2e1a3a3a2c1fb28a119c633883590c324d8a2f6c6550c9a16142f689ff08d10f5603d88bd0c86107430a927b29f217dc32986550c9a08ec3f783d513fe2942391c353064d1a6e3e881ab2a95190e09c84ad0fdd09fe307834f050a09fc03a95528b130abc98043dd8c2219dc3b1857507ba55dc32c8e430af650ba2acc6750d1113fe3918a6287ab385c3ae8504873b0adc07b839d0aee37848c091c72a92009a1cec3d523c50ade8c0886e845f122c9b540a380321892017cc6f005e33ac15b834709fe419c11786bb09fe0adc4f990e32b1a30ac1ec802f19d60d1c833861501462c941178d1b01ea158c6a88aa3200a06bc1ce44ff856e028c0178ceb068e09043078c6f0fca15dc04b8369852a4b620c3c601030d0ade0518b25056e14446d184a50d3e30841178d1b055e31dc1b48db127ea162438d875125d90da60518b25056e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f543c693490cb6523424588008cb71ac43ea878d269229a22e2c65b0cfa171232dc5150cb619f43ac465b829a1bb45ac865a8ddb14542908693091613542a4879114aa315437b86ed28691d666808cf129ca1974245874589aa51722e2c7450a2a05342e288bd19e2122c26a8758917b171496288bc8e8b1d1426b89990a2a053419085210a7a17146958db509aa52342a4835b0f22328c3c086790fba4afc6b3474589ae14543498d7314aa1e449a48a7e89af1a4c26b45c595de265469493af0b8a1f54695878d26921d124cacaef0a2a27e419085210d26177424585c709aa52344ca802f0a920d6c3c88ca114aa19dc95f8d7093f32bbc29e8a0b14ee27e2577cb0b0b8e2bda53bc52102521f7490e87810c321e446948a73891629ca53ac6751a6129ce26a854893f335942e38d2286d315dc4d6957f13f20da2537c4d91ed129b691f8e14930326040b481cc94d313544004a598a26536a52ac65d220d292e3448f750d2128b627486b521ae378c2528cbb2a75281650d85e11001250e2e590b524c5200650d87450bbe29d23a2c74510024b14525480185ca28dc50d8801145a180c2e481fb26a20ab4539872b0e3a098411985d5059e182c3b1943f1285200695487448e171c2c2eb474594b228dc3a282c914ee0d6450d82b113ce28b430783590cda19c4437838314e6185c3a7857d021617d439d940314a91d164008b43145a28dc32f80670e8a29541a48a1b140a07ec2ea8e6b059e34e45344801968628b43018a4b0cee28dc53b874514aa0b4450d85d5059e20042e48a729003182c2bb8a370cbe200403385d70ec62f2458d90f323da320487d89c526322bbc536861720e20d443598a6e8e8b1d1453b4b4394962d0c50d4b6b8cbe49a441d86a1055207dc3a1945504f92d0e51b8a5916862d662ea82ce968729dc4008b4303ee4fe452a80a305752d0e30785d717f229cca688a54944f1c2c4f946b38a1a147435946078aea181a512c41d0f3e491a511c4a5288d286e50d8a2314410ace349876b0fa21d3c36f873506b21f4c1c282b31aa1288e2e984609437286c5128a1f8bba118250dca1b08c2171c5118a1d8cea42b250dca1d143e289c29086931686118451b865f0b8e288c2ba8c89101a286a5a1c461143e135450e45c1969a17045a74b2f95722d8c5a7811f144500fe351803f201d2c960db81d895fb42748904ad7a30231ba4c0c19713010a061a782809563039496d4a71869e5472520c64d204d2866304928685e7038417945818b0246f24f9c57518e506860d08e3a90eb188c65e464b8d2a192a314c60f10e9135e26b8628879b0f3491649b787b254324c9c69522a1259633c92de90ef1a4c87747658c0648822f2c57d0bc90416339810484b3145412b82592695199e078851502bd192632491228abf50ec86994b288c302d40628b8f143213645a1855f16d60b2c32f8667011e11845bc86b7069a2e5c57c8b590626215c3b285fd165e264c8338e7c8ecb199c2308b79069a023c3b2879517111d965cb866708c22de41a6808f0d6e02d40628b8f143213645a1855f16d6197c2898609132609cc1898b5888c328640628b8f0abe2dac05a81b703b22e5a062cb970abe2dac05a8b430cce023c33580c5035607245bc835508c250ec075874d20be378c394852517190316333808f10be023c35a86670eca15ac40e8471018a2d0c2af8b6b10ee126488480c302fe060c09380eb13da0d441aa936916f121de04786b5018a435a3b2c4e9011d031604786b50eca146406247658abe2dac333834d16f20d3c05a876528e9157e50c8b97011e199c2af86b5168621dc5ac82c9016a13a41ca8b79136e19fa2afcb4310ee2d6416480b50cbe199c0478067171e13645cb855f01fe26dc5bc86b70cc620345c44877816a023c6ee8b7910ee0d445cb89f312ca2e3a4f9c08f1bba21dc5cb837106e60d445a18667069202d432f86b520e217f43318b8928162e3409d91a70bd24f0a43bc08f1bba2de416886770cce0d247b8848f1f0e47641f28b8d043a049c5cb80b510ee4f445c74877816a14942518b430cce197c047887700ce13a452d8b890a1e4ecca6d473181d23e32333c6670cbe2d0a333c73116b2199c5c7865b16f22ac40da8b97016a07645b582d10abe19ac28a806713e617f430192c9165d27ce35090cf209a1d5ca504731816a2ac43338b8f172e196c5bc855f292d199e50c8b970cb62de4558866716b23a645a146679a36023a32dc66716862e5c558808f09d228645c780b501e24d2432d879116b21c9c6ee90d916d5199e04790dd16b22d0c5588a19124e42d43338b8f0e625014597473196862ac432f808f00ce50a4592851117122e342528a410fdd199e04790dd2065196e0478a1909d2047c5c745d186ea08cc827408f972a023c293c1f72a55023e0478b4285770b444f99230811f2e542338b59254e484c39287270e621d3c5ca8467011e2de44db8b9516b2199c0478b79272e0e1408d8a18811f2e545a1952b03ee4db4167808f16d64484392905f2226119c5ac8667172e0d6c57482bb0d5d023e9b682cf172a1744a9581f71712196c03391b50aee182c1e7803d011e2ac42938b2f0406461456b408f972a4db416791b5079e17445c4865b00ce0064ac28b1b171e103404745d1972a174469c82ce8e17) (ReplayFast.packedGroup 6 0x35fc6978e1f07ce03f44b18ee281db1404076871903522a1c01c938c8353140407687190cfa437489493fb000e1eec0d681a90b521a340fd81bd1c6e4f3a0d4c50101da1eec35b81a910d61f920d6c0070cfa0a2c86e83a3221e426c1109099115d06a6400871927f606a4259854683530a2c33e90dd2252001c35b84b701e607ac22383a5115e088408cc097229103ce2ac90f481db1adc4d0402b80561374527402b9002136464940078cfa286c0d692a9000e286c33e86b721ba03b40158b3f01e215645b18461097637a2015d0dd051619f4015800701da565450d86b7020603cc7ae80f11c3e0e8c1cf8f8b02323c148e592f68233018c12b8b45223a3dfa079ca1b02062ca407881e481db001c0158a1b0cfa1adc86e80eb22521c6488a87a301da03cc0818f7f08c215640d440f3a1ba00ac35b867d1436001c8948719222a1e8c35880ed81d615649c6846107e6331c0768b5b165656445b140ed82060ed445a8f04800f00ac50d867d0d6e4374556800701d6156455c83b508c1001e0158aab0cbe437455682c90cfa286c8708ab304e203cc076800701422ad2003c1030ce620a441393a7023228ec3be83b90d924314176828f03be001c360859b042d09c650d8aad02060796a078f5c805719f450d802b035b1374230402b8d6e14fc01541a9876a1704a938bc280574374a078e4f069a00ac7d38501143619f435b90dd02062d6c15c820903ca025c04a80991b8e06b45af8ffd03524d1a0f2c2b91c2a08240fb850121ba19f450d810316b62cfc07e834d00563e9c35b8e1f23d200e40f2907504ee2c841388127075e0d440d686d500fe2d54a31917c857319f450d90dd0572217c36342b98a02437433e8a1b02062d6c0158fed035a217424d82b90d61126e33e8a1b020643742808b5b1fda06b42448eed093611c42398ed116cd1b1e08186b194c63a320d6c3510a26437433e8489291a2d9a015c28b0a0219f435b90dd07020e4c1d181c5039221ac8bb81ab029a286c10481ad1efe3e447c5828900563c140b99283097d06b610481ad02063fb45ad8a631be61ba2348c34d0d6e45fa33ec4130d6e15645d585c708c1196e20984610ba62ea2325c4e309161d9a30dc2ad17a9171614e89ba8a9f1adc2ac45479d1a3a1c1fd84051d1241fc745411b9d42046c71f44f1873e435a049ce1f0746024a0dcd05503720a8ca7844bb87e643d425d44d78b1a0822049c093256d10f61048e1f092a200453d87e51d15104e2f080b488170dfc0d190828813428c87a8408876f151c3fd43b582060f9c26e89631f2a44a47b74367888e12521aec54f178d0ba61f983f5004a4e7a15bc60311250a2e35b869084e70ab4205426d894629ba129c4d9291908aeab8909883673dd485641ad8cba55e20c6d0d9152104669a18a3b09e2192a049c18d25660464049418da8fe38a20a9c09f05161b620a8c8c11f9d053e1098c9e81ab03545008a2b036a28c206ac96f17da2b02065c2c921960d6494b822b05d101fe35b8c930d122d7c33a85cf1965011695482088083448454840058a2a148433586930a7a054c21386010912094c30c861b0c3a011440687c30f7e1f0413990cf09b213541ae91130e061dbc0d9828d000a12547774005884e0534190894d293a001429c847708f601040a8843d076a3b82020c04100fe47947e183b71f7d01fe7cb83b71f25010626291011f7e032c0a14005884e068c0d3807f1eee0104066910102c6001406a8063296901fe0a6814f02a206347ad807f1e0501160a984270c021224129861d0c3614f41368531129a13b415b81b1036606b40228e910a7237dc0d181a706b6379c0c68dda808b11dc23d8dfd1bf201540228412856f14f41368153084e2534244814d293637ba136c153084e122429e8521092a37fa129c5150a4219ac29e92f1209a1f543c6854d1b7205344a6949d1c0611fc29c81a31bce053c0a88dd700fe372a0a9c2b70b8a183428a85210cd609b4129857d10ea19d40a9865d0bfe0d9c82643eb8baa11820a9c2b704da094c33a85c510ea15f430681530a2a0b3c24584d513660d9e30b8101240217cc84c8f6484a7094c0a983670f224d2454e865d0bfe264c547436784a6054c28a86930f0229543ee8d9c84db0adc2e2860d04a6054c0a683210a4219ac29e841d07d6542432992470fde2894a4e908b024e47940d1847f06ce114c2fb92a904da54ec11992370d521a1c1949473165e175468b43eb8afa288a15bc5c504a6054c26b853d005e15f451184d70a2a148415b879126922a7c32e85ff132629cc6a042b789ae1454349878114aa1f746cf425382a61454aad85c7059d054e2e2865b06aa0d6c30884d70a2a0534290853d04a6122c2e384d51366152430b87910e4e1cec3c087dd0cfa0adc2bb8e610bea20643478531046632bc6339203062643640a9903707d63cfa15bc727005e18441908e61103231a4658909121b219e42a580eb056d19f630b867d1cc2343233ec6171cc21a3c68542538b8a196c1aa835b09ae053419085210cd614f412987d1275e1ab430b867d0d8e1a3c67d467d8c2e18442bb8e610bea206411990910cfa04a43ee87890e86480c6278e75189919f664892c51a81094e2e2872704a61e043ee85c50a4219ac40093490f1e417c35686171cc2311a32dc5150d62)) (q (ReplayFast.packedGroup 6 0x241443e8b4b009e215c095850f131616a469a88a6849b099c1268447102110b6028804f16962414386884e849b09346ee83450d6e111c48295150d52269408184bb085a213a25dc05100a604ec9e185e91ee5111e12683450d6e54543548ddd0256144c3068446849b001c26986b7049a2a4445f89390cbe1a4c25d89210ff214849a28839069a1aa409585130a02247225dc6030c0222642d4891c849b4b141268b4b13b62414614875b06b61cf44d28d331021093696284bb0eb60b2c39f876d051a09344cd8803130a2be447b424da5521294280860d083a093492387ef027a1fc225dc6b711d21bac4679075000a20ba1eac2e1009e014c1ea8f211e4617bc2ce8f2687ab013c2cf85a11e9617bc79642cd8a2a144c421426791c60b3442d89fb13ae1a4c0268267212e04ec7c489970a260a343b7815b11620904704924d111600d44f542678976279447182cd10b60d34027805312661d6c39f871d0eda1d2c45889d7009a0a344cb84a504ce190c1ea85ed288d12ee47182cd10b6275c028805309760e7400c89971266144ca0c44bb859a216c47188b1110e0144027805303f634d448790251bea24ca166c8e313ae14544fd869300a2013c32f84bb1162135435087c10e0a1c843b7816309360b3226ac603116112ee32f89d70a2a27ec25d87690eda444c3da875b12661316a9989970c0a2b5c4f244bb93ae01540279235132e0144029953304ce24cc1ec89a90bfe279224dc3cf00aa013c029874b13ca28641ec8996888f015402988f7100626144ae84950916040c7cb85e91f0910b6095860d0f79103e0fd887c8817194c25484a5094e095ca8c8a71004d0ee61a7827f266e551a1dac349094a425c09d8e9d2ac627aa1b6c36d234906360c68b4a875f00ec8968821083a103a1cac05b00ba027404f88d086870ddc81f8ebc85db01ec8b592d48573032424a861522d50a3e9518e76851703e407b803304e2046a13bd03d04f909c63b0828484af0094109c60f0b0a084a10bc05b03d5084e11f81ea84174c3c10541eb8bea53542fc41ada8be4a9440041a985ba2d2a0d1cf1328c2118208dc0270a8603ea079cb4b146e27540d88acc81db299450740dd8d42431c39782cb05c62dd40fd8be680ff55b45ed4045a7da19946c9400f8b92175454e400780fe003c0d186b70d1219d4003802b892a1022003d0dd0516001c007802b008a1adc34486750b960d340748f0d10020b3c112806107461a3449a81ff023631341098c24808b00ac1a686b7008a037425b858d0d51037635b86f281273c1c2628f48805700ac03f86b726ca12e438c87bb0f46163489b407f8d6e1bd2015ca05005612fc0158a6701da19f486e9129000e07ac06e80930d1a07fc07581a3001e282c6d085d91de2136403f8237273503b638c911521ba44a40d181ac8127068c076402b8a9e437435b80f3042e07ac06e90f5012656540154093801e0a2c0799115225a182c1d2402b8346001c33e828b21ba024c0d48a93100200ac26a8a9707ce084c80542178ab21b9a079c0f30d6e437434493650cea089438c84b881e7001c33e86b721ba503c07988ae83fb135426c8800819f2f643f281b1019d07ae0d181eb094a14c20f5c1eb0cfa437446e81a3001e001c35b84b715ea12e407d81fd0a164aa423b91ed042e24448c388af0ab2531210bd2a9229e36420fec1a30a6107ae407951e83470a2c0f5839f10ae182c00781a30d6e1bcc48841eba80a1adc2b79463001e126404b867d21ba503c0d1822b1206001c2ac8227115e47b48a580a08347003c35b81c92176518c0d1834312b1068e7fe81a3217643741ca8a4322ad0796535833c837b2f1470640c79c4e08b4712400f842e437435b828b03d6095c0078a371c3e0e7c8bf82170516003c51b90dd0d6e19f40f582571c3e0e8c00385a903ca06f40fe80c71849085e2d481eb03ca0a2c35b938d21ba19f412b800f146e001c0de868d074607f46128bcf09ba09c20fec1031c6e186c7be41bd837a38dc2168bd483d70a2c86e81eb11ba003c51b86b703fa13c470f41fd83d614c40fe86110d224a6ca9d41fd8d6e085c33181fc842f16a4104867d21ba07ac46e800f169628dc00391150e3206b410b41fd801e2d2c86e81eb11ba16a40078a370cfa43740fe8bd1179e529c5ee41fd8b52082433e800f146e136400390dd04e21a340de8a2903fa040ca4c8c3484e316a4145800721ba0e8c87f92b7053a076a0f5c1eb0a020372076c0ed0cf9085e26c868d019e06f40d8897e83d719f400780ed946e2d2c26c8c5b1de1003e2d48271042e03b40f290dd0d6e0a2c33e8257000e09dc14780ab01321244a3183a3115e0a74110800f0e3201f40ed81eb03fe1f940de8e37059d07ae47c81eb100203c4561428f81da1adc145828f0572268c22386f485730a3c076827704e2079486e86b70cfa095c00382b9086e12fc38c853b014e453c11088ae857319f486e86b7051603b412b827103ca001c223843f25360e9496588af053a14ec05388d0851f03b435b828b09e215ba13bc27101da1adc848827724aa15bc23d91930396461ca04427784e203b4248822a84e31adc07681c91ffa42ec1a6954328c6102c66a4257a2ee23742b54217a71a0796485820883bf0a74373827c8353001c33e828b21ba4adc1d18ef11526) (ReplayFast.packedGroup 6 0x276c28d89ce808f0224298403f811200040b68047021214cc01f410980a2013c029813311bd00fe0008051009e014c46f816d0cc600040a680870006013c029803f066e21547998f2927d204243438f191dfe1dcc798403faaa204dc000816d069e198c30681a125aa2f4c6f2803b007d0686023843f057253d2023c60d009a011c229416d83aa05b40448001042633b4120888b034207847fa94f50cee4fca0f0c001069e0782109c001011207549398019233a17ac21941e19eaa060a0eac001009e015402982411e5d05b6044800124e6095c00c91e8827324e409ac44711d102364ed83551521022e4a289b906aa2482044c001069e01342528089026a04e404585050846108404684a501161414936860f069e022409c809702da12f4ac5833104e21c1a0b6c4a50a0a108c307834f01f2137c2f2823f05060a8433a8dfa811b183c1a781d5015a060c07c828b0bca0a52045c60f069e022409c8135094a5274086879f08fe0754a7c818301f232da044c17f24520674a10401f8eda1ed2000c07b0496021c044808b011a014402a805302da007c00080691296262c4de8a910c02143c92d81e10e8218ec90b406980a2015402780530fb20ef43b492350a06250200fc9db0426266a000c34f00d205b4409806f00ea01ec00f898b0c0200020c4c5251349000603d898b137a143c0378075069e05340438001009a0144029924d0c1e090432a82d105b247fc19f9501120a26345a582a723863e7c9cd81891ee5007e026805100a6493430794e30482195416c801f23fe3ed419f898d12da3e7c2a28fb682db01a403d816d04f601ec028805306ca090c1a1853b1f6a3ef41358269053e51bc13f453b80a2014c244899b123a496c3a187d723be26121a1c07b068612244cd835512390d0e028805500a63f0c7da82690bde3ee43188fc484f7007c9de9448848701440298941122a144c30089a9118505b6034807506ca276c8e8894b009a01440298a9124b60d543a187d70ebe0b84211857d02da4554700851919165324482416d8c1e0144029823f04863ec4a37922880d349b4351806902da04d409c806f00ea17942f985f9047e1c4caa3416d80d205a40b6807b049605340288055009e014c13d814b06861f641de8769246a25044cd8503923a261c85b925a877b01440299113077a251c4e7925b12490ef688990bd00a2015402986e109f248e449c4343810e0004044808b011a014402a894b1316276c4de8a910c02143c0f08ded1bb206246ea427b80d249b43518075026e08ee2f28e808427014402a804f139e26e491a9209228901a6034826b24da0434351806f00ea084c8ae813b026a140caa391ff212628d433b868305c2171c1a14213a4da01a413581c702da01d403d825704d61a8c026821305c219d42be8fa117de399a109c59904f60ef448b4069a4da0434351816d00ea01ec026805100a6172c05c80691296262c4ed823713a62a44349865d24b61d0c350850f081626f425e8f0d2a8d02e6037807500f60d940998137048202e43e682570bca519a034d26d0b96043400f86a302d20d3c1cc8213004a008c2c18423078643b411d85ef1c964e2c034853a847744d4a0f4213809a49b4086801f0d4601d403d823b283e084caa391530849084e037807b042653e409a8421146a421a11dc16900ea0d3c11f8269047617c401390c120c6039432c86770cea1a0c340905509c22d5c2a0453b926211821bcc85f06f112ee7928f4f0b463d221bcc22f00a2013c029837911861bac4489071069222fc3b287172226496c474437989d20de4838812b097641c435a853b0c1614fc2a784270a1e40244e0454f8d6a435c4c7453f8d6a014402a804f00a6161c3a586630e2e402485e853f130a261c27d899a8a7f143c4b385db10f514ee3058663113a402428788a2897713a429f853b12321ad42e384ba8a8f013c0298764897715641704379869212ec29f853b06f2248426e89188a7f014402a889f11321d6c223874101d61e1c6f188a309f622da1bcc6b50a7615641a489191242014402782e106f20f9c7a381711f8114ee028804f00a61d6c6fa873f03f61c743b288708977013c02987fd0fd61fe43ad873f04cb1c743b2422f845e099424dc4e9000d093612684f884cb238c25d885b0a7622c402780530a8e14fc1a289330eb61cfc38e876d0e96279424d8a670c0609922a3c12b0c1a145c4cb453fa10208ba29dd405045d13c6a8084d58c1e0904a9f44bb910e08bcac285d513c9099e3ad88e2849b128c4da422f849a099c11789fb049a099c11788e31392014402a86e10a3a1e0c3c48787216a1d0c3ea875b126601ac487866d29061ab41a88617233a22c4216d351110d08be028842d0a1a04ac11784bb100e45143c487430eb64a6c3fc44bb845e1434095805500a212ec82986e1137112ee02887890e0a1d0c333875b0d6e12ec49089dd108d12ee35b8055147612ec47789dd106912ee35b8ddd20ea20e2117c00709a60154467822f119110b6216899e888f493c3ad442d9016234c35b8051085a24943ad87410e06199c425834d0f2a1f640959074885b234c40586b71bba240408f884b20ea198c9bd4267849a275c4de89a500a201545a582671bba2a443ad87410f0e13ec4ed4267902226f4133834d085a14444274267937a))) (q (q (ReplayFast.packedGroup 6 0x442d801f13f6145c4cb89b50cd61294117895700a2014ca9992471266146419440898006000442d801f094a145c4cb822f12ae013c02987650e2e444c1338933071e10744bc83cd0ba6279200fc22f12ae000442d8051009e014c04488b10eca1c7c381801e8113000c11789570112022c262893304ce1cec4fd93d7110d022e04587050d421a4c4fd408b845e255c000885b00a2013c00f40898cbe238a043c04f00a61d9404390bd0e2d000e000885b045e255c028804f13921444001801f82c206bc40f40038002216c288805100aa1bec85e824c8003000402a805101121c5c85e8003003e2722043c69500a2015401f863b09f1000e044871d0ea61c5c889822f0002255c04388b10006014402989fb24b624cc157926f093d02260008087116208bc2a38956810f08bc04483650002022c4cb808900aa013c4e480870a1e1e143b6801913ca181421d83d112f1022e000839d13ca17544434089800224cc00089b50002099c3a08787010e27244fd805100a608bc4ab866b0652146439d874f0e861f5c252881f287644ec875875f03560aa448782e1266a0ee2043c00100a2015400fc9b509f627ea001c00113ae238c04389c901121e243a180030eb624ca001c00111c6275c04389c90a1a1a5432f801f116202243c387c102560534a6b8003121e013c02982d113f6147400c82412a42279414386051e6601ec4cb408980a245144da4087845e000400f88b1010e0d944994087845e00044ab88e30cbe007c45889d700a2014c34b875b088e37d439d911301d607dc3a78e6914b2265a00fc00111c600044eb801f1392143434a822f12ae197c01fc04f00a6022200fc00100a2014c471801f126637d40fd8886803f0004471865f045e255c001890f13ae04fc7c3899713f60d4430485130d264c2c44340038002238c00089d7000622c4000801f126608bc4ab83651392011c4fd401f800208bc4ab865f00a21a5c391835311da265c8898a58800700041178957009e014c21682650e55000611783790006007c000803f13b6229c4828b4b06b20b244f3887c807f000400f808b000600fc4098086807f228c48088d3007e0b244f3887a81270abc3384087809e014c2868087008e22dc474865f0113180c38440878a1a014402a8913112a022445d404786b2011a03bc2c9211d011e02880550dc2449ca41403f92020d644e74003808e000c12382d10cee013401f8dbb0046550201fc03f000619dc023834900ee0604043833726123dc42be848e80ef011c01f800305a219dc045801f00020d240298077006e00d425f8a672082220419b830b0d0e1aa4095869d27b61f6445389bd17b2262c158906c810f011c01f80030cee0d240c1818100960cdc7b880698cee123a01fc0470006091c1688677009a13dc07c95648007011c1688677011600041a4814d010e000c0278053068248ec19d803f05ea0bdc03485b52542543c77f8f19289e3ccc3b98f310d0e198c7fa90851ea60f52034c04706920b4419d800101160134027805300d243cc104860b0aee0dd48cc81eb08f24a740388e1080d3011c1a482d106760004045803f05ea0d0409b8677009a01a43ff81f480d3011c1a482d106760004045803f05ee0d0402780531c2205a403b803714ce01a43ec812b0d521a1c21e406980a62f6473f403f85a20d241a0867700aa013c02990111e520f2ca278169202a024c7f7803f00ee00dc96e8a6700d2274c98a88a6807f014c7f780552022013c794803f00d2229c2078b4a8127014c02a9011009e3ca401a803f00d2276c0c489bc8117011c02683b4803f0004023889b1296022c4a38f891282182428988c30cbe256c00f828c8117252c000808b11350236286869502b5022e461850d0d2a014402a895b0113056c3c386e0808f0224000805100a6022c023925b06aa1cec3a783832876023415588a7036e1faa046c87d21aa1fa2023c05100a6011c45b408b80022a4444c804f00a6281445f886d036e0aac0fd825f22790226000889b122a014402988c31bea07ec438406993c2404a023c8e916d2223201fc44324c10006000803f009e015470d403f808e00fc0448001009e01a405580a908f211d41bd808d0126052c8fe812d0be2196433b867503420b8482a81d5097501a6023803f01120004034808d069e222c080804f00a643dc795808b10aa44d4084408b80a6013c445814b1dfe3ccc8428f2d0996022a084d0ed0046036489989c70849040614d9050811b0004445803f069e02348a09050811b013c00080531e6a011c799803f011204247954069808e00fc0448001009e17bc03486770cea0ddc170897520aa024c25d814b011901a601f80890bde01a491b809323fa04b4a664093808e00fc044800100a2013c78a8f1702123c42034c047007e17bc000834f00a2013c034946901263c5478b81811e221aac075813881270d3c08094f9000201340cb81310306009c01c8770811b07540d04069808e00fc0448001009e421472d84251fea008c0b6814b2886068404581d51ba23c1c7a48f4501261324034808d129501a602a87d9077a1e3c2a480691336273c217804883ab022c02781091e96132c78441a1809e3d0c7a08f01099626944dc851d133d05b6023803f01120004028804f1e2a3c5c0848f1105de3c3a084c6ab0116) (ReplayFast.packedGroup 6 0x119217ac4d50afa5402177c893011d0b869f192a6859b17fc47a82ce8577175404742b992f617fc30082cf014634aa02dc05b00ba46ea159c2d72a3500fe051803e83eb18040fa429b8d2a4fba14ac4eb092a36d426d903482bb0e5c0ae8f1d1e6d0a3630592ea85174454a2b428797b20102131ca1b04c61182126cce912e5064e0c9824c817702ec36d427f816a14846aa404180822d2a107c327184906ce0d990a483173ebc433846b06b20b243ab872f0d920e0c1c292a7214e02dc0c5820e84f7104c5d542738d2a46ca135c3492a6d09a62ba8d210b65099e28d8a6e84cb0f5c2bc4263851e1c542008c1f1c5d097e0ed8b2916562aa4598811f166909465cd84608003000415940cd80020332127c0010da5083e000820e820f0004083424d8002440a062c0c503f6313a121d2a5140908d65b88bf505622cf2117c38319f9084e1ed896083bf1b340ef42078a261224301928f0f4e172c30b871d03ee17420fac51312861b7a0f5cf9b005d07860fd827283ab54d401741a98a3a149465341a1988a1a8c2eb419797d64eec6074195832a06c40d78d06832b29740da8a8a83134ed49d68bea82db350c2f08bb882c70d2483841018c0606d4080415d872e093c1288ff282af055c31b901c82af18bc80c414b96963d7c0d44139869a0dac0998aa302fa05fc3319275046904d6306841d0c86129470c8edb288d04c6120857d0f9a13c4a03412ba60a2c1a084c2c70831040685993d281171a6c85c408998ae2b640318bda80a71c6401c831f041a081a028cf5121e5013e353844d2581013656b94772a31011e30684172a8a17ca01fcad724610006000801f8bbe287a001c24101460da2000c22f008e00fc3fe800101e2230a000c03f045e011c0018001009a01440278053129613a400f871f0e06058c2888517128e250421b84a521c230ac9fd83ae80a7011c028804f0a2a058c380871d003f08bc01f8871003e226c02780530c060ab4131403f803e00fc448803f008e007c028804f0fd606bc078815d0e061d5495c8862810f06bc51b403f808e013c02982af0eca1c743a98389035e1fa4043803f146d021e0fd8a36807f197c157804f00a61d9438e875307121c6c85a8ef905c619140ab803e80ab1ce489d4047800220bc00088610002011c425804f045e20f400f882b00a61d9438b90bd0115011e000804f045e20f400f882b00a61d9438b91130eb620e438d90b5008e000c2528de301d6248c41a930926aa15dc429404780022184023884b109e0154166883f0ba604bc42940558d260004117883d0cbe007c01f882a808f08bc000883d109e007c415850d010d007e023800110c208bc4ad801f139e014402a804f1372128c3a381af1045011e023801f00a2015408089bd01121bec85e84fb134902260238101011208bc4a58051009e007c4de851102c206bc40841018112007c1178109128e1444117801f128e000c35a8051020213a490e85590c320b82084c0030112014402a804f00a604c4288812b0212496c3d0874109421c0c0b180eb28a5042600186b5021104c6307801f10f6007c00186b509d2487c2ac892529a20b82084c10924d504ae02880550946013c3a381af140904261a38920820308bc4a240898002011c427801f0002212c04587870111022e028805509f6211a044c0030c1e1ad43a0921f0115011e00f8001045e014402a8089107a218442586e1008e1e2441a87570e86022c168920b06a243543f14089845e007c0288055009e02244e7895b036a1d1c25189b88113007c0288055045e02248fb86fb217a1b844698515077a1bfc85a8705003e204c32f86a1000201340808625025a2702080c04d130e370c30281f713824a9c15d89008113007c117805100aa230c4a386e10f121c14080401f8262007c001822f12b6022435a89db23ee06d4381875525722232044c01f011224e41a38001025604244ed412b8112007c49c83470262000c838942d0256145c4cd4131803e000443041098d52419c166812a8113000400f8861003e000c04489db1bc603ac09a4089803e02248fb86fb22261d6c00f88e8811308bc4ad401f800208bc0448109107a007ca998915000a251200fc109045e0224000883d0a2a1a4c4a0828d0c021db400f410980a2014c044810923ee1bec889925b20be1c043b687050a2a1a4c0018001009a01540279235025a04c4a9994b9125223bc2bb83dd0c5104c648e8ad7131d04b632e89ee82130224349800100aa013c084953315ae0b3442188530cba18143e392348213000404488390116211c3a192f28203199c3fe40898c1e000c000822f00a2013c044883d12961ad490f891511861d6c3a087031bc628b407589410a2e058a044c60f0d26000c0008089068e54cc56b90711316274c302884f0a2e19740288055009e1e9c350876d0e0a10ec19781628113000c000808910722a4445f865f0d2601440278a2d123a180428b87c10e06058c0758de281130224028805324b61d0c3eb875f05c2000c0008101108e19ac4e886170d1e214c0ca882882030144029925b0e761d3c1aa88a9224a1fa2044c05100a6496c3a187d70ebe0b8439f876d0002233c464882f0cd602244e893871195022e000822f00a2014c41c925b1079022602a804f0a2e4c9a00fd2671185000e04488b10006)) (q (ReplayFast.packedGroup 6 0x4fc3438f7106a2489209fc0cb0012052c62880b5020a30e440081b703b230c4168937f0a421a9423082b1020e3f448118f5522d1041e8a9903922223faa082c0cb0012052c0ea808f0d6e37740838c508013098400480cb011e04fc67d8ddd19a20b2c05a88010d6e052c0ea907515fe03c416f8d532aaa1cb2004c461027e2d6404780cb0cee075496285d70aea1d8c49f803d28ee291c6458009020904fe09f82cf0bfe04fc16780cb04c2093c1178cd105a2052c32f8067041e29548598d3f15fe129474e420f8e9e052c40081b704e504fe130824f045e33440a58461056209a409f874f041d04fe130824f19a2052c32f806721661dac57f93f1027e34fa134c26103aa180c0018bfe845f052c32f80cb03aa019c230822f0bae15d43b1803d26ae51dc158952304d220049ca874f0ed6144c7c14269a6ae07543b180cb0c02180c94689b717ed093e230824f03ee052c13081d503fe0ac416785d71b02354a127c46122421c9c3a7814b0562083e9ca88008297023c0658b4b12d609846a3867703aa019c1f582cf0ec6175c2ba83d907be0f5c0fb8d252a46291c3008d3b0a1e20ec75a8a9101d64c24082c58b22d9032e04780cb03aa041438582ce820b023c0828461041e07fc2c388010d6e075405a824f20ea09a46a58c9302962914392835b10fd09a61348c9b15b631ec57e934884d3047c0818b0329322b82127c08f020a075494d420f9002041404781d518a22d2c61280b5294e4a6c61841058196041467b820f049e0b3c573851519fe02d4290865d190a19b4047867503aa17fc82686171ade3e6a127c1d5011e1c2c065420f820a24fc67b80cb011e19d40ea8c39049e0b3c3b185d70aea2f2410783d7245e07dc6788513107633046dd857b2639093e0828c390cbe321467b8cff049e33041348cf50bfe369a134c5671001093e06581051872321449f8cf70afa0ed467a850d049e3a0405a840d14762002127c65f00ce2fa496892bc841f180c3008be9073a33c2082c20f18a2032c6a581051606093c117820f19360b246a580cb03aa019c2eb857503ee09542898c891a59093e2ff86010f3a0b3c1ce8d2c820b326c164865f13060e040ea8067036a040460181050bfe18041678d2d0bae028c0fb903f0d85041632f806721661d3c4a88460816f0d64399874f0fa2429c86281050706219c7d78291016e14a4127420f841e032c230866d011e19d4158886f0c2e175413482ce84e74ae4230420f87d6083a0c5c76b0d421f440c540cb84c2351c64b8d5303aa02d4065880104e6529c13f40cb84c2354c6a380b50a42023c64b86b719f63134065846084ff2774668427384c2313464b8d47023e2bfa001c395068e00640014107a0ea30c45678005016903461ca8347000500c632e86a10e5e1dac3e887330cd215cc0188faf12460d6492988670f9e1f4c06886210c3e045c263810681171864334808a84c31724230422f96b21182101c75f284a1f5a045c35501161d7a0f0c67f10010756230860b16b104d60318d34825f01bc03a952105a24a749269501026e1ffa095cc431695042643980c5a1c65634753408f811e177c62780c50269000632f9371000103160978b01059a04ac67e8067018a0d3c309810903aa334c9bc8b6a83ab04bc58080190189042606281d51a56143c6a08ad703aa34ac0628613025e2c046aa850f1a82200405a84a5289a04ac67e897b19a64de48758c9908c24fe440281f7005e09948d740c583aa34ac0978b01059a04ac67e865f00ce300410180eb021206ac10c874f0e4e1dac289850f1a92350418c8cd3018a4482084c20301d604ac4b88c0103c204bc58082cd025633f432f8067045e1a8441d85c320d61cbc66983510466042416e422f83aa34ac0978b01025633f42878d412312334c4f88d54840704ac4b88c0103aa34ac0978b01059a019c9c88eb505c6143c39587271a821c743a78261045e4de41198351118d07860fd808e83ab1194097922f160104be097812b19fa0c849bc88a9140904be669812f026b0aec167412f825e04d45fc8c00825f04bc09a8c010c260d1c64c82d1029a25ec101958d0762000a09ac65f025633f4033824b055e04040ac8d49059e03148348d2b07b2184457891ed0b2d04be0958cfd1aaa3a64502412b826a30043018c4f03aa334c097812b147a0b3a095c577025e075466981351802180c627812b1fe244aa095c1d519a604d4600812b1602313c6958461285645e40f0412f82562c0428885171a8234ac097846483ab04ac580834503aa145428b8d491a561ae486b41d5826a30043018c4f00ce499c38e81d505de32620eac1351802313c47e8233183a118209ac135280a352209acd5502562c0428a8c4f0cbe02d413f866b000a334c15c866f03aa4132095c2e1059e04d466982f71a92313c32f897b00ce01ac64c82731a56144c193812b18010c9e1a682410c1e500409885bd005d09ce09a8cd300d6326417082cf05ee35241668c4f12f63e243068d4104e63004120807b10aa0e3468e42738cbe4af485a827285c304d466982f71a920b34627865f00ce01ac64c82c903ea34ac7c48d410a1a09cc86390b505c104d62308c4f064e04d4890432783ee07fc2e582ce826b0bdc6a482cd189e197c033872f216a1a8413985131a8204d469542f7ab0a) (q (ReplayFast.packedGroup 6 0x3fac63e8cad28ca4b1c9bb8a5b05ae08f4a3c41078242041c50281b702da17540cb41d589c600220cbcba503b22dba083c0af025a0e040b2834f0a86281409081b702da1a4c32f82d1032e07545d285ff09b24ec408393db00f618541388a5a83ab175409041978baa504a0b2c12d02b205b4607853122ce30445eb82091d1d04b60ac812d02ca057a0acc15f015e056435a8f5102b228142c3812102da2f841648be106b2057c35a84e90cfe30220cac5db0011064e24481258e8a0022090c381024204940c98189057a057c2748bfb1d71064e0af812502cb217c0574125824204940acc159001205940c5c5e117610596057839d02da002495581650c02144c349865f25d21d1454041658bc22e620acc009181e05b4349865f070202bc517819709c61ba49178c04824b02bc0908c11069e270c0af8677070205b46d08bb3024a05642fe8d6300f60b04670877129ea0904a9086e5134e454c89a82990586469c46892d51bca23641b189e909662fba0acc2b10242304432f907d111e0d44a908ce0824b2ecc158816d015e0484608834f26460b046708d7d0cd617246ce952102160d4445c4121824204940ac8d9d0b922eca0acc121024a180c157816d0d26092c1c080af057a2ecc10481fb27f233841a482d1023e4c8c43a8b9f0bb23fe2092c0090c0605b405785e1024a197c5d8848b0e8a2e92092d22f27b504860af83810365047e0fd82ab0cbe0d7a080c5d3001102b61a482d1253a0cec1f28245026602b2077c6170c3207aa068c487001102f61ac87250e4e417c3a7945b10cd02be5028009015e03bc0ea80bd015e047c0778d0d035e0344078810103ee28fc1714101823e02bc07780bd1a1a06bc06880f1259a532c6b386011eae4cf4671816500c62fe460a40ef817a03440788d8309ce149c2dc40d1815e31a427380bd023e30ec0d78d83023e30ec8378b48817b2acc05785e3163102d63c589d8815f047c0d980ae806300c40c540af82da02f405a811f015e330c57580051a0902d605e80af016a2b4c0f08c32816b02bc05e80b515c605b458781251c2502d6068816d036a02d42fe80ef03b20b2c1aa820311521b0c0fb8d7d0bae2a3a077cb6f00120ac4245852b09c6281205ac65f0d2606d428a80b521661d3c4a88b6e81a306d428a865f0bfe05b467280b50baa2dba05ecb4b023e02bc5488d07162e05b41aa88a9151502be0908195015e2ec45a5811f1a0e02f46ca8d9b25fd02f65a580bd254e4d440fb8bf9181d02f608f8d070e4e1d3c6cd9124815f05b434981590a2a0654090811f03ba02bc5be85d5056e34245f5861301a2184c08f89f30ec64d3462440af8592197c3498515023e06d41ac8e9925f20404a578c530002525c3e586c301de1d443a9874d0bfa17fc29181f70e6a417c9298faf0c3a18b43158193015e02f402f820f068e0a0c14282390585083e60885d71825077608f8c3b1692316ca0641958242048c5ae4121824205660918ab2824b0ac4559412182da1a4c08f846705a20484092894915da2faca90835106e20dcc926803f2486416c684800d004629548d787d11592342a092c467024204946079521024a05646ca84670242303c4df811f05a20dc41b9924d2486416c0068023235e16f46cb415988ce04840928c0f137e0b4401f412588ce04840b682d1024a05640ee803e82b306d428a815907121d543c680090916459c2a64159823e0622092c125025b30442ea8b32824b07741a381b50a2a05b434982d1023e548492682410c1e0d441b88373070e46a43e5905b025a003401191af1b3904860b6811f024231a45a58c3b036a08643aa878d0012192c50a41218d26047c0908aed141614540ac8d950c220f6400487630b8e365a090c6930c06197c3b587910e9e047c0ca82191a0e048452e411f823e083c2338124841f4b1408f41e198b200140b641d58ba6367a08fc11f02bf007c092cbb70247178400441218c96002208fc00709d2048408f816c8243002462c8ca51af62c3c5408927036203c4092411f800e134c0ea811f15a6309c51b81b12692040c3c986ef0245047e0ea85210d26047c09080f115ba529c57183451566057c3ca8a0a82bf197c00384d30d6e0adc4068ac522e22c12090c6930012282452685151436171c54782b70baa28bc5138a8c823f281400384d3023e2b7408181211245047e290866b0d2614540d8811f269224bc3c883510dfa1c9c0af816505be4364093825d058e31f47ac8be083ab001c2698b4b162e32ac54580f1124e040c090c72d0de204820b1c5850042091c16b82b31cae486a0a5c7250e4e417c3a787e70d5d04fe14e8f9a820b171c2ee802e8197101400440b586aa1f3a047ca670c16460413283df00cf12bc8d74009811e002424d808f0196098467d8067020a023c00486b504c213a409f8677016a325c164835903c104fe04790ad0011019e1308d53027e0754047870b011e041409f846100121ad40ea8067059e326c274800719fe4bfc4708163243e2c0c0ac8c02827f023c68d8008820b023c1308c4d01972874004c14b0012041461c80b5100206dc09f81d9019630c209fc00918a1032e00480cb03aa2774082918d02964dfc4008461016a30e429094b0819702d40a580090196041461c808f0cee1a94628866b0a4220040db81d91862) (ReplayFast.packedGroup 6 0x14ce849820a8a632d2c4f68a90888b49dc6e14273868e058c02e8079088a009c13980d90f35095612a83788a5f48ac015422f836a08ba00fc01f29e503be00f80ee8a53007ca74415f803e057a14ac01f0529022600f808880ff007c03f4045803e011206ec01f01b903b600f80ec8a4f007c5304523803e3442017c01f005d051600f81448a23007cac04505803e4c82281c01f2795140600f8eea89f3007ca6544f7803e36d2273c01f2979139600f948a89c7007c54c44df803e2a9a265c01f29f5132600f8b84898f007c7e944c5803e443225dc01f1311127e00f932e891f007c9964487803e4c42242c01f11c911d600f885888d7007c4fe4469803e32a2233c01f19b9118600f8d88889b007c62f4447803e344a221c01f194510fe00f8c06887b007c62b443b803e357221bc01f1a0510ce00f8d6c885f007c55d442d803e2c32212c01f163d106600f8aca882b007c61f4413803e30da207c01f185d101600f8bbe87d7007c5e643dd803e306a1eac01f17e50f4600f8c22879b007c45943cb803e32d21e4c01f1a3d0ef600f8d788773007c67743b5803e364a1d7c01f1b5d0e5e00f8cbe871f007c66d4387803e2f9a1bcc01f18f10dd600f8be486d7007c5794369803e2b921b2c01f164d0d8e00f8ba086bf007c6064353803e2eb21a1c01f17b50cde00f8b3a8663007c56c432f803e2d42194c01f16c90c9e00f8b128633007c56f42ef894a3a9a176c33721910b8e8ae802a85c3129401542cf85a21962166c29d044a0a8c58e42c1855a0ac45f842bb8afa016c04b80a7048a555a15cc6592a023a041e483471d0209044e242ab92a6002214cd1c109790a461a492af2305085e25284a70ca6183c10b840a84fb183c13e8c7705050a168fd91ae84ff483401542039d861962064c7b90c2a487c1a38469047a296c10192d501ea0324176420387a6080a139d47d1ccd02be11f927880e7003430a841d1c0202bca498073082909c6282802a84d348a4015426187a2002212ed091245a176212dc1210b15096601e918e849f128c978921d0fa2049c3c0889729c5092e8dc90c4845f08bc7c0934a84730084817422f8d3e096c73786ff0e0642d43aa82e304b20e22108c9ed21b2049c39286cb0a0d083e349850d0a3a43343df8641217a1e5a103c65f0f7d015602a9458840b09c41428de50dca2f4a101c3db11b508061a39313120d07fe43a952129ea01cc94e41eb88fa20ca0f0ce5d09de3b5a0eec9e3001107664228008832f00242f08b7a83173f247ce84ef1f8d0626178801c82db47bc8e241658c22318a0afcc5f01e22c4a09fc7c5021e12a425e40fb840a471c07d9456827b11bc115412da97e11bc9b94107825227b2082c105001103fe33b868a815f14bc09e91548127182c3ae813e8057002401580ff015e0d34083809302ca03a40968427001205b4298815f184e2d2c62c9043020612140c4415f82be05940c5800882bf05b4349812d0a26065c0ec812d02be05b400484850a26197c35b80af20ea17f43a241d9815e057c35b834d020e32946be8ba5056e481460441978012176c5d280090bb605b40b28531020e14845ae812d00121214057834d020e024c0b280e9084e040c0c4c4951f31024e0b2812d02be001c26981070012293451b8a8b0592286c0498a8d03fe2a4c72987912649024e0af8007020e04b40b28a8b0a26109c269809302d9059624d815e825b057c00384e902590566a2f8008825b057c35b80af069a041c074812d0cc632746b08a791aae125408192ab1c9904b6096815f0a0202ba096c107193a335c6b08a791aae529c0b6410782be4b14015800901ff17845be409382be2a2c5408a790912220c4d98a8f0c2e29d2015c15f012600ac5a586b5001213a42ac85c718cd00ae049802b184e28dc29e80fe8057041c0498c650aee182c2c780930056041c63288d50243182c2bb8bc907ae291a015c093020e319430585770b1e024c0838c650aee057c30588d50b2219dc32c84b3001242b42c5916d07b200aa083c0930baa2d2207fc16d06b2024c62c8c5b01fe136432440318d26197c0184093820e04040b28a05012606dc0b6815f059219b41ac812d217e03fc0fb82110c0e35f2083c10102420594049810702da1a4c32f815926ae081c64e416582ca17542de8bb482cb281404981b702da05941648359109a03fc3a6905f159209ea0b2c121195e02f62e380088127057c0b28121012632ac35a84e9001215640c44093820e05b40af819701261ad427480bd09ca248a049c0931b2d065e0b6810702ca065c6ca8ea50b11065e50e815e8313171c6574165832e041c100858704960e040b2820903120af418a8ff282cb346c0af4159824232b2083c009020e174c0904107940a07840db815902da002408381f7025a174c656412d85920d643614107815e04b40f08165069e05640b68693140a0e040838ca51afa0d645c590d501d607743a74107820e078450281b709a605940b686930cbe0e0429081d910d231f43748dcd193907860048159025a36542ed8bb0820f04b40ac81071b2a065e2ea8bb0820f05b40968531070202bc0b2834f0a8605643498a05036e041c0cb8ca51afa0b241ac8b8b21aa1b0c075874f03ee07762e68d5700f6562c3dc4197815e06dc1a786930702136429081d910d2))))) (q (q (q (ReplayFast.packedGroup 6 0xba2b3ce77080239ca2afc6b901d628142a685530abe12f43278657141a0a3c2b38e71001239ca2b3c1171c8e0024724455f81d6465435c8a050a9a154c2a7c28f080230822a6c56f0ad624b470f452d873e126c35c86a907af182c2324005893601fc502956707564bac1a88463222e180c0af80af099607bc335918b0f860b8428c8647000907be1bc80f106c9039613884ad01ca239a00dc54f003615341eb83df0a5a19d40f7454f80361534a9241ef8aea006c84c931d015607ba2a6c4b3095e45b2296c6751ef639d42ba90470eba1a8c9b28658854b028429682a50a9e006c2018675215a15348d7454f87e202842be84030a5a0a9405086750b624efc2db454d87a61252152c0a1080619d400d865326ca0b844b086a307e214d42c085b10b6e0a7423982a52345151e82385ae8a8304044ef452d8806028433a90ad07b61252291ceb50111100e232852d0a460c6c201452d814225942c692ba8a474c6c23245178f3e09c2248c52307a1100e24884028a2307f44d9450ba7ee401c24e40a18142048c24a83d91725052e17084b88143041424d90ad0142198433b80eb0296127a284c5090b7a13b45b0450996c6065465c449f817a048c5b1414b817a048c5a78b831796052c49141b3893606ca0a5c35902951246852801b0ac212d450292a5017a00bc1f8849108ca0f6498b8ad4892300842c0811088073b1c20183f11d8112160ce91d686db11b47bc432b893e0ebc28d83b4855b143428784328493107412484ad04e2008447341618a4207f4a424087815e000ca97841306f20cc423a860d08ca0f64533844d244e103420e8129132646b490e863d0f1203bc3a1832a800b02bc002844d06f211d4335918b0a1218d2002c00301120de404383f9015e0cc423a86a10e0a0584093800504d1021e0018087011210f41bc83f9015e11d43d3876d01a248cc206844d231608661708270810f000c043841506f206ac35c83f9068602bc1988475090a26442b6848109221e9c3df86c520be2b240178219081e0db433c850b055a11d431c8617296d142e47e92511f5908661bc84750cda1abc284860d0efe4bac209408780060d0c057833108ea0de434986a10eae021c10c450986f2185c30c802f083a321a1fcc69306f100261fc800888031004004448d891a00221ffc3ff0011100e201800889db173c0044407880e00221fec3fd0011122e245800887f70fec00444dd89ba00221f3c3e70011051e27681468a0f13b4876402b8a0e00aa27cc509005512b6285802a883b10740154421884200aa211c423005512ae296802a82830504015413b827600aa252c4ab0055121e256802a85eb206c17a41e5868a07921bfc6a706fd00fe8c0803e825f015c0974139837e04e21dbc81b0f99024e04994c486d3183c1ca41e983d20eda0f7c7df03dd094e2868faa81c70b54071405b80b624f2106c70f1a39028e4289530809b46040514005a3161132001c9af000a083400185750c260132127c5250899000e1068613000508361068413000a10f41bc824f1696144c2448369289a1134129835b081e281426c8883136600bc30b8575286e548a129c25314090da61278b4b08260da41bc424f841a1214127944d1ea2184c47884a50aee071c11f95470aaa0bba127c3790c260834478844d082612941988577260e372420a8355090a28140d7855f0f96103c8d7802e841b104c1bc802b049e2d2c1068379000a10f42878475082a0d54226866b0a4a544ca058729066218f43e888ff038d01ce2ba8679059d00161ce833106f21214051841300e600145a54073873a121405184130aee378419880af06f208340398415090e00aa23ac4850a2e053428886010bfe10f42318577014637841bc847509f201cc5a545178662144430085ff087a14061ce846289f300ac209869f0c0217fc288843d08c611d41ce8b4b0662083420a848786aa544c22640738c1a1074a84923d27c201ca23ac511090a17fc23180a308260e741b4445b8aee102e00485d31912118a156c2ad065d0dae244843c86d3001419842578cbe0372127c2570662093c2098005800a113212bc5770a1a13b4242839d087a095c244840b089a0bbc26989b31d2e4daa177d37d096d093e05782410c1e03bc127844c85bb0024917845a8423197c0448dca816f224c1b140af891e02bc28b84f9094a041405b821105a20ec4125c01f08c508462478105016e19e427c9299257e119205bc48f015e145c221843b09f228148fc831b106102be247848705de0cc40578211063202dc1ad836b06d21ae4907860b0a0a118a108c48f09f24a6408286790496141495f8462815f10bc198848f090e0c9c33584f9094a4a6408282dd06324cd412580af042203ac9069317070b175423142dd86620c9c16482dd0e66431450242dd866210bc05b836b05de1c9c2ea935108c6083420c424b891e13e425281050cf215f416740b78592123c193847509f2121c177853d06b202dc39382dd05be07dc075920d140a43ac1258369055e542c20c40b786b21d3c05b8384891f34e4232448786ca145c1de40af871e145c1b44073815e01cc01342ef8a02123c17784868a03118c0ca85008a7f565c004422d956e2d345108bbb12be2dca063c935018e045c71e822d1c7d102620480088a77082449a80cf1c49) (ReplayFast.packedGroup 6 0x3ba02dc031000210fc048834901a621d42ba83cd02620dc41d88493157e25f405690630ad201c410a805a82630aec1be41158062034c1e882bd09920f5408a8375062e04be1ac9016822b035c33c834901a60c7c7b840d780620d2406983d107aa132419b802f100a19c41a8837505a20cf419d8133026e4a14484400180620cdc06983d50c020af406b83750686119418b81150276143c00083d0822b0a44077c09309c1035e16886010062034c1ea833705620d241a184650cbe0f44349860b0026143c35092690eae0d441c4833b0356091c31f40d38122561423180310baa0cda048c031079a0244009860d01390246018809107ba035c30680470916049c06940d780620f74286809100d60dd42628a0506be128c13340d386be03260fe9384813b0d2409d82e12ac60d2409d80c9056622249c940918d760f5c4ee4081855e0d0419e823306a24d4a009c13b0025011e93e803106920acc0408099012205f496b88d7013a21d41ca867b01ee1ffc0138817077e011a04ec3950caa27ac1e9804681230e541a486a9012202a493e838102620acc009814d06420e6c1d083a7067a045432a85f30c4611fc114832b1f1e406c8148fbb2006034c1448360812302640188349082e107c46b839b067a09ac32b95628103004c22b8349072a04c4077817f25ae0204061807100260cac27584f709b6412a040c031072a02040f2938313d5004e06b805d0122026c04e809f002607bc66a853681af0d24354812f19aa060415980c901ae195c243833d0682009c14f944081af0d240c780c9056600c401584ad0aaa157420e817f02fa4b5c0408dbf004e4fdc06b8df11e1628120c7c6530caa063c2564181895614ba097c3490d5204c4097842103de12b423f94c682630d241228341067e1954858412f81920d24159812f25ae36fc4f5802706820b8ca4e899c825f1aec077c1bf057d03262528423095902e69d492af0b2901de1a4854302760b8425682b32ac6108c6dd406f824e04ec9a18a0480630d240189405002601bc099813701720bb419a860f00ee03241b8812f29ea44cc1618183266e1ffc47982a1042a0a1425884cc8193183c00993f3056a0a0205cc031280a01bc00c834904820cec58e8657041601de3078013017249ca037c349227200c4a02832d006250140098019069203bc037956300ee0324009824111e60a9c8d340c981ee08e203bc3490c2a01ec88280c90aca06040f380f717a501be1a880310692025405481c106e631ac018910500de501400c84630932281418e856900ee12d41308ebe81df195c018940500260d2484f823d199a01d44b0406f84d200c4a02832c806300c409d83490482538c936833f00ba108426a86ba80630834156806f0032118c2ff81310d2619741a4860f048249341ca833f01de1954168835109e2000c3598030826304c42028019070904c6001850d00de049c3498019041a1394103919d0c2e04c2103c019041a1394037812708c619741a8820e826327d4103406f84aa04c435d83490d5201bc17084ad005611dc7489169067e09bc0bf413180de0bbc2359347069204c212ac69500de0064231820d077a181428182ef0692183c120924d067e0b1c1a882f504aa000c1e481f724e249a2037c20d05de0064099813b048215f430783b72a0217e40378f791c2a49ca177c0190b7d0a0614088f2841b0904307807b0cc6215435d838d04190a366e28275ab1a0bba138c43705620d8a0f7c13b09f1072e06c891e80630ebc22380310795057e70284e7015e148a0adc06b06360a3410481451d05018e0af84e70cbe248c85a815b00c64e6c34983d082bf0dd4031844280ef10f422183bd00ee10ea0add3a3077903f605784e707f20cc40448e64810b00142fe92eb0c0601fe20c8387242a0d7a02bc60307a1001604280570936001450280eb05f60bfc0af84dd015e07bc349866b010e090c8b980fd110201fc134815b094615cc3bd84d0810b1ae400280570ada0bec24d88fb01d6090c201813e80af126c50280eb05f60bfc02b84bf0ac2072c04280d11d89072e24d80eb00ae12f4329840a80af001424d8a0501d60bec17f815f09ba015c25c85611d9215cc1388ec501a21074042c4350879015e17084af0ae640ea002c0eb05f60bfc50280050396070c8b784b90c9e194c00b8e2a800b1ae4075849b140a015c17d82ff02be07bc33580050a32153404284bd079e09d4a028428886b03c42164429940a07bc34980af00fe139c23284290cbe03c40ad904d085a1dbc30b80d11d2610d2214c43d0112034479e427581d6126c17d82ff000a281435c80570a9a021492b8464810b203c25786cf09fa1144214842c80af154c846854c800b03ac17d82ff140a001412194ff1c55001617d80eb05fe015c35c878b00420034254902d0aae09d41a5807d010a030492b800484eb0ecc35480c104ea10aa17fc1c9069a05f4440824285f714b435c855f0ada126c502831b05f6100c35c856d093603ac25e82e105fe15cca38834d20ea01ac225817d11f651aa2b9c15f0a4a07ba17fce51022e39ea17dc55f09360c6c179911905fe0bec075888104d21a5435c856d093628142a684d3080604fc04a80a911f631fc8a79073015e057c0f7807f256a180c10380868abf126c2af88dd05fe390405e84650aea)) (q (ReplayFast.packedGroup 6 0x14301803f00d6119c7ab80af0a1e0d3486b843a807f0d7c301844d0cbe11a4164803f08ce1dfc17b8326807f113434a8005218e011c0574013a80a00060e0801300e20234000844d08c20ed423485290cbe14346d3803f0c0617fc280835e800301c419581c100020ebc1cb850d091609b45024001811a01c41958013099607040228105013a197c049809107960d6ca6492110fa2109439d80010f562ba43b5812704660ab48828855075241e204ecb4b081e04540fe850d1235024e00981c1011a01c4195810501260f2c1ee94c90fa21c9c9a884048127197c048c32b0996122c28681fd0a224dac0598617081a17f48f3408d80e20cac00981c1008a04142098a9108ce0ee424581fd0a1a1444705936b0a92185c206878d23ce0234307849081030b840b381c504d2024425640718382020403840918266374a040c01f020901c618d829480df0b840f1403f89ee04b4038860108760ef422181fd1659007e43a818e802704140238013003e185494486150afa0904a808e81014620dc8f989eb010231fc994401f802604142be8e81081a042c30b8369008e370c001865f015e0704022801f00de0ed40df801300060704022865f008e370c1b481050afa3a040858617015e007c03783af081a0ed404e930f007e1192037c047015e413431a832b06a20b84211920b261e27aa00fc12d0c0210ec1de84f70a21004e00f84e70025007e00f864d0815007e02380af0382041400f85fd09c6015c3018093025e0d7c1ee88eb03fa28e200fc46508b6004e02381c10026197c88b806f0fb612541084013815e02dc00f814500260de41f58397026a0d92009c145015e1a4c0098b4b01220cc2009c0af0d26004c0488150816f02dc34983bc828b0d0c1ee83d106ea1a4c0fa401f88c6051400f85d50a0a0d4c1f58405066e21dc349863120d107061eb81c083c708645f1879e838311944b28104837f0caca6c418f85c210743cf8181883a086205bc0b7087905961f388aa8267029c86840138266004a0b1c60b08c5054620c8151085d02de21f80b7088500062fe80010bfe118c300839d025a0ef40389405086e071c1aa823302c6464423a4163886e1cec3a78271227505260a484ac82a302bc4498318829b049c28c8268807f15dc01f81bf1d0104b6300843281f7426c11540dfa482078ca0f40b1a122113c03cc12d092901b613d8525215101362008ec4807b07440a84035824604041ae401d8caa19442d9847d003900c601880fb05a2493401a9273007a036401c8162807b00d4a7a8241068e03ec98992732a420b44926923b0c1e0134018803d05f2454c46889ff0a6500f601a94f504820d1c07d9313007a44cc121403d806a49cca7a80fb05a249341a3824124765484307804d0062037c182891f02c600f44d3814d057215f40584035806200d403c806d088900d601880fb006a0b449268241068e4c4c307839502c6039c06f828514820a820b1c2d1249a09041a393132476183c1ca87ff04760a844ff8284806b183c1ca80fb006a008c168924d01ce0034026860f072a46bc0584035848200c41a3803502c620dc948403585a20904a9082f90c1e0ae43ff8035040103ee018804d0482183c1ca834701f6195416c85f903020cfc0c78165012a01b448f81bf884627aa0c7c2d70cae082c9394181848203ec32a89ad2a02183c2fc93f722ea0edc0b2913529e905963078081088903ee120860f068e26ac9058937012e4fcc15392d929ea17dc040c41b04e501363098031068e0e54120804d230a03ec0404153827600aa0a6c41d089d04ce34983ae82634e6c194412f89160f7208ac48b169503be77484ef1ddd035e0558ddf02a502e67f38fe309de3e8a04ec4a105c2146c286804881231e9c2e5876d03ee10e4a708efa810315dc13e40718c020e3a037c36b1695011e1eb800080270f2c15b84048003119400081f704ca00c41ca85770b2a0f7c8ed80130692011c9c980f700e1011e232800103ee0e542bb859507be476c132811500250006000860308ca48bc0408cd5013a011c093806b00260cac0488b4b089a01bc20740918d2a197c350901f05350206232801300020d2416e80b90a1e10dc21e83bd0b12110c16880810122049c3c487d7087613ec292866b081a2abc35640b980261a54000834901720de41e4865f21561a841cb82d1012102e64ee846500620e5435d8013069202e407780d6822b04dc03840ef8cbe10542328031072a18ec07c80ef18c627aa077c01300020d24040812701221e2412784f481230abc3ab8721012102e64ee86bb00261a5400083490d421c8407780eb1d6a10542e1904f06a227dc05c40ef93ba004c2328031072a0d2406bd45701ae4e4c09b857700e1035e00683df1b8a12fc2ca8563266d017602e84ac813b00c41568357013902e620783590829016e02d856a81234f9c8274071804e091c8ff85f908f23de202dd46323a500062328031000210fc1a4809100b6184407a917f0ac60f341a180d7022a21d405c80ad00e24b0487340b98062034c1ea8349000210fc264835107061d3c39383750262248c0758c6a80b7034c0188349000210fc15e84c907aa0f34232861107a2035c2ba816500b627ac16880b906ea0c5c19a812e80b700c419b80d308ca035c15e811500b604cc1b98291062e) (q (ReplayFast.packedGroup 6 0x38545ec8e86810b009416b820307e50046000800700ba0d3402f806b00d2221434292c501d2126c35b838107fa101c7268ee12122020c05e8085004a008c00891cd094e44bc74f80872336035c3cf40879dde08640388ab106723b3c75782e703520642042d09123260fcc84c935b1dde0864055803113960a3c2588202810742440f593df1066464c1f980ab043201c44e5946b040501ae000849b0d6e1e9400086b720ea126c24a800109364754034834d0882112c10c89591142141a034c00100be4b141c981e9038a001c342805d00d201ac82382030002194c82b8e4a80d70004034849b00d6115c02f80070d0a4b1402e86b72122020c038907f27d6198c9ef40838002001c02f8685258a01740b384bd1492194c32b946b0b8a4d72038c06d00e202060778e6280e3101c0f0406d9dde101c76e40698002126c035845700be0e8c962806905d2127c05e827b00da3aec50d8bbd09161434136406980d601c4034407f8a3e0182038c00109361adc8db849480d7000402e849b010209fa034c0010936017422b800900c702f4036405f80024b1402e834d0d6e1a2c412864f00be018c331806921f24ff44ba815880d3000402e805f104a02a41fa815880c7000402f805d0d6e1a2c32784bd01f20d343548825258a018c1d683b3058a256488f8cc502b1018e000805f00ba1adc345864f097a126c040845700c5017e000805d0d6e1a2c32784bd069a1aa4962849b092a31c4331844123aa43e402f821880c70564848805f82ce38d2004cedd1dde0024772405d80020d3442b860b00021adc8db800100ba001c02d8685258a12d4257834d10f23c34307857d2756196482382db21220eec9ad83390bf50176000849b06ce0174000800700b61a1425792c50a3e43d41a680e9096a0e441c9804f04c601842c6825880bb0004003805b0d0a12bc96290f5069a03a4305851f00ba14242008e9f1d9e0b9c726405d9c923a6c76682e70a1101360268ec080b7000441290f51d820a94026405982760f9201fc00103ee0c54168803f06920cec034952117b2175c2f48b1a807f07ec18a82d10562016490581d103ee0af45ec8ac7007e0c8a02cc00103f60c5403483470b92306202bc00100361d8a02ac0010cea311498e87ae806300c4a0a8a9a8063149401840539d823c4ca83804c808b059c0e8403f800219d42ba9423273100c628e8a82805f00043448675081100665488b4b162240ac6c5400583660002001c0010d6a207447d805a80031194029861328ee0064029805724da00fc2328577000200140e3823f04ea15542478217069e37240188003008a0154013802f21ea0b8c02c81970116119a02cc3e70a4a3b9202bc465051600fc029810500aa4d34ac640558002119402985771b9200fc01891af063e12ec1bb8ebc808b46d4232403fa302119200cc465230200640298465000213ac26d86bb092a13dc7a880ed03a23f9200cc053018a1192002ca0500a6000c0008031077200141b283c9098e4922002c00500a611941a78019073a0ef423583b9075e034402a850f05c200fc02284b702420ec40824045940a11940298f51069e184c00080f50aaa158c10c82692122220402284b5051d0156232805301a21804001865f0032132c1a78ff11eae3bdc07583cf1ea2229402f84310ac6060a002c05308ca000429e82eb0a7a1194029800502120ef2002c0af000214f4029848900620f241da83650a4e132c0fe80a5000a197c0c340538002132415e8001063e3aca024c05900b9011e8488218808b0c7c0ac403f800212ec1bb84df063a1cc2009d47500aa1464292812704d100160008379082a0d54209400180020014975860f02b500167ec81050afa004c01f82e100020014023824909ce02bc022404785ee0002022c65f0996037201fc001280a00fc2518001008a0d0c1e8865f0cd6149402380d325d602bc2fe833700921754826840d155e118a023c045000200fc1e88525070e0d0c32f86b9000a01fc86c91b7216a0fa421f40458002011c35c91b70002011c02295850495011e022869500020014057804700d6014c27382570879014e000804700d602bc34a800500c6197c02b80dc808f011c0298063810e0002029c05300af00fc00080570a4a0212029c0af0d2a00040028052808f02bc022869500020014273843d085a110c09880631a6901162138045008e000435c81c906363bcc4bb90750336456488491d30ad9011e02280010a1e182401f8005008e4bac038837906620cbc6cc816280e3000400286090a1e011434a8053a53e04c2023c69504ae0de4209840f06620d6c90840458002109c28786090d2a00140358045035607240e180bf028e095c07e8413066202240948dbc808b119400086b9084e01148a7836f20e6020c1d580a90136041433c8005051623ec7bc9505008e096c029894e808b041433c804500e211ec7a9407180021ae42b6846508da11cc40c404580021ae4213805b008a01ac34a800523a615b424c80c308ca011c0fb91ed0a0e2564029815e808f023c082404580021ae402d810500d60114a7b91d3013e02ac04c847b08fe11dc8ac842b02b207cc52b8977109212bc0ae93170415011600086b900d600fc002856d22120eac4bb83511d9214941bc83b9020e0d9201fc01306be0ed422680010d72) (ReplayFast.packedGroup 6 0x407c82e1013a12d4048834f01ee0124007926d0d461a0434392fd000e1a8c17085330136024c49d811b250a108c037409d8002001c525800105c2012407b809d01220d3c07c86a30146296c4e68495043210243cf867512d1028e00080070d46003c012809b0cea19dc7ba81df281e3c4c8a99039210e0fdc7858fff1549026e35182e10a66026a04ed34d0519026e0f88093800e241c1418133006600aa048c85f0001007e091800f800e2e1c00f8bc116a6003c0488abd013a024c04d807701d62ddc50d81b7046a38c204ec69500ee506a04dc007001e2cf45c38b530cbe007c5e08093029609fc2698a1b036e026c5d1810107b22f1a04dc5130c1206ea03bc00700ed024e50d8007175e007c5e0851b0a1a003c5c384d9046a130a048c007001e2cf45d78b53170e007c5e08a1b036a145407884d9045e0244322872d05bd003e003801f170e003c50d8001000e2ebc5c38b530cbe007c5e081b709b2024c03b82e116ee506c7b086e916ce2e8c33b839d0a661dc2049c007003e2f045d784d9170e06dc5a9865f0d2a143428d9583258e2e8c1ce8bc6810f001c1048a29046a0af47fb408189d2000200fc00109d2000435a8559017a2f2a007c00f1579006e00d8da90baa2f0200dd1b5017a006c6d6400f800e003c3f98011003e03c404380811781021e008848b010d0246381878d0cce52143db814c810f1454078855125c21e4a00fca9b0a2a122c2a887990eae4ae450d401180222a240fe8a9a802313740ea8d8a801f0004003800318c2004451b84dd001e07448d884e916a644cc1588eb8801f000c6308a3709ba00440d7800f000213a473c400f800631840078011800e000c620400f969614540da81fd091615443cc875725722d4a001c005000e2d2c0018197168e31b4158937f0a55000e0038b4b0a2a000c29081fd001e06d40b094ad0f221e4c3c787810ef2417c97886170022183400f85f70be64a1432a864d010e063c0c0915303a611c47e740878cd6059495a8c2c803f103499d841c8023185c5a585210a2a321cabe801e801f001c0918b408007000c008400b800e07340ce91d28007000433a90ad1696003c0008007000619d4856812b092a2d2c5688575001614840fe89b30c2e074472585b31faa3f9c8c9831500770bc48e6400b82462d1a001c00126de021c27480031222002c786803b12c1021e003936f010d000e000800709d212dc1708003039a08ac38881dc8077001c000800d146e00ec01b80910d6a13a405a94530096387a048c007010f2b445a5849502560744079937f1bde4592040d2e3257101960328401010101960328ee480d3082474180871d91019676f84ef1cbd016e590844b0929004605e8123169d003e0d88a368013048c131400780024aa400482a50002003c003805b0d0a0c4c00480110222044c01080a7015208848c39196802300040078009000e016c3428313095e004424d8065221e03ec6ef919680cb00040078009000e016c3428313096a004424d802904c6465400d820900ca3a3c0678e7a80cb098c080825c8037006c0004029800212bc2a39187232a027c0558029032a006c12e402980fe377c751400f80024aa4007914f0002001c00484af00b61a14007809b0626029c113807f00c9003e0008009093600a494d83670002001c004805b2536135c18981b9022643d425a8011093601a436b8263018e172c00740698002002402d929b09ae0c4c0dc806580c2172c5c940298002016c18980070226002487a8685096a12bc008849b0ff600a434c80690a3e019403f80611436098c12f910f12a901fe8f690930f610196000805b0626001c00490f5022600a40348011096a126c36b83a504c6182c0008009000e016c87a856706261a14257851f00221a6425a849b041201fa014c009054a00040038011001212bc25a805b06261a1487a811307b60f6410480650936147c01481cf0ace098c03fc53b037a05540ec40298002016c18980070d0a002425790f50a3e004425a811307b60f641048065084e126c1c0949d00fe1b5c2b38263018e24c429d8029037901fe000805b0626001c3428009095e147c1ec808a80cb112403292f7018201fc131405b80b60022047d0f51d8100e66e782188013000400392c500220024327864d0cea1a149548038810f28a428e8bd8807312f438c87a3044a164c49d8b928013000424d8011258a2054004834b068a0e7c043813d092a023c6448af10da2194c01c8298811f14fc10480cf00b902369ba8494811701845c94087810e0214054909108f608648e7807081130a3c0188eee801300049628011146602240429091045611ec10c80a9001201c40e584bc811300043ca80698002126c24a405f80e20862004c001000e126c008909b01520b84258951708ae01c4848806900120a3c018405d9d0e0ff474440118002001c24d86b700ba4b1402f8685002202a409c8c71010f20cc042c06901073b64035c3fd1dc101a620384011da90046000806b00d22214003834d00be1a1496280e900ba126c35b80111db2100476a8e470106198c05e9131010a127c081827a810b000402e8007258a0d34074805f00d201ac0088ed91ce2391c24d86b70d0a22142008ed50106198c89881171c5a03dc07c84b1010a009c83a83ef0a7201b48da860f0a8a)))) (q (q (ReplayFast.packedGroup 6 0x3a424a808f039211cc05681ff0186179c0bf8215034201a409d407d801a49140cb4021804a007402986a5023231c4074800d012e4b9a00ec00d004a000402686a51ec601f404a809725ca4b9ca6f801d03a2008204bc1a50329025618085aa80fb003400086a3009a009403e85ad0ab501f678d800c80a7125408c8c710cc603a2014c09b035204e4abd40258052014c02683f507e602ac0da80250446068a029d0f5009a00a6050800d023231c407a813f0322290400080e90d460b4410d830c804342448c3805e801b00a408880e1011e4ee402980f90cb215f40148111004600340108113014e023c02986a5017603e485080a901c208a431393c1012d014e014811101c2008c0068021022602a404a80a721423ecc05a80f10452189c1fb80971eb20cf41a4807d00a5025e7ff815d1d79014e01481130152044401180b501e20fdc0538627004208a48bb91291f6606c4789882d1ffe2ae2014c0ff0052048c065935701fe014c0918101177501ee1a7861500f60812029c12301fe122c7628053143606f40db8e6c80a7048c01480ff01964d5c08080ee805300a407f8053092a3b1404b8e9505461b9c3f082cd01bd014e07f80b700a602f45de40b781fe014c2458ec503be046411380ff033a00a405e8b93093e0e7405b87f480a700a407f80dd059a24ec0298f1314da06d41fb40dd81ba3af4276815c81bf3b1424581630c65025e06880cb0916053c6b540298052023c07f80cf01be025c04c822707ea039c25a81590a7e0674789815481cf00a406f8097044e02641fa80ff019e4a9407340df805203fc06780df254a045c08a905505461b9c36682251d7a10440f6815b2a2206b208ac0df022e47c41f980e780a6286a06fc08f019e445425a80df07e6056429f849d08e6039a014c0ff019e00a402a81c5022a4a943dd81c1036a13840ecc1551cd90456047805501e2045c0ec82090a66185432984af01620454a0e815883b324ec50d41c5819e02640e092a51436045c8f8909900a5070604780cf222a12d43dd909902b214fc0ce84e102a900a607f80cf01be4a940148a1a81bf023c38c84b50442025c055822b093a0562014c0ff019e4a9408b9357053a03c405a86a30d4a00a40ce80df035b08243f281c51fe500a607880b50d4603fc06792a5022e4d5c01480b1035900a607880b50d4a1a8c14e80ff011e12bc014829704ed045e24a91311d8903fe040808e816f03fc59c82af016d043e18381078262043a073cfff03ad023e08380e7011e3b12073cec7140e028407340cb84a21254762408f8196045c04740cb9d8e032c75f411787fe3b1a073cec107f63afa06dc0a9123d034e07390c28183122c57d4083a132160202bc48b003501467778ee507fe3bc201ac51b0a4a006a017cec5038200bc01a81051d8a029402b802f038238cc25a84b1010601ac84880c1003a145c76280a51c66070402b84b50962020c06082d1005e00d499a865501b601ac9ae801d04560144a6f861709a6020c848879f00e2049c019850702de029c04a80d3022d0146028820a822f3b14052808300d63a2c9cc806114a2286c0078bd903b24a52060d09123f64bec32c9193013e02a410c8deb039601c2035c2f10b55015e76281c1005e00d40828ec51c66015c8cd83f312ea008c1e383bb078a02941fa8117043202a4283807080af01ac977402f8102040c01740358246286c76280af08123b1405786a30202015c5d4803501de13740608b37204100fe0ec87e4800f001c01f4053800e014a0efc0070a1500f6003803c81ff001c160400181fe00020ecc007118905b6003816c8177001c05d41d7800e13fa0d0c1a10001075600387c883a7001c39b41d1800e43da0e7c00728c90736003958a81e7001c07941c9800e2c8a0e3c007130107160038a1281ab001c06a41c3861e0002025c001000e012a0e0c0071ee906fe0038278837b001c46641bb800e40e20dcc00722c106d600391528367001c70341b1800e44d20d7c7ed000106a60038e84833b001ca83419b988a00020cbc0072ab10656003956e832336cc0004187800e4a4a0c1c0070f590606003880882c7001c4954161800e277a00ac0150001057ea5d800082bb001c4d8415b800e24320aac007118105460038864829b42b40004145800e1fca09cc0070fed04d60038f5482634004000412f800e3322096c007208104ae003854282534d94000411b800e22b208bd309000104568f080008217392c0004109800e437a083c1d700010416344800082071ad400040fd8d0a000207dc683000103e6340800081eb19dc00040f18cea0002077c007170103b60038d0081d3001c1bd40dd800e0dda06bc0071a1d034e00382c2819f001c0e840c7800e297a062c0071879030600382bc817f001c5bf40b7800e2e0a05ac68b000102ce0038d18815f1a1c00040a5800e0c52051c0070a8102760038d148137001c0cb4045800e0112001c0031555024e01584ad08ee3a4201cc0a9013202ac23880388123001c1708093096e011c00281d10fe60242049c001000e13a40e887f3012609fc88a853f2122464c10c40938002001c27487f303a2011c048c2a50acd011e8ca804680eb0004003907920ee3d44170827f28a61a2c12c8315012201d416283e100c20bc41e04091800e0d3cac58a5080df) (ReplayFast.packedGroup 6 0x220428386dd05aa3f5a004c00d0076005c01d800d010a12bc25a8011009214f400a845701ea001c299804b1102098c498807b0782002401b817107c2013c354404b88ae0192004c00902f50126006803b0022424404284b5004200264408008804312d40bd80170731005601d80150432424413488810096004404284b500110056025800d05c2004429e80f5021204cc0298567002a055402484ad0292039444080d3062201f42ba8020809314f4025803b00220b840298085096a11dc29c81a70011005601d804b0a7a0b840298085096a52740088015021a488c641817a802b00ec025800d0a7a0b840298085096a04cc024801101ea001c256879f110206d423f826300ea01fc030801500f9014e23d90910f3d012e29e949f04d214f402880d9009631c40a140518432499413f404b843209a429e800702de4ffc24a403b801a001c07a8104802314f4012813522d20fd401d80530096014428e801100ae3bb2025c53d037900ee29e800d0076003c0de80cf004a04d41fa81cf01ea021425a84af030601f40dd806104b614ca01dc4d3004a14f4006813507ea45a40df81ab0076148402284a3250213cc093840d037a0192022c0cf004a073c07a82e1009209a410c807d0e92059c0b58169062209fc0e6865502422fbc045403b8a7a06fc01d8025013609ec1aa84ed16d900ee29e8025026a0fd48b481cf1da6148428e827b05c201f40d9824c804f153c02a828e803f001c040856e800f00340818045000e00940de8408800f001c022890b0cb6007c02580070d4601144858103007612dc05882e1004e14fc22b8209007e016201dc04b0206001c3519289008a4fec1ed84b3235e00ea01ec061007900ee022803a8097040c00386a3251201149fd84bf0972084c329803b00964d7a02cc5251d1d009e08180070d464a2402293fb12161a940258653095212cc15580b126ba16c42c081dd0dc653049588026800f040402c8103000e026c5428d5b1b1a31746c28fdb1752144c349865f036e52aa02cc1030d460114a3b849500d64d6c204858103ba210498b40078206001c5508a37286a29f454a865f0a26064a003c10300b213645a580d7177608dc6d4865f05621a4c0098a9101264d3c934811d06a2001c75a40598206011402c8d751b5202cc63a808729a612240db865f04a6052c037809080b3040c349805901ae031407685210cbe203202cc10300b22d345a58c550562148428984c280b31a4c352810300b22eec11b82b100262a441688093023e49a422e8c16812735a4584850f00ed016632f8693020606dc59285210dd233645ce82d10562130c2868b0905c204ec049805880d7040c351804528ee1254204802d09821d8ca3d931680d301a46ac400180d60002003c0070001023e0c48000811b0bcc0004083a232000203ec2fd000101ee178800080f303f4000404b81f60002022c0af000100ee15284088017033c005815e80570a942048025804a07240028079019e03c403d86a7069200ac2a58001000a003403d802b00760624067817702ea012c2d2403b81e2465a015c001001a001401280cf00f60d240df81750306073c03c816b0d4e04d407886f90076011403e83110906537c52389550056468c92e950280fb04d40cc919e808b000400280cf00f605d40bb800d009601aa01dc001001a03c401d804480f7000400680f100f6011417891cd07820212022c57f000a04d407885b722d2461c1e283c3097a011410c407b800a033c09580f100fa01ec6f5935c80f70014067807d001a0234168807b010502360068005019e04d40df818121325242041c0f10afa012c167407d800200341788025000a04d407892fb010a12bc2d7407b82e6071c09640798002009400280cf015e49b2034c51d1abd01562008e2e808b0114038404d88023bba012c001014a03c40828103026a033c0dd8025037a01341ce807a809b03c408286a50d46061c92582170972013425b4025804a0032029c14b008a09a2012c0f5020a040c0678151026a009452d93fb0105009607a8105020604d48b480cf02a2492c0de86a5004a0114134804d03ba4244038404d800203d4a1191870311009625f84b9275605a402540218baa058200ec37f0119005e07a91b50b96460412d400d814a000600681af0002033c09181d880030074006802500a6008400b8c7100021a940ca4017801a03d400b80a9033e069c134804d14a616ec8488e34809b003407a830325f6013200bc055002e169c0264017801a03d400b4055820e0032010c025003a014c02a808f0392008202ac00d011e015476592a5096a3afc20386311d8a05b47594055801a03d41858307043e000435e86a3212201e408b84531c2e42bc0dc81ac80a701540348025001a0074029847301ea023c24e849518e207242be80c321ae1834071900f02fe12d4283841d08a901a600686a50001015601280550d4a066a02ac00d003a03d403e830905a604c45088a53060e01a40958ec5004a005c0d880550a66558c27080272a9e0942034c025001a007404a819f00d20c1a04ac01d00fa043c006407d804a01a62d6804c80a7003407a8f70804306ec0ab401d804a003400e8495023231c402980e90d460544010821d00fa194c0348079021501a600e8025001a00840ce821d00a60544352811918e2)) (q (ReplayFast.packedGroup 6 0x4404280a9039600e2008c00f0016445484890992326086405481ca801f001c00280f1020a002c007822b096a00443538763029a002400e400f800a001c0788105096a00443538001068e002c0a68099267e45ac0074011800a03c49038007000a03c408286a9001612d40a680110456021430684948023002c003800501e2041425a914b2732445400480010152003c83f84730d7a007c08d400f800e001400580f1020a445425a814d010a42448c980710029002e00480010692003c0be80f700160002007c001026e002e00582d10019002e003800501e204140008349029a04ac0048003040612d4961838a800b0014000800b007601e40078e1d140e424487a83f324b2466c03883391b49003e01d800b0012000400880850ace12d422b800f006200d401380290106023444083e48023000400387a50076002400984b5002214fa009c003054a12f2005c019043225d400082690282002c0048007002e006c00992650a7e452c0198021892a50b49ff80d50666539c0ed4013800612f400981c28037006410c8975001600242b3802903ae0f9c7708409003208644ba800904d2220404284b5004e005c0c79130802f006410c89750016002401c80168033002c004801908f600e423f8567005205140eb83e70c323b9a00cc00b293a063c24b840923360024a7b80178ace004605e81d6801701dc000400980060004003802500120d240058081026a1e941fa8085096a00440a9813b025d00460048001000e002c04087a5004a04d41fa848500c6003a005c003001500260018009001700ac25b40098102033a001c001000e193c32b8129029a000c01280cf1c3a1e940424003800e193c08284b1029a000c004813d0026007c006400980060b84327814d08ae001c25481290cae021484892fb01b6017a001c2e10c9e053422b8007020a12c409480010692198c3d28181011201b406880688003003407a814d0002033c00b4001801a000c000800901ea002c0a68457002200d400c820917b23a3a00cd22f0929005e00680030002002400c87250eea001c07a810509a6053400d8b4b1522002c00b84a30cd61afc267857107c6007c6448494803303d40a6818d050e03ac00940178136006454140138da21252004c00d01ea053400080090026005c01086d1027a007a010c00d000203d40a68494803f03d40a682a5003b028c29f4017938e1252009c00d01ea05340008007002d0026001800d01ea053400d8007020a002c00080eb096a12c40c687250eea004c0048017819e41e40ea40138006003407a814d01d606343928775000e0414269801b001600041f1813d099e0042004c53f000e03d408284d3029a0c940148009006a19ac0b281d680170034000800301ea053400d800b0026048c05f401384d2049c07a814d15220d5429880eb00a1002e00680f5029a527c000c003001a03d4003800105c2002c00f8a910036041400a8085096a004c28c8109003a009c5418017018d007644081a7270212b200bc66b000e03d40828b4b15220b841aa94750e520aa43e887d70e4e1ceca12804128b207dc0938a17095a008455a4013800e03d40828085096a007c5a58269024e220413180271506031c009823114050056170909100a60862005c001001a03d4003814d020a06fc04e80448003003407a8001004a002c0a68457026a0fd4007401180062a445a580110035002e000800b000614640af8a911696006c01a80108003000c00f8015000200d401880190135000600f84570001005600f84570006006c5a58a91002200d4000c00100d90046003809b174e0d54a1c926d181500060068003003e03d400381050252000401a8123174d00065a5865f15220b2c22b801b001e461c00081d301360d54769400f809a3b92004c0f5011e16ba000c4d3094619ac34a80f507c6461c87a8001099e11f42d987a90eed000e29e80110076005422b8009002e000c00e802d0046122c007402d8a7a00d428e80310136337c63083ed1629008e7f384071fbd007600b853d0902003c29f907f2ad61252007c50d0a7a00a407981450cbe144409286170c3217f48f381d680070a9401d800d095e12d400880150012005c29e845709a60b9400e90050456027c054845903a611f48e7802d00024c5c1058931001e08b40aa80030a3a02e40c58fcb1fba3e9424681f90085007629e84570a1a159c01481450cd6146c03281271102051c9ee921d01924f1401381850526117c24680cd00a9005e29e845709a6103484880170a6a159c01481450a3601343d94017a1220214848840d09a614f4240853f26d600a2004c0150076004429e800d0012007429a90910a7e005c24a90910a6a48bc882803e802f14d400b80230979005e84885350a7e001c253836d002e41e401f401d801214f400a801d00460a9425e8c7128d5008e07b802e803b001c29e8011001200dc1a786a7003a008c0bd90650a7e12f4329858f007f082401f805c8047001c29e8011001200ec01b84b502f2008a01bc05b0d51008e008853d00122c8422a8494803b002429e801500220fc4237907f00460074017cc710a0d002601d853d002a115c024800901d612d4017805f091200cc228806900d900260048049001a00ec29e801508ae00440c18a4907e6426405481d3006e01c4a408066806f) (q (ReplayFast.packedGroup 3 0x1407893570002001ca16910b24ba002cab58011029a461c9ad809f22b227ac2d5803c802b003c00280f10006000425e8013230e0eec04f8015263a0f7c4f585aa802b00140788003001e12f400991870132002c8f58047232a4244008814d001221e448f8015014602e200ac00f00160014078814d0012388406040138022002400a80130acd00560028003000201cc006401380160014078814d01450046009800f8016001c00280f1020a05340048003000212d4007911b00664c3c00880850a7e005400b81cb23aa008410c4017800e00140788105096a0044042814d18e100560058007000a03c4082800f096a) (ReplayFast.packedGroup 1 0x7000a02a400990990002000c922800c800f001c00a800501e24d5c008800b029a00240518566800f000c0078015097a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32573 : (runProg 6 (evenMask 217) (s32573,get4 s32573 0) p32573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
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
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h4 h28 h30 h52 h56 h64 h68 h76 h84 h90 h100 h106 h107 h110 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u116 := (R u52 Z2666 52)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32573 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4004 u76 76) u100 100),(R Z7592 u28 28),(R u1 Z4 1)⟩,⟨Z882,(R Z4734 u76 76),Z882,Z882⟩,⟨(R u52 Z1824 52),(R Z5256 u100 100),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6679,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z296,(R Z4170 u84 84),Z296,Z296⟩,⟨Z1126,(R (R Z4868 u76 76) u107 107),Z1126,Z1126⟩,⟨Z2030,Z5426,Z2030,Z2030⟩,⟨Z3103,(R (R Z6795 u4 4) u68 68),Z3103,Z3103⟩⟩,⟨⟨Z500,Z4339,Z500,Z500⟩,⟨Z1378,(R Z5000 u100 100),Z1378,Z1378⟩,⟨Z2336,Z5602,Z2336,Z2336⟩,⟨Z3455,Z6908,Z3455,Z3455⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4511 u100 100) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1606,(R Z5121 u84 84),Z1606,Z1606⟩,⟨(R u121 Z2548 121),(R Z5794 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3735,Z7220,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4046 u76 76) u127 127),Z7723,(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R (R Z4762 u76 76) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1911 117),Z5305,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2843,(R (R Z6732 u4 4) u68 68),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z327 71),(R Z4220 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R (R Z4893 u76 76) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z5459,Z2083,Z2083⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z6814 u4 4) u68 68),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R Z4387 u107 107),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1447,(R Z5041 u127 127),Z1447,Z1447⟩,⟨Z2407,(R (R Z5654 u100 100) u107 107),Z2407,Z2407⟩,⟨Z3534,Z6959,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z745 71),(R Z4592 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1646,(R Z5146 u84 84),Z1646,Z1646⟩,⟨(R u52 Z2623 52),(R Z5827 u127 127),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3829,(R Z7297 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4076 u100 100),Z7788,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1058 117),(R (R Z4794 u76 76) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1953,(R (R Z5351 u90 90) u127 127),Z1953,Z1953⟩,⟨(R u57 Z2940 57),(R (R Z6753 u4 4) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4260 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1232 u120 120),Z4924,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2194,(R Z5509 u100 100),Z2194,Z2194⟩,⟨Z3326,(R (R (R Z6841 u4 4) u28 28) u68 68),Z3326,Z3326⟩⟩,⟨⟨Z644,Z4427,Z644,Z644⟩,⟨(R Z1498 u125 125),(R (R Z5075 u84 84) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2459,(R Z5685 u100 100),Z2459,Z2459⟩,⟨Z3595,Z7002,Z3595,Z3595⟩⟩,⟨⟨Z788,Z4627,Z788,Z788⟩,⟨(R u65 Z1695 65),(R (R Z5177 u84 84) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2669 52),Z6059,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3874,Z7379,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z263,(R Z4119 u127 127),Z263,Z263⟩,⟨(R Z1098 u30 30),(R Z4832 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1990 7),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,(R (R Z6773 u4 4) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),(R Z4296 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1312 u28 28),(R Z4967 u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2259,Z5560,Z2259,Z2259⟩,⟨Z3413,(R (R Z6864 u4 4) u68 68),Z3413,Z3413⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4478 u100 100) u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1574,(R Z5096 u84 84),Z1574,Z1574⟩,⟨Z2498,Z5725,Z2498,Z2498⟩,⟨Z3651,(R Z7058 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z828 1),Z4675,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1761 u100 100),Z5214,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u56 (R u52 Z2685 52) 56),Z6247,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩,⟨(R Z3974 u76 76),Z7471,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4018 u76 76),Z7604,(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4743 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u52 Z1832 52),(R Z5277 u107 107),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u62 Z2792 62),(R (R Z6715 u4 4) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4184 u84 84),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z4875 u76 76) u107 107) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2044 56),Z5438,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z6799 u4 4) u68 68),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z515,Z4348,Z515,Z515⟩,⟨Z1389,Z5006,Z1389,Z1389⟩,⟨(R (R Z2345 u110 110) u125 125),Z5626,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3470,Z6916,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z710 7),Z4524,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5127 u84 84) u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2585,(R Z5800 u107 107),Z2585,Z2585⟩,⟨Z3741,(R Z7238 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4051 u84 84),(R Z7738 u28 28),(R u1 Z40 1)⟩,⟨Z969,(R (R Z4768 u76 76) u90 90),Z969,Z969⟩,⟨Z1925,(R Z5320 u90 90),Z1925,Z1925⟩,⟨(R u56 (R u52 Z2879 52) 56),(R (R Z6737 u4 4) u68 68),(R u56 (R u52 Z2879 52) 56),(R u56 (R u52 Z2879 52) 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4228,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R Z4904 u84 84),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5479 u107 107),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R (R Z6819 u4 4) u28 28) u68 68),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z609,Z4399,Z609,Z609⟩,⟨(R Z1471 u30 30),(R (R Z5057 u84 84) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2418,(R Z5658 u100 100),Z2418,Z2418⟩,⟨Z3566,(R Z6972 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z751 71),(R Z4598 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1652,(R (R Z5159 u84 84) u107 107),Z1652,Z1652⟩,⟨Z2656,(R Z5842 u127 127),Z2656,Z2656⟩,⟨Z3835,Z7309,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4088 u107 107),Z7837,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,(R Z4800 u76 76),Z1070,Z1070⟩,⟨Z1963,(R (R Z5356 u90 90) u100 100),Z1963,Z1963⟩,⟨(R u57 Z2947 57),(R (R Z6757 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4267 u90 90) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),Z4931,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,Z5519,Z2204,Z2204⟩,⟨Z3339,(R (R (R Z6845 u4 4) u28 28) u68 68),Z3339,Z3339⟩⟩,⟨⟨Z650,Z4440,Z650,Z650⟩,⟨(R u126 Z1536 126),(R (R Z5080 u84 84) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2475 u64 64),(R Z5691 u100 100),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3611,Z7019,Z3611,Z3611⟩⟩,⟨⟨Z800,Z4643,Z800,Z800⟩,⟨(R u65 Z1703 65),(R Z5185 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 (R u52 Z2673 52) 56),Z6079,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,⟨Z3878,Z7408,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4128 u84 84) u90 90),Z270,Z270⟩,⟨Z1105,(R (R Z4838 u76 76) u100 100),Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R Z5395 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3029 57),(R (R Z6780 u4 4) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z436,(R (R Z4311 u90 90) u127 127),Z436,Z436⟩,⟨(R Z1363 u28 28),(R Z4982 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u106 Z2280 106),(R Z5571 u127 127),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3427,(R (R Z6869 u4 4) u68 68),Z3427,Z3427⟩⟩,⟨⟨Z680,(R Z4486 u100 100),Z680,Z680⟩,⟨Z1581,(R Z5102 u84 84),Z1581,Z1581⟩,⟨(R Z2502 u110 110),Z5732,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3671,Z7091,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z847 65),(R Z4690 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,(R Z5235 u100 100),Z1788,Z1788⟩,⟨(R u117 Z2755 117),Z6281,(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨(R (R Z3979 u76 76) u84 84),Z7482,(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4023 u76 76),(R Z7646 u28 28),(R u65 Z23 65)⟩,⟨Z917,(R (R Z4750 u76 76) u127 127),Z917,Z917⟩,⟨(R Z1894 u53 53),Z5286,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 Z2815 126),(R (R Z6719 u4 4) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4191 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R Z4881 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,(R Z5446 u100 100),Z2058,Z2058⟩,⟨(R (R Z3123 u116 116) u122 122),(R (R Z6806 u4 4) u68 68),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4366 u127 127),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1393,(R Z5022 u107 107),Z1393,Z1393⟩,⟨(R u62 Z2358 62),Z5633,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3501,Z6923,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),Z4532,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,(R (R Z5132 u84 84) u100 100),Z1637,Z1637⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z5810 u107 107) u127 127),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3759,Z7261,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4060 u90 90),(R Z7753 u28 28),(R u1 Z44 1)⟩,⟨(R u52 Z983 52),(R Z4777 u76 76),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1937,(R (R Z5328 u90 90) u100 100),Z1937,Z1937⟩,⟨(R u56 (R u52 Z2885 52) 56),(R (R Z6742 u4 4) u68 68),(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨(R u7 Z336 7),Z4247,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 Z1200 56),(R (R Z4909 u84 84) u100 100),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u106 Z2166 106),Z5486,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3234 u64 64),(R (R Z6825 u4 4) u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z626,Z4404,Z626,Z626⟩,⟨Z1479,(R (R Z5064 u84 84) u107 107),Z1479,Z1479⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z5673 u100 100) u107 107),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3572,Z6978,Z3572,Z3572⟩⟩,⟨⟨Z771,(R Z4604 u107 107),Z771,Z771⟩,⟨Z1657,(R Z5165 u84 84),Z1657,Z1657⟩,⟨(R Z2660 u116 116),Z5855,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3859,Z7334,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4096,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R (R Z4812 u76 76) u127 127),Z1082,Z1082⟩,⟨(R Z1972 u110 110),(R (R (R Z5362 u90 90) u100 100) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2957 121),(R (R Z6761 u4 4) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4280 u90 90) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1274 121),(R Z4941 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2212,(R Z5527 u100 100),Z2212,Z2212⟩,⟨Z3380,(R (R Z6852 u4 4) u68 68),Z3380,Z3380⟩⟩,⟨⟨Z654,Z4451,Z654,Z654⟩,⟨Z1553,(R (R Z5086 u84 84) u90 90),Z1553,Z1553⟩,⟨(R Z2480 u64 64),(R Z5700 u100 100),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3616,Z7037,Z3616,Z3616⟩⟩,⟨⟨(R Z807 u76 76),(R Z4648 u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1724,(R Z5194 u90 90),Z1724,Z1724⟩,⟨(R u56 (R u52 Z2677 52) 56),Z6089,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,⟨Z3882,Z7440,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z288,(R Z4139 u84 84),Z288,Z288⟩,⟨Z1115,(R (R Z4843 u76 76) u100 100),Z1115,Z1115⟩,⟨(R u71 Z2012 71),(R (R Z5402 u90 90) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),(R (R Z6785 u4 4) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z452,Z4316,Z452,Z452⟩,⟨Z1369,Z4986,Z1369,Z1369⟩,⟨Z2313,(R Z5587 u100 100),Z2313,Z2313⟩,⟨Z3437,(R (R Z6878 u4 4) u68 68),Z3437,Z3437⟩⟩,⟨⟨Z686,(R Z4492 u100 100),Z686,Z686⟩,⟨Z1590,(R Z5108 u84 84),Z1590,Z1590⟩,⟨Z2507,Z5738,Z2507,Z2507⟩,⟨Z3679,Z7158,Z3679,Z3679⟩⟩,⟨⟨(R u65 Z854 65),Z4703,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5242,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u117 Z2764 117),Z6331,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨(R (R Z3988 u76 76) u90 90),Z7503,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4031 u76 76),(R Z7692 u28 28),(R u65 Z27 65)⟩,⟨Z943,(R (R (R Z4756 u76 76) u84 84) u100 100),Z943,Z943⟩,⟨Z1902,Z5293,Z1902,Z1902⟩,⟨(R u56 Z2830 56),(R (R Z6724 u4 4) u68 68),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z322 71),Z4199,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z4887 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5452 u100 100),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u62 Z3181 62),(R (R Z6810 u4 4) u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z550,(R Z4375 u100 100),Z550,Z550⟩,⟨(R (R Z1443 u76 76) u90 90),Z5034,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2401,(R Z5642 u127 127),Z2401,Z2401⟩,⟨Z3528,Z6934,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z736 71),Z4548,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1641,(R Z5140 u84 84),Z1641,Z1641⟩,⟨Z2613,Z5821,Z2613,Z2613⟩,⟨Z3764,Z7284,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4067,(R Z7762 u28 28),(R u65 Z69 65)⟩,⟨Z1051,(R (R Z4788 u76 76) u90 90),Z1051,Z1051⟩,⟨Z1948,(R (R Z5340 u90 90) u100 100),Z1948,Z1948⟩,⟨(R (R u56 Z2902 56) u64 64),(R (R Z6748 u4 4) u68 68),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4254 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,(R Z4916 u84 84),Z1222,Z1222⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z5494,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u126 Z3306 126),(R (R Z6835 u4 4) u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z632,(R Z4419 u127 127),Z632,Z632⟩,⟨Z1490,(R Z5068 u84 84),Z1490,Z1490⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R (R Z5679 u100 100) u107 107) u127 127),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3589,(R Z6993 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z780,(R (R Z4619 u107 107) u127 127),Z780,Z780⟩,⟨(R u1 Z1678 1),(R (R Z5171 u84 84) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2664 u116 116),(R (R Z6017 u4 4) u68 68),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3864,Z7348,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4113,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1089,(R (R Z4826 u76 76) u100 100),Z1089,Z1089⟩,⟨Z1977,(R (R Z5382 u90 90) u107 107),Z1977,Z1977⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z6769 u4 4) u28 28) u68 68),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4291 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z4950 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2249,Z5536,Z2249,Z2249⟩,⟨Z3386,(R (R Z6858 u4 4) u68 68),Z3386,Z3386⟩⟩,⟨⟨Z667,(R Z4466 u127 127),Z667,Z667⟩,⟨Z1560,(R (R Z5090 u84 84) u100 100),Z1560,Z1560⟩,⟨Z2488,(R Z5718 u107 107),Z2488,Z2488⟩,⟨Z3620,Z7044,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z814 1),(R Z4670 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1755 106),(R Z5201 u90 90),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u52 Z2681 52),Z6209,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨(R Z3895 u76 76),Z7456,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨Z292,(R (R Z4154 u84 84) u107 107),Z292,Z292⟩,⟨Z1121,(R Z4851 u76 76),Z1121,Z1121⟩,⟨(R u71 Z2019 71),(R (R Z5417 u90 90) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),(R (R Z6789 u4 4) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u106 Z484 106),Z4328,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1374,(R (R Z4993 u100 100) u107 107),Z1374,Z1374⟩,⟨Z2320,(R Z5592 u100 100),Z2320,Z2320⟩,⟨Z3447,Z6893,Z3447,Z3447⟩⟩,⟨⟨Z695,(R Z4507 u100 100),Z695,Z695⟩,⟨(R Z1602 u127 127),(R (R Z5115 u84 84) u100 100),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2541 121),(R Z5752 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3719,Z7198,Z3719,Z3719⟩⟩,⟨⟨Z873,(R Z4708 u127 127),Z873,Z873⟩,⟨Z1819,(R (R Z5249 u100 100) u107 107),Z1819,Z1819⟩,⟨(R (R u117 Z2770 117) u125 125),Z6633,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨(R Z3995 u76 76),Z7519,(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4007 u76 76),(R Z7594 u28 28),(R u1 Z12 1)⟩,⟨Z897,(R (R Z4735 u76 76) u90 90),Z897,Z897⟩,⟨(R u52 Z1826 52),(R (R Z5257 u100 100) u127 127),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6685,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z297,(R Z4171 u84 84),Z297,Z297⟩,⟨Z1127,(R (R Z4869 u76 76) u107 107),Z1127,Z1127⟩,⟨(R u56 Z2036 56),Z5429,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3104,(R (R (R Z6796 u4 4) u28 28) u68 68),Z3104,Z3104⟩⟩,⟨⟨Z503,Z4340,Z503,Z503⟩,⟨Z1381,(R (R Z5001 u100 100) u127 127),Z1381,Z1381⟩,⟨Z2339,Z5606,Z2339,Z2339⟩,⟨Z3456,Z6912,Z3456,Z3456⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4512 u100 100) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5122 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5795 u107 107) u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3737,Z7224,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4047 u76 76) u127 127),Z7727,(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R (R Z4763 u76 76) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1914 117),(R Z5312 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2863 117),(R (R Z6733 u4 4) u68 68),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z328 71),Z4223,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z4896 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z5462,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3201 126),(R (R Z6815 u4 4) u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R Z4388 u107 107),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨Z1461,Z5042,Z1461,Z1461⟩,⟨Z2409,(R Z5655 u100 100),Z2409,Z2409⟩,⟨Z3546,Z6964,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z746 71),(R Z4594 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1649,(R (R Z5147 u84 84) u127 127),Z1649,Z1649⟩,⟨Z2632,Z5830,Z2632,Z2632⟩,⟨Z3830,Z7302,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4079,Z7791,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1062 117),(R (R Z4797 u76 76) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1954,(R (R Z5352 u90 90) u100 100),Z1954,Z1954⟩,⟨(R u57 Z2941 57),(R (R (R Z6754 u4 4) u28 28) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4263 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4925 u100 100),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2196,Z5513,Z2196,Z2196⟩,⟨Z3333,(R (R (R Z6842 u4 4) u28 28) u68 68),Z3333,Z3333⟩⟩,⟨⟨Z646,(R Z4434 u107 107),Z646,Z646⟩,⟨(R Z1499 u125 125),(R (R (R Z5076 u84 84) u90 90) u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2461,(R (R Z5686 u100 100) u127 127),Z2461,Z2461⟩,⟨Z3596,Z7006,Z3596,Z3596⟩⟩,⟨⟨Z794,Z4628,Z794,Z794⟩,⟨(R u65 Z1698 65),(R Z5178 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2670 52),(R Z6063 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3875,Z7383,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z267,(R Z4123 u84 84),Z267,Z267⟩,⟨(R Z1100 u30 30),(R Z4833 u76 76),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1992 7),(R Z5390 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),(R (R Z6774 u4 4) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4307 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z4971,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2260,Z5564,Z2260,Z2260⟩,⟨Z3415,(R (R Z6865 u4 4) u68 68),Z3415,Z3415⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4479 u100 100) u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1578,(R Z5097 u84 84),Z1578,Z1578⟩,⟨Z2499,Z5726,Z2499,Z2499⟩,⟨Z3663,Z7071,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z840 65),Z4676,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z5216,Z1765,Z1765⟩,⟨(R u52 Z2686 52),Z6269,(R u52 Z2686 52),(R u52 Z2686 52)⟩,⟨(R Z3975 u76 76),Z7474,(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4019 u76 76),Z7615,(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4745 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u52 Z1835 52),(R Z5278 u107 107),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z6716 u4 4) u68 68),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4186 u84 84) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),(R Z4876 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2047 56),Z5441,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z6801 u4 4) u68 68),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z519,Z4351,Z519,Z519⟩,⟨Z1390,Z5007,Z1390,Z1390⟩,⟨(R (R Z2346 u110 110) u125 125),Z5627,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3471,Z6918,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),Z4527,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1633,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1633,Z1633⟩,⟨Z2596,(R (R Z5801 u107 107) u127 127),Z2596,Z2596⟩,⟨Z3756,Z7244,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4055,(R Z7740 u28 28),(R u1 Z41 1)⟩,⟨Z971,(R Z4771 u76 76),Z971,Z971⟩,⟨Z1928,(R Z5321 u90 90),Z1928,Z1928⟩,⟨(R u56 Z2881 56),(R (R (R Z6738 u4 4) u28 28) u68 68),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4232,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1193,(R (R Z4905 u84 84) u90 90),Z1193,Z1193⟩,⟨(R u121 Z2126 121),Z5481,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,(R (R Z6820 u4 4) u68 68),Z3231,Z3231⟩⟩,⟨⟨Z620,Z4400,Z620,Z620⟩,⟨(R Z1472 u30 30),(R Z5058 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2423,(R Z5661 u100 100),Z2423,Z2423⟩,⟨Z3568,Z6973,Z3568,Z3568⟩⟩,⟨⟨Z758,(R Z4600 u107 107),Z758,Z758⟩,⟨Z1653,(R (R Z5160 u84 84) u107 107),Z1653,Z1653⟩,⟨Z2657,Z5845,Z2657,Z2657⟩,⟨Z3840,(R Z7310 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4091,Z7843,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R (R Z4801 u76 76) u100 100),Z1076,Z1076⟩,⟨Z1966,(R (R Z5357 u90 90) u100 100),Z1966,Z1966⟩,⟨(R u57 Z2948 57),(R (R Z6758 u4 4) u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z387,(R Z4271 u90 90),Z387,Z387⟩,⟨(R u57 Z1242 57),Z4935,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R (R Z5523 u100 100) u107 107),Z2207,Z2207⟩,⟨Z3341,(R (R (R Z6847 u4 4) u28 28) u68 68),Z3341,Z3341⟩⟩,⟨⟨Z651,Z4443,Z651,Z651⟩,⟨(R u126 Z1541 126),(R (R Z5081 u84 84) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2477 u64 64),(R (R Z5692 u100 100) u127 127),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3613,Z7021,Z3613,Z3613⟩⟩,⟨⟨Z804,Z4644,Z804,Z804⟩,⟨(R u65 Z1704 65),(R (R Z5186 u84 84) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2674 52),Z6081,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3879,Z7420,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z284,(R Z4130 u84 84),Z284,Z284⟩,⟨Z1108,(R (R (R Z4840 u76 76) u100 100) u107 107),Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R (R Z5396 u90 90) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3030 57),(R (R Z6782 u4 4) u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z440,(R (R Z4312 u90 90) u127 127),Z440,Z440⟩,⟨(R Z1364 u28 28),Z4983,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z5579,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3430,(R (R Z6870 u4 4) u68 68),Z3430,Z3430⟩⟩,⟨⟨Z681,(R Z4488 u100 100),Z681,Z681⟩,⟨Z1582,(R (R Z5103 u84 84) u100 100),Z1582,Z1582⟩,⟨(R Z2503 u110 110),Z5733,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3672,Z7146,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z849 65),(R Z4691 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,Z5239,Z1790,Z1790⟩,⟨(R u117 Z2757 117),(R Z6311 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨(R Z3983 u76 76),Z7483,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4026 u76 76),(R Z7647 u28 28),(R u65 Z24 65)⟩,⟨Z926,(R (R Z4751 u76 76) u84 84),Z926,Z926⟩,⟨(R Z1897 u53 53),Z5287,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 Z2816 126),(R (R Z6720 u4 4) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4192 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R (R Z4882 u76 76) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,(R Z5447 u100 100),Z2071,Z2071⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6807 u4 4) u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4367 u127 127),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1427,(R Z5027 u107 107),Z1427,Z1427⟩,⟨(R u62 Z2362 62),Z5636,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3505,Z6926,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z723 7),Z4535,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,(R (R Z5133 u84 84) u100 100),Z1638,Z1638⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z5816 u107 107) u127 127),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3760,Z7273,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4062,(R Z7754 u28 28),(R u65 Z66 65)⟩,⟨Z1023,(R Z4778 u76 76),Z1023,Z1023⟩,⟨Z1939,(R Z5332 u90 90),Z1939,Z1939⟩,⟨(R u56 Z2888 56),(R (R Z6743 u4 4) u68 68),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4248,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1202 56),(R Z4913 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u106 Z2171 106),Z5489,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3235 u64 64),(R (R (R Z6829 u4 4) u28 28) u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z628,Z4415,Z628,Z628⟩,⟨Z1481,(R Z5065 u84 84),Z1481,Z1481⟩,⟨(R Z2449 u107 107),(R (R Z5674 u100 100) u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3574,Z6979,Z3574,Z3574⟩⟩,⟨⟨Z773,(R Z4614 u107 107),Z773,Z773⟩,⟨Z1658,(R Z5166 u84 84),Z1658,Z1658⟩,⟨(R Z2661 u116 116),(R Z5856 u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3860,Z7337,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4099,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1083,(R Z4813 u76 76),Z1083,Z1083⟩,⟨(R Z1974 u110 110),(R Z5366 u90 90),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2961 121),(R (R Z6764 u4 4) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4283 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z4944 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R Z5530 u100 100),Z2242,Z2242⟩,⟨Z3382,(R (R Z6853 u4 4) u68 68),Z3382,Z3382⟩⟩,⟨⟨Z657,Z4452,Z657,Z657⟩,⟨Z1554,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1554,Z1554⟩,⟨Z2485,(R (R Z5701 u100 100) u127 127),Z2485,Z2485⟩,⟨Z3617,Z7038,Z3617,Z3617⟩⟩,⟨⟨Z808,Z4651,Z808,Z808⟩,⟨(R u106 Z1743 106),(R Z5195 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6099,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,⟨Z3883,Z7443,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z289,(R Z4140 u84 84),Z289,Z289⟩,⟨Z1116,(R (R Z4844 u76 76) u100 100),Z1116,Z1116⟩,⟨(R u71 Z2013 71),(R Z5406 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3034 57),(R (R Z6786 u4 4) u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z454,(R Z4322 u100 100),Z454,Z454⟩,⟨Z1370,Z4989,Z1370,Z1370⟩,⟨Z2316,(R (R Z5589 u100 100) u107 107),Z2316,Z2316⟩,⟨Z3441,(R (R Z6880 u4 4) u68 68),Z3441,Z3441⟩⟩,⟨⟨Z689,(R Z4494 u100 100),Z689,Z689⟩,⟨Z1591,(R Z5109 u84 84),Z1591,Z1591⟩,⟨(R u57 Z2509 57),Z5741,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3689,Z7176,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z856 65),Z4704,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5245,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6387,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨(R Z3990 u76 76),(R Z7512 u28 28),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4032 u76 76),(R Z7694 u28 28),(R u65 Z28 65)⟩,⟨Z954,(R (R Z4757 u76 76) u84 84),Z954,Z954⟩,⟨(R u117 Z1903 117),Z5296,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u56 Z2833 56),(R (R Z6725 u4 4) u68 68),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4203,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R (R Z4888 u76 76) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2080 u120 120),(R (R Z5453 u100 100) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 Z3182 62),(R (R Z6811 u4 4) u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z553,(R Z4376 u100 100),Z553,Z553⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5036,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2402,Z5645,Z2402,Z2402⟩,⟨Z3530,(R Z6936 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z739 71),(R Z4551 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1642,(R Z5141 u84 84),Z1642,Z1642⟩,⟨(R u52 Z2617 52),(R Z5822 u127 127),(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3778,Z7287,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4068,(R Z7763 u28 28),(R u65 Z70 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1949,(R Z5344 u90 90),Z1949,Z1949⟩,⟨(R u57 Z2936 57),(R (R Z6749 u4 4) u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4255 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),(R Z4919 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R u106 Z2186 106) u122 122),Z5501,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6836 u4 4) u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z635,(R Z4420 u127 127),Z635,Z635⟩,⟨(R Z1495 u125 125),(R Z5071 u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5680 u100 100),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3591,(R Z6995 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z783,(R (R Z4620 u107 107) u127 127),Z783,Z783⟩,⟨(R u65 Z1689 65),(R Z5172 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z6035,Z2665,Z2665⟩,⟨Z3866,(R Z7359 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4115,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1092,(R (R Z4829 u76 76) u107 107),Z1092,Z1092⟩,⟨(R u7 Z1984 7),(R (R Z5383 u90 90) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6770 u4 4) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4292 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u90 90),(R Z4954 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2250,Z5540,Z2250,Z2250⟩,⟨Z3388,(R (R Z6859 u4 4) u68 68),Z3388,Z3388⟩⟩,⟨⟨Z670,(R Z4467 u127 127),Z670,Z670⟩,⟨Z1566,(R Z5091 u84 84),Z1566,Z1566⟩,⟨Z2489,(R Z5719 u107 107),Z2489,Z2489⟩,⟨Z3644,Z7048,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z817 1),(R Z4671 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1756 106),(R Z5206 u90 90),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u52 Z2682 52),Z6213,(R u52 Z2682 52),(R u52 Z2682 52)⟩,⟨Z3899,Z7457,Z3899,Z3899⟩⟩⟩,⟨⟨⟨Z293,(R Z4159 u84 84),Z293,Z293⟩,⟨Z1123,(R Z4852 u76 76),Z1123,Z1123⟩,⟨(R u71 Z2021 71),(R Z5419 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z6790 u4 4) u68 68),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4334 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1375,(R Z4995 u100 100),Z1375,Z1375⟩,⟨Z2321,(R Z5593 u100 100),Z2321,Z2321⟩,⟨Z3451,Z6895,Z3451,Z3451⟩⟩,⟨⟨(R Z700 u110 110),(R Z4508 u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1603 u127 127),(R (R Z5118 u84 84) u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2542 121),(R Z5789 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3722,Z7203,Z3722,Z3722⟩⟩,⟨⟨Z875,(R Z4731 u127 127),Z875,Z875⟩,⟨Z1820,(R Z5250 u100 100),Z1820,Z1820⟩,⟨(R (R u117 Z2771 117) u125 125),Z6635,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨(R Z3996 u76 76),(R Z7578 u28 28),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4014 u76 76) u107 107),(R Z7596 u28 28),(R u1 Z15 1)⟩,⟨Z909,(R (R Z4739 u76 76) u100 100),Z909,Z909⟩,⟨Z1829,Z5260,Z1829,Z1829⟩,⟨(R u62 Z2789 62),(R (R Z6713 u4 4) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z298,(R Z4172 u84 84),Z298,Z298⟩,⟨Z1128,(R (R Z4870 u76 76) u107 107),Z1128,Z1128⟩,⟨Z2041,(R Z5431 u100 100),Z2041,Z2041⟩,⟨Z3107,(R (R Z6797 u4 4) u68 68),Z3107,Z3107⟩⟩,⟨⟨Z512,Z4343,Z512,Z512⟩,⟨Z1386,Z5004,Z1386,Z1386⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5617 u107 107),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3458,Z6913,Z3458,Z3458⟩⟩,⟨⟨Z705,(R Z4519 u107 107),Z705,Z705⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5125 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5796 u107 107),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3738,Z7233,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4048 u76 76) u127 127),(R Z7734 u28 28),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R (R Z4766 u76 76) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1919,(R (R Z5315 u90 90) u100 100),Z1919,Z1919⟩,⟨(R u117 Z2864 117),(R (R Z6734 u4 4) u68 68),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z329 71),Z4224,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R (R Z4897 u76 76) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5473 u107 107),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u126 Z3203 126),(R (R Z6817 u4 4) u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),Z4391,(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R Z1469 u30 30),Z5049,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2413,(R Z5656 u100 100),Z2413,Z2413⟩,⟨Z3563,Z6968,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z748 71),(R Z4595 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1650,(R (R Z5157 u84 84) u107 107),Z1650,Z1650⟩,⟨Z2652,(R Z5831 u127 127),Z2652,Z2652⟩,⟨Z3832,Z7304,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4086 u107 107),Z7827,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1064 117),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1957,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1957,Z1957⟩,⟨(R u57 Z2944 57),(R (R Z6755 u4 4) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4264 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z4929,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2198,Z5514,Z2198,Z2198⟩,⟨Z3335,(R (R (R Z6843 u4 4) u28 28) u68 68),Z3335,Z3335⟩⟩,⟨⟨Z647,(R Z4435 u107 107),Z647,Z647⟩,⟨(R u126 Z1530 126),(R (R Z5077 u84 84) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2463,(R Z5687 u100 100),Z2463,Z2463⟩,⟨Z3609,Z7013,Z3609,Z3609⟩⟩,⟨⟨Z798,Z4630,Z798,Z798⟩,⟨(R u65 Z1700 65),(R Z5181 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6067,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,⟨Z3876,Z7391,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z268,(R Z4124 u84 84),Z268,Z268⟩,⟨(R Z1101 u30 30),(R Z4836 u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1993 7),(R Z5391 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),(R (R Z6775 u4 4) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4308 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,Z4977,Z1341,Z1341⟩,⟨Z2261,(R Z5565 u127 127),Z2261,Z2261⟩,⟨Z3424,(R (R Z6866 u4 4) u68 68),Z3424,Z3424⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4480 u100 100) u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1579,(R Z5100 u84 84),Z1579,Z1579⟩,⟨Z2500,Z5727,Z2500,Z2500⟩,⟨Z3666,(R Z7072 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z843 65),Z4687,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,Z5220,Z1770,Z1770⟩,⟨(R u117 Z2746 117),Z6271,(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨(R Z3976 u76 76),Z7479,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4020 u76 76),Z7627,(R u65 Z21 65)⟩,⟨(R Z915 u90 90),(R Z4746 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,(R Z5283 u107 107),Z1871,Z1871⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z6717 u4 4) u68 68),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4187 u84 84) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),(R Z4877 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2048,(R Z5443 u100 100),Z2048,Z2048⟩,⟨(R Z3120 u122 122),(R (R Z6802 u4 4) u68 68),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z540 u76 76),Z4352,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1391,Z5010,Z1391,Z1391⟩,⟨(R u62 Z2351 62),Z5630,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3472,Z6920,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),Z4528,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1634,(R (R Z5130 u84 84) u100 100),Z1634,Z1634⟩,⟨Z2605,(R (R Z5806 u107 107) u127 127),Z2605,Z2605⟩,⟨Z3757,(R Z7248 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4056,(R Z7742 u28 28),(R u1 Z42 1)⟩,⟨(R u52 Z974 52),(R (R Z4772 u76 76) u100 100),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1931,(R Z5322 u90 90),Z1931,Z1931⟩,⟨(R u56 Z2882 56),(R (R Z6740 u4 4) u68 68),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z333 71),Z4235,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1195 56),(R Z4906 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 Z2128 121),Z5482,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3232 u64 64),(R (R Z6822 u4 4) u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z621,Z4402,Z621,Z621⟩,⟨Z1475,(R Z5060 u84 84),Z1475,Z1475⟩,⟨Z2429,(R (R Z5662 u100 100) u127 127),Z2429,Z2429⟩,⟨Z3569,Z6975,Z3569,Z3569⟩⟩,⟨⟨Z762,(R Z4602 u107 107),Z762,Z762⟩,⟨Z1655,(R (R Z5163 u84 84) u107 107),Z1655,Z1655⟩,⟨Z2658,(R Z5846 u127 127),Z2658,Z2658⟩,⟨Z3854,(R Z7322 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z194,Z4092,Z194,Z194⟩,⟨Z1077,(R Z4805 u76 76),Z1077,Z1077⟩,⟨Z1969,(R (R Z5358 u90 90) u100 100),Z1969,Z1969⟩,⟨(R u121 Z2955 121),(R (R Z6759 u4 4) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4278 u90 90) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),(R Z4939 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2209,(R Z5525 u100 100),Z2209,Z2209⟩,⟨Z3372,(R (R Z6849 u4 4) u68 68),Z3372,Z3372⟩⟩,⟨⟨Z652,Z4447,Z652,Z652⟩,⟨(R u126 Z1542 126),(R (R Z5082 u84 84) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2478 u64 64),(R Z5696 u100 100),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3614,Z7031,Z3614,Z3614⟩⟩,⟨⟨(R Z805 u76 76),(R Z4646 u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1706,(R (R Z5192 u84 84) u127 127),Z1706,Z1706⟩,⟨(R u52 Z2675 52),Z6083,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3880,(R Z7424 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z285,(R Z4135 u84 84),Z285,Z285⟩,⟨Z1110,(R (R Z4841 u76 76) u100 100),Z1110,Z1110⟩,⟨(R u71 Z2007 71),(R Z5397 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3031 57),(R (R (R Z6783 u4 4) u28 28) u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z443,Z4314,Z443,Z443⟩,⟨(R Z1365 u28 28),Z4984,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,(R Z5580 u127 127),Z2295,Z2295⟩,⟨Z3433,(R (R Z6874 u4 4) u68 68),Z3433,Z3433⟩⟩,⟨⟨Z683,(R Z4490 u100 100),Z683,Z683⟩,⟨Z1584,(R (R Z5106 u84 84) u107 107),Z1584,Z1584⟩,⟨(R Z2504 u110 110),Z5736,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3675,Z7147,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z851 65),(R Z4692 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,Z5240,Z1791,Z1791⟩,⟨(R u117 Z2758 117),Z6325,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨(R Z3984 u76 76),Z7489,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4028 u76 76),(R Z7649 u28 28),(R u65 Z25 65)⟩,⟨Z938,(R (R (R Z4752 u76 76) u84 84) u90 90),Z938,Z938⟩,⟨Z1899,Z5290,Z1899,Z1899⟩,⟨(R u126 Z2818 126),(R (R (R Z6721 u4 4) u28 28) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4195,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z4883 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5448 u100 100),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R (R Z6808 u4 4) u28 28) u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z545 u107 107),Z4371,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5028 u107 107) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2364 62),(R Z5637 u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3519,Z6929,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),Z4536,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1639,(R (R Z5136 u84 84) u100 100),Z1639,Z1639⟩,⟨(R Z2611 u122 122),Z5817,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3762,Z7274,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4063,(R Z7759 u28 28),(R u65 Z67 65)⟩,⟨Z1044,(R Z4782 u76 76),Z1044,Z1044⟩,⟨Z1945,(R Z5334 u90 90),Z1945,Z1945⟩,⟨(R u56 (R u52 Z2890 52) 56),(R (R Z6744 u4 4) u68 68),(R u56 (R u52 Z2890 52) 56),(R u56 (R u52 Z2890 52) 56)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4250 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1203,(R Z4914 u84 84),Z1203,Z1203⟩,⟨(R u106 Z2177 106),Z5492,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u126 Z3302 126),(R (R Z6830 u4 4) u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z629,Z4416,Z629,Z629⟩,⟨Z1485,(R Z5066 u84 84),Z1485,Z1485⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z5675 u100 100) u107 107),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3575,Z6981,Z3575,Z3575⟩⟩,⟨⟨Z774,(R Z4615 u107 107),Z774,Z774⟩,⟨(R u1 Z1663 1),(R Z5167 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2662 u116 116),(R Z5862 u127 127),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3861,Z7338,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4100,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1086,(R (R Z4814 u76 76) u100 100),Z1086,Z1086⟩,⟨(R Z1975 u110 110),(R Z5367 u90 90),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2962 121),(R (R Z6765 u4 4) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4284 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1277 121),(R Z4945 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2247,(R (R Z5531 u100 100) u127 127),Z2247,Z2247⟩,⟨Z3384,(R (R Z6856 u4 4) u68 68),Z3384,Z3384⟩⟩,⟨⟨Z663,Z4462,Z663,Z663⟩,⟨Z1557,(R Z5088 u84 84),Z1557,Z1557⟩,⟨Z2486,(R (R Z5707 u100 100) u127 127),Z2486,Z2486⟩,⟨Z3618,Z7039,Z3618,Z3618⟩⟩,⟨⟨(R Z809 u76 76),Z4655,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1744,(R (R Z5196 u90 90) u100 100),Z1744,Z1744⟩,⟨(R u56 (R u52 Z2679 52) 56),Z6145,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,⟨Z3885,(R Z7448 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z290,(R (R Z4142 u84 84) u100 100),Z290,Z290⟩,⟨Z1118,(R (R Z4847 u76 76) u100 100),Z1118,Z1118⟩,⟨(R u71 Z2016 71),(R (R Z5407 u90 90) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),(R (R Z6787 u4 4) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4324 u100 100),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1372,(R Z4990 u127 127),Z1372,Z1372⟩,⟨Z2318,(R Z5590 u100 100),Z2318,Z2318⟩,⟨Z3443,Z6884,Z3443,Z3443⟩⟩,⟨⟨Z690,(R Z4495 u100 100),Z690,Z690⟩,⟨Z1600,(R Z5113 u84 84),Z1600,Z1600⟩,⟨(R u121 Z2535 121),(R Z5742 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3716,(R Z7178 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z859,(R Z4706 u127 127),Z859,Z859⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5246 u127 127),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6471,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨(R Z3992 u76 76),Z7515,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4042 u76 76),(R Z7696 u28 28),(R u65 Z29 65)⟩,⟨Z958,(R (R (R Z4759 u76 76) u84 84) u107 107),Z958,Z958⟩,⟨(R u117 Z1905 117),Z5301,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u56 Z2834 56),(R (R Z6727 u4 4) u68 68),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4211,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z4889 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2081 u100 100) u120 120),Z5456,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u62 Z3189 62),(R (R Z6812 u4 4) u68 68),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z559,Z4379,Z559,Z559⟩,⟨(R (R Z1445 u76 76) u84 84),Z5037,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2404,(R Z5646 u127 127),Z2404,Z2404⟩,⟨Z3531,(R Z6949 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z740 71),(R Z4590 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1643,(R Z5142 u84 84),Z1643,Z1643⟩,⟨(R u52 Z2619 52),Z5823,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3823,Z7293,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4071,Z7781,(R u65 Z71 65)⟩,⟨Z1054,(R (R Z4792 u76 76) u90 90),Z1054,Z1054⟩,⟨Z1950,(R Z5346 u90 90),Z1950,Z1950⟩,⟨(R u57 Z2937 57),(R (R Z6750 u4 4) u68 68),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z360 u4 4),(R Z4256 u90 90),(R Z360 u4 4),(R Z360 u4 4)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4920 u84 84) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5502 u127 127),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3319,(R (R (R Z6839 u4 4) u28 28) u68 68),Z3319,Z3319⟩⟩,⟨⟨Z638,(R Z4422 u100 100),Z638,Z638⟩,⟨(R Z1496 u125 125),(R (R Z5072 u84 84) u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2454,(R Z5681 u100 100),Z2454,Z2454⟩,⟨Z3593,(R Z6996 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z784,Z4623,Z784,Z784⟩,⟨(R u65 Z1692 65),(R Z5173 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6037,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,⟨Z3868,Z7365,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4116,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1095,(R Z4830 u76 76),Z1095,Z1095⟩,⟨(R u7 Z1986 7),(R (R Z5384 u90 90) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6771 u4 4) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4294 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z4958,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2251,(R Z5557 u107 107),Z2251,Z2251⟩,⟨Z3390,(R (R Z6860 u4 4) u68 68),Z3390,Z3390⟩⟩,⟨⟨(R Z673 u30 30),(R Z4471 u100 100),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1569,(R Z5094 u84 84),Z1569,Z1569⟩,⟨Z2490,(R Z5723 u107 107),Z2490,Z2490⟩,⟨Z3645,Z7049,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z823 1),(R Z4672 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,(R (R Z5207 u90 90) u127 127),Z1757,Z1757⟩,⟨(R u56 (R u52 Z2683 52) 56),Z6215,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,⟨Z3919,Z7458,Z3919,Z3919⟩⟩⟩,⟨⟨⟨Z294,(R Z4163 u84 84),Z294,Z294⟩,⟨Z1124,(R Z4853 u76 76),Z1124,Z1124⟩,⟨(R u71 Z2022 71),Z5423,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3071,(R (R Z6793 u4 4) u68 68),Z3071,Z3071⟩⟩,⟨⟨Z493,(R Z4336 u107 107),Z493,Z493⟩,⟨Z1376,(R Z4996 u100 100),Z1376,Z1376⟩,⟨Z2332,(R Z5596 u100 100),Z2332,Z2332⟩,⟨Z3452,Z6896,Z3452,Z3452⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4509 u100 100) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1604 u127 127),(R Z5119 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5790 u107 107),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3724,Z7204,Z3724,Z3724⟩⟩,⟨⟨Z877,(R Z4732 u127 127),Z877,Z877⟩,⟨(R u52 Z1821 52),(R Z5252 u100 100),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2772,Z6653,Z2772,Z2772⟩,⟨(R Z3999 u76 76),(R Z7588 u28 28),(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4015 u76 76) u107 107),Z7598,(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4742 u76 76) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u52 Z1830 52),Z5266,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u62 Z2790 62),(R (R Z6714 u4 4) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4183 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),(R (R Z4874 u76 76) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2042 56),Z5436,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3116,(R (R Z6798 u4 4) u68 68),Z3116,Z3116⟩⟩,⟨⟨Z514,Z4344,Z514,Z514⟩,⟨Z1388,Z5005,Z1388,Z1388⟩,⟨(R (R Z2344 u110 110) u125 125),Z5625,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3469,Z6914,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z707 7),Z4523,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5126 u84 84) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2560,(R Z5797 u107 107),Z2560,Z2560⟩,⟨Z3739,Z7235,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4049 u84 84),(R Z7736 u28 28),(R u65 Z34 65)⟩,⟨(R Z968 u84 84),(R (R (R Z4767 u76 76) u84 84) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1924,(R Z5319 u90 90),Z1924,Z1924⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6735 u4 4) u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4227,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R (R Z4903 u76 76) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5474 u107 107),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3208 126),(R (R Z6818 u4 4) u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z599,Z4392,Z599,Z599⟩,⟨(R Z1470 u30 30),(R Z5056 u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2415,(R Z5657 u100 100),Z2415,Z2415⟩,⟨Z3564,Z6970,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z749 71),(R Z4596 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1651,(R (R Z5158 u84 84) u107 107),Z1651,Z1651⟩,⟨Z2655,(R Z5837 u127 127),Z2655,Z2655⟩,⟨Z3833,Z7308,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4087 u107 107),Z7834,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1067 117),(R Z4799 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1962,(R (R Z5355 u90 90) u100 100),Z1962,Z1962⟩,⟨(R u57 Z2946 57),(R (R Z6756 u4 4) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4266 u90 90) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,Z4930,Z1235,Z1235⟩,⟨Z2202,Z5516,Z2202,Z2202⟩,⟨Z3337,(R (R (R Z6844 u4 4) u28 28) u68 68),Z3337,Z3337⟩⟩,⟨⟨Z649,Z4439,Z649,Z649⟩,⟨(R u126 Z1535 126),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2472,(R Z5688 u100 100),Z2472,Z2472⟩,⟨Z3610,Z7018,Z3610,Z3610⟩⟩,⟨⟨Z799,Z4631,Z799,Z799⟩,⟨(R u65 Z1701 65),(R (R Z5182 u84 84) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6075,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,⟨Z3877,Z7405,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4127 u84 84) u90 90),Z269,Z269⟩,⟨(R Z1102 u30 30),(R (R Z4837 u76 76) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1995 7),(R Z5392 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),(R (R Z6779 u4 4) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4310 u90 90) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,(R Z4979 u100 100),Z1358,Z1358⟩,⟨Z2262,Z5566,Z2262,Z2262⟩,⟨Z3425,(R (R Z6868 u4 4) u68 68),Z3425,Z3425⟩⟩,⟨⟨Z679,(R Z4483 u100 100),Z679,Z679⟩,⟨Z1580,(R (R Z5101 u84 84) u127 127),Z1580,Z1580⟩,⟨(R Z2501 u110 110),Z5730,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3670,Z7088,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z845 65),Z4688,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,Z5233,Z1773,Z1773⟩,⟨(R u117 Z2749 117),Z6273,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨(R (R Z3978 u76 76) u84 84),Z7480,(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4022 u76 76),(R Z7633 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4749 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1893,Z5285,Z1893,Z1893⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z6718 u4 4) u68 68),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4188 u84 84) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z4878 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,(R (R Z5445 u100 100) u107 107),Z2052,Z2052⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z6803 u4 4) u68 68),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4363,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1392,(R Z5021 u107 107),Z1392,Z1392⟩,⟨(R u62 Z2356 62),Z5632,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3500,(R Z6922 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z719 7),Z4531,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1635,(R (R Z5131 u84 84) u100 100),Z1635,Z1635⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z5809 u107 107),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3758,(R Z7254 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4059 u90 90),(R Z7743 u28 28),(R u1 Z43 1)⟩,⟨(R u52 Z977 52),(R Z4776 u76 76),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1936,(R Z5325 u90 90),Z1936,Z1936⟩,⟨(R u56 (R u52 Z2884 52) 56),(R (R Z6741 u4 4) u68 68),(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨Z334,Z4236,Z334,Z334⟩,⟨(R u56 Z1197 56),(R Z4908 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u106 Z2164 106),Z5483,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3233 u64 64),(R (R Z6824 u4 4) u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z625,Z4403,Z625,Z625⟩,⟨Z1476,(R (R Z5061 u84 84) u100 100),Z1476,Z1476⟩,⟨Z2431,(R (R Z5672 u100 100) u107 107),Z2431,Z2431⟩,⟨Z3570,Z6976,Z3570,Z3570⟩⟩,⟨⟨Z770,(R Z4603 u107 107),Z770,Z770⟩,⟨Z1656,(R (R (R Z5164 u84 84) u107 107) u127 127),Z1656,Z1656⟩,⟨Z2659,(R Z5852 u127 127),Z2659,Z2659⟩,⟨Z3858,(R Z7333 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4095,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z4806 u76 76),Z1079,Z1079⟩,⟨(R Z1971 u110 110),(R (R Z5361 u90 90) u100 100),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2956 121),(R (R Z6760 u4 4) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4279 u90 90) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R Z4940 u90 90) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,(R Z5526 u100 100),Z2210,Z2210⟩,⟨Z3373,(R (R Z6851 u4 4) u68 68),Z3373,Z3373⟩⟩,⟨⟨Z653,Z4448,Z653,Z653⟩,⟨(R u126 Z1546 126),(R (R Z5083 u84 84) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2479 u64 64),(R (R Z5697 u100 100) u127 127),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3615,Z7035,Z3615,Z3615⟩⟩,⟨⟨(R Z806 u76 76),(R Z4647 u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1712,(R Z5193 u90 90),Z1712,Z1712⟩,⟨(R u52 Z2676 52),Z6087,(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z3881,Z7439,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z287,(R Z4136 u84 84),Z287,Z287⟩,⟨Z1112,(R (R Z4842 u76 76) u100 100),Z1112,Z1112⟩,⟨(R u71 Z2010 71),(R Z5401 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3032 57),(R (R Z6784 u4 4) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z446,Z4315,Z446,Z446⟩,⟨Z1368,Z4985,Z1368,Z1368⟩,⟨Z2310,(R Z5586 u127 127),Z2310,Z2310⟩,⟨Z3434,(R (R Z6875 u4 4) u68 68),Z3434,Z3434⟩⟩,⟨⟨Z684,(R Z4491 u100 100),Z684,Z684⟩,⟨Z1585,(R Z5107 u84 84),Z1585,Z1585⟩,⟨(R Z2506 u110 110),(R Z5737 u127 127),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3677,Z7154,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z853 65),Z4702,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1803,Z5241,Z1803,Z1803⟩,⟨(R u117 Z2761 117),Z6329,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨(R (R Z3986 u76 76) u90 90),(R Z7502 u28 28),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4030 u76 76),(R Z7688 u28 28),(R u65 Z26 65)⟩,⟨Z940,(R (R Z4755 u76 76) u84 84),Z940,Z940⟩,⟨(R u117 Z1900 117),Z5292,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2825,(R (R Z6722 u4 4) u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),Z4196,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R Z4884 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u100 100),(R Z5449 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6809 u4 4) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z547,(R Z4374 u100 100),Z547,Z547⟩,⟨(R (R Z1442 u84 84) u90 90),Z5029,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2368 62),Z5638,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3527,Z6931,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z733 71),Z4547,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,(R (R (R Z5137 u84 84) u100 100) u127 127),Z1640,Z1640⟩,⟨(R (R Z2612 u116 116) u122 122),Z5818,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3763,Z7278,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,(R Z7760 u28 28),(R u65 Z68 65)⟩,⟨(R Z1046 u53 53),(R (R (R Z4787 u76 76) u90 90) u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1946,(R Z5338 u90 90),Z1946,Z1946⟩,⟨(R u56 (R u52 Z2897 52) 56),(R (R Z6745 u4 4) u68 68),(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4251 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1210,(R Z4915 u84 84),Z1210,Z1210⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z5493 u127 127),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u126 Z3303 126),(R (R Z6832 u4 4) u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z631,(R Z4418 u127 127),Z631,Z631⟩,⟨Z1487,(R Z5067 u84 84),Z1487,Z1487⟩,⟨(R Z2451 u127 127),(R (R Z5678 u100 100) u107 107),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3579,(R Z6982 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z777,(R (R Z4618 u107 107) u127 127),Z777,Z777⟩,⟨(R u1 Z1672 1),(R Z5170 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2663 u116 116),(R Z5868 u127 127),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3863,Z7340,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4103,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R (R Z4825 u76 76) u127 127),Z1088,Z1088⟩,⟨(R Z1976 u110 110),(R Z5371 u90 90),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2963 121),(R (R Z6766 u4 4) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4288 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z4946 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,Z5534,Z2248,Z2248⟩,⟨Z3385,(R (R Z6857 u4 4) u68 68),Z3385,Z3385⟩⟩,⟨⟨Z665,Z4463,Z665,Z665⟩,⟨Z1559,(R Z5089 u84 84),Z1559,Z1559⟩,⟨Z2487,(R Z5717 u107 107),Z2487,Z2487⟩,⟨Z3619,Z7041,Z3619,Z3619⟩⟩,⟨⟨(R Z810 u76 76),Z4667,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u106 Z1746 106),(R Z5200 u90 90),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u52 Z2680 52),Z6149,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3886,(R Z7450 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z291,(R (R Z4144 u84 84) u100 100),Z291,Z291⟩,⟨Z1119,(R (R (R Z4848 u76 76) u100 100) u127 127),Z1119,Z1119⟩,⟨(R u71 Z2018 71),(R Z5410 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),(R (R Z6788 u4 4) u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u106 Z473 106),Z4327,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1373,(R Z4991 u100 100),Z1373,Z1373⟩,⟨Z2319,(R Z5591 u100 100),Z2319,Z2319⟩,⟨Z3446,(R Z6891 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z692,(R Z4506 u100 100),Z692,Z692⟩,⟨(R Z1601 u127 127),(R (R Z5114 u84 84) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5745,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3718,Z7183,Z3718,Z3718⟩⟩,⟨⟨Z864,(R Z4707 u127 127),Z864,Z864⟩,⟨(R Z1817 u107 107),(R Z5247 u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6581,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨(R Z3994 u76 76),Z7518,(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4043 u76 76),Z7698,(R u65 Z30 65)⟩,⟨Z961,(R (R Z4761 u76 76) u84 84),Z961,Z961⟩,⟨(R u117 Z1909 117),(R Z5302 u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2842,(R (R Z6731 u4 4) u68 68),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z326 71),(R Z4219 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z4892 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2082 u100 100) u120 120),Z5457,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u62 Z3191 62),(R (R Z6813 u4 4) u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4386 u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5040,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2406,(R Z5652 u127 127),Z2406,Z2406⟩,⟨Z3533,Z6953,Z3533,Z3533⟩⟩,⟨⟨(R u71 Z742 71),(R Z4591 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1644,(R Z5143 u84 84),Z1644,Z1644⟩,⟨(R u52 Z2620 52),Z5826,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3827,Z7295,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z88,(R Z4075 u100 100),Z7787,Z88⟩,⟨(R u117 Z1056 117),(R (R Z4793 u76 76) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1951,(R Z5350 u90 90),Z1951,Z1951⟩,⟨(R u57 Z2938 57),(R (R Z6751 u4 4) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4259 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4921 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z5508 u127 127),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3325,(R (R (R Z6840 u4 4) u28 28) u68 68),Z3325,Z3325⟩⟩,⟨⟨Z641,(R Z4424 u100 100),Z641,Z641⟩,⟨(R Z1497 u125 125),(R (R Z5073 u84 84) u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2456,(R Z5682 u100 100),Z2456,Z2456⟩,⟨Z3594,(R Z6998 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z787,Z4624,Z787,Z787⟩,⟨(R u65 Z1694 65),(R Z5176 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2668 52),Z6039,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3873,Z7378,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z247,(R Z4118 u127 127),Z247,Z247⟩,⟨(R Z1097 u30 30),(R Z4831 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1987 7),(R (R Z5388 u90 90) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6772 u4 4) u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4295 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4964,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2252,(R (R Z5558 u107 107) u127 127),Z2252,Z2252⟩,⟨Z3395,(R (R Z6863 u4 4) u68 68),Z3395,Z3395⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4477 u100 100) u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1571,(R Z5095 u84 84),Z1571,Z1571⟩,⟨Z2497,(R (R Z5724 u107 107) u127 127),Z2497,Z2497⟩,⟨Z3647,Z7055,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z827 1),Z4674,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u106 Z1758 106),(R Z5210 u100 100),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u56 (R u52 Z2684 52) 56),Z6245,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,⟨(R Z3939 u107 107),Z7465,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨Z295,(R Z4168 u84 84),Z295,Z295⟩,⟨Z1125,(R Z4857 u76 76),Z1125,Z1125⟩,⟨(R u71 Z2023 71),Z5424,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6794 u4 4) u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z497,Z4338,Z497,Z497⟩,⟨Z1377,(R Z4997 u100 100),Z1377,Z1377⟩,⟨Z2334,(R (R Z5597 u100 100) u127 127),Z2334,Z2334⟩,⟨Z3454,Z6905,Z3454,Z3454⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4510 u100 100) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1605 u127 127),(R Z5120 u84 84),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2547 121),(R Z5791 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3733,Z7211,Z3733,Z3733⟩⟩,⟨⟨Z879,(R (R Z4733 u76 76) u84 84),Z879,Z879⟩,⟨Z1823,(R Z5253 u100 100),Z1823,Z1823⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6677,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨(R (R Z4002 u76 76) u100 100),(R Z7590 u28 28),(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32573 ok32573)
