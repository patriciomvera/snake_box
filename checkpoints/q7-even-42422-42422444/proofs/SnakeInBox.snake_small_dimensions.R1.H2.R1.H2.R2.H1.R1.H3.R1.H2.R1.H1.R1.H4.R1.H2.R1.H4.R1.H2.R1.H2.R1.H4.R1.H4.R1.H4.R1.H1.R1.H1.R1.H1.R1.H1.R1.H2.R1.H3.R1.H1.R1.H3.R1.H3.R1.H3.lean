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
private def s35494 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490135) (lf 8191291221909447508030) (lf 90117)) (node (lf 11476967587) (lf 1117012562409111563) (lf 11476967587) (lf 11476967587)) (node (lf 97322144410151951708749891) (lf 837769591081353270) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407143526567) (lf 8781541968785162420236) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112710479126669) (lf 85771235688476) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 85767678918684) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 105561572573248) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 909361) (lf 7969714098252183502870) (lf 909361) (lf 909361))) (node (node (lf 7748434236364146507923) (lf 102258474123275) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995960976) (lf 102263037575208) (lf 105564995960976) (lf 105564995960976)) (node (lf 6107619411) (lf 1117012562409111638) (lf 6107619411) (lf 6107619411)) (node (lf 14093884496544902398014) (lf 7674755346455666966554) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10478164982626875768844) (lf 105562176667712) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 855787295844221082) (lf 918828887084433452) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364451407) (lf 6493920523659648335884) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309867) (lf 8191246171619522560036) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204359) (lf 3260783) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 125352782102539) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758931139) (lf 100064014434358) (lf 13758931139) (lf 13758931139)) (node (lf 843849) (lf 8191029990041315360788) (lf 843849) (lf 843849))) (node (node (lf 385055) (lf 94567328481320) (lf 385055) (lf 385055)) (node (lf 103915460059277) (lf 8412724189696705167388) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 1116998269160849472) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 7969759134248457289750) (lf 2023603) (lf 2023603))) (node (node (lf 86871553228934) (lf 125353654517812) (lf 86871553228934) (lf 86871553228934)) (node (lf 11363716796102272647188) (lf 8456306728) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232775720983) (lf 1117012562812010586) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 7453250305681208459296) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 119852807815179) (lf 1302559) (lf 1302559)) (node (lf 96111964126363120197550110) (lf 8486511174787770613804) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332287299617) (lf 8191029985643268849676) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522869) (lf 999900283486847014) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109426215) (lf 1116978477548240924) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 113263053914246) (lf 1116992771602710582) (lf 113263053914246) (lf 113263053914246)) (node (lf 16040878283) (lf 6125057704176870785044) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695903) (lf 123151745089547) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 1026915279751708712) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 1035947767908483144) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 7969876227838769135638) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738740763) (lf 100064886964278) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642841255) (lf 1117012562409111592) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950553) (lf 891789700288266252) (lf 16711950553) (lf 16711950553)) (node (lf 3260687) (lf 7674737335355692335136) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 112155958018059) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 105557948629044) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909264) (lf 7305649320498383061004) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375425) (lf 855785096081817648) (lf 3375425) (lf 3375425)))) (node (node (node (lf 106507) (lf 85770966892555) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 1116978477548339228) (lf 1400875) (lf 1400875)) (node (lf 663625) (lf 1116994970223034426) (lf 663625) (lf 663625)) (node (lf 1941733) (lf 7674728321559367811092) (lf 1941733) (lf 1941733))) (node (node (lf 11879587985) (lf 864785690750451723) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 864791188308672552) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 112158642454604) (lf 1712209) (lf 1712209)) (node (lf 140754200232120) (lf 6493992588950267789338) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 8043618172539944263818) (lf 918836587893719098) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16644513974) (lf 94563771777068) (lf 16644513974) (lf 16644513974)) (node (lf 122060489179290) (lf 101165808181280) (lf 122060489179290) (lf 122060489179290)) (node (lf 3391773) (lf 6494019616045590200356) (lf 3391773) (lf 3391773))) (node (node (lf 123705863938193) (lf 123151745466379) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557171361) (lf 123151745466420) (lf 106115557171361) (lf 106115557171361)) (node (lf 6778560549) (lf 828759097855049740) (lf 6778560549) (lf 6778560549)) (node (lf 3162443) (lf 936856486981271620) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 155659) (lf 3440987) (lf 8191246189211708604484) (lf 155659)) (node (lf 12013854883) (lf 119856096591962) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 9150422830154240180278) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 8781650055176219508748) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552835717) (lf 85771235803164) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926672416805) (lf 85770363273244) (lf 59926672416805) (lf 59926672416805)) (node (lf 42336231399437) (lf 8265123235300205346880) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657385143260282928) (lf 6493992586751244533782) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 3557007381) (lf 9060286516) (lf 3557007381) (lf 3557007381)) (node (lf 3959857203) (lf 1008911876090232872) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 123153758814294) (lf 14698569923) (lf 14698569923)) (node (lf 17248821441) (lf 6272631663363885400096) (lf 17248821441) (lf 17248821441))) (node (node (lf 86322065875085) (lf 1008911876090232843) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559227) (lf 1116987273641525292) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195679) (lf 7305577262904345001996) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457325) (lf 828755801064947750) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3457393) (lf 1335435) (lf 1335435)) (node (lf 125355869642914) (lf 126452293746699) (lf 125355869642914) (lf 125355869642914)) (node (lf 13758931077) (lf 9150503894947532996662) (lf 13758931077) (lf 13758931077)) (node (lf 991333) (lf 6272586620770541846548) (lf 991333) (lf 991333))) (node (node (lf 1187979) (lf 100064618266664) (lf 1187979) (lf 1187979)) (node (lf 103915728511117) (lf 8486529180390187106332) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323533) (lf 1026932871938015304) (lf 130306155323533) (lf 130306155323533)) (node (lf 135255098540210) (lf 7674638250666331865110) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 2214780949) (lf 136347495333899) (lf 2214780949) (lf 2214780949)) (node (lf 11437512784544503578662) (lf 1035940071326973992) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151174) (lf 1117015861346893920) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 855785095008075808) (lf 3211529) (lf 3211529))) (node (node (lf 6375612447) (lf 125353386082376) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405487) (lf 9150620983040286703660) (lf 106115691405487) (lf 106115691405487)) (node (lf 12986944728738332016672) (lf 828747003226963980) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522871) (lf 8781505954281794551846) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 819750800901554310) (lf 774704902646890524) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035941177349128326) (lf 8486367067296275890234) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857723248842) (lf 7305649324896429572116) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 139277) (lf 126450682626059) (lf 139277) (lf 139277)) (node (lf 4228243499) (lf 100059182432296) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1035951066443415624) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 7674755344256643710998) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590957989897410068490) (lf 1008906378532012043) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802505322663) (lf 1117015860944044072) (lf 135802505322663) (lf 135802505322663)) (node (lf 50033349713947) (lf 972854493581082636) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227927) (lf 7969930276531855818784) (lf 3227927) (lf 3227927))) (node (node (lf 14966841503) (lf 1008918476045942860) (lf 14966841503) (lf 14966841503)) (node (lf 1441187619047604256) (lf 112155286896692) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1153045214162190496) (lf 828753600296828940) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3506497) (lf 999900284157935664) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1155211) (lf 85771235426332) (lf 1155211) (lf 1155211)) (node (lf 102816082665643) (lf 837755297430192156) (lf 102816082665643) (lf 102816082665643)) (node (lf 99739700883462732043010058) (lf 8412724206189379584058) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676909) (lf 7674755343157132083220) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 94567328825388) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605737) (lf 1008906378532012072) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510223433) (lf 9150566957436944203852) (lf 6510223433) (lf 6510223433)) (node (lf 1007725) (lf 7010528444612839030810) (lf 1007725) (lf 1007725))) (node (node (lf 18143888236565) (lf 981886979388424203) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 819749695013699628) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869901) (lf 972865488697360416) (lf 6241869901) (lf 6241869901)) (node (lf 3522845) (lf 7969759141945038684196) (lf 3522845) (lf 3522845))) (node (node (lf 1008894837821505680) (lf 126450683002891) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 141300197695649) (lf 1008926169741606964) (lf 141300197695649) (lf 141300197695649)) (node (lf 129757741859012) (lf 882806691430170636) (lf 129757741859012) (lf 129757741859012)) (node (lf 3375437) (lf 972886383511928902) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548899) (lf 3277151) (lf 7969930297422576746566) (lf 548899)) (node (lf 8338730055520019054755) (lf 1117015861950873696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 9150449851752004452406) (lf 14161633475) (lf 14161633475)) (node (lf 1071983720075411622) (lf 6124994653782087483412) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7527046280383705464964) (lf 1026906483658555403) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068532859376786292772) (lf 8486421093999130017820) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100344827939109294114947140) (lf 8412724209487914467392) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974931) (lf 6494001593950499291158) (lf 974931) (lf 974931))) (node (node (lf 85771907383428) (lf 9060401204) (lf 85771907383428) (lf 85771907383428)) (node (lf 12550856883) (lf 105561572507688) (lf 12550856883) (lf 12550856883)) (node (lf 14161584277) (lf 8412724223781565628506) (lf 14161584277) (lf 14161584277)) (node (lf 3219847) (lf 7969732118148251156512) (lf 3219847) (lf 3219847))) (node (node (lf 103914654638229) (lf 1116998268757737483) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559197) (lf 981879282807259180) (lf 12953559197) (lf 12953559197)) (node (lf 1008928926708908190) (lf 8191020978444014092300) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211569) (lf 7969786164642314584102) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 125355869642884) (lf 85765396955164) (lf 125355869642884) (lf 125355869642884)) (node (lf 1630279) (lf 8412697182392592056374) (lf 1630279) (lf 1630279)) (node (lf 8120999977) (lf 6272613642368306118676) (lf 8120999977) (lf 8120999977))) (node (node (lf 1695889) (lf 105557411561483) (lf 1695889) (lf 1695889)) (node (lf 6936768500368374268044) (lf 819749693805658152) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963875027697804) (lf 119852807929928) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023543) (lf 882806692101259286) (lf 2023543) (lf 2023543))) (node (node (lf 729111) (lf 837769595309211702) (lf 729111) (lf 729111)) (node (lf 101717107957927) (lf 123151745466408) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 1117019159881777254) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195149) (lf 972878685319921696) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 126450682888203) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309487) (lf 1008906378532012084) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025179297) (lf 8781343810401557757964) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473723) (lf 8191327237512327004198) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1237127) (lf 3506557) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 9150359765465805717532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416071) (lf 1026922976333332538) (lf 5436416071) (lf 5436416071)) (node (lf 130857051963562) (lf 6494019607249497178132) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 401425) (lf 136348770959400) (lf 401425) (lf 401425)) (node (lf 7449600047) (lf 5771788328) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 125352782102600) (lf 14966989007) (lf 14966989007)) (node (lf 141303956299993) (lf 8191327228716233981974) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 102814874558611) (lf 1116992771199516683) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651925142) (lf 125352782102568) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584816600607743361050) (lf 909809595953266710) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3408153) (lf 6272640672762163413028) (lf 3408153) (lf 3408153))) (node (node (lf 53328528777233) (lf 1035940073810214988) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691421857) (lf 125351037042740) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789635) (lf 8781397853597086302220) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 8191327243009885143088) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1155085) (lf 85771235524636) (lf 1155085) (lf 1155085)) (node (lf 12550774955) (lf 864776896133988380) (lf 12550774955) (lf 12550774955)) (node (lf 120410416455883) (lf 1116994970625966138) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449927727) (lf 828747003898052630) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403094675) (lf 1008900883859898412) (lf 10403094675) (lf 10403094675)) (node (lf 4362477585) (lf 100064014286888) (lf 4362477585) (lf 4362477585)) (node (lf 123709085556881) (lf 1008918475173527628) (lf 123709085556881) (lf 123709085556881)) (node (lf 1711434936395595868) (lf 7674638252865355120666) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 18143888187405) (lf 1035930175722176523) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104749883086422042) (lf 9150422824656682041388) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241755165) (lf 999913474338046032) (lf 6241755165) (lf 6241755165)) (node (lf 3162407) (lf 7453277329477995986980) (lf 3162407) (lf 3162407))) (node (node (lf 1008911880453062800) (lf 8456421387) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 9445602264933595480224) (lf 119855223881780) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 129757741613220) (lf 7305766414088694906892) (lf 129757741613220) (lf 129757741613220)) (node (lf 3539277) (lf 972891881070067792) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 8191327257303536304202) (lf 1204357)) (node (lf 55528357437477) (lf 123154631475296) (lf 55528357437477) (lf 55528357437477)) (node (lf 55530236715075) (lf 1008906378532159542) (lf 55530236715075) (lf 55530236715075)) (node (lf 843877) (lf 7010438369321756573716) (lf 843877) (lf 843877))) (node (node (lf 253969) (lf 1116978477548142603) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 1116978477548617756) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114897932) (lf 8486529200181396406336) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 679987) (lf 7969741119849947774998) (lf 679987) (lf 679987))) (node (node (lf 5838921751) (lf 119852807651339) (lf 5838921751) (lf 5838921751)) (node (lf 12550824083) (lf 123151745351720) (lf 12550824083) (lf 12550824083)) (node (lf 118761350267028) (lf 8486529214475047567450) (lf 118761350267028) (lf 118761350267028)) (node (lf 3318163) (lf 7674593220167616217120) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413228692) (lf 112155286896651) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 69823350956091) (lf 8265123224305089069100) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690051153) (lf 6493929530858903093260) (lf 53332690051153) (lf 53332690051153)) (node (lf 3391797) (lf 891813892429758502) (lf 3391797) (lf 3391797)))) (node (node (node (lf 172037) (lf 3408249) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 981870486713860124) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027664488512367419458) (lf 9150593966940080570422) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 598057) (lf 7231844334202947633172) (lf 598057) (lf 598057))) (node (node (lf 1302663) (lf 9060401192) (lf 1302663) (lf 1302663)) (node (lf 8707709974640019669132) (lf 918828887084204072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465227) (lf 136347495612488) (lf 5436465227) (lf 5436465227)) (node (lf 8523800679) (lf 999900282413105174) (lf 8523800679) (lf 8523800679))) (node (node (lf 729121) (lf 100064886849590) (lf 729121) (lf 729121)) (node (lf 135802505339063) (lf 8456421416) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901719) (lf 792710508083281932) (lf 8120901719) (lf 8120901719)) (node (lf 3326221) (lf 8191210140623480274976) (lf 3326221) (lf 3326221))) (node (node (lf 10805829783) (lf 136348770959432) (lf 10805829783) (lf 10805829783)) (node (lf 864796144299327646) (lf 102259413696564) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 141302345441489) (lf 828750301761896460) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244351) (lf 909828291207708714) (lf 3244351) (lf 3244351)))) (node (node (node (lf 335889) (lf 3408255) (lf 335889) (lf 335889)) (node (lf 335911) (lf 918820090991247388) (lf 335911) (lf 335911)) (node (lf 5436416069) (lf 8043699252721969889338) (lf 5436416069) (lf 5436416069)) (node (lf 892973) (lf 936849887495585812) (lf 892973) (lf 892973))) (node (node (lf 5436219409) (lf 94567328546860) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 126450682724392) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 981896874993303628) (lf 16040714443) (lf 16040714443)) (node (lf 140754200477912) (lf 828750302701420570) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 120409073901723) (lf 864793392365174842) (lf 120409073901723) (lf 120409073901723)) (node (lf 136902151184567) (lf 819749693805723692) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 909811794976522266) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 7305658340891777351716) (lf 3277083) (lf 3277083))) (node (node (lf 106113677910173) (lf 119855827861590) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691323553) (lf 1008918473160097844) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 7453250294686092181516) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 999903583229689918) (lf 3227975) (lf 3227975)))) (node (node (node (lf 81000834017446539126980612) (lf 837755301926486044) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6862972516324592599178) (lf 8486367050803601473564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698520779) (lf 1008911876090298432) (lf 14698520779) (lf 14698520779)) (node (lf 131407076245678) (lf 828750302432985110) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013723795) (lf 94566456066059) (lf 12013723795) (lf 12013723795)) (node (lf 864788446912544912) (lf 981886979388424232) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322190992) (lf 9150621000632472748108) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17181802684) (lf 999900282681540634) (lf 17181802684) (lf 17181802684))) (node (node (lf 10477894764999764770828) (lf 102263037575179) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015911276699) (lf 8412580083304722071596) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690001999) (lf 5903624713299868942348) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309863) (lf 972878685588357156) (lf 3309863) (lf 3309863))) (node (node (lf 2886000675) (lf 1026940568519524363) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 1117018059967332404) (lf 4765294659) (lf 4765294659)) (node (lf 7449927719) (lf 8191237151226128269324) (lf 7449927719) (lf 7449927719)) (node (lf 3342673) (lf 1071975470918910040) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 155653) (lf 3539287) (lf 8191327250706466537534) (lf 155653)) (node (lf 12013838499) (lf 1117012563684425818) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 8043618185729653817398) (lf 13356277955) (lf 13356277955)) (node (lf 127008828350631) (lf 8191264172823892541452) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112711552868493) (lf 918820090991050763) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403964965) (lf 1026906483658915868) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 8412634137495366893632) (lf 1679437) (lf 1679437)) (node (lf 7449747505) (lf 8191075027137100775446) (lf 7449747505) (lf 7449747505))) (node (node (lf 1220629) (lf 102263909990452) (lf 1220629) (lf 1220629)) (node (lf 105564995944592) (lf 105557948629032) (lf 105564995944592) (lf 105564995944592)) (node (lf 1794259) (lf 119855223881814) (lf 1794259) (lf 1794259)) (node (lf 14093884496544365527102) (lf 8781587012478017601562) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88521223397525) (lf 105558888153099) (lf 88521223397525) (lf 88521223397525)) (node (lf 855787295844155546) (lf 94563771940908) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825364418639) (lf 828743704692031500) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375405) (lf 8191264186018032074788) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 1117019159478976523) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 8043699250522946633782) (lf 125907840311491) (lf 125907840311491)) (node (lf 843817) (lf 5903651739295679725588) (lf 843817) (lf 843817))) (node (node (lf 647199) (lf 9060122664) (lf 647199) (lf 647199)) (node (lf 130303739125901) (lf 8486511165991677591580) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 112155958018120) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859795) (lf 8191120063133374562326) (lf 1859795) (lf 1859795))) (node (node (lf 100065692762246) (lf 126452897726516) (lf 100065692762246) (lf 100065692762246)) (node (lf 1387172460461588500) (lf 981896874993221672) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 48934106488855) (lf 1026943868799320160) (lf 48934106488855) (lf 48934106488855)) (node (lf 3547567) (lf 7674638256163890004000) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 119856096297032) (lf 2214846491) (lf 2214846491)) (node (lf 96114251527134608588390430) (lf 9150593961442522431532) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12986944728738600517712) (lf 8781325796003048243212) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359031) (lf 1071957877524906022) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109418018) (lf 85770363011100) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1035941177349128326) (lf 864793387868880954) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040878251) (lf 6272631656766815633428) (lf 16040878251) (lf 16040878251))) (node (node (lf 1695919) (lf 123154631229480) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 1035922479140667432) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 1117012562409111624) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 7674737329858134196246) (lf 7986667575) (lf 7986667575))) (node (node (lf 85231410240267290920763402) (lf 981884783385329718) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642841239) (lf 119855223881768) (lf 105015642841239) (lf 105015642841239)) (node (lf 16644833497) (lf 909804098797781004) (lf 16644833497) (lf 16644833497)) (node (lf 3293455) (lf 7969885240535582031904) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 981896874993221643) (lf 14966579355) (lf 14966579355)) (node (lf 35738356162593) (lf 981890277923356724) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976446263456) (lf 7453223273088327909388) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3408193) (lf 891813893100847152) (lf 3408193) (lf 3408193)))) (node (node (node (lf 221195) (lf 9060024331) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 819740898920677404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 729161) (lf 102263037804602) (lf 729161) (lf 729161)) (node (lf 1941709) (lf 7674737328758622568468) (lf 1941709) (lf 1941709))) (node (node (lf 14027071633) (lf 94567060275244) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 100060390408232) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 8265123241897275113548) (lf 53331750395977) (lf 53331750395977)) (node (lf 1040507) (lf 828752501724708890) (lf 1040507) (lf 1040507))) (node (node (lf 8043618171440365453450) (lf 102263641784378) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136352328261814) (lf 1008900880973856812) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410617757850) (lf 909815093511405600) (lf 120410617757850) (lf 120410617757850)) (node (lf 3440925) (lf 828755800930730020) (lf 3440925) (lf 3440925))) (node (node (lf 123708011454621) (lf 123154631229526) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557105825) (lf 125351037157428) (lf 106115557105825) (lf 106115557105825)) (node (lf 107598678076771388835266596) (lf 7305703363693911605260) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195211) (lf 972885284000301124) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286731) (lf 3473755) (lf 7674755369545411149892) (lf 286731)) (node (lf 15235080355) (lf 1026943869403299936) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 864791188845625398) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 5682272796012252938260) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552966797) (lf 981870486713761803) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926672416781) (lf 8043699236229295472668) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162629) (lf 8412697187890150195264) (lf 59928820162629) (lf 59928820162629)) (node (lf 958547) (lf 828752501456273430) (lf 958547) (lf 958547))) (node (node (lf 3556941829) (lf 4832264203) (lf 3556941829) (lf 3556941829)) (node (lf 3557187619) (lf 1026926274868150312) (lf 3557187619) (lf 3557187619)) (node (lf 14698569875) (lf 125352782102614) (lf 14698569875) (lf 14698569875)) (node (lf 141303889002688) (lf 828752502127362080) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 103914386186389) (lf 1026926274868150283) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107373) (lf 94566456295468) (lf 12685107373) (lf 12685107373)) (node (lf 123160269373646) (lf 7453151215494289850380) (lf 123160269373646) (lf 123160269373646)) (node (lf 3506477) (lf 828759099599880230) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 1026915284114751620) (lf 136347898544139) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840311429) (lf 981884780365398070) (lf 125907840311429) (lf 125907840311429)) (node (lf 827465) (lf 828747003763834900) (lf 827465) (lf 827465))) (node (node (lf 1187975) (lf 100064886702120) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 9150620974244193681436) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 1035940071326974024) (lf 130305886822541) (lf 130305886822541)) (node (lf 991349) (lf 7969786155846221561878) (lf 991349) (lf 991349))) (node (node (lf 188437) (lf 136348770959412) (lf 188437) (lf 188437)) (node (lf 11437512784544503578646) (lf 1117004865827602472) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151126) (lf 9150621013826612281444) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 882806692772347936) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 125351037042699) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405471) (lf 1116987274044571692) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944727638820388896) (lf 7010456379322219577356) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3359035) (lf 7674737338654227218470) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 8043555121041219354652) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453701) (lf 9150449853951027707962) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857723248810) (lf 7969732111551181389844) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 3288473613) (lf 126453166161960) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 105557411659816) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 1117015860944044104) (lf 7449862223) (lf 7449862223)) (node (lf 136356019617974) (lf 7969930271034297679894) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 87421711769747) (lf 1008906381418037302) (lf 87421711769747) (lf 87421711769747)) (node (lf 135802505322647) (lf 123153758814248) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825608357357961290) (lf 999876090942701580) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277079) (lf 8191291205416773091360) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 1026932871938015243) (lf 1318945) (lf 1318945)) (node (lf 175926222913568) (lf 5771952180) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 7305658327697637818380) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 1071957878195994672) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1269899) (lf 774704900767711243) (lf 1269899) (lf 1269899)) (node (lf 11745468587) (lf 8043618171436002656284) (lf 11745468587) (lf 11745468587)) (node (lf 12175202411205714526218) (lf 1008908579568877626) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15906480301) (lf 8781587009179482718228) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812111379) (lf 981879282806915083) (lf 1812111379) (lf 1812111379)) (node (lf 3288703017) (lf 1026920777309929512) (lf 3288703017) (lf 3288703017)) (node (lf 53331750363153) (lf 8412724216084984234060) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007709) (lf 7453250302382673575962) (lf 1007709) (lf 1007709))) (node (node (lf 18143888236557) (lf 981886982677020730) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104751532957909034) (lf 8043600165833586163756) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241869853) (lf 972867687720615972) (lf 6241869853) (lf 6241869853)) (node (lf 3277089) (lf 828759099465662500) (lf 3277089) (lf 3277089))) (node (node (lf 1008911880453079196) (lf 136348502523990) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197630113) (lf 1026940568519524404) (lf 141300197630113) (lf 141300197630113)) (node (lf 129757741858980) (lf 909828289194442764) (lf 129757741858980) (lf 129757741858980)) (node (lf 3391821) (lf 999907981276201030) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 9518817198302440800260) (lf 3318163) (lf 8191291226307494019142) (lf 9518817198302440800260)) (node (lf 1351717) (lf 1117015860944044043) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 918834384642572342) (lf 15235375299) (lf 15235375299)) (node (lf 1108012517094375590) (lf 6272568606372032331796) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7527046286980976582794) (lf 1026906486276390940) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11068532859376786292748) (lf 9150503880653881835548) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100344237589254090412032012) (lf 8486511185782886891584) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 974899) (lf 828753600967917590) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 5771788299) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 112155286896680) (lf 12282388643) (lf 12282388643)) (node (lf 14564237461) (lf 8486511200076538052698) (lf 14564237461) (lf 14564237461)) (node (lf 3227907) (lf 8191093047033168429088) (lf 3227907) (lf 3227907))) (node (node (lf 103914654638221) (lf 1116998270033264704) (lf 103914654638221) (lf 103914654638221)) (node (lf 12684992669) (lf 1008900880974135340) (lf 12684992669) (lf 12684992669)) (node (lf 123160269275294) (lf 8781316788803793485836) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244337) (lf 8191147093527231856678) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3506547) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 819740897712603164) (lf 1368103) (lf 1368103)) (node (lf 47833655337027) (lf 8486484158687564480566) (lf 47833655337027) (lf 47833655337027)) (node (lf 6778593321) (lf 6493974571253223391252) (lf 6778593321) (lf 6778593321))) (node (node (lf 1302667) (lf 105562444922920) (lf 1302667) (lf 1302667)) (node (lf 8707709976289488486564) (lf 837764092583575592) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062962225558880396) (lf 123151745466440) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523817079) (lf 891813891356016662) (lf 8523817079) (lf 8523817079))) (node (node (lf 270357) (lf 837769590141796363) (lf 270357) (lf 270357)) (node (lf 101717107957911) (lf 125351037157416) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288983) (lf 675616918174089228) (lf 6510288983) (lf 6510288983)) (node (lf 3244301) (lf 999900283084193824) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 126453166161992) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309471) (lf 1026920777309929524) (lf 105015911309471) (lf 105015911309471)) (node (lf 141302345490641) (lf 6051252709085342334988) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506491) (lf 828759099868315690) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1368199) (lf 3539325) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 819740897712701468) (lf 26940786663461) (lf 26940786663461)) (node (lf 5973286983) (lf 1035930175722291258) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 7453250299084138692628) (lf 1941613) (lf 1941613))) (node (node (lf 663569) (lf 8456044555) (lf 663569) (lf 663569)) (node (lf 11879702699) (lf 119852807651368) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 1117019159478976584) (lf 16040730831) (lf 16040730831)) (node (lf 141303956299961) (lf 6051252716781923729434) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 120407060603027) (lf 100064618856502) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076626847213796245654) (lf 1117019159478976552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825607806998102042) (lf 936831194120192022) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3424537) (lf 6494001601647080685604) (lf 3424537) (lf 3424537))) (node (node (lf 53330676293661) (lf 1117004865827602443) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691389105) (lf 126450682888244) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 828755799320117260) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 891817192172601406) (lf 3342661) (lf 3342661)))) (node (node (node (lf 42334217805837) (lf 819740897712504843) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452195) (lf 8043645193033766928412) (lf 11745452195) (lf 11745452195)) (node (lf 13893214411) (lf 918839882200711232) (lf 13893214411) (lf 13893214411)) (node (lf 13503584176538181550126) (lf 6051252714582900473878) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12013707411) (lf 1035922479140667403) (lf 12013707411) (lf 12013707411)) (node (lf 91880723694654925561987088) (lf 864793387331960872) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123159329751244) (lf 8486529206778466173004) (lf 123159329751244) (lf 123159329751244)) (node (lf 2105581) (lf 882806692369694746) (lf 2105581) (lf 2105581))) (node (node (lf 51129505521685) (lf 1116994970222805003) (lf 51129505521685) (lf 51129505521685)) (node (lf 105016045559979) (lf 864785691287486508) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826911) (lf 999913474740699216) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 7969786163542802956324) (lf 3211559) (lf 3211559))) (node (node (lf 1335331) (lf 9329164374) (lf 1335331) (lf 1335331)) (node (lf 9445602264933327044768) (lf 1026943867054456884) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1892455) (lf 7453340366678639755276) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 999913478834339920) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 8191327260602071187536) (lf 1335429)) (node (lf 55528894308389) (lf 1035953265466703883) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530505183301) (lf 1026920777310076982) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121016421) (lf 7305586274501646270484) (lf 8121016421) (lf 8121016421))) (node (node (lf 647185) (lf 1116978478823964700) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 85770363387932) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 1026926276613275712) (lf 114912724082885) (lf 114912724082885)) (node (lf 111830139851395718072385586) (lf 8191102048734865047574) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256777044239291965458) (lf 119856096297012) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 837769598262853778) (lf 125351037042728) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14094467220) (lf 9150612001129799385178) (lf 14094467220) (lf 14094467220)) (node (lf 3350935) (lf 7969741125347505913888) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413228684) (lf 9060401224) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 69823350956087) (lf 8412697176895033917484) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018385) (lf 7010438364923710062604) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424565) (lf 909828290939273254) (lf 3424565) (lf 3424565)))) (node (node (node (lf 303109) (lf 3424633) (lf 303109) (lf 303109)) (node (lf 10846928735012546469922) (lf 1008892084880736284) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 12027736546106405347394) (lf 1008906380545622070) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 16040960227) (lf 7305631310497920057364) (lf 16040960227) (lf 16040960227))) (node (node (lf 1433735) (lf 9328836648) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488437388) (lf 94563771711528) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465223) (lf 8456421448) (lf 5436465223) (lf 5436465223)) (node (lf 8523800663) (lf 7969849206241004863510) (lf 8523800663) (lf 8523800663))) (node (node (lf 1261056276323024916) (lf 918834384642424843) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 101717107859607) (lf 1008926169741606952) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288969) (lf 792710508485935116) (lf 6510288969) (lf 6510288969)) (node (lf 3162383) (lf 7305793446681575456800) (lf 3162383) (lf 3162383))) (node (node (lf 12819112095) (lf 9060728904) (lf 12819112095) (lf 12819112095)) (node (lf 864796144299262110) (lf 981886979388424244) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123709622460577) (lf 6125057699778824273932) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277119) (lf 936849888971980842) (lf 3277119) (lf 3277119)))) (node (node (node (lf 598057) (lf 3441023) (lf 598057) (lf 598057)) (node (lf 3288670245) (lf 981870486713958428) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 8412634134196832010298) (lf 5973286981) (lf 5973286981)) (node (lf 7315693645) (lf 972878684514615316) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715085) (lf 819749693805658123) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 136347495333928) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 1008918473160179788) (lf 14966972615) (lf 14966972615)) (node (lf 140754200477880) (lf 7674566195271317061658) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 120409073868947) (lf 102263641669690) (lf 120409073868947) (lf 120409073868947)) (node (lf 12886417590) (lf 837764092583641132) (lf 12886417590) (lf 12886417590)) (node (lf 120410684874907) (lf 909811795379175450) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293467) (lf 7674593222366639472676) (lf 3293467) (lf 3293467))) (node (node (lf 123705863954589) (lf 119852807929867) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744817) (lf 1026932871938015284) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859779) (lf 7969759128750899150860) (lf 1859779) (lf 1859779)) (node (lf 3260743) (lf 1071961177267748926) (lf 3260743) (lf 3260743)))) (node (node (node (lf 86321394720901) (lf 864776894657298443) (lf 86321394720901) (lf 86321394720901)) (node (lf 1417261) (lf 9150449837458353291292) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 1026926274868215872) (lf 13893198019) (lf 13893198019)) (node (lf 909421) (lf 7231844335302459260950) (lf 909421) (lf 909421))) (node (node (lf 14161207443) (lf 100064618266676) (lf 14161207443) (lf 14161207443)) (node (lf 105564995961004) (lf 1008908577555300392) (lf 105564995961004) (lf 105564995961004)) (node (lf 123159329751184) (lf 1117004866230616140) (lf 123159329751184) (lf 123159329751184)) (node (lf 69826438225983) (lf 7674701303260138422298) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10478164982626875818004) (lf 105562176553024) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 105015911211163) (lf 8486367059599694495788) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 6051198665889813790732) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326247) (lf 7674728330355460833316) (lf 3326247) (lf 3326247))) (node (node (lf 6644097059) (lf 1026940571136852058) (lf 6644097059) (lf 6644097059)) (node (lf 5033730115) (lf 125352782102580) (lf 5033730115) (lf 5033730115)) (node (lf 6912794663) (lf 7453376395475658784780) (lf 6912794663) (lf 6912794663)) (node (lf 3359063) (lf 8191246185913173721150) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 7674737355146901635140) (lf 286725)) (node (lf 15235063971) (lf 119855828156506) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 8264979114614571089974) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941383) (lf 8781559983183671934988) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293049477) (lf 85770967367708) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403964941) (lf 1035913683047874588) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388921925) (lf 9150503900445091135552) (lf 44535388921925) (lf 44535388921925)) (node (lf 893009) (lf 6125057705276382412822) (lf 893009) (lf 893009))) (node (node (lf 3556941843) (lf 105557411659787) (lf 3556941843) (lf 3556941843)) (node (lf 1466419) (lf 105558888153128) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 1026943867054456918) (lf 1728707) (lf 1728707)) (node (lf 17249018081) (lf 8191327230915257237530) (lf 17249018081) (lf 17249018081))) (node (node (lf 88521223397517) (lf 981890277923356683) (lf 88521223397517) (lf 88521223397517)) (node (lf 846779546229620890) (lf 1026915279751938092) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 105785658228184424664121374) (lf 7010429357724455305228) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391789) (lf 7969930278730879074340) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 1117019160754192486) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543875) (lf 8265060179407863906358) (lf 15369543875) (lf 15369543875)) (node (lf 8121016361) (lf 6051225691885624573972) (lf 8121016361) (lf 8121016361))) (node (node (lf 647215) (lf 3489988619) (lf 647215) (lf 647215)) (node (lf 103915728511141) (lf 9150593952646429409308) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323589) (lf 981896874993221704) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859763) (lf 828759098526138390) (lf 1859763) (lf 1859763))) (node (node (lf 100066162565254) (lf 126450682724363) (lf 100066162565254) (lf 100066162565254)) (node (lf 1499191) (lf 1008918473160097832) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 9150621011627589025888) (lf 47834326425623) (lf 47834326425623)) (node (lf 3383707) (lf 7969786161343779700768) (lf 3383707) (lf 3383707))) (node (node (lf 2214846487) (lf 123154362794056) (lf 2214846487) (lf 2214846487)) (node (lf 96114251522628260181950494) (lf 9150611975841031946284) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12986944728738600517664) (lf 6051225687487578062860) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3408183) (lf 7305766428382346068006) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 100617059360931) (lf 774704901304713244) (lf 100617059360931) (lf 100617059360931)) (node (lf 126457193447558) (lf 8043645209526441345082) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040681643) (lf 6493992585651732906004) (lf 16040681643) (lf 16040681643))) (node (node (lf 7600842271574581133446) (lf 125353654517800) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 1116987273641295912) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 119855223881800) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 7969885235038023893014) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590831888008332066826) (lf 981884780365135883) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 100617327796375) (lf 1026943867054456872) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 936825696159399948) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 8191246169420499304480) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 981896878281670732) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028272) (lf 1026926274868150324) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564909216) (lf 7969732107153134878732) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3440961) (lf 936849889374634032) (lf 3440961) (lf 3440961)))) (node (node (node (lf 352267) (lf 102263641554955) (lf 352267) (lf 352267)) (node (lf 10994466657705893576714) (lf 8043600157037493141532) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1663051) (lf 8412697184591615311930) (lf 1663051) (lf 1663051)) (node (lf 1941677) (lf 7969885233938512265236) (lf 1941677) (lf 1941677))) (node (node (lf 14027202705) (lf 918828887084204043) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 918834384642424872) (lf 16040583343) (lf 16040583343)) (node (lf 5436448841) (lf 8412697194487219961932) (lf 5436448841) (lf 5436448841)) (node (lf 1007707) (lf 828753601236353050) (lf 1007707) (lf 1007707))) (node (node (lf 8043618172539877081226) (lf 102260353220619) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16644571321) (lf 1116987273641361452) (lf 16644571321) (lf 16644571321)) (node (lf 999919527894007962) (lf 936836691275677728) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3473693) (lf 7010528450110397169700) (lf 3473693) (lf 3473693))) (node (node (lf 123708011454609) (lf 125353654517846) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115288670369) (lf 136347495612468) (lf 106115288670369) (lf 106115288670369)) (node (lf 125909316706469) (lf 7453277316283856453644) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244363) (lf 999906881764573252) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 7969930296323065118788) (lf 548875)) (node (lf 12013887651) (lf 1026943867054456843) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 8265006136212335362102) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846534) (lf 5903633724897170210836) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 6346382602072256233604) (lf 981870490002604060) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926403915789) (lf 8265060165114212745244) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 8486484164185122619456) (lf 44535388872717) (lf 44535388872717)) (node (lf 958515) (lf 7231862349700968775702) (lf 958515) (lf 958515))) (node (node (lf 10537312403) (lf 9328721972) (lf 10537312403) (lf 10537312403)) (node (lf 3557187603) (lf 1035933474257109032) (lf 3557187603) (lf 3557187603)) (node (lf 14564352197) (lf 1117019159478976598) (lf 14564352197) (lf 14564352197)) (node (lf 3187075) (lf 7231862355198526914592) (lf 3187075) (lf 3187075))) (node (node (lf 103914386186381) (lf 1035933474257109003) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107357) (lf 8043699245025388494892) (lf 12685107357) (lf 12685107357)) (node (lf 1008928926708908190) (lf 7674512144379207122956) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522861) (lf 7305703377987562766374) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3539313) (lf 1335443) (lf 1335443)) (node (lf 125355399856260) (lf 136348771008632) (lf 125355399856260) (lf 125355399856260)) (node (lf 15369543813) (lf 1116992771199778870) (lf 15369543813) (lf 15369543813)) (node (lf 827433) (lf 6051252713483388846100) (lf 827433) (lf 827433))) (node (node (lf 1302673) (lf 102258474024971) (lf 1302673) (lf 1302673)) (node (lf 103915460010125) (lf 1116978477951549468) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027697860) (lf 1117004865827602504) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958565) (lf 8191147084731138834454) (lf 958565) (lf 958565))) (node (node (lf 270359) (lf 9060728884) (lf 270359) (lf 270359)) (node (lf 11437512780695877238806) (lf 112158642372648) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777753) (lf 1035953267077333092) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 891813892027105312) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 125353654517832) (lf 4228112411) (lf 4228112411)) (node (lf 106115691372719) (lf 100060390408244) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025179345) (lf 7453178237092054122508) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391803) (lf 8191246172719034187814) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 8264916049926136627228) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4899528773) (lf 102260353335354) (lf 4899528773) (lf 4899528773)) (node (lf 130857723052202) (lf 8781388850795878055956) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 5435957261) (lf 136348502523944) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 4832264232) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 123153758814280) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 8191291199919214952470) (lf 2039929) (lf 2039929))) (node (node (lf 102815008792731) (lf 1026920779927552054) (lf 102815008792731) (lf 102815008792731)) (node (lf 7010591510958326464662) (lf 1035953265466703912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 1071933685383413772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293463) (lf 8781587015776552484896) (lf 3293463) (lf 3293463))) (node (node (lf 4362346525) (lf 1026932874555457612) (lf 4362346525) (lf 4362346525)) (node (lf 106115691421881) (lf 119852807815220) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504023779) (lf 7453232280287582666764) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 8191246178216592326704) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1400971) (lf 774704907143184412) (lf 1400971) (lf 1400971)) (node (lf 102815948431523) (lf 9150422815860589019164) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175256455500821782538) (lf 9150620990736868098106) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1957999) (lf 8191327227616722354196) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 981879286095626284) (lf 1812127763) (lf 1812127763)) (node (lf 4362477613) (lf 1035927976698888232) (lf 4362477613) (lf 4362477613)) (node (lf 101553310987325458780586000) (lf 8486511192379956658252) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958557) (lf 7674611231267590848538) (lf 958557) (lf 958557))) (node (node (lf 15944730714125) (lf 1026922976333217803) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104751532957909018) (lf 8412535047308448284716) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321741) (lf 909820591472197674) (lf 6510321741) (lf 6510321741)) (node (lf 3195173) (lf 7010555471708161441828) (lf 3195173) (lf 3195173))) (node (node (lf 8265006124671624773776) (lf 136347495612427) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7121298999747529801888) (lf 1035947767908483124) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 125909249589412) (lf 936849886958714892) (lf 125909249589412) (lf 125909249589412)) (node (lf 3457357) (lf 1071965575314260038) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 8781587036667273412678) (lf 1106053)) (node (lf 55528894275619) (lf 123154363039840) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 100061330079798) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720617126) (lf 6493929535256949604372) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7527046286980775231620) (lf 1035913683047514123) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11068532857727317475340) (lf 981870486714236956) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947084) (lf 9150593972437638709312) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1007667) (lf 7305658333195195957270) (lf 1007667) (lf 1007667))) (node (node (lf 5838659603) (lf 9328836660) (lf 5838659603) (lf 5838659603)) (node (lf 12282388627) (lf 5771952168) (lf 12282388627) (lf 12282388627)) (node (lf 14497235140) (lf 9150593986731289870426) (lf 14497235140) (lf 14497235140)) (node (lf 3252619) (lf 6494001599448057430048) (lf 3252619) (lf 3252619))) (node (node (lf 103914386137229) (lf 105562176995392) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 1026915279752052780) (lf 1564735) (lf 1564735)) (node (lf 122610177917086) (lf 6051207673089068548108) (lf 122610177917086) (lf 122610177917086)) (node (lf 3260721) (lf 855785095410728998) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 30239321546787) (lf 864776894657396764) (lf 30239321546787) (lf 30239321546787)) (node (lf 56630687899719) (lf 9150566945342316298294) (lf 56630687899719) (lf 56630687899719)) (node (lf 991305) (lf 828750302298767380) (lf 991305) (lf 991305))) (node (node (lf 1433739) (lf 9060286504) (lf 1433739) (lf 1433739)) (node (lf 8707655931444491223180) (lf 864785690750451752) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963875027648652) (lf 125351037157448) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8121147479) (lf 936849887629803542) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972959253) (lf 837769595577647158) (lf 5972959253) (lf 5972959253)) (node (lf 105015777091751) (lf 126450683002920) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882121) (lf 693631316280950796) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260685) (lf 7674701306558673305632) (lf 3260685) (lf 3260685))) (node (node (lf 6375858207) (lf 136348502523976) (lf 6375858207) (lf 6375858207)) (node (lf 7084410014100092207262) (lf 1035927976698888244) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025113761) (lf 6272613637970259607564) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522875) (lf 7305703380186586021930) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (node (lf 2751782949) (lf 864776894657495068) (lf 2751782949) (lf 2751782949)) (node (lf 598087) (lf 1116994970222919738) (lf 598087) (lf 598087)) (node (lf 893029) (lf 7674638249566820237332) (lf 893029) (lf 893029))) (node (node (lf 3288604689) (lf 9329164328) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 123151745187880) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 126452293746760) (lf 13893198023) (lf 13893198023)) (node (lf 136905775325369) (lf 6272613645666841002010) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120409073885339) (lf 100064014286859) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651826838) (lf 126452293746728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066955) (lf 765696606900404250) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 828753601907441700) (lf 3195163) (lf 3195163))) (node (node (lf 6510092321) (lf 1117004867103031372) (lf 6510092321) (lf 6510092321)) (node (lf 106115691389089) (lf 136347495497780) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892579) (lf 7010528436916257636364) (lf 1892579) (lf 1892579)) (node (lf 3162439) (lf 936853188446388286) (lf 3162439) (lf 3162439)))) (node (node (node (lf 80999653353768227677749252) (lf 819740903416971292) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550791339) (lf 8265006121918684200988) (lf 12550791339) (lf 12550791339)) (node (lf 120410282221763) (lf 105558888218688) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911055) (lf 6125039690877872898070) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 1116987273641295883) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 102259413696552) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322190992) (lf 9150611993433217990732) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105533) (lf 936849887898239002) (lf 2105533) (lf 2105533))) (node (node (lf 51129505521677) (lf 1116994971498381370) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399648923) (lf 8043645201829859950636) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690034775) (lf 5534689831825006821388) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 8191147092427720228900) (lf 3227943) (lf 3227943))) (node (node (lf 2617548835) (lf 1008926169741606923) (lf 2617548835) (lf 2617548835)) (node (lf 9445602263833815416992) (lf 1117015860944044084) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6913024039) (lf 8191210129628363997196) (lf 6913024039) (lf 6913024039)) (node (lf 3211601) (lf 1071971072872398928) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 1117018059967332363) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953832472922519257092) (lf 1035927976699035702) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6913040457) (lf 7674521155976508391444) (lf 6913040457) (lf 6913040457))) (node (node (lf 253963) (lf 85770362912779) (lf 253963) (lf 253963)) (node (lf 130304007577771) (lf 8265123215508996046876) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323595) (lf 9150620994035402981440) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023651) (lf 6494019608349008805910) (lf 2023651) (lf 2023651))) (node (node (lf 100615985488019) (lf 123154631229492) (lf 100615985488019) (lf 100615985488019)) (node (lf 1387172460461703204) (lf 126450682888232) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14497120404) (lf 1026940570264436826) (lf 14497120404) (lf 14497120404)) (node (lf 3449251) (lf 8191102054232423186464) (lf 3449251) (lf 3449251))) (node (node (lf 846763051944411276) (lf 5771952139) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 69823216705591) (lf 9150566939844758159404) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018337) (lf 7453160222693544607756) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473717) (lf 936849888703545382) (lf 3473717) (lf 3473717)))) (node (node (node (lf 565253) (lf 3449251) (lf 565253) (lf 565253)) (node (lf 10847144907794660253730) (lf 1026906483658653724) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 12027736550504854519879) (lf 9150620988537844842550) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16040960171) (lf 7674566191972782178324) (lf 16040960171) (lf 16040960171))) (node (node (lf 1695879) (lf 119852807553035) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 981879282806915112) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 1008926169741606984) (lf 6376005711) (lf 6376005711)) (node (lf 8523800631) (lf 7305793441184017317910) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 918834388870463542) (lf 1269787) (lf 1269787)) (node (lf 135802102669479) (lf 1026940568519524392) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967257) (lf 101164466003980) (lf 8120967257) (lf 8120967257)) (node (lf 3211535) (lf 7674728328156437577760) (lf 3211535) (lf 3211535))) (node (node (lf 14966595743) (lf 8456306699) (lf 14966595743) (lf 14966595743)) (node (lf 864796144030826654) (lf 1026922976333217844) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345441441) (lf 6493992581253686394892) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309887) (lf 972878685991010346) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1188989886728896516) (lf 3506559) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 335909) (lf 1008892084880834588) (lf 335909) (lf 335909)) (node (lf 598085) (lf 9150503897146556252218) (lf 598085) (lf 598085)) (node (lf 7315693613) (lf 999900282278887444) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456909) (lf 819749699509993516) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 8456142888) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 1026932871938097228) (lf 16040714439) (lf 16040714439)) (node (lf 1153058410315055288) (lf 8191075029336124031002) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6862900449933387776138) (lf 102259413696523) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136352328261814) (lf 864785690750517292) (lf 136352328261814) (lf 136352328261814)) (node (lf 122060489244874) (lf 936833392740794394) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326235) (lf 7969741127546529169444) (lf 3326235) (lf 3326235))) (node (node (lf 123708011454623) (lf 119856096297046) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744801) (lf 1117004865827602484) (lf 141300197744801) (lf 141300197744801)) (node (lf 1859747) (lf 8191120057635816423436) (lf 1859747) (lf 1859747)) (node (lf 3293511) (lf 891820490707484740) (lf 3293511) (lf 3293511)))) (node (node (node (lf 95117487743109) (lf 864776899690758172) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131685) (lf 864776898818342940) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698537163) (lf 1035933474257174592) (lf 14698537163) (lf 14698537163)) (node (lf 7449976913) (lf 7305631311597431685142) (lf 7449976913) (lf 7449976913))) (node (node (lf 12013756563) (lf 100059182432267) (lf 12013756563) (lf 12013756563)) (node (lf 97318457409680) (lf 1026922976333217832) (lf 97318457409680) (lf 97318457409680)) (node (lf 123159329734800) (lf 1026940568519524438) (lf 123159329734800) (lf 123159329734800)) (node (lf 14093884496544902529118) (lf 7674728324857902694426) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10478164982626875817996) (lf 105562444988480) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 102816351084699) (lf 9150449846254446313516) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909938767) (lf 6124985642184786214924) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162411) (lf 7674737337554715590692) (lf 3162411) (lf 3162411))) (node (node (lf 3422904355) (lf 1035947770123173978) (lf 3422904355) (lf 3422904355)) (node (lf 5033746499) (lf 1117019159478976564) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 7969885229540465754124) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408215) (lf 8781541996272953114686) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 7969885260326791331908) (lf 548869)) (node (lf 11476983971) (lf 119855223881739) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 8486340043499488362550) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 8191327223218675843084) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112710479093893) (lf 85767678558219) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055082509) (lf 1116978477548503068) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 981890277923536960) (lf 44535388921869) (lf 44535388921869)) (node (lf 663601) (lf 6272631657866327261206) (lf 663601) (lf 663601))) (node (node (lf 29139004465171) (lf 105562444922932) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691421747) (lf 981890277923356712) (lf 3691421747) (lf 3691421747)) (node (lf 1728659) (lf 1117015860944044118) (lf 1728659) (lf 1728659)) (node (lf 17249018049) (lf 6125057710773940551712) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914654638235) (lf 981890281211904064) (lf 103914654638235) (lf 103914654638235)) (node (lf 855786745484361882) (lf 1035922479140896812) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025195727) (lf 7231790286609372577804) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440941) (lf 8191327236412815376420) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 94569074278532) (lf 126452897923174) (lf 94569074278532) (lf 94569074278532)) (node (lf 15369609413) (lf 8486421108292781178934) (lf 15369609413) (lf 15369609413)) (node (lf 6912811049) (lf 6125012668180596998164) (lf 6912811049) (lf 6912811049))) (node (node (lf 9961593105864873607178) (lf 9328558120) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 130304007577765) (lf 1008892086894460956) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 1008918473160097864) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 7305703369191469744150) (lf 1728691) (lf 1728691))) (node (node (lf 819742003734659206) (lf 136348502523956) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307581975) (lf 1026932871938015272) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 1035951068054077536) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 8781442900588476366880) (lf 3178761) (lf 3178761))) (node (node (lf 4228128799) (lf 123154631229512) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405495) (lf 1026915281496997932) (lf 106115691405495) (lf 106115691405495)) (node (lf 12986944728738600452128) (lf 6272586616372495335436) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3424567) (lf 8191210143922015158310) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 7084324429206577840156) (lf 127005875298467) (lf 127005875298467)) (node (lf 126457663250566) (lf 8265006138411358617658) (lf 126457663250566) (lf 126457663250566)) (node (lf 15235375275) (lf 828752501322055700) (lf 15235375275) (lf 15235375275))) (node (node (lf 1187857) (lf 126452897726504) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 94566456066088) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1026943867054456904) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 8191246163922941165590) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590957989897477251082) (lf 981884783653765174) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015642742935) (lf 1035951066443415592) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 936825696562053132) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 7674755349754201849888) (lf 3211543) (lf 3211543))) (node (node (lf 14966579351) (lf 1008918473160097803) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028256) (lf 1116998268757737524) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564843680) (lf 6272640659568023879692) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3473729) (lf 972878686393663536) (lf 3473729) (lf 3473729)))) (node (node (node (lf 614411) (lf 85764591550475) (lf 614411) (lf 614411)) (node (lf 10994520702000933650442) (lf 9150404801462079504412) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 50033081294923) (lf 9150566947541339553850) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676941) (lf 8191246162823429537812) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 94563771711499) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 981884780365135912) (lf 1450033) (lf 1450033)) (node (lf 6510223437) (lf 8486484170782192386124) (lf 6510223437) (lf 6510223437)) (node (lf 1007675) (lf 828755800259641370) (lf 1007675) (lf 1007675))) (node (node (lf 1286173) (lf 102263910219834) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 94566456131628) (lf 1531963) (lf 1531963)) (node (lf 6510321755) (lf 936836691678330912) (lf 6510321755) (lf 6510321755)) (node (lf 3490077) (lf 7305676355290286866468) (lf 3490077) (lf 3490077))) (node (node (lf 864779649745649808) (lf 126452897726550) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 141300197695665) (lf 8456421428) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307497435301) (lf 7969786150348663422988) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342667) (lf 936857586492899398) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286739) (lf 3539291) (lf 8191291225207982391364) (lf 286739)) (node (lf 15235113123) (lf 1035951066443415563) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 8486367065097252634678) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720846502) (lf 6051207677487115059220) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7526974222789667537028) (lf 1008892084880637963) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11068262641749675245580) (lf 8412634117704157593628) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 51132727140365) (lf 9150566950839874437184) (lf 51132727140365) (lf 51132727140365)) (node (lf 1007735) (lf 7969732112650693017622) (lf 1007735) (lf 1007735))) (node (node (lf 10537312389) (lf 112155286732811) (lf 10537312389) (lf 10537312389)) (node (lf 3959873587) (lf 1116998268757737512) (lf 3959873587) (lf 3959873587)) (node (lf 14564352149) (lf 136347898544214) (lf 14564352149) (lf 14564352149)) (node (lf 3195139) (lf 7453223284083444187168) (lf 3195139) (lf 3195139))) (node (node (lf 88521223348365) (lf 1116998269764829248) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559213) (lf 9150503889449974857772) (lf 12953559213) (lf 12953559213)) (node (lf 123160269373598) (lf 7969660049559096819724) (lf 123160269373598) (lf 123160269373598)) (node (lf 3178801) (lf 7674638259462424887334) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 774704900767809564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026932878448541828) (lf 8265123229802647207990) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121000009) (lf 6125039689778361270292) (lf 8121000009) (lf 8121000009))) (node (node (lf 1433745) (lf 102263909990440) (lf 1433745) (lf 1433745)) (node (lf 130303739076749) (lf 94561490010152) (lf 130303739076749) (lf 130303739076749)) (node (lf 936861435992506508) (lf 112158642372680) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958517) (lf 855785094336987158) (lf 958517) (lf 958517))) (node (node (lf 5972959255) (lf 8456142859) (lf 5972959255) (lf 5972959255)) (node (lf 105015777091763) (lf 119852807929896) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287348809) (lf 1117018060370149476) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178765) (lf 936849888300892192) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 126452897726536) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372703) (lf 981884780365135924) (lf 106115691372703) (lf 106115691372703)) (node (lf 141302345490649) (lf 8191048000041778364428) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440955) (lf 8781587019075087368230) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531652230) (lf 8412490002516081475612) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436416071) (lf 1008908577555415098) (lf 5436416071) (lf 5436416071)) (node (lf 129757540335786) (lf 828753600833699860) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 270353) (lf 136347495235595) (lf 270353) (lf 270353)) (node (lf 7449468967) (lf 112155286732840) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 1117018059967332424) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264583256) (lf 8781587010278994346006) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 120407194837147) (lf 1035927976698888203) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925158) (lf 1117018059967332392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 909808496441638932) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326231) (lf 8191327234213792120864) (lf 3326231) (lf 3326231))) (node (node (lf 6509830173) (lf 1035940071326973963) (lf 6509830173) (lf 6509830173)) (node (lf 106115691421873) (lf 123151745351732) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876195) (lf 8191102043237306908684) (lf 1876195) (lf 1876195)) (node (lf 3359043) (lf 7969930285327948841008) (lf 3359043) (lf 3359043)))) (node (node (node (lf 1663115) (lf 85765396856843) (lf 1663115) (lf 1663115)) (node (lf 11611234467) (lf 864776895194464284) (lf 11611234467) (lf 11611234467)) (node (lf 12175256455500754599946) (lf 1035930177333149754) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523735143) (lf 6272586621870053474326) (lf 8523735143) (lf 8523735143))) (node (node (lf 10134659219) (lf 1008900880973791243) (lf 10134659219) (lf 10134659219)) (node (lf 4362477609) (lf 1116992771199516712) (lf 4362477609) (lf 4362477609)) (node (lf 123709085573325) (lf 9150593979034708475980) (lf 123709085573325) (lf 123709085573325)) (node (lf 893021) (lf 8191120065332397817882) (lf 893021) (lf 893021))) (node (node (lf 51129237069837) (lf 1035930177937129530) (lf 51129237069837) (lf 51129237069837)) (node (lf 11585104751532957843482) (lf 9150404810258172526636) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321693) (lf 936857582399258694) (lf 6510321693) (lf 6510321693)) (node (lf 3227941) (lf 7305703376888051138596) (lf 3227941) (lf 3227941))) (node (node (lf 1008911880453079184) (lf 9060728918) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602264933595545760) (lf 1117012562409111604) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1062975421309026468) (lf 999900281742016524) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490125) (lf 936859785516154954) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 8191327255104513048646) (lf 1138821)) (node (lf 29140078370853) (lf 123153758814219) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 981884780365283382) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 828744804740546580) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 139275) (lf 1116978478555529244) (lf 139275) (lf 139275)) (node (lf 11068532859376786243596) (lf 1008892084881113116) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939107644646129676) (lf 1008911878103760960) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811059) (lf 7674593214670058078230) (lf 811059) (lf 811059))) (node (node (lf 5838725143) (lf 119855827861556) (lf 5838725143) (lf 5838725143)) (node (lf 12550824099) (lf 119852807815208) (lf 12550824099) (lf 12550824099)) (node (lf 14497235092) (lf 1008926171754922074) (lf 14497235092) (lf 14497235092)) (node (lf 3293443) (lf 828753601639006240) (lf 3293443) (lf 3293443))) (node (node (lf 720662262378037388) (lf 105561572507659) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356244535) (lf 1116987273641639980) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 6272568601973985820684) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 882806693175001126) (lf 3375413) (lf 3375413)))) (node (node (node (lf 106501) (lf 3375481) (lf 106501) (lf 106501)) (node (lf 56627600613411) (lf 85766739132444) (lf 56627600613411) (lf 56627600613411)) (node (lf 56630687883331) (lf 8486511180285328752694) (lf 56630687883331) (lf 56630687883331)) (node (lf 991273) (lf 7010483405318030360596) (lf 991273) (lf 991273))) (node (node (lf 1695883) (lf 9328721960) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486540) (lf 94562832187432) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 126450683002952) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 972878684648833046) (lf 8121147447) (lf 8121147447))) (node (node (lf 729109) (lf 100064618414134) (lf 729109) (lf 729109)) (node (lf 105015777091735) (lf 136347495612456) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401673) (lf 693631316683603980) (lf 5973401673) (lf 5973401673)) (node (lf 3293453) (lf 7969849211738563002400) (lf 3293453) (lf 3293453))) (node (node (lf 10805829787) (lf 136347495497739) (lf 10805829787) (lf 10805829787)) (node (lf 864796144299327662) (lf 1116992771199516724) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 141302345490593) (lf 6493974566855176880140) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211583) (lf 7969786166841337839658) (lf 3211583) (lf 3211583)))) (node (node (node (lf 335877) (lf 3383707) (lf 335877) (lf 335877)) (node (lf 3288670247) (lf 85766739230748) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 102263037689914) (lf 5436416069) (lf 5436416069)) (node (lf 893005) (lf 855785094202769428) (lf 893005) (lf 893005))) (node (node (lf 5436088337) (lf 94561490010123) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 125351036878888) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 136347898544200) (lf 14966972619) (lf 14966972619)) (node (lf 141303956054201) (lf 6493974574551758274586) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 120407194820755) (lf 864793387331960843) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653868811560468630) (lf 136347898544168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 765696607303057434) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 7010510435711887654948) (lf 3244315) (lf 3244315))) (node (node (lf 87046201075363972919820304) (lf 112158642372619) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 141300197744825) (lf 8456306740) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007363) (lf 7305676342096147333132) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 972881985465417790) (lf 3211591) (lf 3211591)))) (node (node (node (lf 81000833945388945089052676) (lf 837755296490422283) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550758563) (lf 8412580074508629049372) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 981890277923422272) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 6493974572352735019030) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 1116987274916986924) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 102260353220648) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912791199888) (lf 1026932873683042380) (lf 114912791199888) (lf 114912791199888)) (node (lf 1941693) (lf 972878684917268506) (lf 1941693) (lf 1941693))) (node (node (lf 51129237020685) (lf 102263642112058) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399583387) (lf 8265006130714777223212) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701915) (lf 5682263784414951669772) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 855785095276511268) (lf 3260711) (lf 3260711))) (node (node (lf 2885984291) (lf 1008926172627337306) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 123153758814260) (lf 1597507) (lf 1597507)) (node (lf 7449927751) (lf 7453367388276404027404) (lf 7449927751) (lf 7449927751)) (node (lf 3244369) (lf 999917876880851032) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3424613) (lf 1138823) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 1117018061242564708) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940559313576148996) (lf 1116992771199664182) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 991335) (lf 7969669061156398088212) (lf 991335) (lf 991335))) (node (node (lf 385035) (lf 94560953106443) (lf 385035) (lf 385035)) (node (lf 95119232770189) (lf 9150566931048665137180) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 1035933475868033088) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 7674611229068567592982) (lf 2023635) (lf 2023635))) (node (node (lf 819742003734659206) (lf 125351036878859) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1387172460461703188) (lf 136347495497768) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232775721031) (lf 9150621008329054142554) (lf 52232775721031) (lf 52232775721031)) (node (lf 3482023) (lf 828755800662294560) (lf 3482023) (lf 3482023))) (node (node (lf 846764701413179532) (lf 9328836680) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 69823216672815) (lf 8412724198492798189612) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332689952801) (lf 7969669056758351577100) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506485) (lf 972878685722574886) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912192706764834) (lf 1035913683047612444) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12027736550504854511682) (lf 1035927978309894198) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906463915) (lf 7969714097152671875092) (lf 15906463915) (lf 15906463915))) (node (node (lf 1433759) (lf 119856096297000) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 1008900880973791272) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 1026940568519524424) (lf 7449747535) (lf 7449747535)) (node (lf 7986798679) (lf 7674728322658879438870) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738724379) (lf 100064618528822) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802102669463) (lf 1035947767908483112) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901705) (lf 855760903269236748) (lf 8120901705) (lf 8120901705)) (node (lf 3244303) (lf 8191237162221244547104) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 9329164360) (lf 10671579287) (lf 10671579287)) (node (lf 860289795624386718) (lf 1116994970222805044) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 141302345375905) (lf 828752500785184780) (lf 141302345375905) (lf 141302345375905)) (node (lf 3350935) (lf 999900283755282474) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 401449) (lf 1026906483658752028) (lf 401449) (lf 401449)) (node (lf 5973352521) (lf 981886979388653626) (lf 5973352521) (lf 5973352521)) (node (lf 7315497005) (lf 7453367392674450538516) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940557) (lf 837764092583575563) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 837769590141796392) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 1117004865827684428) (lf 16040845519) (lf 16040845519)) (node (lf 136905708208312) (lf 6272631660065350516762) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 8043492070650799079562) (lf 918836583665713163) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136352328261814) (lf 94562832252972) (lf 136352328261814) (lf 136352328261814)) (node (lf 122060489244826) (lf 999883787524096026) (lf 122060489244826) (lf 122060489244826)) (node (lf 3375389) (lf 8191102056431446442020) (lf 3375389) (lf 3375389))) (node (node (lf 106113677893777) (lf 123154362794070) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557171377) (lf 119852807929908) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 8781415867995595816972) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 909834889216999492) (lf 3342663) (lf 3342663)))) (node (node (node (lf 95118293082253) (lf 85766739034123) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 918820090991411228) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 1116998268757803072) (lf 14698504387) (lf 14698504387)) (node (lf 909393) (lf 7674566193072293806102) (lf 909393) (lf 909393))) (node (node (lf 14161240211) (lf 100064886702132) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544912) (lf 1116994970222805032) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 1035947767908483158) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902529086) (lf 7969885237237047148570) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10478164980977407000588) (lf 918839882200645643) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 855787295844221098) (lf 864785694911365164) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825364451415) (lf 6272559594774731063308) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 7969885242734605287460) (lf 3195179) (lf 3195179))) (node (node (lf 11208532131) (lf 1035947767908483083) (lf 11208532131) (lf 11208532131)) (node (lf 6644392003) (lf 136347898544180) (lf 6644392003) (lf 6644392003)) (node (lf 131407143526599) (lf 8191246158425383026700) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424599) (lf 7969930293024530235454) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p35494 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1efc3f3518f8572463606e8300a31701ac0e19184823f014c0dc833b023d46260dc80c48e8302b40588594814f1d04053518781ca133c062518581ca460e26880c4a3030b64180517f80ca43ba8bec7d50e4d45ee033871922bd45e63aa87d68e7b029c3f1873ca2ef0ff423747798ef2029a868c2c721a145d63eb87e3908a1f8a8b9c06d05a6031239dc0a70e76210c393805d000a453a8b8c007087145be02982d5018945b622c84eca2cf06b40319166a2d702c406182fca2d313442ca516781da459619390eea2c700dc03c516181620c028a9c0d10982454a8afc4b907fa4576228843aa2b7034426385fb22a51cfe39f80a6a1af435c053473f8e7e4566395805c8e8b1d140535157815a455605f82fca2a7097c22a8714a2a31cec053514f846208f28a3d147014d20c642588310d3545361cc8adea29716ec27d5149809604423c9c72b0f251de63bc824087471bec1d151478e821eee41187ba8f03204c3c0514581de4502091c0510245450e06184faa28301440e38120a26f06b40319136a2770144077913aa27f080415b513d80a244ee0dc81208fbf1efc3ef513987a60c0283dc18f20f544de1d081430f7a204c3ad471b8e36029a89ac201044d43961b480a721ca050a82bc0a709da415c39d5133a23e0f2a131c36904c544c62b385010aea1532897c5751a4520a60298828a25b070416b83baa24702fc891512b80ca098a894c2e90795449e1cc83c4a24b21643d6c84b0f59448e0568300a2430384180444180aa133c20184408e6f1e044098736a23f20ec3e2511d8de220e44258848a237109c2f7511980a203bc091482985aa20a227ec4fd0b49445e42c88079096201a88ac2ef078920ee41e883a8e871d0c05350b19002207442e50758d5e0c2418f477d8efa41d417947aba1621eaa380c6bb0af61c02889c309063944460e083bea21f0c3c1ce836ca1d3036c874485590ae215485d510d89a60312885c1ff044d433e05680b3219d44163579104a1a701440e290d2a20b0c2488250e384ca029c871877ea21307e42fe82428eeb20d43ba5107838a0cdc092472b906a1caa092c051024943be05390ef0235441618e90a106d9440e42b87aaa203038c2dd81eea1ff03041df4731908a1cc287ed0c50e011c9639288550f3543b603281f921f209943b990eb908a1dfa3bcd0ed0ee91dc60f183f48e371cec421872e8e331f7c053871b0e891c363b887790e1a1c6439387dd21d51f6639f80a68e2b029c39d873f0e1a1c5439387d921d743ac02e50fb906a1f6287cc1f9047943de1fe8527087d43d603a82f30e6243ce4228790a1e301bc26680c48e9320d43a450ef8e9243b641a873ea1d7001c21d50e980d2063c867475990461d6286cd0d90ee1439e42187708eab21143aa47d590861f52872c75521c7211439e50e1828a1c463aa871121bf1cf405350dd87b20eea86bd0d70e8505860358160a1b70efc16b83f48eef03bc08f474b8e96208c3bb50d990861c9a86bc23b21ab1c643bc50d3866e047a118c779014e1c643a142298452006c118416580d60592868c1f90475059607b81648f1f0bcc053878f10861cea867c0450119433602982e1105307fc124471f8e3e20a2865c05508061112864c01d0062089a863c6ff218b21543928847908e1bc2861c06b02c90ee626d85c0876f0ee405f83b68f5303041dd47238e461ea2850d0a10f55082e104820b0d5143062b781cf0b4942fe04084b4a17b04fc0bd50bb8d661e6a3ccc84b0f3142e62818516a16f072485483baa14f1bc42d390a7109142d6363870706b21b72390c81b0e421f241e350b3a0c600ca858c7250f8142be35e8700a15b07541e350ab8f821e8e42b87a2a153030c2c950a79096205a852c1d3078d1e6e37187008e3b1e6c1e3871d0f89428e42a90a190ae1e5a84fc31f20cb1bc4832879a8d9f1aac367509d82320caa402c80510ae1d7a84dc0fd0d514266406881d0f65425e42b8804a12b078c2e450938e3a1e9c19547fb90ae1fea848c763211f20f43cd508d8d8614cc845c1190a55422616e8278a10f1504842c7050db1420e3318479095942062d184fd907620f440c44f389e602c427e507f8d7a0e6c1944203840608041c2507d81e60442829c40b20a541ee0778110a0f31c143705077822200b4116507590861e3a839c38b070941c61c786f8a0df02c406081e8a0db0154220506b8fb641a6411874aa0cf02dc05e8032a0cb20f4426506384060814354506180aa1354220505f89be0312710ce6d1c42148c73346df837a16320f8c6c50dbd07ae0f880ad03d541762da905b89a213ea82cc0e107ca0c0282bc8430fe5415616c8678a0a701bc26a84808b7f16fc37c504f8e121be22c7c06f080a413a221c0550806110a2c5c58f0182162a828c1bd0b6a13442c8504f89361334240504d899e1102825c6f1078a212442587c2a0931adc29e86cea08f19ac822c3930df1410e1c886f8a083152c378880510ae211a81fc20704f140f637285690cbe40ee14890398de21e24415884ea06f19ac37c50358ace1532819c0f501fe0662818c837205f215c42a502d8d561ad429c86cea05703fc0af50298d561adc36750278a0a141c0195025840e0b6c12850238ace1b942ba85010a95408632b856d0921407e17686590521407627284e919dd) (ReplayFast.packedGroup 6 0x49b60318065071649b2946c38b11e54a2e0f081db01894a26030806507220e4c4c688f3250f0bb4149528587161be2941c63711914a063f8878d052949fe138864aa4fb20042a8527b8de21a3c3675279852a085c4645277908e0c248818370a4eb0e2437c5273871a25c2938c27106fd49be3f6880aa4db25c4935c92524d30c241b8525f80ce018492f52678d5a20ba932c56d24c7198c4e75261852a0864464511da23a1b3a92fc4e709294976031806124b7074c0be5257a262495c404525983960fba92bc83b0d9d444616e837b222149563ee90fb21aa1f64005823ca4a701a406d80c4a4a30064113524f8092023a926c3690749492e025822ca493097c923c3fd08aa45f621d917d00b9460e0de80e3230541ae293884f20d6046a922c03d01a2097c22e805ca4871754324524185860f0c3a183f3074148fe0df80f702b948f633584b2a477155c8155239816217548dd523785ae0bf291ac0f1036e060c0ae5233819a010c2468078a3b719848ed523182ba058407f855ca45f0bf4916c0c309ed435e03182cd035a435a915c1b907b207ba90dc12324364132914c1c50241469e2ee91a6a44f15142c652258b5a488e26885928bff17fc30286a8a44315142ca521f8a06158a90ed0e90556485290dc333067e4866207840d0d510aa6874818f05560aa2872c0650592439286cd0d90479485e024851c85530aa42df81eb242b0fac1f186f8a427133c224521181ca0c02907c051038a0312906c82b241700b4088520987be1be2903c32502494816331864ea40742ac1e252018cc6410a8ffc5cf0bd147c61dd83bd071a47c28fec5670f9d46260289188a3f702fc0f351f981ca13da8fbc3d905ae44828fac2ab0df1050e1b481ad028547ce1de91f186220e128f7c3ab018947b616b81c92309417e0e4905ea3d719e48f4c5d50c9d479e1fc8438a3cb04848f1c02f20d9478626f91baa3bf136c224505f85ca417a8eec4db088d476e2e7864ea3b3175430951d78806475626d906c84cb0a0413251d386120daa8e8c48d00ed473e21780310459473618e87990f860f128e5c5630b29472605780ad07750ab615782ad0df1471e8818846a38b100c83651c3806210ba8b8c7e10e8a1c9c3ef917100b908163318204a383149c08d51bf8406089a8dec167022146ee1728678a37307242c651b786ce0eea8dac367076946ce37c8667045146c605683bea35f418c11751ad87f210ea8c3c66505650ad626e80c485630ad437b82b0840b089c102864ea2f7195440d517785ca0eea8b6c6630df11a6e3fc869aa2cf0714092516381be129c04847378cca0ada132c04103ee01d439b82648efb019413e81f70ef94576378915b8f960f1a204c409080e1aa28a9c047055e12ac048515185ca0ef2887c849101a168a882c2c104a643f60658041050e43b287bc0e309e943d63f7884886ab03bc090434d869a1a841aa50e180ce43823bec2bf0ef943b603090f4a15f1b8c87e507780ce454a81ac2c122b54086260917a84c70194131485781a645b2429c06722ed21461669166909f130c87b484d809641da425c055230d211625d915c908701848b1483d858e43b241ac6e7220920ce373910e9057012c11348258dc642ba2a9c6e50aa5153e372854e8a971b942a545e38d5a178a0a1c063028501e6030807884cb0194132414580c605120a4c063029101d6030807488d7019c235414780c6051a234c06708d111b6033846c80ef018403b482389ce4082190c6af06410c7e357831e86471abc191431d8d5e0c72133c06504cd11be033846e8dfb1b8c37e436b8dce0daa2a8c6e50aa11536372854c903f1b9481a43718dce0dc21b7c6e706dd0db6373836c8dff1b8c37f47038dc61c0a3ffc83d0ffd1e9e41e87a68ea720f43a9481d907a207a40dc84b10651fae42587ea8f0b212c3c2476190961d82389c8350e251dbe41a876e8fc3210c8a847cd90861f823e5c7cd0f951ed63e687b48f431f343d0478d8f9a1e323b4c7cd0ed1203640e881a9003207440647f9903a20023f7c81d0fdd1d9e40e87668fdb20ac3f6471790ae1c5a200c85708011efe3df87f88fa71efc3e9481390262092408c82310211dae411876a8e1f211438747d1908a1f423b6c8450ed91bc642986f090932144378483390921bc2417c84f0de11f3e42686f08d3720cc34d4717905e1a6a200c7cf0801004e38b80128e271c4c009470f8e1e004a8d5c369035a0b241d051138d5e444a898c6e522611c063718700a11301b4844507d809641f2826c05520994176071905c890301bc240409580d20252048c06901210926029824884a3014c128424d80a60932125c0530495093e029824e84f301b413c503f80da40fa093c051024d023e034808e811b01a4046409380d2024a090c051024140ae035902a82bf01ac0af415d80d605720b1c06b02c5111602a8444888f0154223506188164182812c05320491df63be8264a353199c37c477780a21dda8d3c5db006546963ce878990561e228d1c1b9024943ce16180d507860bca3bfd0f30efd4686384919f871e40da8a3c66b095915f62bf857d228e0e928cec1bd0b6207a28cdc5b103d5112602a8448a33306f42ca51978b6246560de8592a32741bc2c947bd81c613da1f9c8130f790fb61f986f507d946462bd8b908fcf)) (q (ReplayFast.packedGroup 6 0x382c1ea8e18a6331b0c08c8e1306554c5e7178e0d064e095c71b83d31c65382e7058d7502d6383248ad1c7016a00a4124830f00da01ac48a831f0f2e4c547098119064e277409f8e269c27384c1b48e0a922b01ac48d8915027e04647055315861e1e8c881836d027e277484ec6c321394c4e037806b243d4c462b386f09dbf01a4035819a9b4b01a4036806b1b4a3b7c13f8ee0a61f0e44034806d00d60ac41f2819aa38f02cc01381269aab1b9c036806b06e235548e34e2980d201b40358da71daa05c4714530d856e02d40548300a48f1304923530b802e00a41165309905e1c7c344530780de01b432b8655139b476c4e65093a126216a4a6c06f00da19744a6530589f612c27dec309213d25368ed894c9def01b40358ef71f7a0da47eb53038e3210e2980c2db040e092a97fc2d525f14bf60248090851b1abc3cc881b051a0c8a106c20d041e1aa297dc065057e1d0a97cc1ff049513e62c980ad09f145d626083fd087e45d423752f781c20f9417c52f5898a0ff42fe843ea5e70b340da87d8a5e31ae437f52ef81c24bb60dd80c4a5d70f9417d52e981c24b9e0de80c4a5cb137422352e385a60bf214cc2d305324b86100827890ab215441b52df890e12146c352dd85da412a96dcd8f026235d296cd1170a994b5e07180db1b194b562a384689d83117c22c8ec0a59f203442452c980da0b7406252c38cc6192a074c0e901da35da95fc0fd21854ade3878728a51b013c01952898bae4a0e36486a8a4f30bdc1c7866b01060ada3bfc2bf05e61dfc895526b899217dc21d5267837e03dc09349b189aa26c2932c1c106f60b741da526386f64222930c39524b309841bf43038556037404842fb860602bc17d4eeba11e1f12514c2b3055a0ada511c3a706220dfa50dc08b033d283e5078adb0c5a2fe2507c6370c522b5a4ffc39524b127a62d2898d901a2172464c7070df12256078815c8643263419088952506288c514806300c223242968541141e27a42bd81cf218205f44e7c761102d263619088952506288c2b78a0f0a822322190c3211191253e35185e886430c844ff9283144628a403180670a5a273c4c683910e0e286c50785670aee4a8c4048801100e1ffc42e88170b4a072c4f485010e0242341ca894f06b20fba50dd2830a82288a4e7d2831446273c2a08a0e939f28a4296806300ce159c2bb92a312e3201c40b81d50b490c869418a23139e0c8437c8705141e1c1c4c688c9143625c40aa86d700c6140c2af856309ae164c0ea81bd1db1286e514806300ca0e641b787b510be1c044f4492584e2369a479c2dd07790c86190866114350c8633283208927140c28a432191e61ab43298a29139e124c081928314461b8c775878d0de2499450785410a061454492841706413bae479865324c1273e031806507260e34479892512e20c241b887b10f121964944449389263bac50792bf259d124e9418a231452018c03289cf0df21c1c249898d033a067c0aa81cb12e20e641b787ad0f864b241e449cf8ca6273c7758a0f24be498a775d283144635662a090b8939f194c51486e30fda19849334493a506288c514806300ca1c143838a0f131a124c479808b139e195c92f87e9220635640aa92c289274a0c5118707131a1c145078a290dc60184032865905da0a4c3c1878b0f1a425c3f786f10d5a124c50d4d5980c6019c0328d5908f2198c2b185611dd61a8c32482df1abb137c33c4d599452165c371806300ce01844e7865709ce12543f788491aba35642668e0781be13e24d8c40b089123264d89283144623243828a0f09d249ac51485150a064adc4ff89e9100e159c2bb852f255123264648e0711e549b633486f8919323249684e07a4d6381c50d8515256e202c3c492789c0f4b5c464ce070206018403288c9124a4a343ce87970f12440c93688f30cb2085c14a528da0ea0c8c4b88217251949ae9358427259f286c31589b0a4f3197493043218cba0184032821d052a1e1c847881d06421a5c2f1526b9c0e4a0c511806100ca273c2888657259e15b42b48571141e27fc44a8705124a4b4c47992d524d61e0c93c526ba506288c382910324d64b5e33086f8a5ab23cc492804d00ce018450d842f043a00c4202822f0ac606246e152d387264b4633286f8a4cf499c50d526180c2019493052cf882e018403389cf0cae125c3f68a290dc62494966c6af105d4b2e24d84f29c0f381c4d852c985de2322963c0df0121421618387a1063940660e585c49c0f42e44ff8a2900ce018428e8517256e27a4403857f102e14dc8428a0f0b16159c2d190191c0e138c25089cea10b1a7c941908514454b162b385a4a56f28a4031806709fe140c95b89fe8aa715fc2a952738a06146a935d26b24e54b0e4b892c187320dba950c06100ca4a1a249c06700c24afc950851b082e109c4d889cf09c6124a95fc5670ada27fc4e78503257b109c28d52bb8e12170295cc30707360caa95bc5530afe27a295ac7af211e41d2959c27120e54ac62e78648a4d7018c032926aa55f078c1f752ad88f21572955c76710914aa640b85a2a54f05542af52a58cfe1bf2951c5770a9d4a86031806709fe140c2a889fea53f1a641b8529d85ba0eea94dc4e72533195c24a5297821e146a94ac5d30ba200ca92ec56f24b94a4e281855ca5230554947c5030abd) (q (ReplayFast.packedGroup 6 0x1fec40a51c79fe6456605e80ab09f5442e32286470c194366160914e8e1b1c3411e5071a1560f1a824c0fd01e606627b2c38b07013d5e0df81208fef0b3c11e44ed89da45643fb4519803a00940158031204e146277bc4dd08913b9e06080b103dd3b8e33a85d50c193a962508ea3880a12022abc557218539c610582489c970e3437c4e2b8a8e0522714c1ab01da046a70cc3d507c20dfa209c4130d51369605580a9080a01340194d5f858e090a6aac1b10235288e216804b0bdd287e0f284f10b8d28661c9819b033e03c48614a09a516171a501c389144527ce7248e4b0a46383a4f1c053049600a40624805900a05f24eec70920e127360dd92c89367066c0cc80450121268e23c84b2893320bc3f6849892eb04340cf494d8ace15dc2a5494b8ada43d44114947872619ac04582b692830e6c1e3493d8092025248ec06f00da47a2468c6af1399232e7cb844d1f312226455891d111223fc4658a250c462342444c91d1112232e31b861f1195222648e893d1112234249ec6390c4626ca48ec06f00da2474362893511a218b48ed8a1e923b247449ac6370c6a22da48ec8ab11fe245646886391371243636288ff8e0e1b6a45dc7cf211e0c72102c205117638644ba48f1a1b20172474cea51f160c9c7e048bb91561c1c44dc8890db50a163fd852a840b22ac1028709050a1b74444c0b7016a01bc036869d0d8a279236ec5410db90a161028915050a22ac47b889b111201bc03691db0cc6287c32785d513721874512488980d201ac4ea80732626280c09f8da890eb0a1c6e942059156081445d8875072202dc059806900da01ac989819b11d216346f78ef91f7e0da413f8fd907b23f2243ac8bb040a22ac9898889016e02cc03589dd0b1a21d245dd313040a27744f1857713e50816102857311762376037806b0ac1081610288ab238e02dc05a80b3077e164c036806b1df23f641b481191d4522ee45d89f70af6282245dc5750afe2862449c1191d7121d609f8ef890db00a41244205840a3d944a588dd129a1b9c034806b0ace21b443a8391033625040e5857511fe14cc357888da59e1692436c13f1296159c2a288dd129a1b9c05b80b300d616344a091310aea20046af8848840b22ac7b2891510ea04fc10288dc850b22ac436888d11760a1443a9313128e04fc102c06f00d2005c036806b1dce36a40398281127a08147714285a38e22ac436888d1176224c47882850cb24c4c48d806f00d224347ab84b3084e18a44fd490d8d561b9c37887a11b4a41d2142c6ab016a01a4036802900d615ac09f830f0dce3b9c6d48e71050a1bc43da836d064e092477248f190da22348e388ab1176224c18786ab0dce01a400b806b0ca623c42b5813f0de235546d48e710f6a0a041b68ee3064e442c77248f1a38e22ac44688bb11264c4c05b802b13ee23c448685bb13ba268c83681191d66114475a490da626243477b853913b92436989839513ba4c5441b902c91e31bdc3798934912701bc0368629112522ee48a839100de01a4036806b033a040c48e90750f4221048ed8e28911b21b447888bb26261aac373806f00da24344468567209220e440d865d1127476c449490da626165c35586e700d201ac1c8819d020638ac2b3890d103620e4824490d816e02a403780690ca6197c982890c9c571aac48d9311209122ee2cb8875072222ea478c86d0d561b9c2b788f1129a211c9899097128e04fc898894091e321b431488f093cb19e432848f18d6e15bc35586e700de01b432c881b10721b3c29891db13c923b632c881a91b338d4715816b1b0521b646e88ab238e4c4c476806b11b221b409f8e71023223a246cc6ab00d201ac1c88915033a23c4081904911b24c4641c879920e94c3e18f930b8f4221043674f65a626251a7abc5710ad627127a8c06900da0adc1588669261538a6314902d13c9386631b88ae9c270c1c084831e9c170c1c18f4915872201a4035891491771b9c355894d11fe252c45d90750f421bc49898567128d36969898109123528a6716816b1af52736832911292d747ac3264967816e02cc037806b0b261582455c8ab06c124d605a80b301520bf41df83f0924301b4714892102d605b471849219c5201a40368d7f02d236d248ac1e303352436037806d0cba2732455d1c7016a01bc00b806d00521c1c12488ab07223b7c1f283d503c6243448a8903114e24d411388d912ce08648ed892092cf01b44b3493587ca0e440368935145124561c88edf03c61c1c034806b26261be40ce8103122924d600b8029261e19a411649158ca60c1c357831f0f42423c48a86e5126a1bc24b3cda512ce0da47ab82571ed9259e7b28e87064e3d4249ac5690ace198c4e449158ca61abc4b589f70dce1f3c2b686631389243649a88ff12961abc18488bb063e1e8437393130df2251c3299310917701a40358103033922ae45588bb0212229c02d890c9177220443448ab804e005c08891c700da01ac455887510f221c4187831f0f2e1e8c444830f2631220602d8880915722ac0138017022202d40148249238e01a403588bb115e259c08c8e111c16095c1f28e14917722ac0138017022202d401482490152471c059806900da01ac7098119122a07a470c9317117538660e789e2922b22ac01380170222356448a48ab9156016c49c4e139c26) (ReplayFast.packedGroup 6 0x1a5437853af8cc623929d6c6bb0df94eae28a891f8d3e1b62452c8a50cc218b448f53a985aa093a9d3c02d003208b29d2c33104994e8e1f281eca74307fc126423fa2fa08fa9cfc6a50c254e762e786610bd54e6e068870ca7331a9c1a9539781be024a386d17d0e1946e626f91b89abf07e46af53958d7e1ad435d8d30a727039407085c2a71718ac9c553918d921734306538f8c3e18dc58e536588aa4d929c6d38b199e18dc58d538b8c7218d45a7455781fe155a9c4c1f5059a08ea44ac1c3112942f62b590bca70f1aa420493858bb200ca9c1c3fb090a11a29c0c3bf077a0e241c2537f81fe156c861536b830640aa7accf5904ae4daa869c4d70ab2164252fc0f721a5293e33185db08ee1922522d37f14be291410d8a4e94bf085c10c8a5ea6ff28bc51e821d14614df60e283bca6f709c4159537985aa092a9bbc04901194dd60f489dd03cd1fde2fe87f6a6e71cbc3e6846aa6e31bf481886cea69707d49a552cfa59e16aa9b7c5ad244d4db62ac815e8b7316e437c48cd84ae2332761c3cb0b5639f640687c89c371a7c35383568a6b115429a45b3893613da29ace1b0a6a04ac02a80510b65386e29a8e7d1c3604ac02a80511d854da617683ca9d7b117475e4e7d8a6a4da40818e7c9d871184761536b84aa3dba9b4c1330a694d9e20b9272a6c71b649afc69f0a2d48262f491598d46146a29ac45d0a6901e614380789c3716ec8ac453588aa386c02a85351d7b11848024535817a02ac27d80551c36115429a80511d7a16ec0968f3a9c7717342f44e1b88aa386a1f3c3e72411386e02a8e1b26c6144c29a4e1b8a6a456428980550b76014470d812d1c754d461c6815e9e871e8419147918d6a1b3a29ac53508aa4d9a29ac45500aa014429a85b388c63b1229ac53522b215cc05e80ab00aa04c40968e651e861e442d985be8f231bd43c885c4a6171c2437c83e10b89399e22e8463200d18560fc914e8a6b115429a45b38cc613da29ac61500aa4d9473385350c2a16cc02a80510b6a118c9a850f9858e43e22d9c5b3017a02ac02a901708b6117c80490130b8a1e4498545b388aa16cc02a8463025a4d7a2d9c05500a23b14763845f0b663b0a9afd0170b6e3d0a3c8c021002a0644088476d8eda1e429a5c25321b14c8e28a85030b294c2e37c84a509ed282e0aa83110701185622e8e670a6a18542d68513141528469859074941701542308455200918be79d84511e79185602a84550a26402229ad35f0a6a02f405c84510b264c8a29ad35f0c2a02f405c80550a6a405c9a585148c2b18541ef8a111cce4da4213862f141514d630a83df0a6a28424efc7991c1514d629a89dea6d302f405584f50a264d9e02a936588c2118c8084e6788aa0154733936388c2398a733c05508aa399c0288e1b22b216b40988e648c2b165c30a53618b9a17aa9afc3df0a854d763f187728c2b185427480bd0156015422a846308ba4d7427d9010a6bb02f405580550a2613ec802461588aa18529adc7990645185627480bd015601549ad46118c2a1a74308535b89f6398a795c5131d633ac40968f2aa6b311347f04e7d80aa014473e812b1c754d4e35986fca63311e432451c78cd6022c25a4f8f871a0eea741c83911c71e6418e48a98e3a41d21efc0b907be02ac0f7935311523a0c096812b12f624248e38513116a238c19187990f864d32741c8a901720f7c05581ef1f1e02f405c80510b263a0a8bec011000a45f2454c4611151238e109821b042e26a498c88e2a64b0e3499253578ace42ba99ac45108b23f7278cc65511190f7e1ef8e858d8e0d6447f43df9152118449b80511e321c1c05d80ab00a6005401188b5266a3a4c12f825d1d223a141ef82fd26ab49b4116535380a24cf49a99355216a24dc98f899b02323b429a3c25504ae4d1c1f28f72a6ab02e405581ef26a64cf47c7931f1e9d4d4e99e88a9263e01542289016a6a33b140968f42a69f014c0288131027239d28e6c30723994d3617783ca9f1b148c7424f599eb2096c7c6534b8a0616329a4c39506ad4d1e02893459d1e04b4788534384ae04dc722534180a6014478dce99025a3c6a99fc05300a204c409b8e10a67b4ce44ef853b13354ce62998537134922a698f88a926454cde45c805b13354c8e0288055017a02ac27d901b1d9a404c229852313354c7e05e80b90b2522a605e80b90b2622a271ace35025a04cc70b4e359c6a04ac73c51c780aa38ec98f93389d2f090c3a5811a915302e40558051238e1b5499181ef06b245647668e9711514c8e029805126464cdc74d532380aa4c8a99dc12d1e654c8e09693231e8a4ce622a88b4a66f01540288ec708aa4cd612c88b4a6673ae40958e5ca663015402986c523b14cbe02a8feaa65b19bc37e532b87362094994c3c5264f1f2c42f4a1b8726286a992c155033147a68f4908c9f1f26940ea897a9c3b04b40998e1c9eb7423c40c4f198232266a74bc01500463d6c116931700a6014402d8937135e08e474b825f025a3e3c1f28f189e2b096412f8f14a647014c12c8f1ca6430e241f8531f80a609647174f1980a6096478c4f5b80a60974796c2591eb53ace02a80511d6604b479648a991720464454531d84ae09547b5531b916a24dc11c89aea63319a42f8531780aa014c98ac5cd0c253f0e12b8fc2a6230054011822ca3d3)))) (q (q (ReplayFast.packedGroup 6 0x15dca04548f8ada159c672548d843a086c55f525b8212073492d548b8d9217643545489843a086c56254878a023432a42c57f0aee341aa41d4831a2a15ac55254838ace15bc54f54798d461a7ca3c5481810e51fe21484b4a8fb062428d511d8d564472a3dcceb0ad23442681c6b30d6a340a53aca730ace29d2a3cc2470c2d51de352837e89fb13f436749ab860e04244d5817ea8eb140c28a90b9080a4f36026842ea23b44743e78693279951ce8308610a8e3085c5a2546f84322b52a36c31107620dfa5eccbd9152615b45524bd98ae215bc6774a8f97b215b42b78a8e97b333ac2b88aa094b329645ec857114b929662b6856f14b151ae027804b0a3542163579084a8d30e6c825546785d2412aa32c3110d8e1aa2a31d08f288551861888386a8bf0e6c8e6544785ce511aa2ec21b23992ad610e821b156939362bf8d049c93390472685fd1c91516e06d808ca3e7057c8f9838291771abc45d545984362b1aa2bc57b0df9515614b81750795514e0ea92cea8a30c44a27c6c906a551362ad86a89d073a0c814544b8cba4192a24c2170645511e0e583caa88b0874a21c3070639356e1c68d5a882710442094f439e861bc2a20c389119150fe0398496a87b039417c5085a10a1bc2a1dc38906220e9c1c05439a0720a52a1bc07310921fbc24b5435808e023aa16c307285950ce0e9915ca8630b9c15953eb899a170292dc39b27d50f263b487cb03a60e2c839837f027a0e5492d83c900e20b9c15b542f872a0f12a16c213063950ae285815b0abd4476357911ca8530c4494454278af62232a12c0c30779456e8ad885ea3e7057c8f9542386220ecc1bf5421a0e6507e1bf81c102bd3a0e1838e82a83b022415b541b899a13eaa0cc6c50c2d4d6e9ad86cea82f01bc81385150a2e101408680328cfb19f42d154158afe152aa09c6bb0afe42baa08c98d0b45503e37192cea81b073c53b540b81820ef2a04c57b19f94a5e2149296a80f0e3c464540581e20442a01c6ab0d5a2fe2a00c535137526d629a89b492f714d44bd53ff85ba4ff60e083ba9cfb39f41e552a9900e4aa29fdc7050df144ce89986cea7f31a6418e53f78d7a0e6c37f53f5820604f40ce50a1a142474a7dec6e70d5e3ef29f9c4050bd14fc61a893ef837e03dc0af53ed81c613ea9f5c71d1c154fa62e693e4a7cf074c0c052aba5560602996c6b926594f96362860ca7c7423c191535ba6b620e29f0ceeb07954f7e00e822ca7bb06dc1f853db85ee0aea9ecc0bf03dd4f5e93490a12225215642a86cea7ab10d473253d3809e12d29e8c42b279f08942f753cda11e0c7a978c66f25e14f2e21584b4a793084c19153c5873220d29e1c6550de1242629a8908a7830b4c18049cf83a616ac4e7817aa777449437f52778dce49da9d1c1d3259d13b606984eca493130492450e5835a4392876c0cb21d913e626884f8a0d706cc835524d85924932810c0d320414dee07093a2a45719949bd407981c248aa020c04100f1399e22a8e669c5706bc71551d1819a4742977c2d725dd154e2808552a547159c951525f8cae497a131c2c904c5214e2608852a2130b2c88453a584124e929c1c4b92705434e0e190d2a6db070c9b653b985b241627abc0f71ead4ed61cd8824a75f07248a848438192210a958c6612561155e0e18556a477070c91d503f85b640fa9b5c5670ada270a950c571138d4a062fe870c9adb05542b04d5b82aa355e2af86a70709350e031806524d1288626f82df018926ae848831e9317139c2d147f1a776229495086e5135622949dd92a11aae1b9c371866513164ebc24186f70de6019c03080650ab2356c6b68d431442024c3f880db01ba0dec1f849ab8cc21994329806100ca23ac4fc821d250226aa950c8a50d5e194c87a8a21914a4eec4d5c06700c2194c9d7849509c2125c20b925f276a1994379806300ca26ac2e4851d0a2a06f4874850326d636b431f8da693171abc329806300c2262c9dc866514421bc43b4878d254221ac9dfc1cd02f9288632993af27721994330806300ce01843718d57038648ec9e08497082e28843c58767113a05fc081851aa77319944c58573275e1abc329806300ce01849df92a1277220bc42387ed212e497c24b854f276a105c47589ab09254ee633086530dca1b9c6ab88eb02aa4ee29dfc5730d5e194c03180670f061e343c490970de24efc2a786e31aae281c6adc15512f1355e031806700ca356c31f8d5693171abc32986650cc2262c3c48997277b1b8c41753bba77622923f8c7f10fda1e349de53bba75e1bcc329806700c24f0c9dd93c49317018403288e1276e262a9e0c7f10fda1e349e053c78dc61b9450353c5892a13844d585c0a7874ed432993af24be4eee3f687f10f1a4eea9e0c6af105e28863718a20a77b19949de53bf8d5e1b9c41753bd8d5e194c41786e70cc24ee29ddc6af0ca620bc37186650cc22886030806511f24edc51053b980c201944b688df276f087414a49ab8a8219844d5862b0c5226da4d5c9ab0c6a28729dad3af0ca6019c03080650cca19844778a0d043a0a543c387830f16423c84b87ef092e105c9da851b02060c8a9dac06300ce13fc281855113e94ece0ff8248a75f19849d753b1a0720a4a9d7d3af0cc6272a9d7d3b10cca4eba9d8c65300ca018410e82950f0e423c3c686af063a) (ReplayFast.packedGroup 6 0x4282851c309060e3012824c1ef032d355e85193f683c319942e785eb044617a4027864f080a078426c806f072651f498f86f90e16355c2e786c50cee4c5c354803301e6412407e819d0abe06f49294d5783c219942e7864f0bd217ac027822328fa101498f84d900de19e405d80bf0066054c6ab556985de4caaa3ec40509b201bc1c984811d4a251c16c8301015603840198a1b01e2066a6abc5930abd20f61cc92f083c3173c332864f09b201bc01283930df2355c111822503c220f42f48405090255a43648677262e51f2ab4c5e9080a1364240931f00de19e405d803302a6157c2d79416aacf15a4a09556580a202e41dd834ca8fb0e4c945803328fa054cab1c07f033551f6a3e80c4aabb139494c547d829e162401991cd8a16157a50cc36529c90786045894708f20b6418080ad03c228626abc39305720acc03f9180907b009433283930df24fec2e7864f09b201bc1098223044a17a42028481263e355c41e8677200247344da947ca39b18d431b8af515c62c0c1cb91cca8fb00cc9458153021a0662800d00115b618e45ea531f89b201bc34f850b006602ec98b8678907b0e4c33282e7056e01fc2e7864f09b209ec9fd86f9044608942f4840509020d746ab85f30cee092412f84f70d0e3e7441e8fba9aaf13640378679017600cc0a9855f0b6e1b2c82486a8804b0e4c2e7866504e2192c012931f02aa355c1c182e5039247c29f9c4e909ce329298fc5cf0cca09c4325864f09b24c7c9f98480a63f00942e7866504e2193c037864b0726022c9e8894708ee0ae416c8223060202ac070803302a2066a012c5cf0cca09c4325864f00de557c98f802504e2173c332864f0c961364aad955d0d4201bc9e8894708ee535c98b9054804b09c42e786650c9e192c26c955b2aba1a9c1c9806f0902009420291ef0706053406282f528fa0ada8f7c3a923dd4c7eaad839302aa355c1c1931f20bd55860a68382aabf19944ee555d80de0e4c839837f029a05541d480c5004a1204a5983db128d556e1c9807f05ee0adaaacc49d0df1555e0aa85629ff33f1c7f886831ff1555628284210a29554e35c8d0caaa302bc05683bcaa9f2ea410e8bfca6931aec9a4508b8afe422aaa6c2d70779552e364860ea117140484553f98f424fe2aa4d511108d551e35d86bd1859551699386feaa871f8c3fa52d98d7615fc28092d90df955061cd90c525e113c627884ef01891c962b98724aa7f49841e253858bae4e129a4c7fb205e14042bf852b0f36044c9a4553d82aa0e02a9dc4210a3542c635d8119276a42c4295481d8cba2072a9cd52d226121563598854850b0a1441b481d8d5a08743e785e3903a423c191831d02061a5c2f1851aa4af14c492b51af809e46ba3c2c7850f8554de3e6872ea23f0f1c88f902caa6b54443cb5533a9860312a37c21d28dd54c635d85010afe4b643cd4cdb99b615fc6784d17985e0e6c68b552f964a15a459d5459843a5162a31c21d28c554b609e819893d327a43cd5459a8b22d9aa95c691103d4b3e27392ceaa53206ca93c7c326d1178e20b85e292e314cc2b391310aea25c28c8c577232154969da90a3a146510aa91c3072a4152b610e94ad05294ec617693b0aa4342b4a8fceeb063d1d463cc8750856b015415a551d82aa487aa4dc5010aea526c898551ba4321122a8cc2e31ce140c636790310dfd495e35a9256aa2f030427a551581f6048a8f4d1e90b45544ea4c9022a5530bb41758b068a97159c954854aa6130bb49845511a12e1532a87c1d5111954362bd932caa170bbc55e5509a9e6541e024819caa0b14042ba908caa070cd41bf5501a9be158a479c38511e60e02a7fc57f19b553f640d88590df9420627390808e07206c42c8702a9f70b8c12454f9860e427aa7bc5cd0bd90cae183832aa9eb07541e55081a1021b3aa79c199033a036c04852838b9a4a0aa78cb1f042e2e229e5c667010e4f2aa77c2eb052153b617483c4a60b01a403780a9016e4c12a75c06b003e3ffaa74d4d706fd539e38594b2a9c7159ca7154e582420d325e4c4e709d22f22a71d1310aea4aa2a70c5430a29537e26b8592a9bb14ec2998bca97e3536c5f8857517cd536e2bd857717bd53661c694d30702400e0dd8198a00318d431b8acc9fff0e041c1806d29ad3cd6035806d0705168605480b303de3b7a2cec5390a7e32ca2cdc59b2002168479c459b8b3a166c79a4f379e6e3ffc2cf9002a9af0c5c18c8032931715b44c554d5a6d61fc284fc6af213d534e0cc819d01b607ba93dc84124f553462b685671845533e25994cd81be13eaa65c37f0c861aa2a64c4e70ada443aa63c6b3261d53162ba92a92045514e29d9452a6a715ec298941126a5530e0ef83f0a9830c1418e54bf8d3e143436c54bda6521bfaa5dc21706394eb62bf93aca793040c9e4525986224962a5cc247296f184c30794b589ba41b2a59c6671c9552c69fb839b2651238e4718858a82b1404a0a54af8cce109c71d54ada7c61e1aa55d01f0f121f1c1e254a9842e510aa53c81b294b1f0c1e554a383a6524c0c0449589ce01cc24a54a18af64302a4fc287064552760e7888ca93720243ff908ca9331ffc404511da23a1a3c34a930ea92f01140465495a01e1134809417b839e05eaa49c6af0ec61da484786f10d2a0c7a4e7c56f139d5246280854aa813)) (q (ReplayFast.packedGroup 6 0x1b3c1ef435f822a15e41af89a50d9f26042bd89948af30d7c4ec89a503aa1a7c1af8573134a24c435886cf10721d843d688610af1221644292a712c515e64d286b10d9e21043e583cb05de250c2bc88b89287269436788410f960f2c17882ef078e0b0c0da88390f3214d402a805300a2029c3a2874320d21eec3ef90d5128641d4987935b060e0c341d293890af6187c6aa843d1d29250e0da87e10e4e00e402e4861a4ba2182498c35f134a285448848a38ada206a41fc981073624fa1afc115015602e40f786cd017a01442c9883f06be224e99d8eb8907f20fc05c81150d9a014c0108855072a286241fc115015602e40f789a5017a0154029883f0d92289c4ca859303aa3c742fd8f44907f045405580b903de1b344d280bd06be26542c981d51e6520de1c68380822b1ac44d29601114623ec498933d022a27bc50285670a0240b492b8839106e20fc09e87990ff62034846852b0b4a254c094943b20ea25da08ad33d126202f405c859311f6228c4d296010d9a04542a189e6822b1b341e086b1205a21549b8883705a21fec4fe86c91126422c08a489380a2224c4a149fd90aa4dc416886cd07821ac43658325022a19bc4fe4115a05a20fc40690c1106e1fec41c87990ace140492b85a50a5604540949075226d279e02a80531f62405c2fd89e70d9224fc4b788549d3714f44d24931934a580429e8931280125be02980511f620c9c7684931ac0225bc47d86b10d9e215441c87991d36580436680bd0172164c47d805112620e744b1889386c2224a498cfad12613a6e05e80b90b261a7cb0086cd0042005474d496f817a02e42c9869f2c021b343588021002a1b243678839106e1e64817896f1d374a9c0888e9a92df23ec7d6932d12dd3eb645196010d9a1a7c83a81031d37150c28b492d8f5a248a432c13f226121864308d43254e2192491c30906d923eeaff89a49147269448880bd0172015402980510b2624b42bd88fb1d8e3eb4997812d1e8a228c1f282571f9923ee4d28911125a15ec05e80b90b265804298805300a2580c74d8911125a15ec298811911f64dc436485f71245580e02a80530bf6248c308866d26e10a1642a8327050a1e4250ac57b125927664d28a150af615dc4ec55ff8a6a57fab00c9a50a6a26d41ef95ff933615ec4dd55fd927e15ec4a955fb80a60144352869d06a51c5e37383090e2d4ade95b805cabf3015402980512bef1b24ae686a506ad49c61c59270aad7173402a80532ad557d633491590bdd57ce93f827128ed49fe332927e934b14d44d255c78c125602926c1ad249948f6045923ca7a319ac9e8511b8cce446a915c38b2455010606580409347198c4d1525f8ada497aa52c6692b8d500e35794029e331ab478c5241834e49029a1c2552685527e145949ea7c34f8483a428b8dd20a2c14694a4a93f206c3e787c3211e527c1e555f18b4626343cd55ef85ee0bd406255ed8ad21f3aaf5d0bd2123424483a55e985b24ba2a8fd51f2b35579e0e9856f0b49396e72d812b1d6d57962bb8824a7b701fc9ed55e3809201340cb55e18c9640fc30b55df80d201bc25955dd80d601bc2b155db86721aa2824c06b00d202a40599048abb31a7c3508100a9d70e34035806d016602d48f894eaabaf174421285e8abab1a9434e8350a72b1acc9ca55d38c0e1aa2ae8c39103c6067aae7c1c9077557363648612ab27535cac955cb8a06141c86155c9a53a06ec0e0819aab27564c01955c78ba6088c2f555c5815e4f62ae1c1b72185570618a90c2ab3b567465055bf8376065aadec03302a23ffaaddc57b221d56e62b99019a0320f1aadbc3092b59566610b9598a98b159ca6255b5884a141428d55b384c2474aad8c1bb239207baad7c06b00da0e127d9c6f5033d21d67d988751ec5568e03795a29f6f16448698f6983920e026f3cf691f6e379c1408f729ed33da413e82871bb53da66e2827f1ed156b61cc836cab57488c2b051cd82a64732ad4c2d305b2192aa8bc0ad2a2d44d62e785eb226a569e02785e8a3a3010c8e855a58382430a928c02d24a1568e20280329c7f568c71f812d1c3d568e09581331d0110462088480a4530d4c914834e83c3173c0f04d01a90a34042bd8d148e3b1c7418e55539f8e095c7cf5395a72a554aad0c2e10495567e0a581990372040295cc6bd2571567663883971881566e1cc83c6ab3353b47759112ab2f11fc9585595829e157aac9c10d02a25362ac8c535263a22d2ac7c69f296d449636495850d5130266049124ab1b0e6460055738cbe0a5a8a6caf116020e5c5884af3842e4f5a570caf3229a2b8298ed573263a3d522cec53d0b39562e10b9112ab130d4cac3c0fb0d5144d62e7864f226a17aaac2c3132b09559602980bb2ac9458e0249162aae7096cab941e183c2192aac2c31500653e4e12c825f1f252bce1cd839d15e5560e29a88b4ab030b8c12550318d6640c29b8c6b326e14c5e98b94d2a24b312c1ce8c1086df0e643cd912506dd285650a8a050aea27baabfd0270066043428b557d811612c2abdc6a7069d4eee1cc93bb06dd55e632b92778d5e49daabbc39906d555d62bd8577165d55ce98e8f8a98130e6c1cc8c08aae31e9c42d556f8d8e51f2ab6c0f301ea1aa2aa3c6b32a8d55ae3628612a8fb0c541a7531f84be09647c55317837a0662850d1130732) (q (ReplayFast.packedGroup 6 0x73408481e71c4638c41b48e368f2b007c1ad8794913702d405480170052222617c82271ea51e5644d80b7016a01bc03686f312d5007e7428889003e02cc05b80a9016a3a143ca806d00d6582c9c086a5273e27927a9c25904be09747a956158cd22772b08c069005201ac0cb96111056144c2f85613862256bab08c3931dbd583e036806b062241ca9d1c56f27454e7e350939eac1b0e7485749e5816e02d4037806d13c9582e036806b22f30e241c1484f909e45e47155609806200bc18d5159884e456488d5607805e1424b02c56316521572a12c70b0b261b1ca12560387160a6c16b838503820312a69c39329a529d653a856f0ad63222b00c38b2c0209b4a7456018066056c7ff447188e2161c2ae55ff8b9e00bc138831924fe476c83984d902b61202afec06d00de476a9e7c669085a4f3aaf4c271071648ac15c80dd011d55162e9822322350c361cc95452b35041e1868107063d55ee2b7881aaa670b94325552b89b246eaa46c4e917952fce2ac86de96c72b545f9821916c551c6a469471173d548e0aa943aa9a757bca9954cb83c61712927c2711405129e253924ea98f038415d544d8caa195c66e54018d920d5a9f5c66527371754325422b84e209dc115538986fa48eca6553718dce412a9b6c34f06a60714ac48120912b158c44a855c9efb114c7be51c38036470a99ec04501294cee0228033021a025299cc667084e17a2997c6690bd53da621385149adb137caf4476d88f235b2185c4df09ae490a179c1c31ed1087e185831e83ef034415f81f7007609f412d82f30eda087a994c6f703354b1601880290046006c1c694e8a54b07fc9255281809a145292bc39d061e0daa83ed44d07093f4e332827107060dfc35280fd26da193a436c04b20fa04440ad838082d33f4c4368168a3f3199c2f840f581e203d42af4fd382e205a264fcfd30bf63e52624c69f2af5303e64f8c49073a303a8e0c4c9250146061f29180a37b032402e50dd899e111a85dc577205e425ca9586fca1274c9c4a04ed98b82038c2e24db99b7235f2717d1d90cf1389e6c08d7d1aee35e46c48d8b21a2068c06a84c121aa4bea6dcce2702d638ba0b4cdb902d236a2436c16d1db1187e30f886d169e18645a94bf9969e2b6c10e8ac49767085c10c8bf88c3f18dc314861f16992db68498bb3042e2db2849c21b04322d62436c62d0c4634aa3cac86d01891dae12b8e9883af075c3b587949d6f04e40968eb6a11b04e40968eaa8a7b04e429e433d849e092c19e820aa11700ac21742738cee09cc3254feb8e8203127d6c39103353cde10682789e6707041bd92309e0b0ff42a3846e9d3716b40e385170a0e048274ac54502bd1e4e3c982f29cdb10bc01781109c43171426891f89c2b196432a8b849c0f02b406084f694f3006453c4da7861e0db2594c1c302b92a9e0e3812495472ca40398ac2845f013c0198425045d29f603280631b4d1dfe0fb827d0efd29e6017842e94e304a46c14a2780ca0afc13e878e8fa71f4c39c4a15872619949fd4a119546075453c4a058c562a124fec7050b91166e2cd8f3693df081c16d824893d7534c0dc819893cf495421d89df801a00448a749d9a5e20bbc99449a583aa073c5384995932a325c0e78a7c932b07540e68aa68d671984359498f899619ca4c0c4790ac525de171824e92df161c9f5855c92c715d4962422f809e08ba4a9c6f31c75252e33188c88b07160c053494388fe157249fc04f2b4524c624f8e06925b205c42c92a50b45249e0288fff01ee00ca48bc2c12735244635e9093104923ee3318e4a919b06ec86e48b98312057a44bc20b0499221626083fd0871083e13c820f0c91218607b936c87a30f741e886f890ab06cc8e0483f81be133424f808f003a120241cc133025a3852359c5cf0c9515e649687c28a7b04b474744fd8d6a28421efc10324e50e862ea927e822b04542a189a52bfe0f7a1afc6bb21261c0208ac3a1022a02f405c859306be0144768812b1cd90e8674d89a509fa14cc08a83a089fb500408a80bd0172164c27e83a1874227aa27ec9a500aa01442bd8ed1025638821d0c3df06bf42e44ec4115822a5002142c6571295045605e80b90b2604544d2835f13b20f7c142891113d60e8449f84fd020642ec4ef885889fb0e8449f853d12dd0e86359810300a601441d0839506ae0c444b1853d14210e8629e8854850b0d7c4ec80bd0172164c14280bd0172164c1ef89a50156014c02883a10a663ec4768812d1e9e07bc1f288cd1fa10e8602a80511d723fdc2918fea850b008400a91bd0af2008400a8111134a14c40288ed1025a1aec4d2853100a63ec40288ed100aa405c2928285020602e40558f4f03de060c1e08f05035603b427e81450eb621541f98a11059a0e8227ec5310d76159c27e45798d760f7c4d28051124e245c29885671da204b427e435f817a02e42c988fb0af20f7c281855f134a014441f835f112e4ce40c188391da120fe29885030abe01447688021002a04440c18839825a3d3a2bcc3df0a06040c48889eb06be221474d8309298d0d7e0108015237904564d2811506be14b441c86cd07be1b1c2bc89d92bfa42e4081853313de244441f952290730d7c74d89b48d9f4c9cacd435f822a0d7c47d80bd0172164c1ef8579134a02ac0f781d506ca3cca2bcc9a5131e) (ReplayFast.packedGroup 6 0x2acc0d090611b16019cb148d9323023614ae38d75296a00bc90d8d82ab8f0b3419387790be64b928c0c1bb038a460297bd1c51b0d2ace97b8d91098e2acc6c452f7838e06f48c0d51f1ae92ace261962c841319146c540e981d202fcb0f8d8283e73b0c6c240e981d258a46c940e99aea02fc10482492b8e0c946c4812d1af2360c0db81bd037635dc0748d911b0a07cc42a4209ab3a07fc1038d7f0412589c0568d79036e06ec6bb83871b0a360c1b491811afe35ec6c082b104fa2aca0f9c7470e9e43ac3ef963503e607fc1038d7b1afe098c13d827d25ee3602b1ac24b2b8e17cc6c484c708aa58aab13d6271aea02fc6c1963506764ecab13c0bf2c4e0c94b14812d00b6364c6bc9635036e06f40ff92f901d23644ae385f31b12215429384c70e9e1f7c21e5627817e589c124563584ba35eab14d6292c63363c96d8139037235e2b14d6312c5235e2b18c0bf025a35d46c196312c3e35f2b18c0c12c5e04b46ba80cf034207146c282d1037e35dc03187431026071c6c886fb2c62263ab19c40d0a3558c62f985fd088e3622b14d6291b05587e19d961eac5f13242628d892c5b41846c5562b8a4e10f2b14c0c1015a02fc82c8d810d06452c6c6562784ba07fc6bd5625864a0922b0bc055003e031416b9616ac47034c39f4ef78c123bdab10d58d1b013b5e00f96211b0a0b2c76b8d7eac430b0c168962085970afc16596219b02364c07284d322dd08fe22a82590bf608fab0fc249005a048ab0ecf1f04ba35ec6c1833b1051586e25c83fb08d5586633f8d8cac2f1a046c052fb88ba3a5e22484031b0d19ce2f98e971b1a0b6c6bf82d51b020b8c6c982bd25f6204c33980c3017e1becb09cd910b2616d42d68d79025e363a74bc2d51b020b8c7a8400f83620c9c00487d921de1dd40078242801300240058e96ac230af416a82d71afa36140fc83271c53090c3a58e28ab5f35d41a38d84ab3b04b46ba558781f2561aac6c0e12a3f04b46bc54eda3c2364aa30cd8b13623622a19c12d1ec14dc62938f60a5bf07248e5c64523954b762f98678a51b11442298d8d0b5a363a912d219209946de204928ca1e7360c876c33b1ae942f66ba90939eae35da7b8c0af016219e27b6c3d31b053d860938d749ea31a0c6c94f318d0e360278fc0d300b93c1e33f8d929dc30cec6c14ed793de3b0e19a8d829d7b1d148a787e7002211ba30ac0650c2939f60d081a9244a364206cc0d9059e095c73cc451238123c68308d888003000400588f09cd306f426d85930b6a1a1c6c64e458342049271bc01f0cfe1a046c68d8105ae212a718c5fd07f2132421f4e2da56a248a0ebd0f30786069c0eb4e27872601fc0cf4e25a9da3baca5d4e0d889a11448064c6f8b3e3c7a46cc16911b1303e6078c6f072e30fa603cc0f07360e646034c479e6204c473c4c0998125672606cc0d073a311a6d9c131026e04e47064d99871636ca6cacd95050209f46cc4d959b2a09fc7444e23a5be39826decdbd1cd212246c64dbd891a12146c54db98ade3b0a6dbc25904ba3d526d9d07303820dfa602c25d146b09647834a2987320e6c60249c9873a57c24b3c96703aa073c51a49679612073451d45918b22259c06249c581fa05724acc39b2b1924d65658ab5161524862808528922b1b8c3738c56920f075473e85a492070e649b848d583a642f2462c56d259d230e037806d00d60e1c3538562803f24d400f48b38cce22ca45fc109223922ce21395de915f22bc4e48567138922be2b4856d13ed229e84993b491371bd42d0401f816e00ac836801e91030a0413f8e4490fb0e24ad748798cca2472438d0990aa121a635086a50c191e5632c92dc8e3315bca194205871e0e2410242f9806e43b2152c3092a3d00a622a8ebc803f02d40548915003e0a94014816f86023d42014c16f0f2a007c05480b505f2097412f806f00d2017c00b806d005201ac113889b1ed63dc47708f6f1b7a3d84125833b066a13041fe8455019217cc7448f6d087606ac1648718854b05bc12e825f0f2a1b1c00f80b50152005c036802900d61bd436d8869054a0be4113889b1dc23d8419a83691ed90a9636386f50db6097c12c80b3015201a4013801700d60e4c08881e710f20a9443e888110e207347198db702da3b5a440c25f1102005c0138111114307340848e3290fb02cc05481e7002e009c088806900d6241c43e81091b7238cc19d883890f302cc05481e7002e009c088825d00d201ac43c890710fa04245148e2490f3005c013811104ba01a4035887910e207346d98ed302da38b243cc25d1102005c0138111039a042471648698dee097412f80b30152009c00b88692c1e0e4c4ac89030222079c43c81cd021238cc1528e2c90d302d4014889b123a092a0b7c795064a007c05a80b3015201bc0348027002e01ac45988bf11860cd419788a70d5e231471888af071a583c434811103ce235417c88a1039a042449086e31c4e388c0b7949e9c63007c45f80b5016646da462c0b5016656bc1dd48c38d8e02d405986db07761bd4b0948bf803e1e54035806d28c222bc37386c7016602a40138017114e1abc1848e310206044418f9313210e16843d088bf118607bc37b86f50726159c36c88a10de2584432e88c49c6322cc05980a900d201ac7188869032e421c0f74e31816602a4036806b02ce))))) (q (q (q (ReplayFast.packedGroup 6 0x21546c884df0b2a142c8928248908b5764434860d0d460402410c4cf1b19204e07e80ff0c1520461e983bc8f030b5c16e8d811afe034412b86148eb736149648d7e8eaf01646ba8021004e035c8f680e51b0a45bc1938d7c8e97478c2678d8d0e77137478345ff80ba001411d458584b200043bc44c58e96357a163c2d504c700b4b1241a3864a093204dc75b07e61e043ab877503f20c9c131823b05d246aa02cc09b00b2364c1718d7d03460b7c6bf82d91b02095c8688325058d068e04d80591b260b8c6be80f71aee0b946c282df1afe0da40fc80a51021016604d85ff1b020b4c16a8d7f1afa16143b980590be6096487c40598b0a1dcc04d85ff1b020b546be80f71aee0b4c6bf81f90346018c05284c521be1cec6c480590fed1cee04d80c3005e11222c2c0f71aee026c2ff8d8105ae36141698d7f06d20b546be81f9014a16122ffc5ff1afa360c19d82c68bff095c01785ff097e13246c6904d1b1117fe06881a301ee35dc03180a50136030c01780d720da36242fe92070ef1068e04d80c3015e03dc6bb80a50042009c04c81af034606b46c88d791b0a417c97782e11b2636046be82570bfe36248e080d9251a13ec6c645ff81ae585a235cd8b0be626c204dc0d708d636242ff8d93013638dc6c2446b8bfe364c40980270042035c23580c5018e026c6c28ec31afa03dc6bb80a50bfa132439d8d790346208239dc0c71cf24b5a2ffc46b0cf2035c07b80f901f6026c6c2873b1b1617cc2ff88451b111cee32086450e761aa2422c813004e008406b846b018a031c04d8d851d8635f407b8d77014a130441081a31af24b5c228870c9043018c3bc832522cd204e76182591af91cee1a5938088d711ac04d8d851d8635f407b8d7701f6035c06981d11b1a364c26784d1099a36246c885651b1617f42a380d1019e36046bc83d92202363c28f873b19fd11ae04d8d8508d6360c19b8e4488d712dc058809b1b0a3b0c6be80f71aee018c05287430fb21d1486a90fb0fce08ac6c9846b09aa13346c48d8d0bfa211400887f704ae36047b6830088d703dc6bb8063014a12dc7618d7d0e8a1f9c1158d8b1b2612dc03180a50e8a1f9c3ec90fb2562204c2a38d9109b613446c48d8d0bfa0ff421d84e508d5204e25b802f003211bc23683fb090610bc6c3422b896e137426f84d91b1236447828d8a813703dc6bb8063014a06b404d81d1045612dc26e84df09b21d146c48d911b161f9c782422b8136074407b8d77035a3b0c6be806301f603e405280d7045617cc2ff8d8904b2204c6bf91cb0c8a36446c584c70a8e3af2409c0a503f20da487c88118ee616168758266845719e404d41d18042009c06b80c701a603142698d8c813703dc6bb81ad1d8635f405280e70042009c06b8d930456031c06980c51b1a133c2688d891b2217f437d809b1042263a04dc0d31b1a13446c884cd1b16151c04d8759102205142c281670b2e07448378d788457364c77b80f71aee018c05281ad1d8635f42628743102600bc1158d9123be17f42228d88a3bf1bec052898e8457131401791df1b12360c5538ec31afa17f407b8d7700c602940d6874321aa03ec07c8019064a0cfc6af82430ef21aa46bf81f504ae35ec6c085cf04560a62262c4c9098a518277bc0d71dee1b240924ef781f603e4770c5d50d513b0e77092ea8c17180c30586a8858f035c09240a5857a00b416380a504910b2e96b951e814b3b0c6c98ef71b120b1c05280e7004e035c1928315277217cc33a8a7101f6142c6ba85951b222154835874f1b161f7c322962b1afe113c1658d8ca7730b1c15e92f7805a092a761c2c7057a00b412482d11d86361277bc2c725ee07cc163802f05a23bdc6c94ec39d860b1a97bc2c7057a4bae01682489c5738ac6c55089a0d635d2538c6012ba50bde2ca8d90858f35f41638d7f059a361417b837b14e20b3c6c980d72112364496fd2df0a161652844cd7d058e35fc1678d930c8a362c1668d8505ee0dec6bb8367014a039c01785471c561d743f3846f07fa52d46c442f79afa0b046c080d7004e0af453882cd1b0a008406282c71afe00b484482f7253929c66be82c71afe0b046c082cd1b0a0b3c6c982bd01ae4bac1df88cd07760c546bc83d30c8656241a58a711ae94bae1678d9309b2362c26e8d8907fa137c6c882c71afe0b346c280a501ce0d9c1bd8d770a8e38ac3ae87e708dd0b2e16582c71af942f60d981af2179486e0908d74a3030c4ca3c948a9c530b3c29385fd1c51424e0d88d75035a424a886c0d70241279e16c910c8e7719b46c1905925d60b4c9f5411f823e360a074d0d51abd035e07489e71b1a035c6c480c108b24bda074c9e71b1a03a425c8d8b01ae23c2074d3b91af203a40318d77037e5672074c9e71b1a034c90d80e91afa068412c91810e754ee64f38d8d01a6486c0748d7d034206dc0dd8d771b0a018c166873b04ae360cb148d812772364a90dc5f301ae36248a5c0c1088d035e0748d7d229635d40e28d85059a279c6c681b91af2035c22884bb2b8e17f490d8d92ab8f0964386521b818202fc96e514baa3e279c6c684bb01d235f40db81bd037635dc6c88d8501a6149c4284ab3a29635e24f3c9e7019e35e406080ad229658c24f3cab301d235f412c81a1243636242fd845513ce460616691811b09486e0748d7d04b2) (ReplayFast.packedGroup 6 0x74408b8d7d0012364404d8d770e96362405280210bfa07cc3ec877921f61dd412b82431b0200448c5826283e700246c8809b1aee008401380d700ce362c26b85591fd507460048d91013635dc06b80c303a2019c6c585590b2907460e88d81022e35f405287d90eea07cc6c982df1afe095c86841f38e96362405285fd04ae09020e8c1171afa1d2c6c480a505b20b4c6c98d7f0bfa01941188d5e822f00246c8811705b635fc03280a505aa360406880591aea0b846c281b10e8a1f9c0d180c301ae16520d1c09b1aee1d2c6c485450ab2214c6c54117822e068c3a58d8900b235d4073802d08a24bdc2f9843d0fb641a412483251aaa07ca08bc1a30012364404d8d770e96362402c8d75014a00b42918d8f022e04b46bc85b103a2362c16390208413137c8cb41d189ae2fca0d1c0091b2201646ba8021004e36348c1951e801b008401380d7018e034c06284d11b19002601680091afa07441709625001235f40e882e100b235d40d9874b1b12149c04d8d7701fe03f405280e7005a21543a787df034643bc0328067001a35fc6c5843f0be6094432383490d51068e01681a283a300246be802d1b0a074410480d11b020b540d1c1a3058f17cc12542099b0a1d2c6c480e700b235d40e881b30a4e029487781431b261bec4f841d1801235f41638d8101a20c9402c8d75036600b412686730491002602c8d7500120c9c2378d84801308246c0874b1b1207446c985fd089e01646ba81b30a4e029407381a3001243ba237c2091b021d2c6c481d11b2617f422780d7064a20446c1444f8e96362402c8d7501ce0b4c16b8d7f1b0a0c9c262885487e7003c6c28d8307a644820e8c2091b0201646ba81b30e963624293809b1aee029407380d705b207440a190ef079a0c941938d791b0a0f6407083b502a2079a1e6c0592b390bde2fe82570201082606880591aea06cc3a58d890a4e029412b85fb0201050e0328067041235fa080d25513be10fa04dc74b1b1201646ba80a500c606ac0808d7d07e6360417b80d10be6026c6c88527098e1d143ef843f0022095c8a7409b804e0fcc6c0809b0042035c06883cd018a01643a58d891aea050c25d82ca8287050c6c2802707e6360404d802101ae03441e680c500b235d40d58063014a039c86f875508de0c941df8367089e0522237c063020235f402c8d7503560fcc6c080d105ee17cc05282570ef1050e1f98d81020235f402c8d75064e050a1f9c3f31b2601646ba8021004e035c16c81d1079a563406243cd87e6364c02c8d750356018c3a58d89014a12dc26c84df09a61d146c58d911b1a1f7c1e642f787e6364c02c8d750356018c3a58d89014a360406886010e8a1f7c17b84d909be134c6c58d911b1a0f361fe852708a210e217bcd8100b235d40808d7d05ee0c9c6c28325013604f401780190042009c06b846f00b235d406b813d07e6364c6c0809b05ee0c940808d7d064e36146c183cd1b2203440d580a500c6180486f875501ce035c1df864506ce38aa1e6c027004200bc00c93af077e0f34a6b92df0709180602c8d75020235f417b83271b0a0c946c0809b07e6364c09e874b1b1200bc00c8021004e035c2608d8b0c8a11be1df94d727010bde6c0809b0e96362402c8d750042009c06b86011b02050c6c280d107e6364c02c8d750356018c3a58d89014a039c8778527045747846c84143813603441f98d93020235f402c8d750356018c3a58d89014a008401380d705ee437c42881430fc6149c6bf8d91045603143228d8b07fa11bc227c5450e810bde3a58d8900b235d4010802701ae180204dc0d107e6364c0808d7d00b235d40d5874b1b12029407380d701860b9416f8d851afe0c9c1b4809b02860524263854505ed0fce0808d7d00b235d40d5874b1b1202942fe84c907e61fdc6c080d1089e0c9c3c08d848fef0fcc061874b1b1204046be85fd00b235d40d580e701ae0b4c16b8d7f1b0a07e4b088369064e38a42919109089e36446c7877301a61d546c6936f02910fce3a58d89020235f42fe80591aea039c010802701ae0fcc3fb80c701a603440d180c51b1a360419384d1099a36146c18d911b160f4c8da884e8fef1d2c6c484c9020235f42fe80591aea06ac03180a50e861d1486a87df089e21146c082570fee004408c843e908b01646ba81011afa113c6c183271b0a0fcc06b8810889f1d2c6c484c900b235d40d580a500c61d143ef874321aa04046be85fd08771de4121801100b610ea1f9c74b1b1213240808d7d0bfa01646ba81ab00c602940738021004e035c19281a30e861d14877877921aa1f7c2938257048636446c08011230a098e21d844f1b19068e3a58d8900b235d40738021004e035c06380d3018a363426884cd1b2241ac6c54101805a098c08080d126f23602080c13d04c6040401683f305b60b8416a8d7f1b0a36040d1814287e7098c97b41018e96362402c8021004e00b406b84b70992131c6c98d9105c6094406283150202142c3a041438e96362402c8d7500c606ac07380a521de148c6c785271b221d0c1f990df0eaa050c1b491ab02ce49041e0919b1af1098e09e874b1b1201646ba8021004e035c42282e304c6180625b84bb05960312131c0590e9604f442282e303a218046ba81ab00c6362405280e7005e00640108027005a035c053906904c6)) (q (ReplayFast.packedGroup 6 0x1f6439f91710eea001408c823a823f06c40a18d848237045c6be800304ae0b0425d80d108a21c342f980d91b2610c40d2800902363614172811f028635d4907806b1aee06bc8a08d90828706cc115411f822e35f40fc80650976114400182c104ae034400480d70fb245c43ba823b0232486a08dc1171afa07e403284bb00060b0412b80d10012035c84987d90eea029411d4117822e0b8c6c986810005045e029800301ae045c6c690f11b16047c6c4825f0235047e08b8d8d00a6035c267801f0189046e08b8d8d00a6035c08d8d9109a2031426884fb251a22da08dc1171b1a014c00180d7003e03142698d930bee0b1485e9076822f000c1738f308007000c6c040e989ee468427d40a5864a0c9c7b0405988a23c7a007c66d2561000e00480d7003e000c2f981f5001e35f40a192ff023e35ec01d80591b1217dc22a8d9300ba136426f87271b1636443ea88851b06149c876937080b30b5408d8820801f000c00f80d70bf217ec6c98d8905b20ad2001c00300a635f412c88c71b06000c00780bb2271003e0298d7d04b201546c4805100b2002406b8d852bf20b3496d81f3097650cc6c18d8d1af20f9488040038006096412e8d7d1af6360c16a8829022e41646bc40038006364c00f80d7046a003c6be8611059e08c48b980c51afe029416b806521f236143ba80e9013635d40d883272c5e1612074c45d1b0e475cb1792f31b21003e11a80031b26007c00480d722de12dc1048d8910d207446c684cd09a23b5c6c58d91001e20a46bd8237024e0162007c3fd001e1f6c3dd806708aa0b5419281a30e2a033c02c8d79068e03a489041d188aa007c00480d3046e35ec41481ff0d9246dc6c381d1007a1f7c3968f1e84130b5400f80d7041108d600f80d7046a35f40a182d525fe35ec08f82371b12212c08d8d8c823f00240678059023e35e2105c20b049508de22a803b096e002406b924700ba362c39384d70faa364421e962b21e64dc211ac0031b26035c167823122e635fc05290f921ce1c9c11a8d89099207ca11ad2fb00ba00f474b4231859e007c06b80c3096e02940f98d890413212cb0c41f388aa1c32001c01f01ae003416c8d8d018a034c25b84dd09b2137c6c48d8b1b22457c03387dd21f6435400181f5248e00ec6bd92ff03e635f20fac25904ba35f497f8d7a8007035c00f800d1b1a13646c584dd1b12457c3ef872d0fba435487d806709be364425b846101a60b640f98d7d0c0e000cb0e8d751b064164a8f40038012000c01e803b1b0e35ec41481ff236e0c941a2908883e7002406b92f3047e36141929433077a0f646bc41d18976112c8d641a59b1235f416080d3096e002406b86831b26136426f8d8b1b22019c1fe8451217a1d0c3f087d921aa1c9c87d843926e20c942ff41a3836606d4ad7411b8e76046c06b89e28287035c8b7811ba75203846bc81179b060cecace41018b9e17ba074cd8507820e8a052c059013700248864059819e35e40688d8101a6363406b8d8307ca440496d40578cca0aea008d0c31aed003e22a926a801b03944f3400980b235d43a58d89013635dc00484c7098212ec6c88d8b1b1a1564828951e801301646ba8021004e035c0048d91001e015c6c984df018a0b2c00683cd1af100363a58d89022e35f422880270042015c6c980091b2235b46c080e9122e17cc02c8d75014a0044007800d028645c40d891e11b0903a602b8d93022e35f40048d910042009c1e68d791ada095c6c0405780b235d4a8f800f0012364402b8d81002201646ba81171afa0034052874b1b1217f41f940578e96362408b8d7d0bfa00246c8800f001a004402c8d75014a00840138257020206946bc918301b23632007c011022e35f43a58d8900b235d4052805701d2068c6c985fd001e361416b82dd1b0235fc12b868321f236343bd87df25ea38c46c5858f1b0d03a60618011022e35f40048d910e96362402c8d7501ce026406980d11b1a36043ab82d905a6046c6c98d7f0e9a17f407441a38022045c6be80591aea029407382e505be36146bf81b1064e45fa02bc011022e35f40048d91013635dc02c8d75014a039c2ac8d8b00ce015c0d18d9305ca36140d891648347026c6bb80091b2215646c585450022045c6be874b1b1217f48ba4057818600440048d9100b235d4073809901a603446c68d810eae046c3a387e30345004608b8d7d001236443a58d8900b235d406b85231b1e004406980d1001a36346c080c30b5a1d5c16c82d30b1a364c6bf85fd1abe4d740d140118e96362402c8d750a46363c08b8d7d001236440108027002206940d88d791b0a16c41048d9300ae460c6c680d91b024ba41ec8ee680af030c8cb4011822e35f43a58d8900ae361400882d705ba0b946c08d7f1b2601940fc85fd04ae4362008c1f3022e35f40088d83064a015c6c2874b1b1200246c8809b1aee029406b90df21d607440fa823504ae36041e99265076a35fc1b3912b04f60bea0fac1171afa026c6bb80a5005a18548a78d7f03ea0dec93192651af60a6413d83c10f1e36020e8c5f30bfa53b2008c0091b2207440088d930286137c96e823080af1d2c6c480591aea045c6be80a5064e00446c981430fb2437c3958775046210d421b85ff022e35f4073823700ae1c3a118c0a50fb21dd487d81171afa1d2c21d8d888023) (q (ReplayFast.packedGroup 6 0x19649844e878a12563a73ec65d276d39e632e94ac9cd303449244e5b802e53aa722c56d253538de189948a943f1c2450f4e31880658ca408c4cf102132c66588cc50af632f2715d061088212c2714c3891ffd383602590b29b73044402684929b2b012420284a1085d0f6e0e092c8879f0f3c1ed86f89b271a7c9cc485590aa114c706485590aa116c22f900490ab21548034d91a66a3f9a6c7c5410e0a17026c6c69d0d4a16d26c5c10f021a4e12170c2e1049d36260e98db89b0f15ecaf84d85872e28d26c1c2ef120d36064c695e69aff0bbca534d7d9b4e04f49474d7b8cd60df4a0e94d69af315ecb064d7782322c726bac5772be1357e36293e9262a4d8417193b299ff1a0c1e54ce5a0b61344623c0ad0b252fce0de9192963b0e74187835e9567074c4534a35861e42724f3c2ed13c71aec1cc912713bf4c9c3cd498f8a82145a48bc541024203bc07d851691e315ac09f9548918f040ca9648b98b9a446a442c66b2509218e32c87ce90ab116480848538cb253ba428ced909ee1702427c4d309f5212e039857120720a5a422c64f0c9220a616f8678832306441f081ea9043019487148118b7643da3a3c7471b2a365a3fbc0e103dd1f9eb0492188fbf0bbc3e191268fb71f6c55b47dd82320cb22ffc1190bfd1f6e9ce862d17091f562b7949c8fa70d441a982e104151e3e78b812d1d251e061db81191d5d1dee2b9928e8ef3150483c4775a1560ca2080c66102011dce1ce8b70883b1b8caa04043808610743e980768eb7069c35189808ea314c43c8474f87321c022abc2e503921d3c26f8557077d1d36315862919ad155e3ad874d05ca07243a78751072201ac26f83a70aae07cc38491e10df21b2491c86a906820cbc1fa95ef0cc208a47428db727164e343aec629163d1d6e17281c90eb61d3a1dfc59502aa0efa3add1e100aa014c0e482e509be16540aa83bf0d9238ba3abc53913351d4617281c90e9e137c1dd81550b291d3e0cd8fad1f1d1d360e482e509be417c964806b1f5a47c23a5c50308f2225428d41a58b9e069c33381011346011c14f81a482c705740b181c30ab91d1e0388d951d0e0a1c74e474580e209fc43a4743a43241b239dc0af23f5036e06d80928e6b1c2493a472d872e0e746404715899a1202387c4c325a91c360cd8045033119ce0258047033918561c582712bfe0094a1046078cca501a300c0f1036e057a047c0db008a023a2ffc10902761d4470545b5a43211122d9c8bf17ad16962b38577217620542d2458da91a2f822c2c64f0572136475244c59a0234a2260c4c10c32188458d44c1963a18ac5a6446f8cc64c62236c5dd034d11ae332827107160ae2234c6af2095113e12e8a350896167c796444b84b23d7a21fc4290a3510f60e6810927c110ee1c9819888734d441bf4437805e007408843f39746139c5c743cd80de135c97343b59d6a04ac72c43a38cae195467243498622570217bce5b026204dc70b42db8d3e1a9c1a842cfab02192a165c70907224aba163c6c7058b3d5c1a842b58cd613da002c0530009099e26d81f284c73adc62342418cbe50da11fc65f00e615c4a1c423b8cd217ba11bc66d0d6508d683294a884130e3410442318a863da2115c21327390826953955705e6537a0fcc66d03eb119495841f38392164a0e8c66504e2193a0d9c9a3084206ae01985dd04ee069e23c9204834b023406f90828347037c0464145810e10a425941438cd655f20a0c6a50d3a0d3a08fc4bd036a1f8208bc2e525d9036607888b881af0e441f84007897a03342438547028a1d743ac87e70e6a11a40038076814b0704adf40a38cf21364327409b88e6004633192428013128497e4001813635d40009621013635d40008687059500160ff91b6800717cc21e4001800200246c680051b120154001809b1aea06c40d581b31b0a35dc6c8806b20be3d42000c0091b1a028c0028d890006045c6be82c104ae03440088d87007a116439f800100ce11aa008c0051b12100c0028d8920da00246c680051b12000c26e8f50801300146c4814301b2362c0028d89099e035c02a80a5023e4b246bf81171afa07e405180030582095c00490f90ee643ac3f1826706ce13dc241846d0a8a050400840a581b2362c03380051b12133c05180550006045c6be82c104ae034406b81a30c2a02943ad41a3800a36240a1c5f321b902960518003022e35f4160825701a2002406b80a50ef1047e6c281b5034e364482e8d7881b3001447840a381364b6c04d8d75096e028c6c884bd1b1a04b455940a3813635d40028d89000639a4a8f40058012035c00280a301b1046e26685b2800b045c6be80051b1a17ec00182570582046c068870d08a6363c00480d71cfa35e40908d75036641746c8411b8012035c06cc121000a363400181171afa0b0412b80d101ae35d406c85f30236364c26981f3098e584a08dc003022e35f46ba80051b1a0b0412b80d12382132417b84530a4e363c6c885ad20b503666ba8003022e35f4160825701a203646c985fd09920bdc19081190ef103666ba80051b1a000c08b8d7d0582095c26985fb064241dc81a8d8b1b22547c2da86451afe43e48738727248a361c24d84f4800b10c400181171afa0b0412b80d101ae03640d284510976364c38685f3023635fc03682df018a01446ba811f10c6) (ReplayFast.packedGroup 6 0x22fc6668bd7193e1a3c5448f3319a219842e78e9d19020e9c1e89275079e30841eb8e831ac2084c88e81710202446c915893d1a793a7637586e9214a1f2c74e4f338dc61d32347c6e30dca331466685730a062454375868f02aa26048408cae9ab7137c2c948bf8dc6335c37586e9193e2f5c45f86e30dca331448a86eb0dd2447408184fd89fa42e264fc6e319ae1b9466289150dd61ba45eb9291117f22fc54449b5871a05541c149a988f2069c7998560928700548bf894300652146956885083570054217898102b606aa4cdc6a912f700548d349378d020f12484c2ed156d22d633292848ed74344849472184c208da29ac5410b89045639085aa817b00546ad92a704da45fa05dd5c3033d02ae372904080ab0054332910d04e2074432686a51b320032029c0e127810146123954a8047561c09040218baa1994328903f2831005602a8115004200543b5811103c625ec9a78c9f211a045402a8015004226d464f876b022240c40f189fd0a6a0d6401180bd017602ac028956b116a242499b8937135203a410d805302320bf412b8e8892f7015408a80150042327c3b5811103c640c429a802326824d1c45a476b8a6a266c8188c9f0a6a01544da835912f63ff445a876b126d423629a8055136a0d6498d497ba67e14d4011805112f622d264fd031193e0452818c1150a8226d2011c055136a1c1c0114ffd80aa014417b83e51c7d26d64da95828ee31c241c88770936b18dc4da4fb19f0e09547d8476b82321daa011c01500463ff411350298cca192a7fec055071e005401193549e2b0e3c9684c9f80aa005402882f70042327c1314de7889a3d02029c05500a60144010801502323a6499f934f193f078c088497b826e04c412a8e0e8ed7014c028876b1d55222612a8e908eaf379c098874680ab008c00a80552b06014c05580bb111102e6843854126bd01560299583017602ac180805512f601441778ffd06ca02e478a8c9f211902e605c80ab03de1d5c0f34ffdab06014c05d80ab06024c447a94a0b871a282a7d4c54509013ace04881969b2719a482245a983aa16a24ddc1191d0126be7d485fb1ff9256e37295ec90830e4c045866b05751d5e1c9866927f513f62d8932480ab24243ab8055136a364c081853500a60144131878f1d6614b44cd86b509fa4c3c4ad8307126e0d34a288395135e26ec2fe90308eaf01544da853512f6072c88f893712121d5c81488410f963a0c1e5821305ce486a88fc05100a60d341ca8535223e266a6c9c0511c690156029805100aa364cafd94652ac9486e0299590993f150408a4055817602e41de897b0a6a486c02a8053126e26ec4d4839b2ad6327c4d7521ba66214d430c89aea41311bc35192aca40f077cab151ff84ee0e128fdc04d2a0d47b613892b307061a9418881c922a249fa8f1c5032055477e354837d1e6d472e35286a10d4e184ca8c8868a383192432782df1e6d2ec61878309176146f6333842724112fc683092b097d355b42888e0c8ba7174486484250bdd07fe2e981ff0bd52d8ea388b6297c32fc45f08be8a36b46d4314938ca36b4e2c9c6862d163d46b613e8dbe869315641a44dad80c2019c6d645558aaa135c2084349869210e486151ab827e54c28cdc06500c2019c6ec4fcda04e146a290c5230a423f328c2c1ad249a0da43db8755028d460e354917f8a1614240194fc58d023f128bacac505da2c3a8b8d211018643628b7c5c9037a17028b2c5cf204221128afc1d109b249fa8add02b0d51453e37186e718e1311e0588c46a27319942ee826f0c9544ae2d684f2a21b0e2c1388736887310e41c34a2180da28824e2c1c106f227125fbc0ad018213ea5f0cbf70afe2f82726ce4d1a4544262bb8575197544061c4837ea1f345041ab50f38dc64212877d45915ba086410d8b66a1db32a42b88a82a1d7176c23f8650910322040004d2f9a62186469750e3ab0a576a86fc065057e1f6286cc0e509f543462ce8533199542f603280611bad42ce13886b2a133456c97850938b3a32e429d8d06a1231a84352860ea11712c49bb84aca113195c423508388f2004283bc393148218e4543506b9ed21a8c88d4579827a15e23bac775078d235608488d486db1eb4403836d0d32207a834d0992545235684888d4a0b30bbca2e50518806145262bc95918ad005e00b908a9063172c41845798af20f1a81cc4d909010ee637a84cf077140d632b865519ed3b662e281b91db1408633b9242a02304fca9a90749db33b640f385c49fb704248084f4d87321b8c42390af22061a4cad64f2796ae0bbc6504f239e4e3c8c3408f4c9e4f1a1c33f8f268fa71a943e94fd59faa3f043418fdaa02307341525007ab020d5a7f5c39913b136066c093b49fa7191c3544fb7859a0b247c4432f865e0eda4b7c213278921464b788508a5314042bf85289f1f0e744124f6daa8e1b0c6204f619a0234827afc4e909ca338a7a8c6bb28ad3cc623a96069e5b0e2c7e94f1f8722530a783c39127b53a1e3518e869e0b1214b0d484f81ca213a77bc70929953b5e26d91969d8706e488042738bb209ca72dc0372379233616b88cc92631334498402b8056396a047c18f011d18060c186009d7b19848ff4a7d80c229f20b2c1bf02c9129e06f84a69d6f135c7db4ea5871a56f274ec6ab24f512562b784949d2f)))) (q (q (ReplayFast.packedGroup 6 0xe64a0948a3988e422a312c65b1145186e30d862485b70b6c10546319c9a3442312cb510c4a34b230dc61b0c622d52988c481006209e2987c50311294c26024819ea5f7140c35452f79a7e423297ac04505754bce1d883b301894bbe20194b4a5db164c0e18562a5d71a8c6c58516a5d304b475a50518d9252dcae6850520a14a069408516a5cf383428d52df86220e9c9f8943a93bf277c1e350118a024042425c65f109540462b59010a5bb15ac8d552db8baa55b2775d1131dd6449a96bc65712b51b3636691b4a5ab161c23e855ca5933d5c1ab52af848e5732953c5d5211924b608680328cf715ec355867a918b195c462467b925a19ec40d46858dc6431a33dc6850cf64d4a94dc3af01894a561c595f2a51b15bc5e7468f8d1e4a42945cffd208149ee7098a82a4d709c41c144fd89fa4a421b6c39d2bca15dc09f836d10b1499623f8648a4c732c42bb857f196549561c992538116066a926c119061e0e74926909c9afb0e7481791031afa20921afc11906bd49363d289110f5a35f62b98d7ca49315dc9ab5247823215fc4885237827e15ac91b524193de51ca91cc70903c6035a91bc847220620ca916c6750cee0312396c959181625643968c4298af19d477184d52485256662b839712b2308264fcc9f2485486e51b8ae3159a17fc58a51ef94f23f32402c8050aa117fe0e785330bfd47b669f851681eb03d46dc51e194c615bc60c51df815e48b28dbc0b10182079a8d3c6570caa32a28c9c049060540c60a690309e2342e428b8507017539ce29e8f11026239ca6f5c21704322f426f4d23707dd121e8c98deb090e12146f44deb9fbe12346f551939bda3fbc2448fe0817702ec0ce5125a24a2b328c7c5430a39462ea3a951ca30715d4853517f88f254728b9c5671949449610e8ab6a0e30e5c0ea90711469447e2b68b12a007286ca238840998333242b38cc08c0b0e4c3024a09a31e0aca4f5cf5713d526f605980bf018207040dd89bd141212a49944be98382400a00ac01517d13f3600a8fcc94430054510511d802a460a878c01522fd383600a8e0ca1c700548714d8b802a362a1edc01507b535ee00a8d7a879b00541e64a09802a2822875c01521e1434600a91b6927f005449f400d802a003208bc015022d429600a9602a1270054a69508d802a4492840c0152529164600a8590a0bf005499d422f802a08ba820c01529d140c600a95ee9adb00546b64ea5802a3a92813c0152b253ffe00a95a29ffb00548f74f33802a55fa278c01509e13cb600a95849d3b0054a6b4e29802a505a6b9c015270d273600a89cc9adf00548b94d67802a4b226b0c01525dd354e00a92529a9b00549454d49802a417a6a0c0152315031600a80c4806700540194d3f802a409a69ec1d3269934de0e683ca9a6725ec93f4c9fa0c2185a454c1cd021222a2511c7a3146927169188560937b00540608e07141124561e2826105ce251a45fc66b280d1d362ea95e08e230e444a546058cd6022c15c455985de2c6a29cc0df09ed13261c591ec86e709c4a3b81d08367191c1c240c78dc61b94662891506e6140c0d986610b9e16cc37580c7070f109c0d240c7802a1b8c48a86e5198a0dcc28181b30cc2173c2d986eb151226f44df86e7195e14e47968b8b012a01cc69f841508fa11fc2ac94d71c5234dc1c38c81035a41b413b82750c8a0bb46a080331a9a34ec07384c905a20bfc0a480c70e21105600a85030cc2173c2d986eb23b64ac42b1827704ea0ddc9c484df02b600cc33c8605084a1052375c015071a0554a8e847f1ffd14e63718caf0dca331428181b30cc2173c2d98373137e2454a15855d2522250c23f8a89062e09dc29c910117160254640807305da0bec69d45b3885a288c28d4539802a4f3cb0041b38dc61b94662850306e626fc48a8cd10a7211e495689812a3a056c79681b31e6622fc4bd8045087d06ce00a81b30852268a29cc0150dc61b946628373137e245465785b3199a13cc27385390dd60e340aa951d2a7a11f423f947529ae465c38646eb8dc632bc3728cc50a060dcc48a8f2d15122e2c0398d470dd3025449e80450a3514e62d984f30dc632bc66684e70dca331428189152856157494785391ae516ce00a86e3195e1b94662850306e626fc48a85b30b1232ec3478f2d15122e2c03986e90a82356448b94750a2a158c8e1893d009a056c6a48d330066148c2018d408dd31b8c3a68cd08d1f140c1c681552a3a1a3c31f83828b671b8c3728cc50a06245437586e90aba4a44a3a8a890a5a15042d98cd69353025449e8047020122fe4c08479240a11bc13a91df09be1b1433c468f802a0e340aa95571c9611fc2db870d1ffd0dce37186e5198a2454347850306e62146428837b13010dce371868f03920dcc6668caf09e6139c3718ccd0dca331448a859308fa54745449193039e359a428c66308f2069c32685d523c11a3e3718373199a1b94662891507ae32bc27984e71ae64a3c949942b0a7305643718cbb20c204846b785271aa50f5e956876d0d4626a21b9c3d70dc61b9466289bf122a14e428185411ab21454026837303561014a8e8563138a0dec20490eb0d8a47821b9c6610b9e1cd49fd9465275e0dcc35945398dc61b9466283d70e0a140c2a0885087af0f5c3718cd70a7232ea1ebc6e319ae0e5448a86eb0dd2) (q (ReplayFast.packedGroup 6 0x57d27bccf7904b63f1a678c6e7160127162748ccd09ca33c2422c47908de074442284df018227122c2c38b04e21612abfc26f2272476c33a8480aafb4e24024846aaae7070c062556d88f211bc4228f7109a6422aa1fc571287d540e9809502a94314cca50444b84ba112aa9ecd0f153231841b68c2ca2eb54f48ba416f92f602a40b742118d52084469f4c9f8baa327aa9ec2ef2a791e1623980c4851f1e14147556b9b32057aab2c67329e5558e4f78e98aa974ea406b55418c5a2caa34dc6c30d3554be32b8cea96472c8ca97553d85d62df2a9dc6570caa320aa9ac2612a5b11948ed551faa3e2a7c2b48a92aa3f15c42b58ce8aa0f196432a8ac0aa031a8c324469b8d365412a7fc66103fe0932591c5670ada2c8aa7ec6590cae2e3a899c2ef22654ebe27884b09cef13949d74e33955615c467c4839a71201142354059907238cc0958e76807700ec02c4e0f825a383a721c8811c855176a2e8380a4cb3e44036897b24ca00ca606c1d5181953be26f88449877139c9d14c0d839a2932514cc3b14523032a61c1d50229345e68b8c889bcf530c6f381d51549348637186e51a41379ea618a7a8c5f18bc22c8de6a41315cc3369208a9db1754961903f0c1d0bfe07282fea9d70dfc1de945786fe07041c24d8d9b1a515aa74c0c304a11d1e0958746a9af022401954d39a1e046462054718cb219545d2463b8bba18ea17fd5a905fd0ee61dc8446a873499c553928e9147488c45149e593ca146aa0dd41b096518ee4bd863b00da3e42a05c8dd21e2157a833c1550a1211fc2b14fa58186502a64bcee7232d31ae2fc85f71f4930ee6358c97072e30ea31dc97b0c8618ec05a9066a03b1b8ca7e4fd78cc64814a1c86489a5f4074a38461b8c3634ba607cc0f1fad532e33184b4a987073c0e68c94a95b195c32a8cf493cb1a8c4f28d3ea93f34c4692857b1a1952762b78ce2a91b00bca46512fa25e3472a46c47f2c09522e26a8650a0cf176c7c890670cf151ee23b92049ec3176c3284d01aa02157a262cd01098a3d842ba8d0e99c315d4670547980b62c8aa3bc47723b551d6331930512f53e168b590d89c4338842e44f1b80e655ca72fd34504aa3c6a711c4631f0936f66de8e231cbd2c9627484e5164926f60e489bc9d833b04765476b8ed62c627c2c45d1f0951c665684e71995518610c884aa8bb3d5c1a65457a0c2515a3b5c57b164116762ce876aa86f14544598d3e8b3b1674a1b4f5f9ebe13a4a7f54599f3e04c47494feda8b217e42fd8feca8b33e642fb8fa2a8af4b9432854479f3211447ce40a38146192aa1cc2df04f140367c890550146176c8334f918c961934037897a9f0b11848064f5d9eba095412b8f729ebb3e4412d8f5c9eff3e142288f7ea8573e1c12d8fd0a4c73f6475c83271f41455605780bf03d144268aa81e89963498c658910919994d6626885c4a45f0394917533588c250aa6c8cd91266a4d62a1bc53b0a6e341a87fc0c321fd50ce83793eca85711747f05425885a043c93954218ada15a42b88a9ca83b35343864a8d8ad615a454654198a8642e214ac21305294c36036806926194d9e0819366a82f45642139545044a3f32457d313115d5036334870b20894a369468a56a6e34dc4257540984c2495a9f8c10904b60c8a9edc213020645625bbc1cf16ed4f0642080530c094ee68ac911b2103043c0869080a76f456488d810f021a22cc8404b5da38e3ffc0a14ab5956a24d410c8b5ca75f13a4675473b8e76354a759c12524ce446405681b91d6529760e68a5ca6ef048c09280f92b3d481e9bb8a8a94ef29dc0e6940d19211c5e3578716817b237405e4f6d871e481a35ac6b51ed914a635d8528a12b1c2484a40518bb201421b9c38b06e536b60318daca7331414a9d4d7b8d5e527a2c2c5850c950b1e1ac82c6879315bc1e4437586ea35ea120c5710481429603490a48e8b0b9c3a241d781aa075a003c1af000d4e3e0e49424a7131994af4505f80d2417a493cf35124d234637388d0a26b198489a41e18cca078224ac65f0929410679a90409543381c0924a7794ee07545504a5d83aa29729c3d48f28f54e1628886a8a7031bcc37a82b2a6f3048c88c85070a2d23c6280857f11e1253e333894ea6ef159c5464db981e236e2607c1311d5d18c6a04863082b3056460785610d4e0bca607c1590ac5301e6038c0ea6e30074046528b87124a2a4e6c39302a23a940ce9073033201fc2de83dd1dce27329b7ccc90ada32aa973c42725cd4c6698c82b2a61f4c3c85c47418e82171a9afc36105954d761cd8b20a69f1094799531b8b9a007caeb934f0bd117962f2931a85ab4c0416a535781f60d429aac0470096067a9a9c0bf00454d1e2e69315080652da9a0c425268119ee2b7867aa5cf199c8de91f9021a4b9a862c56d218a3d4299dc709208541469a986cd003e17343308ebd20a2575c99d850d211941462e6801f0cc23af4aeb934720a10b5612582d505654d4e31a938ea6a31734364801f29ee10b421294b925ed4d3ea5b9347848e4d062e6842d25ed4cfe21384f2a677006421685f18be24b9eaeb801f0bd21a8c34e92e6859f4c041675337a10217a2998c1cd14214c6e28686a8a2ef07048bb5319a86a0ada2f8c01f0be217ac726c42d2101253e213894f1ed1349e2ba8d2683db02c406081ec9a5b) (ReplayFast.packedGroup 6 0xe746c34a1196c6075449acab5126a2f1410b8b7881af1c1c06b49439422250c0e78c92a24b362c28d4631a8364492103cf33040e51ca290c5210c62342a733ce232426399a79dc45d1e75550e33188452ad90bce1798594a7b34acc35281d0a7070bbc775534390be1d3a8b2d1db22ca4b827c6cf8d203d3d0e35782171e8542ce1c585cf216609c49e888c320823a7417295c2a29b1c248d4512f842623427c6c2130bd53d663578f42897312e4aa19382859f071c0114245a602091416744b98972121442b4ead86f24afa753c2ad2ac91486318912e8a3f3f442908ead0a3e3a9a444c8891eb2096c12b8f8c9c7f3b9c7b893d90cf1384609b9343026238426d9cdb31c7d22267ac852311123a22570cae12299596ea8a85169e77115479d51618186458287bcee721ed59360cf964d033959669b286d922c61c1473f819eacaf1fdc05f9120acab104c2404fa784b23e9a999cae902322cc273fcee727d9016612f80589c7b38f40958e7e9ebf58ac22249c589e6162c1da933319623d7c4e24ff58d0e3fd29b6c69f26d9131e7cc84c71f412b0617782ed1581594e21a80731bf959462b993949ebf13947af40538572014c15d55a1a60256841bf5495a92a114422c9008ac9f1a8c9e78d3eac9b06dc3fb4e779cee139c65451838dca460a9abd3570d51592e4d890dd219612b236ec6c70db9592633385cf2ad9591e330933aac8b1b942ba9236ac87084c130903aac8319645b2563f8b9e028ab02c4792c0958f62329490ac77109c8fc4fb585023ed2840c5cf08dd26362bd85a3131a4cb268ec6e30dca3472726ce4d210158e60e68a96a5f7140c33085cf25f650dc2d98f2c858b0c441628380ac6f1abc56b5635884610ac796500dab524032914c6c9245158ce5a48b571482528459b563184362d4ab17c501015558b63168a408c4b1ab4312542784e249c41e4839510be1c029f7cb490ade290296fd3ef0d924b7a36ec7050db9506e10d821916bd27fe2bd86bb0dc6509c4ff90ae99e31b8c6785083a83613ca728c66d21050b6e36382db069922060008881050e3942a45c5d5245a0314a458616ac5710dc718562986aa27aab13c10914a10b1e18883a7058e50ea9ccc437273158965d181cf14a1588637986f707e94e569ca879aac3f04344cd561d821e47ec28d56198b1613142798d2f0b3a150c80d54e5aade5392b0bcf571a01584633196112841584e692856d19f158464c081530c754db635186a726d956067ab95812b1148f623b923cac1b1ab432a86beac134a5c8134f33aaaa3ccc214810f0a3956ee37195baac0f0c4493846bf8d7e19bcb0341a3808e068a715d0611c5612cab03c57b20395086956846f034e260462381c314412a36a108a8cab13140c680549d9a5215b467d520786220e9c501943b029a0544a7293010d921754ac44a8da40e2a34a4e5229a89e03bc9144ab58bbe2ad2b01d22d2585045e7c8864f09b2045ab00c80d294157ee13795e8abf309b49625585810a56129f5d3eb0c9e19d420855dd816e41b2238d5dd08e20312afac663084211dc25655f3871a00ac74e934f29d557c642c95ef8f321eb446353d3810e4f4aaf6c26f0c0953be289819ea78353bc324478581160e4c33193c10c0a210450d819b04d609bc90880f1060212c46d284b482b30e343c286a302b157a68e68850abc3198c23984d30959436e86d83eeabb7129499d54e18a0a1084a7055d99a7e266aaabc4af031e146a818d0312219356e52792c304ee00ca3b6d22d0ed91e1623c95568edb198c961864904ea1e120acc47908de1db40ac8d5aa7bf00c49ef55d3aab63ff2463d075118e248aae0d5c11d491bae0aa86eb021e47ec9394127a4ce049c18c8836ab9b08a4ace55c788f24c3a852c38b04e248ac23588c300d2022474e90411f4a4292904d3f724124ed2ae1c27129d5570613b904086e309841b855bf8cda0e82adec47903a20dcc35183d6ab5f09c4938915f24f23ff2ad1c6630e6919de13883a10cee53aa7ffcfff03a12536232894cab3f1194130864eaaef1514829556b84c255daa64c31125f5523637187cea8f71954a3d546185d65182a3dc65717b539b628b92811cda1452a1bc5032919481ea109206a663109ca1b51658cc24592546c5671519230e2ed947a8cf71aec33d44159186105291bc657299135e63739236937b1aec6bc48058ad62012145c6ef0515250e1e0933091bb1bcc4de485191ba250a010c02124850f5e42883d6a2cb030c8b24d878d76361a1bac06b06e9429606e90a481eb03d485c538983ca4672783c2eb109520e6332922b08d63c1c034808520623ff48af86a512f60544959401d84e24e24abe88390032007493995830d4a55ac959558383a2457c2405179815e45e28d8c2f30b2545e68d883f0a06309c41b99179252a13648185397a0c2490a049c93d272e036c99e809324e6560aaced39d0d99564e1758296ab230874561557f8b9a4f3c212958d2afe4d02ac7ce3726815636989850321194b2618892c907014d669ac85c8ab13008c1a847a981861ea2840c6a32102146a3e9c6a30fa54fbe501943b26024fbaac3c51725025012ac2c019021e02ea9f7d3ef0699560e3848740ab03071c9474245848a028a4e6ce9d1e6600cc28989cca69f09dc8134fc7a79e4d3a11dc23b2102))) (q (ReplayFast.packedGroup 6 0xdae0068c6d17fa0c240d28d2b15562ea4aa7865d22261e5c881875b04c240fc9eb836b027a04fc1ca8d1f08f226042b0869f0d4e142c87c475b8cc60034636898b1a3e11b43ad81a708f204f491f86a50d3a193441a8395200d262e0068c6d155615ac46841a58cc62aac0068c6d17fa262c1c7883b1a1a109c5558101034a084c68f9113027e14043cb93d7212e0984a968550931700345d48b53155631b45128bfd042e562c3cb91031316098498093d723a604f409f8d1f034a11e44c096350ac21a7c285839521f1262e5a98ba917fa562c3cb90970b9e476c0d384651a3e15ac09f94870aa1214e10b885290b7042484f483b8ade413c69247918e1248023a8c6e328d116a681194990a51152e5a28b330af6152c51e85a92182206440a883b205e32cc5858607205a2d3a2d4cb450a662cca2a5cb45166614cc5a28b330a96206440a883b205e32cc58586070f222d3a2a5cb45166615ec2d4898b164e1d447a8950d0cda2d34008846508f22cf4280867f0a951d465a78b33168a216c41d87508b532d14599857b0b522c9c299898a8b532d145998b510af62c6c29790470e0e2c2c2748cb310ba20342d44cb39ea21c043a7866d072a4a5457e411b8936163c08d84f3238629e46d28d5897f345e427b4bf5923a48b25d9d35d15c522264448f5c974b2cac5ee8217171d2a7e2bd94111ea112261fd84890e1e54dc03b49c5a196111486e802f02463b02440c1cf0ade16aa3a3c7471102390a45cc01b24151db62a2858a896b33e49968cfa8873198c84543a783be03120afcba517f100361c48a0304ee0c4400695a1249e0e9c163815f138a1a7c34e843909691d069ce854fa6aa089a25ac61f273a16cc1134439801a0b1c330861e82bf0e9c1c4831128b90036927800d087257349279134801b0b1c65a84390baa1b245018277062221f4927943b001a1bcc38486a9096a057c262c10f1a7d057e28880ff02be433c2599618896b50ec18885d50d92003435484390e120b1c65a8d211406098492783a7096a4b7c91d948307d244d4114940328e2206c37888170f1a58cc2628ba51e26214cb1244b5a8760c442ea86c90d5210e43799243140609dc43e8389029a48b40ef819f00f634fa006c389074e50ec9278cb3196a1754364831122b60e9c9278cb5140609d4006923903c60bf40728740801b0e241d3943b249e32cc21c85d5062221f425a866300221db478f8081001a12c225ac2c7196a586221cca03071218fc37c8a030c8a18fc2328cb50baa1b24a1d813d04ee0c4443e924f058e1c24354841309fe03fc0198bb302be03042089051098a520c21c8bf5174634543578659015510e625a8439008e22e4a019471015512d65ce8bef153e1964084949302f510e62a78cb7020610e4214852d096a13842a54cb7901e1da4404908f02f62984528944914812ecea1d83110baa1b2435480ff140609dc43e841300661c241639207021e0fa47d98049231d2e965d28bb329122d9265ac5d50d925322659d15727b92e965a78bb3174910e621c8516996307246b34ca393de1aca33bc5cf27a20e2cade827124fe0744a3b90411d3a54ac95995af1b3219dc81592a698eb15fc0da49118232427448887a70ae61f1480c4c4d83c61c1484a8ef71c421344703916901ae3ff40aa80df1f5930562bd81b497e31b1436d45858cd2173c0128271020216140d3957c904b0d7c0da43298d7a0ca4ab8882497970c1c1cd952097070e741af4b15a15a4c9c3804a818b9a1b14a5b93b301860b8c83693e88d9f1b3c3a749c587121b7a4cfc109039e57aa4cec661208506d60da8cb70c462c5236fc3112a064b2231ec3952c0d16669ef9582873f086c9c141b5962a18f42e6839f170619a4a5285e9036a267c9a0439f99762c540da865917961abc36480c705d6085c31b8cb91d0a31d47758c4d062252bc6518f0715020e341cf848f8f2a498481d439f8ada421c65941b58dbe19b44ce80c7182a27145c18659162a0bac5e586af042e52a43ce87970f421e2438f902f052e32ec35e86ff0dfa1bc4344839f036a12f42478599019a415a4e2cb150cd2173436f85e9294a18dc65c86c529f64d1a36fc6df197218dc58a46df962a170431ec62d196918c64f78c9e8b832fc49f444398a0e1a8c28e84291ab5081e35686af17a102ee7bf845f1ef900d68cc85c10be6141428385030d4e1a8c34f90871dce07ac36f80bb0db2147437986f51e2206740a6813d03de1fdc05780e3221a081c33684390902193c13b934f21a200d43a19659196218f45b18631291e334465f92d9196918f67c08f831cd23dd221cc69f0db21bcc84385050d46520479994b7048e57ca103c69f0db21bcc28186a327ca192c921820720a502ee34f90871dce141428385030d4e1a8c28694b70e86183405d8ee7296e44f40f593ed096a1204327843907260e3481f4439896a1be436b89c481770b8c34f90870d4e07ac28385030de61bdc36d819d017606dc31e8439066a53aa8ccc5c1000a143475e40058a0a1a7c35194b70a0e1a9c36c851d0de600149b045c1816e01bc03685030d464664ab687050a82170490287bcaadb02cc05481eeaacb335c63f839918a951ce1c5827123e5506e11282230065484e1ad86c706c9324e2bd89e28ee71dcc5b74b798d52418c07e893e956b) (q (ReplayFast.packedGroup 6 0x15e65a98059193a02f45558ba905d234dc5d48bfd0d5e1f0c3cc94bb0d2a23b205ec75b00b202f4692828318da0e3464e80250cc2173c5d4865905da19f42bc91db0d661194336869319f2139c3448827105a1e643f587cb10460f1420b83950bde0dfc10994c117f91a4e1418c6d017a0164a73467d817a262c692457984c22ff43578059193a0a0c636802517520bb432c85cf0cc20e342bc87c7105e0f1437283950dd6347a2bcc7891f1909a68dc8eb70c9902f65fe828318da0e3402c8c9d017a0e542bc8d1f1a620e6c61e831107020dfc0a882690ad233e43ad828318da0e3451294b30cce3934213911b1a1a08042bf8f330b7216bc669964b292909a61418c6d04d2196432a877b175109a61418c6d017a0e541c68059193a34c41cd8c3d06220e0409e85791a3e1b943578847212e521c134854c8af30e541418c6d00b232745058c3d073634c205ec059193a1abc1418c6d071a15e441d8d1f02aa22343ca8ba90cfa33e432b915d03964c943868103017a427c34986af0ae642bc698483b8dca016464e85790cfa33e441d8d2b0cb611a41778b5290771b9402c8c9d0d5e0a0c6368795004a2ea233ec5790d5e0a0c6368059193a1e545d4867d0caa1dee0128d2a8cfb1abc8ae84690de2072c17387a114364f2442045798af22ea46988059193a0bb41e287c1205e0a0c636867d1a3e34342bf93948cfb594494845798af233e404586ef00b232741418c6d1a620094695910d08d60b9c97f821328be0f1461e87c50bc60d949b6457980b20a0c63685691a3e0ea60aa84c925210a0e1418d3086eb1bcc1c9807f298e389a1b9c373020641d43cb879922061f0c48a91d286e7022c1c98a1b033a072c2bc436da0ea4f6c889428385062ff21b5c5032c090a0e02c8c9d07320a0c173836d2226428441a8797211e098409e902f06e633e41b5894705da2ea21b6c059193a0e641b691d30f5a1f0cacd87af211e04cc83a436d84260a0c130827d17520dac302836c8507016464e8399078a1f2c141436d80b232741cc836b07260dd41b687cb0f6a566c0e588c686db0dac1c9828305ce461a141c85f0d5e016464e83990dce0f1477587c304261e643d6907523a6248c0818261027a0db4378828317520ea467c865b1a5607841b543a98c0a0daa1b6c2610426016464e839906d60db4302954f22b234aa1b6ccf90ad20db21baccf900b232741cc8bfd0f2e423c8179103124604f41b9cbfd0d5e195c4ad836d9a3e1dec9ca436b80b232741cc8bfd11522aaa17ac39901160bd43e187990f5a41d49fa892285eb566c89381cb05ce494c420813d12dd09a62bf8d0c80b30dac1b68c6d0cfa01641c7927104e24a541b988c30706136482a837480b322345fe82690d5e33e4719865720ca09a45558bfd00b2384c61e426986d60db4636867d071e0ea413482f5070620ec0c2873690770dac33e83a905ea0db46368269071e4b141f886f305664d54012822c87530dac1b68c6d0cfa199493882710d4a028a1b5c36d18da19f41d4836b1a561e4633482712c7d0db633e8791196a19a41c78d15155620ec3738059187a34c435e839d06da431c378866d0f6a5024359436d9a623454555867d0f2219a41c78059187a195c67c85cf108a347c1b6914d1a49345668a8d309a43159c6ba4d158f22591c6928059187a0e74187835f1a191e466988d2b0caa1e4468f86ad0cfa016461e8cbb2abe34923c8c67d1a561ab43738059187a557c6928d310caa34543c88aaa9a2b34ac33e86550cca34c4281955f0d5a1b9c02c8c3d1afa211cb098479028a584265dc6bd073a49223c8c56f06da211c6be8d1e8cfb19f45558ba900b230f43c88cf900e62ff45a98cb38cb232ca65cc6e30d5a51823c8c7910cfa2aac6928059187a32dc695888d17fa1ab45d486590ade1f3c8478e12996f109c75e4cb58d5e2ff23c8c7910c3d32cea5482170f3a1e24ac947918cc21cd46368bfd0cfa016461e8d0d1556384c3cb87a30f2228d233ec67d17f92d3e3d3909c8cfb2d3c6868d2b00b230f4183867d175251143cb87a3213a0e549af4b4fac8e19f2446c6e31a6119f65d48bfd0d5e19f467c865f2c26016461e8d310dc61f3c84794a916a519f65d4867d0cb22ff43578d2500b230f469886e3111a1f3c63687ff02b2347ca828d0c911b26f46864791873a34c233ecd250ace22320d2d04709e501663c88d250cfa01640068c6d034a2ff418486e7213e262e2b39613111b347c28192972c211e463ad9647034919f60d286530cfa4cec692467d8cfa14cc686467d8b2e34c43778059001a31b45fe90750f2e1e7c817880d1a1a527c33e8f5080b306941c8800d18da1b9c0818bfd0d5e016469287911a3e34342998575111a262c8c7488d8aea159c424888d1002072ca9c498b931633e421386551a55262e0068c6d0dce48da3c8c103283201660d2810307221c240f195d103323d5c5a787911a3e1be4939804909562d4c18180588f2306941c881e3033204f46868501131615342b4879119f12d3e08181a50722078cae88709001a31b45fe83091012203c84787b5118e0e541f88b53297647d45d4498b8afe34c20d2c1a519f2195c0068c6d17fa0c247198aab0dce216a3adcd2b06d718b45a941a586d60e3c5fe81a51a56198c555800d18da195441d963111a1) (ReplayFast.packedGroup 6 0xab49ba8f5505460aac0214003804e3e6401e8f1701c200e40f481b91d2606f47d08527036e3b9403181bb1f2a068483781eb22aa12ec00384e1288e034c0958e4f243a3e2c34182c31f461f6433c90fb000500e60138f990976001c270803d1e2e03840c781851c9e3b94a23812b00723a4c0dc803f03de033403a812526da146a03cc1b900f1033601e8f17037206bc7d08079a28203ecb0b858a80eb0f04069806300ea0f4490a8f951f160b0c98f962280eb0124070915309563d5497e83030546010e7c5931d144e3e2201fc007007a3c5c0c78e4f026e3e7c06981851dca064c0138f99097603842d885bd1f421be40d7803f1f2e01248a984ab0606024401d8f8b05461cac86f8f88807f001c01e8f17030a3b940c78e4f026e3e7c2d88fa1035e16f42cb812b1d2606e401c802709c2511c07580631f3200fc0218f9b0a8e12e2021c03d1e2e001c0c986f901a6063c72781851dca03ac0b380271f3212ec251863f1d4e3e2498e90e523ee3e5201fc3f901a612ec39f84ed256e0af4242917d1aa63e6c26c86711f45009e00384e1007a3c5c013803f1c9e4184021405d808a41ea021d0e9228e023a01fc0271f2e00f478b812b1d2606e47ab8ee5024a4db422c906123ca06d47cd84db1f4215942a38cc50af612e2013c403296a19fc7d14007800e3a4c02e87eb1f2d001e3438dc9019a138401e8f1701c206e489d812502423d5c7278325005a009c0738ee5007e010c0b6816b288e04dc0da8f9f00f2150c2d885bd1f42001c0d78f9b023e3e8c0d8834b1f2a051c37d82d3151201d431f8e4a836351f41ec88cd03ce0e340ce407983720494a72891700f105ae01e8f172276393c6e48f571dca05b40dc812101ce01747cb91d720c23e840038f9a823f0b6426c918881c73e7ca2c81372276393a02ec4591b92123420b84e1007a3c5c02e811f016a47dc0719120823f00f478b8043091a47dc08f827b24661ce43df88570b2e595c01e8f1707c60fac13d92330e5e3e54021816b1f6e0a7437c416b9f2a033403087e1036206b4413411f807a3c5c8fb8f950086033403080e102d6059c8e8872f0f9a0bf48ab82bd05a61f8408f81b1035a3e847828e931dca3e6c07b834924cd05ae01e8f1723ee3e54021848d019a0184070816b0fea1fcc3f182fd057a1f8408f81b1035a3e847828e931dca21847cd416b90ae165c88440e39f2a01ac036806f2c163b947c484af06d2258202ecf8b1b92017424687330fca210c341827f1f463e24322961b1f35017612f8f8a808712fc25e8fa31ada3e8201ec1cb02661e3c72780ef01c600f409181212452452a01ec0e3039604e47cf882d1f4204cc727878f01de033c7cc82791dca0b4402e8513251e3e5c465803d07f2044421b80451b9205ac2448043091a3e6c24187151f3901760e2883701de144c7cb88cb02460c9462495951f320fe401e8167038a3e5406080bf1dca131c7d081a9019e072c02e8dc903360fdc24480430726051c7cd8483262101760b381c51f2a02fc7cc81a9019e06d40a381d7007a033c10083430e52017498e829b22ad0d0e1008f5507f21f442f0841e85a3072c411427983963d5c3c740e3839604e47cf882d1f4204cc727878f019e1a8435283c31b9200dc2be832506860c4418985131f2e160c3ac8f99098e4d4c46380371f4206a4067816b09123e6c7ca80371f42038c03a81479f123edc0a3407580c209e4322827b1f4601d4168871a8eb33d5c772816b091222322c1c5131f2e00dc465845920c23e748268f571f3610dc7728167091115f60e581331c9e44643c740e381c60fde7ca803700c203848f387d721f61cc43ec8075058609ec17e8f8a8787072c09c8f9f105a04cc727878f019e20ec88c81bf1dca018c0e28f95017e01140348fa1035203bc192831106263cb408883f702ce502c28981d71f123edc1b4814718be151c7cd840b1f32131c4659302828f0da4031857d06d2018c0a391850eb2160a0ebcf95039609e413d829b053e3e2c1f6931d0786075c5838575160920ee3c780f902411faea2c812b0fd520b64168f168aab532c2aa425f8e56097a071c5131f2d00ee98e803b1ea903860718f8b01c220ea12fc25f1cb51a1e3438f8a81c7038c3438f9c918f3d5c772488da0c23e6a071c0e310773c5c0568822905b1e3c09991451c9d208e3c781331045209e7728f571d25208e1aa8e4e8fd7144c72747c583fe53ea360c66d0b81190e360839b0cde52f2237c6a50d3a177432190d10c09050e04589a30eb611e4335846f2272193435186a50d3a09ac4c0814321a2015a3c8c39706e51dee42c81cb2bdd1d6e0a9850b13011bae33283930576461c04295fa8d270bb4a2f442b8cce1b1c71d85cd085658d4354911d03fe3a1a317c6c50db1050e0a18d410ab9108e2bc810d0846173c9e895fd283657b40194423884648f22bcd5fd282d0a0e27494c4817b009433b40598eb60a0c636857907161a4c81b80590e161a4c2bc8a252a8a593c7b48427050631b41c590370cd602f45558059193a16e42de8cd31ebe073431746938af202f41418c6d071609c4332875b0f22173c057867dab524c622f1c657187515e605e8aab0af215ac68f85030dde2ea402c8c9d05da2ff433e8d2b2a9e178c3c387c528a919f605e8aab0af215ac68f96491c65)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x81c75e8417098e2c4c35580c7004a591c89a8b1908ca0a12263cb1f0c5232dc10344c39502432433495d6897f31fc1768b88897b1eb4ab544bb8cb2195c5c484231959129e32c8b8a8947332c66b8c55150e31fc242c1d30d9d11d61c6837e861f0e444644237840e2b8c11b8637183d08de57180c7046e0c3c23a84850e22298c084919f16d21abc431821727c5121638891e10a82253a23acae3046e0c3c1ad8bf10c463072187c6af018e1c1c3828c0b183207549a687c3061e206c97391e0861f308449c865916d24e7405e82132706300211bcae30d5e031c6098657046e1c1c3828c0b183207542b68d7e846f304c32b86af018e08dc53181090ae21f3c847822b064508de6108c1315c624e46c98b69042e0bac11b830f210e1de42a085692426305c6268342861f0c3c1b9c103017108de5b486570d5e031c60c84e70ada4ef481d871f04c208dc344430f98261abc06383230f421bc432f8d9316d1081e1038c1b08ea081c60d830f1d0a31ea103ccd1040e12141b98a83040e15cc668929118a2123692681b486e7081c2b986cd199e33440b3848d06e60ccc947448d840e12146684373982a331a103c30f18f60dcc3668ccf040e031c2468c510712128c3d0894b234e43b437844a3a4f62f42246cbd106e62a0c6688f8f10b21e6470943738d9a333c1878c7b17a233441c88373198e078c22c8c51073a57c47c744598a823bdc84a84d103c60e4439a803f02aa05348b4437399a20dcc628839d17a20c1c4128cd086e7165c1878c7b0d9a333c38388fb234e32a473b856d06e614cc0da4373840e031c887430f96360c3c66383731836334460a9568861f2f441b986cd199e1c146688c1b07360c3c1838b1b1c4a22d45c24373891a0dca187c30f18a2128c22c8a8289473344628839911522f42187cc51061e331c0da8cd10ab2324a187cc51236a306c1878cd107321c140da85411221116622c8475a0a2333a22cccd106e628545c28b1b1bd64e0c5e8437397a233441b986ef1c2a469c22c84a718a1116666883112b7a581c9598cbf072a04f4a9881b486e7331c10383c1018e0dcc18884591092128c400847503a62a0c5058837197e04f489881b488eb081c063881b0f864d3458d44598622331c4d685670ade15b465f8a831952282c0aa92910a0654741c688fb271e4a5c23a8385041a409a1b9ccc717a2081c66880c718a20e6438c8a8308b215b46548373170a0bb425ccc9303691166668820708b1129e1cc837311522a0a251c395018e2f442ac846883530c1c9fb93b521e641fc26581a9269512368288ccf09131b1c843448598ea32fa22cc2a91635107e2e795fd03a224fc85995fe87fb04fc43892c087f72b5431c8bce87f313140ce43f78716570a069c6c50cc2315c06943e38d8a4d1c2f64241847e567c12042978a0649cc4d1874b031226020fec6552a5d05de37286f10f6a3d34ad692c10b0207f441041758d5e1964424417382e6197410e82ed052e1abc0ba832302e205dca9441758f421e6437887c302ea4da20b9c21d0cba1abc3c3878d0f12423c3e38323063a4da434a81730de10f66070858487a30bac1768b10878716ec73f43bf92122c0a1d5d161224603949088d6f28d90da6627863915f50d266278c690c662bea1a1c5030a2a1c24821909503c60e4496a84a51c422fe2199cd590a8236e217ec621140a2aa2169c1850e750b463cc87c3269a2d0215ec21d11a10adea899504856b19b454f42a985de240a13cc6c1153d097e0c5898084af56a48c642358666048a0f4d5a70bd5079e2e885ee83af15c40ddc65f0f9d06c61d59320835f2dc45d5839916f906865b68ac915620874575416ba1de2d445d3821717f5051e6508d2903a62ab208fd1192a2a146a07dd1192a2a4dda075d22d074100fe0cd870d01be00fa073c1c9077d038e2ad902a81c3173c0e88223044a57fc23f8032808b011407881890221034e2e685e9238a357a068c04f085d033604282b68193095c7e540a18cda52f204cc6af0469023e1cd94bc80f32b4410c8b6080ef3a2c0968f0a80eb4234738405d8dee1bcc6f4962080873ebc2fd9014807f12a415a92c6807b23ec279403ba5da162a01cc0f72279009e00c831925660232003c5450b1d000e01e8f1701c600f478b80e100063e742dd800717ee07a2003c03d1e2e000c7ce85bb000e372401b80c901c2059c27d84f3096e133c26684831f323e6c03b83fd26e5001e0018f9d0072127c7cd84a9004e00f478b8007030a3b940c78e4f01d6059c09581371d263e7c76180cd00f20f4490a8fa11f2a3e2c2618547058603448704039804e000c2798f9c804f00f478b8007031e393c0018f9d0b7604dc7cf400780063e7401e8f1701c2001c0f485bb1f3e516409b805d1c9d001e0018f9d094e3e5c01e8f17034206dc0de81bb03723b947d08f951d26018c0958e4f0552023c7c58483093e03441618f9b07f6130c39e870e800700e4003803d1e2e01d402180e1007200f478b800300ea079c01f809901421c241e08007004e3e6413d9375055a0aac7c5931d0f2600ea03ac0271f3200f478b81b91d2606f47d0852709c2511c0da403f800600e4003803d1e2e077401f8043a1d2516c727801902560484749403f81c200f478b80070072000c0ee80d30e120f040138f990976) (ReplayFast.packedGroup 6 0x75e069848309ce165c2bd84f31ae105b62998a9e81a70db406986630ade15ec35d82a103ae175404d86c502da1ab432a82f120390f1e316833282db0db415081d70d8a034c04d85d50cc605b42b7820709d214bc54f82f18cda293c961864920da442a0ebc72f03ae05b42b786e3100e1c644328d1885430db4069866303ae05b40b383670af61aec2cb847905e2550c35192ad13020f1c623905b027a48fc0e184df087212c432686070542571c130929d0df21b5c1b795d50d0e18b464c42f18baa0bc21b6c0d303ae05b4298859700b21754178872f0a6215bc37188070e32219468d41d782da15bcb068621040d05b606981d707320e7433385310ade059c2bd859706da13a4310852f153e168c33688170f321eb44038865090a128c2e790810c964ac42e0858b04c230cc5f6926906b241d40b68ff3107e37ba251c79900b2199c1b3908125622fbc61a906120ea1b243a681030af1121633684852102323a242c66d21021704646436d81a6075c1cc839d0a62059c1b3857b0d76165c1b688592a1a1bf433684850946170463e44858cda199c2e790810c964ac41309061090a04fc432880f0f6a49a45ea93e917a5121660b8e8519850db6069879906da201c43280d30af61aeca508815205e1bf433690811799075e395870081a7075c24280d283af15bc0eb84850e51075e0b387330d82075a399c56f0af61b8c274852f0b46205c38c805b164d1ca66418c732a761ab427482798a5e56ea069c7330ade059c39480d318e613a4297827881a71ca474280d28e671ccc29889d50ade059c1b3857b0b2e1ca46568d2f0a5e361c2d1839d102e30a440386c910ca4bec67447338a6215bc3718cf50e321cbe40b94a08a631b8c29847298e5e1ca4655950d0e57580442e47298e5e15bc39483670af61b8c31a84e90c4214bc6c389d100b2168c1ce8817184e1c6436392fb19e51ca63978597151a1cac394472f9522188453f472b8af604fc43292d9100e19bc40b8cab09d214bc2d1472999ce1884652467d8b9e40a4b1f8f710cf91c8629991e885a70b4c0c291b68e3715b484447198d5a45ea387c6d924261b8212fc5410e0a45b46ac850304be571a381d39d211e50b2261c4c326c11b36357846911a21bc417382130f6a56cc15946c18c5a081a35bc5670aee1c0a1f1c5cd07c50f1e23c803b25590bc6281942083531b8c40d88590f861f3c3d3839b0ea20f1c17881a88d5718d4199469b8d8a421a30ecad70c3a2b62343ca3f15da17fc56c40538de6014c7d9468383aa1b3a33dcf5b22250f66afe83d885a706dc16940cd87260332338c3932b09197634e87d28c77197ca1f423581f208d22ecc5d9255d18a62e6932e83830704756409b8cea026a2e8c6e50d35163e33288448a6314c433d4415882a4a4a2c1c4272afd160637288f08afb1b2498d45658dc643122acc659250d14d62ea863a851315bc1438289294513b6084856f02f5132e34c90b0877f566c8558d84866706d41528b190a662b342658af506121abc1998241077e2c0c383839116422e0c5718359119213b43298ab713fe40dc88f44ed86660efc5818391048213b44a58b1289db2c8419983bf16060e441208707036a0a9458c8533159a132c57a86af0ada197c4ff89bd06b22b8a1dfc2a51632132c57a81b503aa1b3c59042a59642132c57a81b5159a0ccc12086bb077e072c0f18b0307320a94acd81030f8240bc6ac879b0afe2c5a1dfc333048228541208705066613b42e289fd09a20efc56684cb15ea14d427b922f01be066c0cf813d020638b41ca83991e3e2c0a29ac2410e0a0efc8b644ed8a8209021dfc2410e0a0efc2b98534877f132c57a833307222c0c1c981b5077e278a265cb2104820ccc2768705159a132c5718307036a150422c8b0317662442276cacd09962b8c18381b50d5e0ccc12080c7163214cc590876b06be2ecc581870711f648dc58944cb836a09041638b0309960e5459084ed162a2c62276c241058e132c59083b107660e545668333071a06d4357870527f6194c47d8b132ace2c5c0aa91f10c7e5472265c241058e2c0c18886c706660e3416286df14164b2441b8b17048e04f459081b5099625c458c44cb836a15fc2808acd06661abc12088b7018e15047998b130ad2544484444c781f63aba199c3330d5e2b32199c4c715c60ccc58c81d7160628dc0e98b21036a1b3c57a83110ed61aec2b780c70996194c32c9427156d132e37890a7203a1f2c67f44c7836a28dc1998b191642075c581876b15650cce59081d7160628dc1998ae324b62b32199c4890481075e0eb8acd164228dc1208541163206d408494a1098e205c5718799058e41d457a41d7848242d45718acd146e384c84784cb1632075caaf8ab683af2b3451b86af0482031c43181d70ad62c4c58b850306662602265c241216a486a263c2410a8217fc58c432b8d66098480f4241963e0904142c2132b3909061208acc81c30c44070861484832c7c8288ae328863a0c3cb87990f461f0c58f905104822c0c5d98b1f15c61adc1208b03065604bc1e34241963e2b34ace82130eba081c1208af522261e5c817910320a22b8c35b8b21073a495c39086fe84831d741038b1f098e56741098b130d56031c75e85cf0cc2105c0278285146e090455b82232bfe3ffa142cb1f0eba)) (q (ReplayFast.packedGroup 6 0x42d43e881c90036004c0678e7307ca07ec5d68b590a6e07da0fdc11900b61e9c74440cf80b637ac5af40bb8dc242d405d8aa70e0e033c3c78db2819f02ec2c580cf0cce1f4ca2095c6819f1c1c06788fb03f5033e45f82290fa242d405d8aa700360fec00984371172039c06741fb80360fec85a80bb154e22fc00d87d1216a07ec5ad8b591aee2d9a0fdc8bf04521f4400d8533002642d40fb8e7316da05ac10c8119163a2ef20fbc8bf0dc2004c85a83e521d23d744f78756817702ec38880f4817722fc3e8801b07f614cc05d87d3045242d41c880fb002606847398b6d02322f8476841a18fa21b841fd853300260f945f0942a81771f44370801b07f614cc45f8013216a02ec88c88b9105641ac06783e522aa09247ae40cf8a6639cc5228b6d039e26ea05dc7d10dc2006c1fd8533117e004c85a80bb1b66555428e83e520de41b42138be10a3e08a412d8f868177048c092802d24a202fc5f082491f61006e45f81f70342033c08590b50e0e1b843e881c9002607ec10080c3016213bc9ac83e5111227bc124801b117202343ab80bb0436016c10340bb93e602ec0848a488403033c38386e1040208f498584a5275508f610080cf03f607dc08590b50e0e1f440e48013047a124c28e88b90b2a02fc8ab8249111108f63e890b50e0e1b8406781c903ee042c00984a5093651041f3930f111227bc2ca80bf12d5080606787070dc21e3c2e441fb83ee033c383906103f64aec2e484db23aa07948e2937083f707dc06784ef0d0d07de38380cf03c63bdc84a83912bb64d643a8933a8393468c55385c4834341ac085c94f045104164f793a90565033e38880cf11720414998804b20d5041638880cf117242d488c95550026213407388bf1ce6085c02d87da81cf004c3e886e1216a0f948aa906f049241b444440d7815e450a06ac62f2195033e383936280271f4406b860700261f4438390b501aa033c56481090c5e2bb4199851927a9033e85a86e10fa2033c00980d52cb61c1c08c80e71c3e04246d983e507c23aac0828d9f242e516a082c073050e2b3c8d98e8e81cf0464557810901cd035600980cf0fa21c1c85a8103223222e421b882b020a042c08c8e8f066618bc06a410b8dc242d406787070fa2004c88c88b9086e20ac08281a115624d141f090e91b8a01cc8b68ae4820b040c317906b0666111482f810515ca2ac4b298aec820b046439d8aa31b3d004e06787d10e0e42d45198013020618bc51f873b0665004e0678a310d5e42d451983070fa242e451c81c90216041400980b91475004e08c86c310ce541429782b710060ffc391909d065a0b340fd801321aa17d411e41c994660464073d3791c3d033e3e880cf01af14dc19940cf8e0e267485a93790e22033c07387071e2a2c9c56782291572087474740d58e761874ac88b4c819f42d49bc820101ce1f5c1c881670dc21f4485a83c11d02033c1ca83d31d56035406b82651d1e072418782a31d421dfc0fb8a352bde1e92132c3c1216a1b8407383d31d5609ec0b390cd1d320c3c16082af05f107266cf8eab04264414ab182b081af039c37080cf07a63aac0b390b5078208a41328e8f01ae037c6cf90fd220a0afc74c89ef1d41035e073826509c208a474780cf072a1f4406b8b630ada1c040b540d781ce1b841148e8f0fae3a041e98eab01aa1c1c1e08ef726b207246b3877d1d41033e07387d701ae033c1328711245d09961148e8f212a3b2c2738b62819f039c3eb80d7054e3a3c7408ebb02ce033c18782ab053a367c75082c904c90a9e38382a72085080607390b50e22181c11481a11d1e048c00c8eb281cf0e443eb8edf0e221f4438390b502322b943f08229040202bc05680b121261f645748ef701ce3db2100c7e127be08a41098711216a1f4408c8ae51592044c1c887d71dbe1c1c6d9924b0096080482182ad26520a9c09e83f1072a1f6441a82f115be4d6494547e18fa21f5c85a87e3142a1f823f1c7d70af21f4408c90b50e222b94999812d1ad223123f0c119022606849a247d9872a15b485a87d109ce361c57847d78dc21c443e88707216a0f041ea83e503be078c78a87d685f30be46cf47d7a346072c0b382290fae3a3c75d8eab058643f46cf818f25fa14723ebc2290af204649998ae5034235ac46247d387221c1c8d447d18a921c1c3178b350c420cca3e6c549066618ac59947bf8a7613a444047a785d62d7a3c9c9ef1c3114f629e825b0f263d741f28e5e8f2704c409c8e7507ca3a423c7c3e122d91d666d983e50eb11dae81293a505c2440228cc445219614623aec5e704511d667088f5c8363455c0d845498c7206d203cc54900f22f8a2a4c21b0a911d4601f81c326451d2e9b290cb1c451cfe170954a8e7b3cd4455473b823210d429b89c51d8a44647324739894a13ca2a5c54b16a11cce2228447006253a2397c65901311b8638386e08e570bac78d47298a021c82380c5331b0d1a1eb15906c8ba3484c84345798d5a58da2a4c217172914c683a83688a5f526c15b85490ba1128e4b38f22890b08e46124439981a2ddc523436d9cf604ac71c432980b62cea129c3072a4a0e6c995825306510bc63838c190db22ba43628627186d0a86303822883af444c1b440d38af61b8c06981d70a6648da0ebc1cf0b2e075c069848309f2139c0b38bf31ac9) (q (ReplayFast.packedGroup 6 0xee49fd870507be19842378519090615a48c589f88a331c148b689ca88df1c14031806700c201942ef8e7d11f61e0c8c5909708de27044e1855313ad11be2b489a10c6622f21efc66111f623948c5856911d50ee62a083b907be2574382862108dd129603080650ab111be3178320831b0e341dc83df031a259429b895c8773018c03388e711be350c1b587b3020620046ac88eb0aa623e20c6c70507be18bc1c6895d12ca018c0308321077210d46fe818d1dfd0f7e031806100ca350c9eb87b1042e1e242ac88b0852b1e242ac414382860a541a1c54100250a0e1418550852b24a41ef889908de23d403080650a3212941c489731a861ec43c487ed1cfa28741a181010cb20a5228cc7f10cc615c44e944a5a09e050a237d55f028511668af83ff8cca09c4ae943df919e050cb23862d14390c3e6a18928850714044f6414382860c3c1418a2b02860c3c14189291402018c03392a30aee20244078801211e1ed442e8d4312e600344a886bd2bca1bf41ca866d252a23d4196d4a9119d0a0e19682830ace1fc4033806307be408c95189f087bf018c40787690f6a13b46a1870707be2594725888687bf1c1c03382b707be24cc725887287bf1c1c163904310ed0a0e009852d00ce244c141890a865b0cb44ed436ba56a350a196c9190e0e018c19689691a861ecc3b384ed11160e444a5936b0fe2410a196c9190e0e0b1c4a285ff1116410c47d94d4861f050c50989f513c2018c03383fb061e0b1c1b48d430f6620042a98a16861f27d41878391065a15ac447430f93ea252446083fb00c223243f88569138e22fc65988ee82870c3c0a1432d80c601841fd89491356223a187c36b058e0e24383832d1292560437c89e102320f7c187888e87bf018c03281552a3a18fc737432d86d60e2438395810df20b1c3f8856d0cc60cb21b5c0130a5a1c1c1b58369120225e435786e307be25942bd87d510ee0e4437c87f10ada1c444af43df8cb2195c46f88bf12bd0dae742836b07f6285c4a48bb11a860e743d78b4f13c10dae74283df1a860c243d887ed24be0dac4eb89c1170624ea1b5c6070a061c44331847906d64ab44c0815711450f7e383892f114a244c82180d310dd0eb6190806100ca0eb46e38dcb0c8a17dc6e843ad80c217e42fd8e010c8a42f214bc56f0ada220a0a1c929075a22645158a130dc6017c0a1906702aa45fc4e9856d24be1fbc0ba88f504e220e49598a7d008e3a720a1c3df143a24a41d688990722018403289731a861ec43c487ed1cfa23d4509805f24be274c28182970eb6050c237942087bf24a41d688991426018c03283df084600944e989730ada55e21efc3ad113224a447a88cf00c60184032821719662544a9193d712e50eb64948a130ade28ac371806300c21abc1d688f507fe1bc442487690f1a1fbc0bf834307bd0ffe32c88f4875b1abc509856f14560eb43f487ed22064ef46a1897307a756f44e9865b07b228721d6ca1300ce018472289d300c60194ade829712e6109c93b865514390d0e20b806700c2019473e8a1d0c76109c4e9432d80ce019449d89c1133213cc27481191d9218fc74f430f8fe2198c95042f9842e2302178c6a30a0e140c282823d2b0619c401942cd87261bac9aa95e885930e34281906702aa0824b0e8e9c85830eb494d42bf8a620fea0d5c04d279a06ac23c8894856301b403780b5016e25aa157c3b70e5a303a156c08b2106471a153c0e509e619ac84142a19c3a38f214ec10f021a01140e18265a27e0aea11ec031045b19942ee822c847301b4100422d84de080210cd46b0459080632590390c9d07ee18e83fa83934c7c99a8332838700cc2d0811083430fec52e81cf14a903d6378909f0f420c241918aff042e2dc206ad62716c9006eaa386b51a1d004e06a801b03861c1c36c86c50026033e279874a802742d437080130036033c07a87070db21b149ce839101f6470c103824d1ea60f947398c05043614f45e98239175903d606783910e0e0a8407a85150bce1be207ac707123d039e6d085231bfd033e06780d50e0e52fc28b88b9109a20ac2f3940681ab1c1c9d540cf81aa147406a810101ce1f4485a91190026072407a81a11ce6033c10d81030386006c5468d1d0a423ec429982f103fa53e2067c707216a18bc06740e7917210dc85a91190386039a0d0c1c30fa242d41fd8be10a663b4408c8a53039e06847a740d5a16a1c1c06a81fb0432596c100421980361b8406a8437279a19841f3420180261d6437041fb8c5e4ea206ac0d50e0e42d436c94bf0d8a093445c851681ab004c3e88707216a4de406a888883ef2d8c0e78a448393070c0e485030b1507260e487d1216a2a9c0e1801b00261c1c28a92810a2e04440fb85630c0e135c92881fb1cda4714444862f29fd07ee30391571a0107de0e1858a839348ecac341c38dc207241f088c90cc2006c0e18707123e39b20e4d55f0e0e17249ac801b09ee02bc3e890b526f2070c3438e21002618bc127888924a2452405c41c380361c1c0f1909526b2070c29c8fac83873bdc0e19095216a11641a1916882173ff41c040cf8e7e22e412640bb84ba09646dd401b83ee42d438386e1017607246d983e1235207dc370801b216a1c1c3e880bb039236cc1f28013117e042c06781fb00b62eb20fbc8bf0176042c370870720d6) (ReplayFast.packedGroup 6 0x18c032890527ae085c458405598de3eea029c92f15e6234a014c49f258d002e08b802901ce36b4030806700ca3764029800b1be647241ed400b80ce039c03080290016381404e805300aa0294701400b8052018403380e700a636b48bb8df3022e02740b28d9d00aa380c06885271bf647146fb809f001614843348e3a813f0184033806510523762005c06100ce01946ec800b013e17cc3048dcd064e17841218dc321ce0a6439392451bc9045e04e80530052039c02a806100ce030c6d681651b3a380c9fe8df3022e13740c48dfa822f019c0308e03014a3812073c05500a60274014806101ce030c06084d909aa0eec08b814b02ca4afc9bf86470d521b1c36281c1064240940f783b881cf0154029809d0052039c08b839314fa053c030806522ee37541398947224605da139c06500c229f40b28d971bba414c85e81898a4e03420bbd0c3005e03c48908a1b0901053e16c8736822f00a453e80530726045c8968736822f018401480651bbe01546ee8053013a02946ea40e780aa014c04e802900c2191407386c70d8a0edc19089b1204a052c1dc8165022d039e029809d0c8a039c94e814b257e4dfc7e9414b80aa014c04e802900c601846d78db1014a36aa073c05500a61914014839300c6018407395c9029636bc6d8819d1b561bec081817682970e4c52791390052017c0db814b033e00cc0258784822f07bc0e040e780aa014c04e802900c2414c75184812caa00bc0c481652b4a070406881ef1a9636846ff8df901ce149408b814f1311045e033936b07be20542d1811713ae281c24580aa83df034403080a51c02149c6d141c180c237d46f88d9b0a4e27844f8857713b5062602a8053013a00a403180611b5e36c40528dab065e36a2052c6fb01a2285c2ba8a0680ab02742c540538052014c031806100ca053449240538052018c0308065124a029447d802900c20194029837b128e374c3fb8a5f0dae36d46cb812f1bb5014eafc8151005202941c988fb0cc601548e38b5d27a60134029405580aa126c153910c80ab198c02f8055096102960f78189013a00a414e80a504e229f40e082732caa4434363954c84e700a41c98272853b00a404e81ef08d6009494a86410b3109ce773819e83df00a4030806700ca09c46ec4189813a00a4235823d004a492a0bbc97902a70dac497414f942e0e641b440d1930627c41cc8964813b00a41c9805f0a0602740a7815301a2157423f847d02ee140c068855d25a619941c9809d02a602bc0c4851b2c9a0dd4132893e8313140c2ae847f0cca0e4c08788510a6a09bc15c80a30d8a38320bbc665072607bc062819f021e0a7429a95a881a319941c9809d02a6053c2818c4721a600ec26f81ef2272067c0879264813b066c94781bd2b11025e3f693bc8053022c13d8097013a027c031806700ca06240688029022e26244e389f506d2195c2b492c102ee1ecc345927c822f018c033806100ca4dac1ef87e91c8a10144bf40d1942e03444eb4029872600a40c493c700fe02140458273138e195c08b429b8afe278208bc08b138e27d42b4807f010a0e4c02f806300ca4acc33282710d4a0c4418c8f910706457c4a4811707f60b949078ed529f204a4737427380be018c03292b30cca4f6413886a5063224c47c88eed0706045c6a48ed50b3e3bba0c4c02901160624157808b00c601941d4827305aa11bc7768efb053e0a6c16e95cf0dd511be031806509ce275c4af92c10f6a217c3a789c085ab022c16a84e713ae0e644af42d580c6019c0328f011dda0a6c3228ef10d023c0a157c9312a2e56aa139c06300ca25fc4ab856d0cae49dc4824189805202141d48a17243e262402f806300ca0da496083990f6a217c41e832108fe17540c4940b21e215cc8468f8f12910626332806300ca09bc1398ee92b9e4a3a014d2d30de600a40c4814f02a601fc04285350c92193c1378a212bd1062601481850312022c13d806300ce018403282af02ca0b549b583df0fd239144bf89d7080b257c4e1906925810f7e031806522060f7c4c28a07258225a21efd103212e018c03380652546154494f897885ab025c04e809f00c6019c4c489c7142e27d41b486570ad205dc6b18d510252353a157c02925a61bcc042815104d714d40e840d180c6019c0308a0713e239149379130805300a414f92d321a61bcc03f808501a247340aa814f0ab657a47c8906317ea1b1c36986d10642499c31082ae81a34b4c014829f03c20624042808b047a0a7c379805f01a20c8436285d527d62de47e640d18be6279420280d080534b4c86986f303120214045805f00c601949ce822d005226244e38a1703fa28341b486e30d5a4b043da86f10ad20bc44fa851b238657a2116c07f010a022c1d4814d02a209c491580eb047a14d48064029a5a64e7486989310de606141c98d95045a00c401785db08fe102c861826b0c8a4f9416a802907bd09ae8919380845b017c96990d312621bcc042808b04d64e0411695e922c21202116c07f011608b489c814f08fa2fd482a426b830a02141c9826f053609ac323803327fa40cc07e86a90d8e1b1436986d1204a4c74570859a87bf113c199418d942a06321dccdcf1c1217f46ff418d8286018c0308065031a241445288d727f60e3448085590f06440c960892e831b15040c693fb0fe2)))) (q (q (ReplayFast.packedGroup 6 0x227404e8029013e285c6ac810302a5027e04e809f24ba1d7c8818d43013a24ba04fc143132d02760058143013e039c43d809d2b7a255c0698982813b039c0a1809f001621ec2b786e312fe497c32b87ed0139039e0318065013e039c92e875f22064b0481787650fda1da42b786e30052002c02f806700c2391408b812b2b7a48244b689330b9e10ac2c7412b92be0f644e541178d5a4f0a073c09f0dc6002c033806101ce56f41ec829711062244356865b21ea3912073c00b013e21dc06888870f6a4d0a04fc6650052002c0a1806300c2027c43d89890e0a4a144ab89051a861ecc3b38d5904be040c4bf857102fd027e33286e30052002c04f838b2b7a0f649fd89c7141a196c44785710d5a018c0338061105e1bc43f68769092e4d9c0bf409f8052002c04f887706d2240435786e300c6018412f895f0cae15c4424876702fe040c6ac409f813e018c03292c10f6a217c41e83210052002c7ed88870d764eec33685c111220e7c433409f80c6019496087b510be20f419087b10fda002c489890b10de1aec04f93bb1ca2243a068c00b0286018c0328877258221ea04fc06700c215c4aae409da59a2412014c09f11ea00a40058899013a28ac2b889d313da1aec28181431322018c03295bd255a25cc2b9836e813f00a40058899013a140c2b889d30286264403080650ab21e0c881830f12e60f5c23c89b7082a18ac50e409d82862644005889900c60184032809d11ea15643c58767277d027601481431322027404f83d312e60c3c3d68a2b0fbe233a04fc09f0ed21bc43718a2a813f050c4c8800b1132018c03093be813b1abc494405380c201942ac809d212e1e0a014c00b1132050c4c8806300c228042b593bf001622642b5806300ce1d7c84b82828017002c0338063013e1e0c84b802900a6280204ec6e500c6019c04b868b0aa100a604f87890f8e1e0c88181430016264404e88f50052018c0328a2b258225cc176942f0d1d027e005809d11ea050c2528990813b050c04f83a9001603444e9809f00ce0184500809d0ad2202c3f68025143a196c24b841b136d03460058423143a18b4467409f801625cc00589ed00160c3c3d98801013a2804515806300ca050c4c886bb06de15cc3d687c30f6a217c281959b224e493441e81cb05ce25441908e3705990276005806300ce014e4f68553145500a60058a1312520274500809f101e1ed40148d4312e500a600589291426027450085670dca1abc02988f5013e200442487f102ce41dc014895100c201941888a2b0aee00941389607143a09a432d8ddd0116274a04fc063226227b204ec1430016014c47a809d075225ca04ec1430016264449486af00a623d4509806300ca1b9c6a1836b27ae1eb4881810304261f0c801871b13a5014e00589290016284c0298a010ace1b940a189910d5e025e030806501a1014e005806300ca24a4029897327ae085c4674053801624a43578143132200a44a88a1302b2282c4e98a2b072a197c2b686e328ce233a014c00b1252002c509802911ea002c0298973028626441d48a0100aa28aa029c00b0286264435780630dce1e441cb8da713a6440c38d40298016050c4c8806100ca0cb414a879c8017050c0c68029012e002c0298a1711de25241fd839b060e389446040538016025c04f802900a64f1c04e405391d6251448c8053060e389445e40d985da190a04ec06100ca159c04e805511f224bc35780d18cb24ec204ec56700c6019c4aa88db013a23f202ac39b00a9021e183924680ab018c03392a3222e5792029c9450736281a014c053005209dc18886c700be0154813802f2bb1015602a80290d8e014c1c68087033a03441bd9465058a175436f408780a6015401483110d8e027c04b800b071a01940438049008e147408094d91eae0dec1a886d70df21fc43768b2326d623bc4fa8b63138e0bbc81e40d180a6015401486c7071a067c0ce803506f60b1403dc6c70dbd0156029802904ee0c44363805f098a043cb0f402980a60c44363809f00160e340308065070a508c1bf8029066a0cdc02a80d90c02466c6cb8db5025e376c36b88fb2caa414c77183ac80ab014c1c6831106fe002c04f802900be01840328055219208a433085cf0d66476c10084d911f64bcc36b80811bb604dc000405580a60e34188837f0016027c0148335070a0544363805f00aa25ec108405580a60e34188837f0016027c0148337066a508ca36838500c2019402a80010256365a02ac6c700be019c0328185010e012403d8101018a522c19080551ca604cc7904055a0a6136402a936b0fe21be436b8db280ab01945b18f0902663922014c311071a0e14363806700c201947dc8dd308263adc0c28fbf01a23d8c014808700921c540808055141a51bc477402980ca3d8c0338fb900c2374c014805511de0be41fd40d180ca019c7dc80611ba6011c0148055142e0a6c4fa409f80a6017c16440978016014c4708989013e26148bf897f0cbe15b448286af132e025c92f409f9312002c04f88e0814b159c3728174813f24142b386e500c6019c4cb809d82ea20049514053813a002c0318065013e014c96083990f5a1f0c1e2959b014a0ba40ea88ee814b42b4460405380c6019402988f8813f002c1b488df00c2019448088ad03aa0ba410b828f2251027600588e112ae) (q (ReplayFast.packedGroup 6 0x4bc54380e718fe15a4661932518aa3bac66b425f81ce12fc5c48223195a04bc543832b018e53c47ac83230ad21e743cc8cc30f121f0c148825f2aca09841ca89b48537085c1204223a36a04bc9738a86825f04bc0738c7f06ce5594454412f98aa04bc0ddc327040d04be09781bb0b0a2e22097c12f03762e24334838b183e0c440b389b90446593c941802883771abc0738c7f018e09ec17680d102e6332c1038273109632b4213866723f249442f8412f81ce31fc92d8cd681cf04bc5c4865917aa06ec62a829b01ce0af410340e78b9e0a6c0dd8c55025e2e2432c8bd501ce44bc88d40e7837631540978b8901ce2a1c5ea8cad0666562c8d281c08537039c543856b0ae2330c6568387236906ee0738a87071206ec2b78571199632b4384916c837704bc5c4865917aa031c966878903760cbc60f41bb825e2e245ea8a0304c2214c199412f825e557c665412f99ae039c543856f17aa1abc0da82a50d76034c62a83210d7e06ec80e40e7865a081c0978c55066e332c5ea86af1372031c0068c1f053632b42b6835101ce2e221a8c39104e21994aad812b0c32016214dc12f18aa003460f832d040e0cdc665832b17aa26e48bf866319860a6c5c482710116251c1e7903085371abca22908f05350cb60978c55066e332c1958bd50d5e031c0068c1f060e07ec656917f1986159c14d909f211e0cb2097c33317aa0d44097911286a3084c10d939d040d04be19b8ccb06562f5435780c70f42423c378829b0ada330c0978cac866f591c8da433587fe17548af432f81320902196d3db28850cae32a84bb040d0c9e3168240864326e432a8657040e02f4656406d80da01bc902430f862e47fa02ac0bd00a907ee32b81fa861b1b94aa442f98a8613cc697859d1fe1053e43a814f235a3782173c6610e690b6621b95b483af2d8c0eb428f851e0cca16acc6b135d0b36763812d1e89010e02185f90bee3eaa157d37d124d0a9e5778adb161e355c5ab42a5836a15ec66b41d783ae0fea11bc23717590a7e2e88778853b152459a429b8dca47f214cc38d2b810a5e2e68ca30c1d0a5632c821711a10a4e2ba872083cf10940f3428f88c20a82141c747155e2ac45178abb0bfe2afa0d4cb250665002e00581a8814f002c053428180161c4a139c2a5042e2f52134c3d116fe0bbc563425f878a31fa121c4291a7d089e8e280c1024104169d08104842306d431c8b36840315b427386591d2e20bc9ce866d0f12084c19541fb8ada1c0c3e741efa73601620e0c2170e5506eeadf805883572fc43799360831b2dd40ea8b988313073c0e68c8882ff40dc2794179a552542c5ba4177998a18e45a14165871a4fea068c65903a603420a9c27f050e3d9a0a7c8750e8a0a047b5414b82963fd47e5414b8cfe3f120a2c3fb214607ea0a1c4d12ae504be33184790eb6140c0a29475284104ae13885d501d61164ab040e7a8c606ea070c30508e90346abd9526813f1dec186409d97ba29840398b64812f22e402583652c2a089a032cd932191018e37b84ab29dd01861ec95d72b05017e33184732bc2192202ac3d90c29002e00580538c6e1aaa014c271017a19f2005c14300a6025c00581091209002e04b814300a600a4005805f00c6018403289890a8201543c5876702fe15ac2b8898512fe124c28190b91ed255540d5406580a6018c030856f02fe1d943c480558286025c458805511c20184032865905d60a4a04bc055012e235c04b805300aa018c03081cd021205e43b387c9269a227a04bc05300c2019417685590f121f1c69b40678f56449a029c00b10de002c44e800b00a6222c030814310f6015443580650ab21e0c84b80d080a7002c030814310f6015443580650ab21e0c8818d4310ee1e1c84780530052140c6ac81031c1621cca328e790b9e2242029c00b113a014c445888f00ce0a5c43f862b070e2242033c6e30016050c43d86af00aa025c43540538286002c43d888f00aa21ac2b3805280ab0154005889d0286265c04e8a0700c6019c03089f10a0204aa02ac055013a018c03380e113ea027c3af90970aa6278204fc05501c2027c0a1898900c6018404e89f50ad64efa070c09f013a050c07389850ad6050c04e898500521c1403180e10a824b64317866f0641039e014809f00c6019c0308065029615ac09780e725820ff43d984ff0ece05fc081898e81cf00a438280e68297199404e88bd013a00a43828541250a18bc4b48feb0641039e07392d0825f018c033850100c204ae0e6880481cf0e2c4b240e18286260a04fc00b00aa223c04e800b11160344400809e81a3018c0338553110d027e01486650e0a1ecc94280d080ab0274005814300c6019c04f887b113a222c9518055101e21cc3e587b501a20c4493883952159027e0a1809d00c6019c030809f140e265c0e988050a0227c204fc09d00c6019c0a1809f24ba1d7c84b92a3123215bc1ef8763211e1da404e93c70d5e1bc4005805f01c219dc08b89f881c3017c4e1801d0cb6084c4fc944301c2251204fc09d0286018c0338905130a4a8c407876909d90276095809d0052050c4cb809f0e0a285c92e81d30ece1f249a688d2813f027404f89790716002c09780e7142d04be04f809d12f20e2c095802927f622143f8857113ad04ae04e800b1139039e37c9037052e1fc204fc00b013a) (ReplayFast.packedGroup 6 0x4a9c30c8d12840f05cc08b8b9913ee0c4402a411782e605dc1888117040e583c02a420783a615bc10383cb0f92203400a84e92322169a103c17b02f1045e08b8189973618b455e4117ac1e0e2c0e9856f02ee1b8c188817b2c0e4acc1388665072a0ec41d983c923e642648158117003200bc9538d1882e705dc0bd817307f62f0c0e993690f92203410341738dc605ec0c48a75151a15bc0b98d110cce109c00a8e3b0c42344a0c4c6e30cb21abc40d88170f8605ec0c49369040e32220bdc17b051a414410d428d9d0a05ea139cbdf01a605da12fc62b1a3505ee0bd825380a6086e5a082098c720052103c7bf002905ee0098541040e05ec0bb4207802a016c597417b802a05ec02d8ad282f706d42bd86e302f604245328d7714d60e2451c820712962a32103c6af002614b4383872f246e292c8cf8a8a82f70054009852d02f607fe02d8a3882f715ec35d86e30ade073c2ff94a113d2205c1ca87610f3205ec0c0831f20ea04f4146830518063d945b541b5865200520d3c5dd005a09dc18b830f034e507a0b2c7970f3240bc3e189370dfd05169ce8213054e19b43599241256103864f7939a81a3188431a8058818f040433095fd03ce10b4047c50d254d0056070801506860384047829118fa031c06880e1002a1c141488541028a1b1c0da8c1d060e0e6c488414581c2421c00a40c7852233540a2825f01c2130c07080d1028a0ccc00a870504be031c1038c210a82004c640905912b205949428a8902e62e2a0a2c0e109120052068c0e105222f4c047c69b002b051400a80d1178206d40ea81ff0d9e023c5dc41ff802a2f5a047c015011e097c72580d1251a0514a6e8333036a2f042bd8d82811f06d40a28015011e03445e080e10d8e1bd45eb86bb0af607543678bb903fe1b5c162839513bd07fe0478015028a2f5c0da80d1178207543678bb9062253742bd86f506660bbc0ac8f251fa23b9c8ca4159a2c2595c8d88f4e81a3023c00a814504be038438382c7054a2f5a00ac291002a023c070815918fa0b1c6298309036a1c1c0a2825f20862a14084831f19aa58043cf40158666056436080e1011e1b1c12f8e8526c2173471d897d009e575c796908d002a03420acc159040e19540ac8207011e0a440ff821b18a60c440a286af018e094c38c957b19822a14281820884a71f0c0a281d50579056614881ff0436314c0a2833305de094c0ac87c329e9056614881ff18a6051435780c72af6206c542936f02b23302129c29104be19640148b8684370514357808f04be031c199827326c2173471d804f295e575c177958d043653d43e1881b0ada45ca10dd4af04be38ec04786570cb24c1c2c18b8083ff0ccc0ff8213028a0a4412f821b05de081c9b084b919a907fe19991130f321f0c0a282ef29e90516070808f07f6269c1488cc90d8e097c06383c7040e38ec9b085cd084e10b42128213194e56347968657197a15a44688f5906d2040ca3280d18bca0012047c0e104a6097c04784c3040d023e070808f0666034410d85df0e0e097c0da81ff20860adc6668c19028a0d243cb839d14450ade15b8c2114c6300433d94a0856f17fc08c8a89163a29a20ffc0e1011e097ca2040d1811e038412f8bd707f62eb40da8d7728822ee2047c253011e31e406881ff040e29bc2b78c81036a15ec3568c0b0d7a0384362825f0caa40743368631273507fe12f80e10986094a068c08f12fa31e412980e10d8a097c5e082b7040e38ec9b085cd03d2034421292e7042631cc2b688d11886409c0ff9346856f023c5e086af181631e464082b71886123463b865519750ade129808f1782302c4be8c790baa0b2463b8567064207440da8465056d0c8635780c716e6512ca2240d18cb2195c5b9842318e5023e0478bd704a633340688a89064209cc0478c21060e3334129825f018e4d842e68213117615b499c8cae8643195432b84a7040e108c65740d198420c1c35789bf0782097c06381d301a22e2c19086550cae081c6579361017a084c396871c86431abc063957b0f8634f41994297873608de3d2909c811f08dc12983330d7a038436282ef011e19b43168297040d0af69a68332846f0f1c11b42538522332460e8cd504be06d412982bd1aee0c82129c29119aa33240da857b01c230743838c7d17a6094c19943219c96314a15ec29117a6307466485ff150900a6158838b004a00a2152d0431772295c06981b485370ac41c5802882531ab437887a110361e94705839b257204a48ae409f8cde1ae404f42918c460cca139c6c10665027e1cc809f1079097e19986610d8109060398cb2844701fc042960706224bcc959915f02a225ea0ddcbc907f504be45980e7aa8a593c11840e1848218dc5ea80e10375002e357841d001503860978a870656039c63f80c701c20e4c334822304be3154ab286cc84bf04bc543802501c1088e0708223195a15a466183d9044632b40708669025e2a1c66b8569198606d4281942501ce31fc4dc8c552aca493460f833327062764109805903ce4a9a070c223195a04bc543832b01ce31fc35780c71712097c08180e103964da43e18799103615b42b48ccb198613f462a82732225038612f810301ce12fc5c4829b025e2a1c19580e718fe1abc06382910de223443ca903b0f4231541ca826101c20c72148c223195a))) (q (ReplayFast.packedGroup 6 0x1b8c2b385772492211c3489097103d09ee357884680cf019cadb426584ca0aec9e993a716b909e621489cc84a70e2ca368a088467026cb03910d01064bca115cfe51fbe151c779422590aa005210ec2fd0029080600a8639160907a636187dc836b3c4c76985471e1d0636198939e8313199c2e9417b97ca042454c417786aa0484283851a82230894a0d81112b69055e2678686825338ac26794cc822f04fc71640d181a20052070c6c70db503662c481572815033e33087c501c1016e00a805b019e045c1c880d902f603ec0948483002a05dc2c5818d175e0fec5ef94db0232138c0c4418d831a05ec0da418d82ee1b8c094856d031a07a4094825302ee0054271856d0d5e1c1c08b90430ca609e20f4c11704a61c1c1c880d9185633f4597872f24da2e420c6c0150c662cbc00a863302ee05ec2c580d90af62b9c094801509c6045c1c880d902f603ec2418119031313cc766417b8686094a094c25300261504094416f9b220052094c2530e0e045c0b788fb025105be0b782530e22045a0b7c0d9184631646718cd91aee05da06cc2531d0a0362094d4790029036602d8015019f18e4583405b84a6016c06783fb0e0a00542a0862f0c422fb2067c05b019e2ebc2cb80d8819f04a402d8beb0b9e19842f4805b019e04a45f5891b02b319842e781e9084a3cb2067c05b02522fac33085cf0bd2016c0948beb0b9e094c330891b0bd61b1c3548511002a421c2f28005084e033a094c05b0c5a2b4a06cc1770736016c5ef8be106be14cc26540a18dc604a202dc05b03fe05ec06c81d502ee094c18386bd073605643ba835f042608cc1f18cfc80b707fc050817b01b2016c0bb86e30d5e05bca578201184505ee0bd862d0c322cfa0bdc0d903aa05dc0bd8307073625041af87c1205e4bc414e417b814230cc0bcc6210029036612981790142036461787050a820054317818881b3016c0bb8253031a0364382854102f60dcc70540d981b2344a0c6c17700b605e40c68d1104561a4a0c6c69b04a506263108c3282f3063402d821d0bbe09ec1e08189045205e417d835b1ed50626244825282df0284618405b802a016c31580a080b70a340ea816f02ee005402d821302b218ac6184159860e0e6c38e405b822e0624146805b072605bc0bb86e3078205646158cfd07362f2c8568103050a1f0a0acc159051a0754296805b02ee1b8c35783c10af61b3c4538c03118a4294611428d802a05bc0c48d110c662cea0acc18902de0564688818d8c5a2cea0acc1770312162c1e0811700b60e4c2d0816f0dc607540ac818d185633f4183839b179642b438e81030f86084c142c62519b2022cb268840831b045c0ea83930dc60f04299857b0d9e229c7a78c031862571478c94d11e660c5c13694ea82b302840ac81d502ee18b40c642738a7600520c6cb2f0d9e2be20acc11703120f0402d83930b4202840ea81770dc61abc188818d04e62cbc32a85332a1e0564591808b0cd6099479942738c5a02820c6c62d2ae906260b78189031a094a0b7c253022e05bc3828d9302de177c050817716d60c1c5b5839b04a61c142a089111721097e3198014843709e400a40a18436028402dc01500b62af2050c2530142063650a81168143086c050816f82de00541948117084605dc00a93f328f2195c2b686e30d5e514a0b7c015173205dc37186af0782045c0c6853b118a4b9c5c640a1822e086c5cd839313f6094c36383c102ee347459e80a104be194c1d1808b05ea31943c2910d04e2581c9d383ab22c2448c16b830123e225ac8e393d31ac205bc713851116f1097e177821b17361abc82582a9072a581c63240a1967a0bbc0bb811704362e6c1c9938705ea319467e86bb0c463464b0383a1072a028210dc21b04be09cc68c8623167909ce10d825f0cb20bb40bb86e304f60f0408b82fb167a08a410b938318ca0e341888207270e026c17985211ee9097e00a865902ee045c31c825f0d5e2cec2748279165d097e9738b228437094c1e0829e840f085c17486af091d07fe3158014818b0e3418892f306fe20dc13a814d018907be336866f03dd0606272801482f70e6c3cb8799205e1f0cadc93b4822f005408b821b04be07fc08b817b0436323c0e682070212060410982d1064506060bd8117043607fc64781cd040e0424b1d951f19d2195c7de949318ce060403985851739086e0ff82070212340c29f828526b5081e08b8bef0a7e07fc0bd8bc3039a340c0bd8bc322662b4a0b9d1411db1045e0bd829f02ee081c0b9817b022e311453980d3190d05ce103811702e6296c1398bba82e7045c103821b14d605dc54a81731925086e0bb8fdb15f2005417784e90a763622103c3fb02f6045c1b48c89153a3f6c0bb4117822e086c1038b3b07f605ec644828d1a22345c82c428d87f60a34a2194a9042616145cc428d82f632243cc87c31a2e4452103c1770dc6081c2b7821b022e05ec146925b160e18b43978c8b16ea19a414d866902f618a471d94a5083d0a360bd8bc315a62f84ab4421b822e08245734117822e081e1048a3882e70bbc51c411782ee1b8c0bd831102e6045c4c38a7516ea581c1ca83b107664acc02a94732056322c00c802f0e324a9c42c92f11919045e0b981171732581c08b82071a2205cc5cc89f702f60c441d883b3256651cc8158019005e) (q (ReplayFast.packedGroup 6 0x149e2c3805a82b7056c02d415582aa016a284c50900b5142e285805a866b21e419a410b8712042a01fc6f7007d0156afe8054844701a411140eb90f203aa281c56f27cd033e06794fe828701ac0a1420b8cca0ac2102c2050e7901d603a820a897b159c8c143bf862a4d5a036c06d1ab508f6b059030817b21f4ad74083abfa02f2030d413094900a65078083047a00a42e6866900c10a6e2bf84a4805308f43348028847b08f420f8083091a0eb41df83fb0ada139c14d9425094a1c041ce841d0a66263454f80590cda1734acb958c85370efc1fd841f05360eb21dfc23d097e0efca128d930cd2277428185cf03c209bcaf485af05210efe1d68669047a2774252841f0a060d7c2e79437279e10ac1cc84bf039a0efc84c841d254e016211ec41f075a016c11e83fb2c2a0eb4041848d0ad213142158399094a1aec2bf91ab2ace1e6c1af868d10b212f40f040d38b9a1b24190408388460d7c1d684bf017a107c04180d307f5020e21184bf017a107c2e793d106be07a41d69615010610ac293805a898b12fc2c581670a72195c32a848d271a173c05e93d1075a1314297808307f5162e1af85390cae1954246858988464e32297c05b083e1bbc32b86550a7212349c684c508460fec1af96150856149e1cc91ab0949020e33184792a863cc48108082898b14e425f8655271a02f420f84230535130e2e7831d802a18ac99c938c85d70bac1a842f189ce123214dc0d306bd0a3635780f4847b08f41af828d083e034e06984a4847b173c2b38545097e108c246823d09ce0bc425282910a5a2a7c0fc94c485233f1c28a428d83d209c433281ef0536129213fc01525ce4e2a11bc6af013a35120e0c1c1069108c604c837a83d309f411885710a4e140c06881e9046e0c44941825580a64e3211bc27d01a207a4364852726264bec8da41e984fa08c42b8848d098a149c24981e9098635f43cb8e1283d309f4118857106f609f41188571091a124c183848b098a149ca1c83611c26496c08481190f2e122470b87a3071242740f4839510da0954745423184fa1314118835f046e0a34196827f073a0e8c1cf870924ea198429a938c851b09f4293931301a21b24148853525f64e3211bc47506be09f4262832f0d76149c281931301a208dc1968e370522130c146810324e64d0414bc62d271908de1af832f060e08dc1af847504fe0e8c11887990c5a52a49c6961508d90a4613e85270a06034436485d5064109fe183827d065e149c262839b052e1e6418e831f0426040c939924d05220e7c176957d08d909f665b91b482a709fc0a98dd704fa378a0a9c1531f6913161c3857107b1130e1e38571073d03669218058810703640418032846314bc2628231098514be9c6825f0a5d161679d80148b0728f456b8b45133e2bf212ecc0502660974707456b8e9600522aec229180a07dc12c8e408ab7418c10c427f9ece370413f8f6e89430fec7168368858f50d400e40278716069c0378089094200cc16380f1004d156645d83ac8aa34a4402d428983a60a22029c0532a810516029814483df014c0f7454980a654f20bdc05302f50be602982f8813b014c04e40d580a60352108c0530421006e029801a81eb014c07a453f80a6379a0d7c053035d051e02981468a7b014c3b9405980a601620afc05302bd12d602984b48a77014c5d2453980a6590229ac0532c5914c6029949c8a5f014c9f7452780a6547a292c0531a5d148e02994fc8a43014ca56451f80a651c228cc05329a513f6029914e89cb014c8ba44e380a63c9a1f9c05307e513560298c088997014ca4244c580a6520a261c05317b112fe029892a8977014c4c944b980a628b2258c053185912ae0298c60894f014c68344a580a62f9224dc0531895125e0298c948927014c614448f80a62e3a246c05317b9122e0298cde8913014c642448180a633ba23ac053148111c60298a9288df014c552446d80a62942215c053178d107e0298bbe883b014c5db441b80a6304220ac0531691104e0298b568823014c5d1440580a62df21fec05317550f8e02988f687bf014c61c43db80a632821ecc05319f50f5e0298c7087a7014c68743d180a634a21e4c05318810f1e0298c5c8773014c5b843ad80a62ffa1d4c05316dd0e8e0298a7a873f014c536439780a62bfa1c3c05315590dee0298b2a86eb014c5cb437380a62cda1b7c05316c90dae0298ac486bf014c530435180a62b6a1a4c053161d0cce0298aee865f014c54c432d80a6299a118c50304610cae1bd93fe8653473402d43278a06016a190c3110d510bf64f7824d05c24b1217ac2eb05de2dea179c5d500da02bc05f82752c050ba6354915f03a210441c581d104e241f216bce6700290b46906851a85670e3433991be8473140c28286a30cca08e417842578cca0acc12b82b885934a2495342ada4e6016a13cd1250d510396420866b250a0e2c302826d1e6609e48e385b901ca0ab213cc42104f10b1eaef8fcc81b309bc2364083803219ac23c90f101b24ebc0418470857b157402d42bba51e016a15bc41b00290aa683092930a410a9e0ac85e4854b013c8e7429b8a023d4496c8859027a201c4a693d88523480c84e4289851235eca51428b805a47ba144c6ef05164f9c3b18767211e1f24191828907950a367169075027a1e5c392855e850b) (ReplayFast.packedGroup 6 0x1ab41c6866504e24acc158838303de1a94188839508b200a435b80a0825704ac20a8025052d04ae014856700fe04f43718025047a148414292950cda04aa142c025047a148403f813d271a1ab41ca8284825742ec13d407f85ce04ac385838d0df201fc193852f00b6135c0f9919507060a8c0cd412b80fe0b3c25c8f6d071a04aa173c6e500fe00949c6823d07b2196c29882cf071a199413892b307060c141ca83350ab200a41ed8213286211a203fc23d059e00940a6815504e2175433280eb22be193c03f8fa927be11aa167c0250c3503360668d32847b09c4332808b11f6251c38583cf04790aae7268291ac9e0a420fac48905de0dea03ac0751fdd07960aa8538836303c474a40a187a2125c05083de8003000429181e90b1d05a600681b102d201841b082e70452057c72387771d1607940f1807683cb0cb408c832e82d31cd41c480610e1200348b6866102d106c638481dd036105a60b381e906c208a40af8e47267a36fc04e811382d2148c3578e0b211e044c03994f90dc60ff20bdc0691a8905a61d480730925021e246849307b2021c2454113a91a0f6207ec1e90a4615841af809d2555037603086530e6a196406ac46d077240441ba40958cb20ff2034c1810919018604a80690686018408182cf067605ec29b81e901fa1b8c35d81011c6a46840898f5701aa0aec0ba850106da1fe429540958e12018403485c7059e0d0c70381031c6a158c0bb40698686040c167833b03ba01a428e81770b76025406e8181076902561a1810300d2146c351831c80d301841a18103059e0cec0bd853700d2145c2dd809506da0aec15e8f57076a060423c80dd83ea123204ac4611fe501a6193850d06da3fda030c103059e0cec03081e503ba467428b869f0d46008c17b40618e12040c1a18069059e0cec0bd80fd0d7601842b9859f012a146c20b80dd2abe05a20fac10908e105a607e86e303d2035429191b502d21abc0848175203a11c43f7866d030207d42484169891a02740c08dec81bb040c1a182cf0676018438480690b3e025495e91b4812b48ec28681690aaa12bc243847080d316b482e859e80c3040c167833b00c238d49c482f680c30b3c081833b00d21c248a0802d0032141c8f685b105560e3c046809501ba4af403042ab87ea1be406e82ab00b90cee0f1839103323d5c71a42cf8b2a1c2416785c706860d8419d85630e12171c1a181030a361a7c3538327244a0cfc1b695d10722410c00684a90332381cae5436d82f615fc07e433f859a040c226813306d90cee167834306c208d4883833f0676040c7ab82bb0dca1c242e383430b3e14b42b18177015a030470380e922ae48e40f4817b01fa03549a4865904f60402167c3430ba22a9c19f82cf02f246d42e680588bb7118422a8f408ba3040c384859f0b5a170623082a08b3f17242e28e9b1b6516561f083430e121be4212c661236901861a180d52c420fb439a8395271a500c32c817b03d213f407e86bb282642bc1938573103a018207ec3ad02120e1a03acff30a8e3bd200fc2bd0a5e03f459440058b3e007c0028425085a165436280748b3f007c002958e80eb173400f906d268e030c03a40058a22143400245958d8a4c549f485cd23961f1437994bf0d510b8e05c859505c6170400f85630d8a421c2cf92a68b83110405c85d50ac6165417180b90d8a1834a8c861282a711540a945a788aa3fea2cfc42109e50b8e05c85630d8a007c35194bf064e34fc3798441000e1764306861313de134c17191ea8b37472c770459983fe29da2cac56301721b14843842909e5163e7ac809c8ac746d42ca858f06c2158a2cac0b90afa179c9a8458fa67e46d22c0c03b057914f629e83fc8ac716042b1458baaa23e9427d40b9817208242798427098105961938516817303441a1908701721ac4363810302ca161e0bc820915d905960bc820915b22c345aa81651c150a7e1a1829e82cb0e6c0b245818ef2007c2dd85131c6a05e402c84410b0246d421393411541160601685d90245158e231845508823fa2277c1bd244d132e2668fa8897f132c1e8857507a50dc62b3856909010b0623c8fd70a5e0af40168b2882fb15ec29995e6820307a401495a3083e0eb41af84c50cc646d42138101094a45942328479027e1604a0a92d90d1a203c0f787b506e101860f48061094a0eb426286bb2826158c3424061805202741d682c10ac207a41af84c50de21da40be813d00c20aea160c0290582027424683ad0ac207a4262882f0fda060494c8465094a504c175c32705790b06014858708560eb40e587090ac20dbc0f4835f098a12fc50f85c709c213bc41788470e3e40bc97880590b16107416086c90b1e0bac26286890cda53b22c7ca0325c64c822c5c3ad098a1af437f85630cc635e439a841e8b0f00a41b781e906be13141d686e3039b1bc43e581cd26d1158e1d6866d0cde016423c80108ac31b8c1d6443388f214e200ac433002913ae2758014889b113400a445188a20052229c45300291186230801488ab115400a445b88b600522a2c6270029106620c801488af115c00a445d88ba0052274c4e90029117e22f801488c7118c00a45378a6e005221ac435002905862a281608abf1514861405b8abe016a29cc56100b514be2b1805a88f311e402d447d88fa016a23fc47f00b5))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac07f80f70592197405140eb86224acc138838b28da508c33282b112f609ac05180e30591011e33282b101b2011c0178311256603fc00c80830cca0ac4953861e808f09c403f838b008e069c46194d6808f0c44138960706721994174897b008e094a06cc07f010609c433282b10716036435283190c9e03ac1c18223022202b403e8e95045b11fc74e4223862e1a9c10c846a81d709c406c86a52052457c332864f2aa246ec075811122464432088c665004e0b1a06cc2710cca0e2c1fb92711b3202bcaa682e526324434326802788ee009a041c66900fe0e2c1588271010657fc08880d88407055402d41ef88f212b20f3c6e307a10796a7c833283b713a420841b789d20fea0d9c1b71d29067622a8e6282633ad40988ff083133d2c7a385471db5059e7f0844d1fcd053627f83270aea159c055412b864e38dc36485d50cc216cc8e0847f25ed03b6417939d0fda084c24a9535047d03662e78256816b195c1e340a985e20fea043c4a504020dd4176846880db1094015405f87be1cbc20a402ba36a017c10981e700fe0ac42e785ef085a4ee4015838d00da53cc08680b480db46d402f82130562173c2f7842d2772079c0b3802a80bf01b432c91b525ce02a499d80d900be04f4006802b097e03b41fd84a5010e1072076c6e50d5e1bc49fc830c815346d4015806d071a09fc0768569091212341ec869309260c4405480cd027a203c42f848b0aa615fc35d8465001e1bf2076c02b0dca01b41c680ed075a0f6c35790850de20f2418880cc81db392c8da807f05621c2c015838d01da0534095416782a202d20a6c6af085646d403f82b10d16043c0a685d31d390536015806d071a02a409e80cd101e0a6c2a640cd85da1f2c3c680cc81db392c385802b0dca01b41c686f10f1a05340818f5908561e5480f839524b203b20a6ce4b005646d403f82b1071a04aeada812b29e605442e780b4825700642168e4d0a3a17bc2de9354824f01bc29740d980fe0dc445780d882173c340968e8c81db10741cd842a810302042e240cdaa7e407a05ac03304ee3e4432784d91f5102069ac922080db46d403f80ed091e0e3405a806d0cce16e48d485bd07c60dbc093812b01360334062808129de42fa066c07f01ca10141c680ed091e13941ca83c50f861e641d4819d1c16040c5f4406d81ca01fc1c680ed091e0bec272840507c646d433383fd024e17340c4806d1d3a0c4406683a906ba0de40b3406d80fe0dac07291b5024e0bec095806d029a0ecc159835d021501b603f80ed091e02d41c680e5013617341f1819d07624a0c27893cb1a9a031481985c30102155c036419d85e60ef2095c07f01ca0ff417d84e5080a04ac1d4835d02cf0e6c7e0412b824e1b241c680e506ca0b12093c07f071a03941fe840509ca0dac02c89d90c860e541d4831107020dfc0a6815126022862076c07f06d60394202865705f603b41d4836f236a0d7409381550ad2002c1fe41278566042e067931c81db0c4432b807f01ca10141b582ef071a0dbc8da86af07fa1b8c330802b0ad21bc423487cb072a0f2c1bf81cb04ee1d02072c0b52c8e4e3403f862d06d502d603f83e3016a00ac33180d8816b01fc05a841101da198c02f84e9027a0392076c07f0822159c05a800d07520fcc1ba8501052503961ba853329c503661c68155064e58741c6815501ca0c3c49694f2816b1c2c2128e4a81530bb41c2838104c20e54a5540918cda19bc23280d880570554015405fa87601fc1c6830f012202c405481990e1a26cc05a809b05621b2c086897b0066266c203805e816b0ac43528e9d0842017a054c2b1071a1be405480c128760f040ed830f0056059c1b383dd242a0fa41c081270d4a192433a84df04a212fc75c8fc91fb23be493180ed058644da054c0b100fe0e34239847b13660f741c082990d4e5872048c02b0eda0e3415881db0256066c386809101be020401584bf0a8614942ce901a812301fc15880910216538474e402b833a01bc05480b3016a02dc01581e5267616420cec38d0df2067499d81ef061e03940d986a70a160e041c2803305ba50720d9c38d03660394187807f00b614bc2d785b708f2066c0cc870d01223a94019955101de438c13141b38d461a940d9852e83df149c2a8419d871a1be40ed819d08fa079429784df2a01076e1c68275070a0e0c3529532833b03941c6830f033a1c347528e9d00660e141948c4719610676385812b83b20e9a072c50908fe14ba066d1fb0ce617ba050c38d0b420554193852f061e587423f9026810f04f4a4d815480ff0e3403f955f0056021c0a6815101ca0cac1bc8665014203341d88223221a4484180819f26aa25ec69980a30aae0b242879392819b1994015954d22a20332072c07f2abe021c012838d04e20dfc96286a704320286332802b045a11aa043c38d24d601fcaaf84c900fe557c0158025071a04ac043961d0142039401582711a660b948f840e5821a0a2a050c38d0cd6022c92a80e50b7e0674101810d16b9021e1ca807f071a02b406081db076607145f4807f24aa0284aaf8025271a13dc1b185c3010e144c15b8eb082571a9c03f955f00560e34839826d07f2021469f40a1857601fcaaf84c880ff01fc0aa838d04e24f64969838300de11f41ff870a80ff08f41b8807f004a4e3432a812b0dc6) (ReplayFast.packedGroup 6 0x1b940008399010e34b43578092812b01841ba83b906de1abc6964061800246d40f4856900c20dd424783b9035e0dbc35d857f276e1e6c184821311c501860f48569236a018497383c680c315a40f491b50126014c10993b700c2122a049c4a50afe279a033d06105d50186176801c80bf0d940b7405d800213541db851906c6131a029d1130f2e40bc1848399278a389409e83730d761e6c2b9857f057500764f180670ae615fc09e82ba80370c2442d400f80020eb42158399083d0036353945723c60e12000c01b00021cd433281688003400406885d5003a0004193801b00c2003c160852303d20032007c3370035003635784fd01e9000600d955f00a6140400d800106de0ff435786bb0afe0034072873503d2194c1b580ab0c5a4074232800f27190036000801b00a60ff42bf83b906de1abc384806101aa41d4900908f25ae123a000c01b001a1c24900801b001a0004b238254801b0004372801b00c207a402e800d00be148c146848c80bf006c02e800d03d21b9403080950d5e024c07a405d80ba017c04ac1010035017e02f809380a6006c04a857f01b9017e0f486e50036018402f405d83d20004372801b00c2148c2468471092607940898cb28003120c000805d00361c240f1836105961dc482188dd22d648bc91085c680bb000400d85690cbe014c030805d0e6a024c1d6835f06a232e411840938036018432f856900021b9402fcf4303c90176372828d075a107c20e835f073a4b72000c01b090615a432f86e500c2003400081cb03c6077406d8161051a03f420f835f013a04fc69a4001a36a006c38484830002455c1d7923901260fb406080b301a21b2403082d91c0e3ea48b7805f054e025c6de400181a21b24000805d09b63b8a02ec01b0e12171c8da84cd09a64ac2000c01b0e12120c040805d001a1b9403092210b8e13dc06f91b500be084c928855f1f5a025c000405f818e034202ec01b0e120204068800d00be44ac91080b7018602c426d84df09ae45ac02e816f041e46043b8893d0a1a053c9a0821880bf006c384800d00a601842e3922f07da1dc41ca805f0afe0eb41eb8117070d017e72e83551125014e00e837507a6129400d870900c21964029800d09563ef40f48569072245b4245405386ea196425286af09620c1c02984ab1af20cdc1974053894a1b94030909f00da07a200ed55f003709ac00e805f0136006c25284a707a612c42a486af0ace32ec02986590caa16241ba401b80be12fc135801b07a20f24052c56709d21ca200dc09b00be12fc00e84fd04d6006c06880b50d5e02a405283df073a3e3c96e885908de1eb40fa883324ae206c09e826106e249544a383eb208d02d61fd841d036e14cc2b389c881530074135809b00be12fc06880a907be10447c788590f3252a420a40a98d5e029625f84fd09d2159c299816d298a443c33684650ca6490a04dc05f097e0074135801b01a2107c1b484ab07ae13a4299856702da3484a6285a30cda11944069243014a199429e4099864e060c0ef82bb013614ba02fc26b0132017a04dc1e70799026601380d080bf0d8417c4055864e09b2029c52501ee02d432b848b07b2124c2998ab4804f026c129401d81a201b4029801d0cd64c1433585d504e2457c0e880bd118649e474e802701d251fa00ec05301a217540e88465074219b4105806d003a00a435781e904d6006c02f809907a6095c029802904d6006c357806d003a082c06885d503a20e8433681e900be02641e8846507a60534a3580552369026603681e9203a1a1425f8395064e11fc938946b1d39017e07b865709160f64292816c80a7017c291805280bf017c34e831c80bf01b40f4826b01a2017c329851f012a196406781db06ea104464f85330569017e8da84c300a701b413580530d5e500c05489a909e608da029c1e903f6014c0af805f075a104c1e48241070d017e0af81e90dc6017c1fd80ed06bd017e0f486e300be03b404c41fb84461b8c1ec415f86de10441fe83a90dc607ea029d38d02be014c316853506e6104c20a836b0aca1b8c340884a84d71094135426d85d60c2c01d426ba36a15f40684257897e58ba129c32708f200ec11fc47905d5088e111848c847b10d449041e7817e42a202fc1e700bd08c6330938c813311b404c8474845b0ff4209829507ad088e24782310925069e0d3849a83df11e433184330a5e1a8c9e041a388f24ac42e7864f05be17bc0f784b325c200ac0d141f58ca600ac32a938d0cae108c07b83d9016a557c24481e1073209840fa91d3098907d624487ad0f8607d4893416382c614ba0d3c295069102660f48099065904a64d48d3a822304f42b982ba80ab173c02a822d03a103de32b848081d7143c0c180750579038e837868681b3115c11540a3a0c212b4044c12909e5020e14e857f1a4d01fe0f584a280fb08240ff854a809f1a94350860f09ba4e7a023c07f01b20c44959804708d6013c078804b01d5013e023910d04e20e2c06c946d08d6581c18892b328461994041807f009e0ce48b0896b01c6156a027c047221a09c41c580d928da013c8908e34809f011c235910d01b20c44959838b04e2508cb038665010601fc07b834b1d2a03ac02783ab03de0ba42ea861e808f01fc023808900fa0b1a023c07f01b2011c18892b304e20e2ca3686650562)) (q (ReplayFast.packedGroup 6 0x41a1806300f241bc742811f012501ee04882ea80f300040098e85023e018c464807b00f2024c8cb8097055a146c28285071f5206cc0484097886e48d415d8fa9012101e6000801300c61a1c230865306863a142968667117e047c114809303962fcc0388095148a2d8c0b5856f0af6503c03c8578812b11747bd407b80023a1403d408388ba042a03dc00100c60d0c38384fb286643648bc406380020d0c1c880631d0a03ec03d81d917ee024a03dc001010601ec1c88e8501f6018c049c45d08c23afc0968f3c810700041a18707007a00043839043068613cc0008343244601ec1c8849d09520bac7d689750abd01ee000807b1d0a0f5410281df00261b5403180830126472c13c80010d4648b49f240938002020c1a180930eda01ec00986d51d0a018c3839061012a0244826881111f61f9a04ac001002601ec36a8e8500c6060c28d8e310d461a9cae58793296d0246043846108ba402c2a38efc810f1184043408380020d0c049876d00f60f9474280910e66161c0bc829d01063e4c0528b468123024c048800106861c1c90084f281270004031834301320ab2048c0010686018c3b68071010305e4041407b80023a1403183910e0e1b6c486869f010201ec47d809121b6555c4d8816e812300040318081121a0304223816e80f7000404080630e0e1b6c34f851b021e0e4437c890d1d0a01ec1f783f506063eb48888d8d02dd01ee000808100c61c1c36d869f0a36004c1a1807a810f1174807407b81321db403d40818002018c38386db0d3e146c1c886f91d0a0d0c2798bf711f6127491190db05d6060c22e822a80f705bc830818301b203aa038c07108ae11448044071a01e1134809406380020e44464866100021c1c900800100c6004c03886d51d0a144c286839114f2470c33285d52a121aa48e5831b20c2100ca5a837d0ca1018e3308001002601c436a850d1d0a225c031855b00e73d4c2604063800201c4009851307220f9403140718002243486583430e72017622a805c80c7067c031919280db055441b402b8002084c1ad831100560e341bf807b2c0e2d8c9b0863f226900ae10b835b06220bbc036927103d6084c17d8b63149a00ac450406d8002085c1ad807b0716188c5d0406b8002001471d406980021b145f8934712a5018614e8c370af630fa02fcf7704b63f0202ec4611fcd016612c8002808f060c0f5402b80021b142e6938529ed00a680984532035009600086d90d8a15aa00dc36907f62a5c7ed8d08801f0a7c000400b80021c144fe8e07010100068da800b0cd2575c00d800b00be4b4c01291b50b9e000400781e104de0a442d785bd04fa08e41c993cf008e00a4015805d0066144c02c90cb065210ec7ab80610402027c2554061886a15fc166405fa36a0b64012800b01a20174a52964e80bb00048da800b0b9e4f3c01292a704120512015cebd23690096afe91b4803746d4afe801b001646d400085430b3a1c2c27985251b2614fc0f58f488037002c07391b4801f002c0148001008e0f5c007838707b6138c21e400f801e002c8da8393004a108c1ec84b907ae0f440c0801b0ad20c9c02e802b0a2a056494180d0805746d40058d93072619a400085b90b5e16f417582bb20c23d5c02f85130541006e8da800b0302195c01486af004a13f41c9912f1f7a08ec08184171b2612640388f110b7a067a007c00b236a00042cb940d0b2e46d4005800f025e0f62007c1e90002165c00584e7008e0f6c1e98387028e13f42998115001e1abc2f1400b801600041ed80010016006c24484050cb246d4213866708561abc10086e3005607a40ba8847100240bc0d193ad01225052015c001001646d400d92e70911006e00580010056101400d83a30ad20c9c8da848300da12ec33085cf0b66018409580d080c30004100841b1d660d8c26a87808057002c000840500360e8c215800100da069a00dc00107b61b8c32f842b0ae24b343c481c0801701cc0c0802b03d2021c8da852300d61b8c030832700e601a4238801b00160f1c04b849280e701ac3718087236a148c01581e900c20c9c0498073091e123400d86af04f6002c1e38e970f2a40bc24980d30df612d2039c09300d61b8c04391b50a460184193802b03d20254039809b0139024e03586e3010e148c01581e9065e11b41af82ed0d5e007474b8093073d025603586e3010e46d42918061064e00ac0f4809506de026e00d800b07720ea404bc0d301a10256176806b0dc6021c2918061064e00ac37481e9000207346a28d3923be50f2035c0870a460184193802b0dd207a41d683d907fa0e1c357807303020bb40e691b50002351c09486610b9e0bfa015d1b5273a46d4330802a80a701ac093402b8056084c104841306d60e5c0298350810f01848da8667084e068a030c06104fa148a030c27d00c246d404386af00da26a475e809d0ac605ea043c09504fa021c03086e507b215a4212802b039a0e1a04ac27d010e0bb403086e5012602540f48569071a122ca5893ad0926217c188853b0199025637282ed0126211c81793ad0421024e8da866d00da4e7435981e92c85021e8da837506de123c1fe85010d5e15a42bf86bb01250186030808703d215a48da92e707b1021e030822d075901868da8061012a021c255841f0d7614042bf86af012740740fc80aa810f) (q (ReplayFast.packedGroup 6 0x1b5400040d58da60002068c6d10001033e3638000819b1b1400040cb800a2c2a063c005190502f600283ba817700141db40b5800a3242059c005060102ae00281ea815300145e240a7800a0bea052c005161102860028b0c813f1b6c000409d800a326a04cc6d70001025e002835a812700142cc4085812606740428e55000a45848e24085810a024e22e8e60810b4bbc3408e6a80f3001464b4077800a0802023c005008d002e0058a3080eb016c29784d703e501c603a83b5026201c4830851302cd01c600080750262150400280711e5e01d41da813103d63b9c28780eb030613bc2974075800a00040388f2f037244ec0908e59005e04dc7f885411dce41b402e4071827204cc9748ff11cb2144c077816f228241847ab80750575012e06080b1018613440254067800a0c9c038851500aa003c0f5899500cd01c600080050a8207ac4ca8071055a10dc2c2906123aa0baa038c001000a15044ca81eb00aa019e17185da80ab475c033404d8002001482390451b260c9c156898f0db60a941ad804d010a0c0c2178f5306621022026c0050726593402b40278002043c19380770a26009c1c9810d00a6003496986f30da21b5c99b80050de60c9c2ad8071009a36dc0e1930108fe015203bc001000a1c3c000832700a6043403b80270726043c37980791e6638a427982eb0ad600ec3628c5680f3000400286f3001a01c436286c7242604149bc931f2cae098a038c6f3064e156c0384077a94a0aaa038c20d009b001450482b903ce011402d4027942a0002008c209001b0014588801116962b740068027148601dc026807100c6040c58081d504d24f8203bc6e500c633c2038c005001a2b1c5888add0d5e00445a5804d02ca0ab429681d500e22cb40ff842716a101c62b6865f259d018e00280a0809b001459c8011169615d42b3800d162214cc1348906804f00140068ac716722b7458880111696074c2b781090a660a2401386950f3e0c7a006c00500222c440068001000a2ce45888add0d5e00445a581d50a6601340508327160233c483888c515e22cb436384230ab61e12026c00500222d2c59c85331622075456e86af0dca159c2ba96451e322cb42118b5080830014114816b04d20bec7b940378a820002008c0010a820004382862f02f22d52006ca43000a00344ca8011002b08245a54011802213a400a40278ece203427695e712c6044200ac56f021216aca618d89139e205c40c8815058606b43b087990ea6140c709810706460c7c10f907527e204ec0658037074a0a1c34b86990f721edc3dd87490ede0a043aa8731014e35541108419002a10040a484670081004629b82731a110036005820915b9002e007800507f6002c1008ad10b1a0bbca6e8d88801700141fd856f001615ec299800d03a605f46c088171032205440387ff205e3d4433680110cc6009c326864926021a9434e804d04a608fc8b081ed09a23c8a026c6bb047a4d245da402788ca524423c40118cda0fec2bd856f002258f4013400d800a0824565400b8016003200bc005236e06f4910400b80021b1484383fb039e0004002800b0d8a421c0dd84f307f629642e680170af614cc54f866d03d64f943078f2f1e9647541ad80498662486200bc20915a1002e000947b009a15040058e6d002e470c0248d3e809b0014a3d80628017000400285410a2a0c9c00591b70d0e1ef41124049800a000400c804d009201c4382854102e6263c01a8db280e30014031ca5907f613cc0dd81eb034253746b2940e80c308a403b80611125004e99484a909e500360bc820915b100160008607001a0b8c0008079002601c436a8359001a00140918125005a02fc0608249238a4762002c00100f2003400980710daa0d642868063068600148aa80e31ce24762002c00100f2003400980710daa0d642898343051e0004286859b238a475c05b80c30126097c00282a88127026c738844a80f30004303807922ae0004009800d0a1a01c436a807901660d6405f824f0136025a03cc001001a0d0c03c94410e720004009800d00e251043ae83590ed6049428980630686024c000800d00e251043ae83590ed6025e7a9939d098101e6000807106b2004c092800d0daa144c2868063068622ac03c86e9012e225c04c809b1ea60a3c14191551e6d026e9289063045d0266000807106b2004c006812500f2025c031851306864dec1f3828f0cc20004006801300e2432c2ed83590daa143444b80630dd2144c1a18229013101e600682e300f102662ae80bb02e2087203cc00100e20d6400986d5001a143444b80630a2604942138229068601e4049d37b04ba0a3a03cc00100e20d6400986d5001a143444b842700e501c600682e30002003448690cb00b9012e87582ea801b00040098e8500c6003434f869d0d8a1b54303804a80c305ac2bb8b628097146c45c882b049a17b46db84c0801b00041a180631d0a23fc006838f07c2047c049815709e6018499c91f9237a1a8c02582d080c3161411481f70105010ea6784f2801b0004742811f0132024c000809900f2004c74288ff023e0d0c03183e520de45540718461232e01c402189ef001a39c2021ce2f0c22010c030829d02323aa43408ece813300044a5809780020d0c279407980020d0c0318e850e0e01e4837809721fe0fc40bf8f84812f) (ReplayFast.packedGroup 6 0x3408a85790ab61b8c785846100fa044c5b18a452a0e4e8a016c02d0b9a0004027806080030064016805900ba000c00086f3015602cc71a85130126028c2c2405d89e601c410481a880b3000c00086f300d5013e060801917ee1a1c02e40198032000c016805f009e01645fb80010dea04c202cc003019e01c402c80c1023a06fc0e382bb00d2050430b9061044e0362034c003019e0d143a1805c80b30164030860300b9018600180cf004501660728002809f017c02c80b302d6013a02cc0590165017e0308069005a000c00c805f09a6033c05984fb09e62fdc0b585d501be45b433183bf1f66066c289855f08f212ca034c0030dea0002030c02d00c21bd409c4061800600640678089069e0c4c0808c4902820d3403080f700e200b4011814500d2156cb0e931d006657d40d44061805a000c00c809f037e01841a6409f803202240738002811300b4030c60900b9017e00180cf0589013e0a6814a803300b4001801909e6035c5fb805f017a1bcc088804f048e027c3518061011203aa030c019005a000c027813b048e0d1c02f81110dea035c5fb80bd09e602cc0b584d3018a08cc06f854f0336155c0ce806102a9027e0019429026d013e016801900be1bd406b8bf7017a000c05694508033000c016800100ba1bd4133809f014202b4a2794512122013c0bd8018815b071409840a18682182a04fc00300021bcc02e802d011a18249cb408da6da000a02fc4f301ae2fdc47d80bc806301dc0839638805b00b402f805d088e111406181490062092c0e4405fa1960174016c0b90006035c5fb80cf02ee04bc32e8001017a1bcc188824506a5006683091c500f5000e001812301f202cca8a805f01a21aa42ea8003024600bc00c802d024a02fc059805f0dea06840689167018203e48d1911904a219e4a8d80a080bf000c09180f9005e00640168125018202b405f91a322ce4464933809f019a094433c844901423d941c0838d011a017a050cfed022e395c0998f2880bf000c09280c1024600bc04f80cd089202fc33c802d04a2468c88c9267028a4c7c46c8fed147d000e07980030412032ca5780f300be08240ff8b4481170e4c335808b04c9017e2748071016603cc0a780599c6a11747954003815e03cc02c84f300e2032400182e1275225dc17e80e080b303cc02f805902f22d1a02fc0f300b213a403881a701ae093c079813b015e05e42608587084602844744059815e017c17e805880bf02ec02c93a92742017c2a2811681c301c427481271fa903260c080cb09d2121467640af81c202cc07980ab019202bc058824f088e03fc289816f0b0a04ec98f811481ff03cc0558e348193038407980ab1c6a02cc05584370a2603fc222816f0b0a04ec27d84d301920452070c0b301e602ac09080691c6a10dc289884d02863ac40a4931d022a03842c24143816602ac21b8513109a41b40b7858502764c7408a412181e602ac71a80ff816622e42898249015e030c34384fb02dd03ce01b80b281c3413422b80708143038456182ed0141039e1a680e582020482064c0c9033d02ce07280e70165032600180c90bfa3f0a059c0b301fe01c2059c0b321ba02e407940cb835213cc03840b381ca032c7fb8c4703ce05840598ff9188e079c3b684f9028607ba065c1ab029204ec0658070835705e414e81ab2aa63de497c80ff015e030c27d8070835700342bd8b4682c3079c6ae40ff81fe1144865845f1fd103fe22f84571fc503ce229845b1fb9032e22f845708a23f8c2218fe8812b030474a406581fe426a02bd06d0bb100a6014845f08a2405a015c5750afe0052012c07102c2009401580e300e2025c065802502c20214289850f014e03b483081ab009e16040388097010a058406585130a1e029c0d58311004a00ac71b86a501e603b4a5b804f0d0e0194848866d0a5a029c830803b012204f4022855f031602fc05680b300ad0196032821880af01c404b80a701da0254a7b8f5300ae00345b181a30b4906ae83092890e861aa48ea80b701820bac6c581b10121029e22e80a681db0cc430540cb80e20584012802b01c601c404280cb23ba11144d8802f081e100c2068097088e03b417580c10abe0242065c45d0a26029a012c0370049029e22a9004804b0374012402b841201c404c856b00e2026437981ff00d62ccc03e80cb0a6e029c5608fce800b001401541a7800a162a03fc00500fd038600282f48003038400041a3800a28420d0c005055d067e0028942833b06ac000417f800a43da0bec0050f5105ee002917682eb0014ae24173800a59320b8c005034105ae00283c282d300141694167800a10e208dc11b000100d6000800500690586002921282bf0014ad8414f800a39fa0a6c0052cad05260029160828f001471f4145800a448a09fc6dd000104ee002917082732fc40004137800a5822098c0052c5104be16d8000825b0014986412b800a4122094c00513d5049e0028a28823f001453b40218042000208ccd8f0001045e0028c06822b00144b34113800a24d2088c0051135042e8438000821300144ca4107800a2692082c0051dcd0406ab7800081fb001498b40fb800a536207bc0050b4103d6a5f800081df001447940eda8ca0002075d3e5000103a600290b681cf41e400040e583e20002071c6d900010376382800081b7)))) (q (q (ReplayFast.packedGroup 6 0x1abc0b6821b0cda19bc3299243033d002e17180270032143400880090026001c2cb876d064a007c7af8687016e030425b817d09ba48c4028800126820864227800d0b0604540058577031206d478e8f391dba13ac10a90d6803f165c3b685db006215d402740078b2e14b42329061003e001c2ed8031021211542d4401fa0c2000c83084650a5a165c2708585298a00c2009c009004e00442cb8019003e004c00390610b0a008c279849f032e143c086810f000e01bc06792e724aa08a40d1899b00d6020a011c0070046009428d40239eae41840038585000a14142658023208e00ba009c01f0b2e0024009802505c6146c5fb95ca804b043401240138b2e007c5fb80050b2e004400f801307261bdc014802d032e458c2c281770a361a8c2f4802f8452068c041402d800a165c008801f004e004c28981950059004e00986f8805b00442cb801f265212cc2794029803e165c00480110882133c826802f005a00965fb855e803f009c2cb80090eda007c01481030a26009403d84e7008a12bc02e8086805300a400f8019004e165c004876d002204ac718844520da03040be803b0122578c047403b9eae157c4098315280100a601380030a2600442ed813300b1007e00c8027002241840018513003e00867ab85c0803f144c0cb80231b290026013800905d6418415d8f570052004400185130b8100260148019064e00442cb80cf01d2079c02085db00120454010852f02c6007c7ab806506ae01842e6803e8043165c014802700220c9c02080030a26135c2c981c70b81002601380290b2e0c9c02080030a26311c008802121a610ec00481968043009c01480190b2e0c9c02080030a26079c0298011019e0014297803b1eae052426f828f009a026c7a9802100c1010626d9061007500a62cb8ce50576165c01c80f100522fdc0ae403985d64b2c156402985d60aec2cb80050316556427940278032001406780e28023165c01a8105232a111c0138057007200a42bb80108073165c0a740278b2e0064013800d029e02ac01a8105088e05d406780030a2614340958061029a3d4c153855a804f00d42cb8105088e4654013857b029e013a019c0ab006a05d4067832700a60aec17580610072060c0c3818506ae0ab40b986a502b22de403940278b2e057c013803500ee0a741cc854515ed009e2cb8035020a111c8ca81750b4e15ec2bb829d064e01840a382d4803b001401b85c8800b006406e8049000a00d40a7856a800b0014024894f0f9a004401980050de601244a780dd008214540518327003a16143b682290346009a020c03301ba00143799305009255542148511254e0102023cf5300fd010602480468067037400286f3260a0124aaa851d0a2e090c351804700b652e2013c0490afe118c7c3401d81ba00143799305009255544a786f500b61a8c283851105ae028ca5b860d0bb20894952884f25ea00ca002c1ff003a0374002807719ba342c5f18d05289a2ccc2b686e30d5e07546bf401d81ba1bcc02495d709e601f4a5a856b0bb2089448e9340800b0374013853307f602d45a281fd1a461abc17786e3003a0da403a94a708d204d41ca80051eb1009e06e804900da33dc691809d17f6010481a84e703aa1abc25e8165004e019a036c0dd0dc601b405a80a9018e15ec357923680db03740368ad707f62f6c177857b0ada241a036c6e30dea03740368b4503fa0bbc00e8369062201d410384690c7a2e7a03acceb151e15a4031406d8d5e1b8c06e81d50d0615ec4628c5b164e0c4417789070ace2a3c193815500ea01b203ec0dd0de60124aeb84f30ad601449c88e3b2bba4d0202ec05d19b500060768000800b00140004071831a0002035c235000101a6883800080c30cf4000405f81b6000202dc0d50001012604c8000808f0b8c2b540178156005c08c404385c615ac01ac04302d6003c02f80ab019a018437b838d008e1d34000800f003201840238049031a02ac0c98191006a29c2024c0cd23b1011e0008019001e010c0558061071a057c0c8812b02ea017c0c386f7020a033476b8047009201a41ab8e1b21223cb479b805b23d610fcabb4069820a06e48f240498002003c05580610322064c00c803501d9011e0008019019a01240234061800200640668061008e0cc490c84090005011e2eb800f020a03343099195238a1034205851b008e0baa030c00f015603dc066806900c2362ca5b4061801e02ac034801900e20c44030806a80e3006400780ab020a057c094906d2bed01ae06685d5006a0c82034c00100320cc4021800f020a03343a180030a1a3b82030c18f02d203ea02fc0010086003c055809925a501762bb8ce080b311840424047808e0242027c46108aa404a021c001012e033407180dd020a02ac0a68043029e013c211808a809f033407186f50de604b497582390a2e013c28a40438086006202bc165008e0aea021c0cf01c603740558111020a010c799955500ad010e06780e301ba04148ca80ab02224bac0a786f50086011c15d804f044a4184048404f8002033c9c291c50319010e28e85172a12061401a403f8c5a047a016c03f0085008e0678ebd273a57f41534019812e0002001c461014d0006001813f0002000c067802d00321a8c01180c117ee01a2016c08d003300b400c80ab0006033c059852d0412) (q (ReplayFast.packedGroup 5 0x5a008c01505d626c400580090096004200ac00b0012005426d804b09be176c0188109033e10d43378461202900560058c4704a613d42b591dd001244ac008c5db001b05e40cf400b80c60002004c0070002001401a8009071a002c01b8105007a111c0018513001a080c0aa80fc801b00240008005001600dc01e8035020a111c2778081009d002e003800a8013001c004800b80861452004c0370155001e00080050d3e1a9c07a810b000e00d405585b5007a000a003c0050d3e038c287810b000e00240ab801b00420062004c007064e1a7c085876d000a141c07a86a7000641843a1809500f5001e193869f02161db400280e30a1e03d4000838d11f600f409482a1010e060402e40018032033c085800101560042000c019000e0004005801d0f2e1fec00280cf01c614b4006810b002a002422a8528802300640038001001600743cb87fb000a033c071852d021600541fd8369001a004428086bb0e2e14a42e5843100424ce4279401d819e042c15f81d70206006e8de84f280170064067810b0002002c00d801d004646f40ab80208047006400080cf021613ca010c0cf02160b8c00fc0930b09007650d84f280370064067810b0002001400e400b800e0064067810b002a0014071800d0002040c289850f057e1e5c3fd801b00160076055904702fd006e0038019019e042c08182bf0f2e1fec00280e30a5a005400680010862055c29480088017161400280cf01c614b408581a50062002c01586bb047a067a006c0190002001c067810b002a003400d82090149006e15d813d019e042c1b483990942040c01c400d8032033c0858ce500030064067800500020c9c006801d01c6004c0018513003617047ab81c729be14ba00dc005019e038c00bc0030a26008415d4013864e418402082ea801b000400c80cf000a042c071815f00f200ca000c019019e000401a800d02161db40828447009d0026003836907f6002400a400d8002005c003857302320da41fd801500560022000c007003a0034000802b0023006c03b4001803a1db4000400d803a1db4003801507f60da4004802b000300040434009800a01dc59883992b324b4c5c940018032001c00e80cf000a038c07a800100560824598400187f61abc1b483090eda005402791c521960004004817d00ee2cc41cc8fa68017033c0388ee0801314b428086bb0dca033c21891c52196000429484dd0c1e20c43fe40078b2e004401380090eda004c003800b003e009401184e9001900962cb802b0aee01dc6318be711aa2a6a011cf4b08ae3cfa00fc0070b2e13840068585209a4e64279400d8ace165c01881710212) (ReplayFast.packedGroup 4 0x3e0088003801a001400580cd01c6042c00480070002144c0079405008a51ac00980030b0a005400b81b1244600741754017800a002c06680e30a26004c001810b17ed0056006800500160334071800f0a26004c00180c10362012a009c00f001a10dc830906d23aa0bac06081b0801f001400580cd01c6003400786870a26004c37b8e3b0216002400f400f8016001406680e30a26004c37b80010716003408580b1292e420c00740138016033496d80050016033407186f9001a144c08580130d0e000c33184f280270034002800b019a038c289914929ee10dc00480010182003c82684d310d20084077400f800a002c00680cd01c610dc289810b000641848ea8091002500360048001071a003c0cc810d001a0002007c00102a20036006831100310036002800b019a038c000838d021603dc004800704f2144c9848d728017003c000800b004e017c00685b521ba4184865844525ca4774048837d1ec10036013800b0012000400680030bb6144c3b6804f00561704018806900d63d5c41b400d8002001401e802700120044289800d0b09004600382e30a35002e00a82eb1362000415d815b001600240028011002e006c96585852292011400ec4f3110a55640b3837721b2054a00dc0070a36006c08d40178ad6005417589b10012))) (q (ReplayFast.packedGroup 2 0x349cc800f02164714a5a80b722d63a7430580468027000c00580cd000e000428d8011238a100c05b8013268e10b474e860a8027002c06680070006146c008800d00aa475c830800f0216002453c8e9508c2024c0c44011801e002400980110bb5004e00580070002034c00c4011801a002c066810b0125) (q (ReplayFast.packedGroup 1 0x304008906d0002001ca1480188007000c009800b019a52bc007800d0216002404985da8007001c00180130a36002c06694af0002001444291af087e) (ReplayFast.packedGroup 0 0x30016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35494 : (runProg 6 (evenMask 217) (s35494,get4 s35494 0) p35494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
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
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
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
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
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
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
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
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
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
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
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
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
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
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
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
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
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
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h52 h56 h64 h68 h76 h84 h90 h100 h106 h107 h110 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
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
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35494 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,Z7788,(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z4643,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1680,(R Z5419 u100 100),Z1680,Z1680⟩,⟨Z2652,Z7021,Z2652,Z2652⟩⟩,⟨⟨Z288,(R Z4076 u100 100),Z288,Z288⟩,⟨Z1082,(R (R Z4993 u100 100) u107 107),Z1082,Z1082⟩,⟨Z1919,(R (R Z5597 u100 100) u127 127),Z1919,Z1919⟩,⟨(R u56 (R u52 Z2885 52) 56),Z7198,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨Z436,(R Z4259 u90 90),Z436,Z436⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5114 u84 84) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2095 57),(R Z5794 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3234 u64 64),Z7383,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4434 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1496 u125 125),(R Z5247 u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2415,Z6890,Z2415,Z2415⟩,⟨Z3524,Z7549,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3822,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z887,(R Z4691 u127 127),Z887,Z887⟩,⟨(R u106 Z1743 106),(R (R Z5453 u100 100) u127 127),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u56 (R u52 Z2672 52) 56),Z7050,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4124 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1110,Z5036,Z1110,Z1110⟩,⟨Z1957,(R Z5652 u127 127),Z1957,Z1957⟩,⟨(R u121 Z2957 121),Z7234,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4292 u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1312 u28 28),(R (R (R Z5137 u84 84) u100 100) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2196,(R Z5837 u127 127),Z2196,Z2196⟩,⟨Z3337,Z7428,Z3337,Z3337⟩⟩,⟨⟨Z705,(R Z4483 u100 100),Z705,Z705⟩,⟨Z1574,Z5293,Z1574,Z1574⟩,⟨Z2472,Z6914,Z2472,Z2472⟩,⟨Z3570,(R Z7594 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u3 3),(R Z4919 u84 84),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5508 u127 127),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u117 Z2757 117),Z7082,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4163 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R Z5067 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R Z5682 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),Z7268,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z615,(R Z4336 u107 107),Z615,Z615⟩,⟨Z1378,(R Z5170 u84 84),Z1378,Z1378⟩,⟨(R u106 Z2280 106),Z6075,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3386,Z7469,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),(R Z4519 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1606,(R (R Z5340 u90 90) u100 100),Z1606,Z1606⟩,⟨(R Z2501 u110 110),Z6952,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3614,(R Z7688 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3899,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z4950 u90 90),Z1023,Z1023⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z5557 u107 107),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7147,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4203,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R Z5089 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,(R (R Z5724 u107 107) u127 127),Z2030,Z2030⟩,⟨(R (R Z3123 u116 116) u122 122),Z7309,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z649,Z4380,Z649,Z649⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5199 u90 90) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6311 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3452,Z7501,Z3452,Z3452⟩⟩,⟨⟨Z799,(R Z4595 u107 107),Z799,Z799⟩,⟨Z1644,(R (R Z5383 u90 90) u107 107),Z1644,Z1644⟩,⟨(R u52 Z2576 52),(R Z6982 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3661,(R Z7743 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,Z7800,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R Z4648 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),Z5429,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,Z7035,Z2658,Z2658⟩⟩,⟨⟨Z292,(R Z4088 u107 107),Z292,Z292⟩,⟨Z1089,(R (R Z5001 u100 100) u127 127),Z1089,Z1089⟩,⟨Z1931,Z5625,Z1931,Z1931⟩,⟨(R (R u56 Z2902 56) u64 64),Z7204,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4266 u90 90) u100 100),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u57 Z1242 57),(R Z5120 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),(R (R Z5801 u107 107) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3306 126),Z7399,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z683,Z4443,Z683,Z683⟩,⟨(R u126 Z1530 126),(R Z5256 u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2431,Z6894,Z2431,Z2431⟩,⟨Z3531,(R Z7568 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4707 u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u106 Z1756 106),Z5462,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u56 (R u52 Z2677 52) 56),Z7056,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4130 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1116,Z5042,Z1116,Z1116⟩,⟨Z1966,(R Z5657 u100 100),Z1966,Z1966⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7243,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4307 u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1363 u28 28),(R Z5143 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2210,(R Z5852 u127 127),Z2210,Z2210⟩,⟨Z3352,(R Z7444 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z714 7),(R Z4490 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1581,Z5305,Z1581,Z1581⟩,⟨(R Z2479 u64 64),(R Z6922 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3579,Z7604,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z964 u84 84),(R Z4925 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1817 u107 107),Z5516,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7088,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4171 u84 84),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5073 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R Z5688 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),Z7278,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z625,Z4343,Z625,Z625⟩,⟨Z1385,(R Z5176 u84 84),Z1385,Z1385⟩,⟨Z2313,Z6087,Z2313,Z2313⟩,⟨Z3425,Z7479,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z751 71),Z4528,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5352 u90 90) u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2506 u110 110),(R Z6961 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3618,(R Z7694 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4052 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,(R Z4967 u100 100),Z1051,Z1051⟩,⟨Z1893,Z5566,Z1893,Z1893⟩,⟨(R u126 Z2816 126),Z7158,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4220 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1193,(R Z5095 u84 84),Z1193,Z1193⟩,⟨(R u56 Z2047 56),Z5730,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 Z3181 62),Z7334,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z653,Z4391,Z653,Z653⟩,⟨Z1461,(R Z5210 u100 100),Z1461,Z1461⟩,⟨(R u62 Z2356 62),Z6335,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3458,Z7508,Z3458,Z3458⟩⟩,⟨⟨(R Z806 u76 76),(R Z4603 u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1651,(R Z5390 u90 90),Z1651,Z1651⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6993 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3671,(R Z7750 u28 28),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3754,Z7823,(R u1 Z17 1)⟩,⟨Z859,Z4666,Z859,Z859⟩,⟨(R u65 Z1703 65),Z5441,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2662 u116 116),Z7040,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z296,Z4099,Z296,Z296⟩,⟨(R Z1098 u30 30),Z5007,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1945,Z5632,Z1945,Z1945⟩,⟨(R u57 Z2940 57),Z7216,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4278 u90 90) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u121 Z1274 121),(R (R Z5126 u84 84) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2171 106),Z5817,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3320,Z7407,Z3320,Z3320⟩⟩,⟨⟨Z690,Z4463,Z690,Z690⟩,⟨(R u126 Z1542 126),(R Z5277 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2451 u127 127),Z6898,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3546,Z7584,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4905 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1765,Z5482,Z1765,Z1765⟩,⟨(R u52 Z2681 52),Z7070,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4139 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1123,(R Z5058 u84 84),Z1123,Z1123⟩,⟨(R Z1974 u110 110),(R (R Z5672 u100 100) u107 107),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3018,(R Z7249 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),Z4314,(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨Z1369,(R (R Z5158 u84 84) u107 107),Z1369,Z1369⟩,⟨Z2248,(R Z5868 u127 127),Z2248,Z2248⟩,⟨Z3373,(R Z7449 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),(R Z4495 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1590,(R Z5320 u90 90),Z1590,Z1590⟩,⟨Z2487,Z6931,Z2487,Z2487⟩,⟨Z3594,Z7627,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3878,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,Z4935,Z969,Z969⟩,⟨(R u4 Z1825 4),(R Z5526 u100 100),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7107,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4184 u84 84),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),(R (R Z5697 u100 100) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3103,Z7287,Z3103,Z3103⟩⟩,⟨⟨Z631,Z4363,Z631,Z631⟩,⟨Z1390,(R (R Z5182 u84 84) u127 127),Z1390,Z1390⟩,⟨Z2320,Z6209,Z2320,Z2320⟩,⟨Z3433,Z7489,Z3433,Z3433⟩⟩,⟨⟨Z773,Z4536,Z773,Z773⟩,⟨Z1635,(R (R Z5357 u90 90) u100 100),Z1635,Z1635⟩,⟨(R u121 Z2541 121),Z6970,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,Z7727,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z247,(R Z4060 u90 90),Z247,Z247⟩,⟨(R u117 Z1058 117),(R Z4982 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1899,(R Z5586 u127 127),Z1899,Z1899⟩,⟨(R u56 Z2832 56),(R Z7178 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u65 Z418 65),Z4228,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u56 Z1202 56),(R (R Z5101 u84 84) u127 127),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2071,(R Z5737 u127 127),Z2071,Z2071⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7348,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z663,Z4403,Z663,Z663⟩,⟨(R Z1472 u30 30),Z5233,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2368 62),Z6677,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3498,Z7516,Z3498,Z3498⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4619 u107 107) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1656,(R (R Z5396 u90 90) u127 127),Z1656,Z1656⟩,⟨(R (R Z2612 u116 116) u122 122),Z7002,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3679,(R Z7759 u28 28),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,Z7837,(R u65 Z21 65)⟩,⟨Z877,(R Z4672 u127 127),Z877,Z877⟩,⟨Z1715,(R Z5447 u100 100),Z1715,Z1715⟩,⟨(R u56 (R u52 Z2667 52) 56),Z7044,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4115,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,(R Z5027 u107 107),Z1103,Z1103⟩,⟨Z1950,Z5638,Z1950,Z1950⟩,⟨(R u57 Z2947 57),Z7223,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4283 u90 90),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u121 Z1280 121),(R (R Z5131 u84 84) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u106 Z2186 106) u122 122),Z5823,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3326,Z7418,Z3326,Z3326⟩⟩,⟨⟨(R Z701 u110 110),(R Z4471 u100 100),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1557,Z5285,Z1557,Z1557⟩,⟨Z2456,Z6906,Z2456,Z2456⟩,⟨Z3564,(R Z7590 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3859,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z926,(R Z4913 u84 84),Z926,Z926⟩,⟨(R Z1787 u3 3),Z5492,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u56 (R u52 Z2685 52) 56),Z7074,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4154 u84 84) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1127,(R Z5062 u84 84),Z1127,Z1127⟩,⟨(R u7 Z1981 7),(R (R Z5678 u100 100) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3029 57),(R Z7254 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R Z4324 u100 100),(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨Z1374,(R (R (R Z5164 u84 84) u107 107) u127 127),Z1374,Z1374⟩,⟨(R u12 Z2252 12),Z6057,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3380,Z7458,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z736 71),(R Z4508 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1602 u127 127),(R (R Z5328 u90 90) u100 100),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2497,(R Z6936 u28 28),Z2497,Z2497⟩,⟨Z3609,(R Z7646 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),Z3882,(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨(R u52 (R u4 Z980 4) 52),(R Z4941 u90 90),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u4 Z1831 4),Z5534,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7132 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4192 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R (R Z5083 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),(R Z5717 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7297 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z641,Z4372,Z641,Z641⟩,⟨Z1427,(R Z5193 u90 90),Z1427,Z1427⟩,⟨Z2336,Z6269,Z2336,Z2336⟩,⟨Z3446,Z7494,Z3446,Z3446⟩⟩,⟨⟨Z787,(R Z4590 u107 107),Z787,Z787⟩,⟨Z1640,(R Z5366 u90 90),Z1640,Z1640⟩,⟨(R u121 Z2548 121),Z6976,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,(R Z7738 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z270,Z4068,Z270,Z270⟩,⟨Z1070,Z4986,Z1070,Z1070⟩,⟨(R u117 Z1905 117),(R Z5591 u100 100),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7192 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4251 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1229 u84 84),(R Z5107 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2080 u120 120),Z5745,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7359 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4419 u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1485,Z5241,Z1485,Z1485⟩,⟨Z2406,Z6886,Z2406,Z2406⟩,⟨Z3505,(R Z7527 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z823 1),Z4627,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R Z5406 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2620 52),Z7013,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3696,(R Z7765 u28 28),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3724,Z7791,(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z4644,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z5423,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2655,Z7024,Z2655,Z2655⟩⟩,⟨⟨Z289,Z4079,Z289,Z289⟩,⟨Z1083,(R Z4996 u100 100),Z1083,Z1083⟩,⟨Z1924,Z5602,Z1924,Z1924⟩,⟨(R u56 Z2888 56),Z7199,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z440,(R Z4260 u90 90),Z440,Z440⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5115 u84 84) u100 100),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5795 u107 107) u127 127),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z3235 u64 64),Z7391,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z679,(R Z4435 u107 107),Z679,Z679⟩,⟨(R Z1497 u125 125),(R (R Z5249 u100 100) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2418,(R Z6891 u28 28),Z2418,Z2418⟩,⟨Z3527,Z7554,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z4703,Z897,Z897⟩,⟨Z1744,Z5456,Z1744,Z1744⟩,⟨(R u56 (R u52 Z2673 52) 56),Z7053,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4126 u84 84) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1112,Z5037,Z1112,Z1112⟩,⟨Z1960,(R (R Z5654 u100 100) u107 107),Z1960,Z1960⟩,⟨(R u121 Z2961 121),Z7235,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4294 u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5140 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2198,(R Z5842 u127 127),Z2198,Z2198⟩,⟨Z3339,Z7439,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z707 7),(R Z4484 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1578,Z5296,Z1578,Z1578⟩,⟨(R Z2475 u64 64),Z6916,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3572,(R Z7596 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z943 u3 3),(R (R Z4920 u84 84) u127 127),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z1814 u100 100),(R Z5509 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u117 Z2758 117),Z7083,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4164 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z5068 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R Z5685 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),Z7273,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z620,Z4338,Z620,Z620⟩,⟨Z1379,(R (R Z5171 u84 84) u127 127),Z1379,Z1379⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6079,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3388,Z7470,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),Z4523,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1614,(R Z5344 u90 90),Z1614,Z1614⟩,⟨(R Z2502 u110 110),Z6953,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3615,(R Z7690 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3903 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z4954 u100 100),Z1044,Z1044⟩,⟨(R u52 (R u4 Z1838 4) 52),(R (R Z5558 u107 107) u127 127),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7153,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4206 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R (R Z5090 u84 84) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,Z5725,Z2041,Z2041⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7310 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z650,(R Z4386 u107 107),Z650,Z650⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5201 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6325,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3454,(R Z7502 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z800,(R Z4596 u107 107),Z800,Z800⟩,⟨Z1646,(R (R Z5384 u90 90) u107 107),Z1646,Z1646⟩,⟨Z2585,Z6985,Z2585,Z2585⟩,⟨Z3663,(R Z7744 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3738,Z7803,(R u1 Z13 1)⟩,⟨(R u65 Z853 65),Z4650,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),(R Z5431 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,Z7037,Z2659,Z2659⟩⟩,⟨⟨Z293,Z4091,Z293,Z293⟩,⟨Z1092,Z5004,Z1092,Z1092⟩,⟨Z1936,Z5626,Z1936,Z1936⟩,⟨(R u57 Z2936 57),(R Z7205 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u12 Z454 12),(R (R Z4267 u90 90) u100 100),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u57 Z1244 57),(R Z5121 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2128 121),(R (R Z5806 u107 107) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7401 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z684,Z4447,Z684,Z684⟩,⟨(R u126 Z1535 126),(R (R Z5257 u100 100) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6895,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3533,(R Z7578 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z913 u84 84),(R Z4731 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1757,(R Z5473 u107 107),Z1757,Z1757⟩,⟨(R u56 (R u52 Z2678 52) 56),(R Z7058 u28 28),(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4132 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1118,Z5049,Z1118,Z1118⟩,⟨Z1969,(R Z5658 u100 100),Z1969,Z1969⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7244,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z4308 u90 90),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨(R Z1364 u28 28),(R Z5146 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2212,Z5855,Z2212,Z2212⟩,⟨Z3353,(R Z7445 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),(R Z4491 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1582,(R Z5312 u127 127),Z1582,Z1582⟩,⟨(R Z2480 u64 64),Z6923,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3589,Z7613,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),Z4929,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1819,Z5519,Z1819,Z1819⟩,⟨(R (R u117 Z2767 117) u125 125),Z7091,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4172 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R (R Z5075 u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R Z5691 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7283,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z626,Z4344,Z626,Z626⟩,⟨Z1386,(R (R Z5177 u84 84) u127 127),Z1386,Z1386⟩,⟨Z2316,Z6089,Z2316,Z2316⟩,⟨Z3427,Z7480,Z3427,Z3427⟩⟩,⟨⟨Z758,Z4531,Z758,Z758⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5354 u90 90) u100 100) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6964,Z2507,Z2507⟩,⟨Z3619,(R Z7696 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4055,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1053 117),Z4971,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1894 u53 53),(R Z5571 u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 Z2818 126),Z7166,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4223,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 Z1195 56),(R Z5096 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2048,Z5732,Z2048,Z2048⟩,⟨(R u62 Z3182 62),Z7337,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z654,Z4392,Z654,Z654⟩,⟨(R Z1469 u30 30),Z5214,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2358 62),Z6387,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3472,(R Z7512 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z807 u76 76),(R Z4614 u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1652,(R Z5391 u90 90),Z1652,Z1652⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6995 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3672,(R Z7751 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3756,Z7824,(R (R u1 Z18 1) u3 3)⟩,⟨Z864,Z4667,Z864,Z864⟩,⟨(R u65 Z1704 65),(R Z5443 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2663 u116 116),Z7041,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z297,Z4100,Z297,Z297⟩,⟨(R Z1100 u30 30),Z5010,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1946,Z5633,Z1946,Z1946⟩,⟨(R u57 Z2941 57),(R Z7217 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z493,(R (R Z4279 u90 90) u107 107),Z493,Z493⟩,⟨(R u121 Z1276 121),(R (R Z5127 u84 84) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2177 106),Z5818,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3321,Z7408,Z3321,Z3321⟩⟩,⟨⟨Z692,Z4464,Z692,Z692⟩,⟨(R u126 Z1546 126),(R Z5278 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6900,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3547,Z7585,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3840,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R Z4906 u84 84),Z917,Z917⟩,⟨Z1767,Z5483,Z1767,Z1767⟩,⟨(R u52 Z2682 52),Z7071,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4140 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1124,(R Z5059 u84 84),Z1124,Z1124⟩,⟨(R Z1975 u110 110),(R (R Z5673 u100 100) u107 107),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3019 57),(R Z7250 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),Z4315,(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨Z1370,(R (R Z5159 u84 84) u107 107),Z1370,Z1370⟩,⟨(R u12 Z2249 12),Z6035,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3375,(R Z7450 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),(R Z4496 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1591,(R Z5321 u90 90),Z1591,Z1591⟩,⟨Z2488,Z6932,Z2488,Z2488⟩,⟨Z3595,(R Z7633 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3879,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z971,(R Z4937 u90 90),Z971,Z971⟩,⟨(R u4 Z1827 4),(R Z5527 u100 100),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2772,Z7112,Z2772,Z2772⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4187 u84 84) u127 127),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5080 u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),(R Z5700 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3104,Z7293,Z3104,Z3104⟩⟩,⟨⟨Z632,(R Z4366 u127 127),Z632,Z632⟩,⟨Z1391,(R Z5185 u84 84),Z1391,Z1391⟩,⟨Z2321,Z6215,Z2321,Z2321⟩,⟨Z3434,Z7490,Z3434,Z3434⟩⟩,⟨⟨Z774,Z4547,Z774,Z774⟩,⟨Z1637,(R (R Z5358 u90 90) u100 100),Z1637,Z1637⟩,⟨(R u121 Z2542 121),(R Z6972 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,(R Z7734 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z267,Z4063,Z267,Z267⟩,⟨(R u117 Z1062 117),Z4983,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1900 117),(R Z5587 u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2851 u53 53),Z7188,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4235,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1203,(R Z5102 u84 84),Z1203,Z1203⟩,⟨(R (R Z2077 u100 100) u120 120),Z5738,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u126 Z3201 126),(R Z7354 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z665,Z4415,Z665,Z665⟩,⟨Z1475,(R Z5235 u100 100),Z1475,Z1475⟩,⟨Z2401,Z6679,Z2401,Z2401⟩,⟨Z3500,Z7518,Z3500,Z3500⟩⟩,⟨⟨Z811,(R (R Z4620 u107 107) u127 127),Z811,Z811⟩,⟨Z1657,(R Z5397 u90 90),Z1657,Z1657⟩,⟨Z2613,Z7003,Z2613,Z2613⟩,⟨Z3689,(R Z7760 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,Z7843,(R u65 Z22 65)⟩,⟨Z879,Z4675,Z879,Z879⟩,⟨Z1724,(R Z5448 u100 100),Z1724,Z1724⟩,⟨(R u52 Z2668 52),Z7046,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z306 7),Z4116,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,(R (R Z5028 u107 107) u127 127),Z1105,Z1105⟩,⟨Z1951,(R Z5642 u127 127),Z1951,Z1951⟩,⟨(R u57 Z2948 57),Z7224,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4284 u90 90),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1282 u90 90),(R (R Z5132 u84 84) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5826,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3328,Z7419,Z3328,Z3328⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4478 u100 100) u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1560,Z5286,Z1560,Z1560⟩,⟨Z2459,Z6908,Z2459,Z2459⟩,⟨Z3566,(R Z7591 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3860,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z938 u3 3),(R Z4914 u84 84),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R Z1788 u3 3),(R Z5493 u127 127),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u117 Z2746 117),Z7075,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4156 u84 84) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1128,(R (R Z5064 u84 84) u107 107),Z1128,Z1128⟩,⟨(R u7 Z1984 7),(R (R (R Z5679 u100 100) u107 107) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3030 57),Z7261,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4327,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1375,(R Z5165 u84 84),Z1375,Z1375⟩,⟨(R u12 Z2260 12),Z6059,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3382,Z7461,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4510 u100 100) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1603 u127 127),(R Z5332 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2498,Z6946,Z2498,Z2498⟩,⟨Z3610,(R Z7647 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z3883,(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨(R u4 Z982 4),(R Z4944 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),Z5536,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u62 Z2789 62),(R Z7133 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4195,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),(R Z5718 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7302,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z644,(R Z4374 u100 100),Z644,Z644⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5194 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2339,Z6271,Z2339,Z2339⟩,⟨Z3447,Z7496,Z3447,Z3447⟩⟩,⟨⟨Z788,(R Z4591 u107 107),Z788,Z788⟩,⟨Z1641,(R Z5367 u90 90),Z1641,Z1641⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6978,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3647,(R Z7740 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z284,Z4071,Z284,Z284⟩,⟨Z1076,Z4989,Z1076,Z1076⟩,⟨(R u117 Z1909 117),(R Z5592 u100 100),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u56 (R u52 Z2879 52) 56),Z7194,(R u56 (R u52 Z2879 52) 56),(R u56 (R u52 Z2879 52) 56)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4254 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5108 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5752 u127 127),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3231,Z7365,Z3231,Z3231⟩⟩,⟨⟨(R Z675 u30 30),(R Z4422 u100 100),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1487,Z5242,Z1487,Z1487⟩,⟨Z2407,Z6887,Z2407,Z2407⟩,⟨Z3506,Z7541,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z827 1),Z4628,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1666 1),(R (R Z5407 u90 90) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2623 52),Z7016,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3716,Z7779,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,Z7798,(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z4646 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),Z5424,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2656,Z7026,Z2656,Z2656⟩⟩,⟨⟨Z290,(R Z4086 u107 107),Z290,Z290⟩,⟨Z1086,(R Z4997 u100 100),Z1086,Z1086⟩,⟨Z1925,Z5606,Z1925,Z1925⟩,⟨(R u56 (R u52 Z2890 52) 56),Z7202,(R u56 (R u52 Z2890 52) 56),(R u56 (R u52 Z2890 52) 56)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4263 u90 90),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1235,(R (R Z5118 u84 84) u107 107),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5796 u107 107),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3302 126),Z7392,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z680,Z4439,Z680,Z680⟩,⟨(R Z1498 u125 125),(R Z5252 u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2425,Z6892,Z2425,Z2425⟩,⟨Z3528,Z7557,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,Z4704,Z909,Z909⟩,⟨(R u106 Z1746 106),Z5457,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u52 Z2675 52),Z7054,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4127 u84 84) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1113,Z5040,Z1113,Z1113⟩,⟨Z1962,(R Z5655 u100 100),Z1962,Z1962⟩,⟨(R u121 Z2962 121),(R Z7238 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4295 u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1341,(R Z5141 u84 84),Z1341,Z1341⟩,⟨Z2204,Z5845,Z2204,Z2204⟩,⟨Z3341,Z7440,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z710 7),(R Z4486 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1579,Z5301,Z1579,Z1579⟩,⟨(R Z2477 u64 64),Z6918,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3574,Z7598,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z954,(R Z4921 u90 90),Z954,Z954⟩,⟨(R (R Z1815 u100 100) u107 107),Z5513,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u117 Z2761 117),Z7084,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4168 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R Z5071 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R (R Z5686 u100 100) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),Z7274,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z621,Z4339,Z621,Z621⟩,⟨Z1381,(R Z5172 u84 84),Z1381,Z1381⟩,⟨Z2295,Z6081,Z2295,Z2295⟩,⟨Z3390,Z7471,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),Z4524,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5346 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u110 110),Z6955,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3616,(R Z7692 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3919,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1046 u53 53),Z4958,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1871,Z5560,Z1871,Z1871⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7154,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4211,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),(R Z5091 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2042 56),Z5726,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7322 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z651,(R Z4387 u107 107),Z651,Z651⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5206 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2347 u125 125),Z6329,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3455,Z7503,Z3455,Z3455⟩⟩,⟨⟨Z804,(R Z4600 u107 107),Z804,Z804⟩,⟨Z1649,(R (R Z5388 u90 90) u107 107),Z1649,Z1649⟩,⟨Z2596,Z6986,Z2596,Z2596⟩,⟨Z3665,(R Z7745 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,Z7808,(R u1 Z14 1)⟩,⟨(R u65 Z854 65),Z4651,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),Z5436,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2660 u116 116),Z7038,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z294,Z4092,Z294,Z294⟩,⟨Z1095,Z5005,Z1095,Z1095⟩,⟨Z1937,Z5627,Z1937,Z1937⟩,⟨(R u57 Z2937 57),Z7207,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4268 u90 90) u100 100),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u57 Z1245 57),(R Z5122 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2164 106),(R Z5809 u107 107),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3318,Z7403,Z3318,Z3318⟩⟩,⟨⟨Z686,Z4451,Z686,Z686⟩,⟨(R u126 Z1536 126),Z5260,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2449 u107 107),Z6896,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3534,Z7581,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4732 u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u106 Z1758 106),(R Z5479 u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u56 (R u52 Z2679 52) 56),Z7068,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4135 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1119,(R Z5056 u127 127),Z1119,Z1119⟩,⟨(R Z1971 u110 110),(R Z5661 u100 100),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7245,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R (R Z4310 u90 90) u127 127),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨(R Z1365 u28 28),(R (R Z5147 u84 84) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2242,(R Z5856 u127 127),Z2242,Z2242⟩,⟨Z3359,(R Z7446 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),(R Z4492 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1584,(R (R Z5315 u90 90) u100 100),Z1584,Z1584⟩,⟨Z2485,Z6926,Z2485,Z2485⟩,⟨Z3591,Z7615,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z967 u84 84),Z4930,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u4 Z1822 4),(R (R Z5523 u100 100) u107 107),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7094,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4182 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R (R Z5692 u100 100) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,Z7284,Z3071,Z3071⟩⟩,⟨⟨Z628,Z4348,Z628,Z628⟩,⟨Z1388,(R Z5178 u84 84),Z1388,Z1388⟩,⟨Z2318,Z6099,Z2318,Z2318⟩,⟨Z3428,Z7482,Z3428,Z3428⟩⟩,⟨⟨(R u12 Z770 12),Z4532,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1633,(R (R Z5355 u90 90) u100 100),Z1633,Z1633⟩,⟨(R u121 Z2535 121),Z6965,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,Z7715,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4056,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,Z4977,Z1054,Z1054⟩,⟨(R Z1895 u53 53),Z5579,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2825,Z7167,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),Z4224,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u56 Z1197 56),(R Z5097 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2052,Z5733,Z2052,Z2052⟩,⟨(R u62 Z3189 62),Z7338,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z657,Z4399,Z657,Z657⟩,⟨(R Z1470 u30 30),Z5216,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2362 62),Z6471,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3489,Z7513,Z3489,Z3489⟩⟩,⟨⟨Z808,(R Z4615 u107 107),Z808,Z808⟩,⟨Z1653,(R Z5392 u90 90),Z1653,Z1653⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6996 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3675,(R Z7753 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,Z7826,(R u65 Z19 65)⟩,⟨Z873,(R Z4670 u127 127),Z873,Z873⟩,⟨Z1706,(R (R Z5445 u100 100) u107 107),Z1706,Z1706⟩,⟨(R Z2664 u116 116),Z7042,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z298,Z4103,Z298,Z298⟩,⟨(R Z1101 u30 30),(R Z5021 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1948,Z5636,Z1948,Z1948⟩,⟨(R u57 Z2944 57),Z7220,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4280 u90 90) u107 107),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u121 Z1277 121),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z5821,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3322,Z7412,Z3322,Z3322⟩⟩,⟨⟨Z695,(R Z4466 u127 127),Z695,Z695⟩,⟨Z1553,(R Z5279 u107 107),Z1553,Z1553⟩,⟨(R (R Z2453 u107 107) u127 127),Z6903,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3548,(R Z7588 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z919,(R Z4908 u84 84),Z919,Z919⟩,⟨Z1773,Z5486,Z1773,Z1773⟩,⟨(R u56 (R u52 Z2683 52) 56),(R Z7072 u28 28),(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4142 u84 84) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1125,(R Z5060 u84 84),Z1125,Z1125⟩,⟨(R Z1976 u110 110),(R (R Z5674 u100 100) u107 107),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3021 57),(R Z7252 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z559 12),Z4316,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1372,(R (R Z5160 u84 84) u107 107),Z1372,Z1372⟩,⟨Z2250,Z6037,Z2250,Z2250⟩,⟨Z3376,Z7456,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z725 7),(R Z4506 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1600,(R Z5322 u90 90),Z1600,Z1600⟩,⟨Z2489,Z6934,Z2489,Z2489⟩,⟨Z3596,Z7636,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u4 Z973 4),(R Z4939 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z5530 u100 100),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7123,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4188 u84 84) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),(R (R Z5701 u100 100) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3107,Z7295,Z3107,Z3107⟩⟩,⟨⟨Z635,(R Z4367 u127 127),Z635,Z635⟩,⟨Z1392,(R (R Z5186 u84 84) u127 127),Z1392,Z1392⟩,⟨Z2332,Z6245,Z2332,Z2332⟩,⟨Z3443,(R Z7491 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u12 Z777 12),Z4548,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1638,(R (R Z5361 u90 90) u100 100),Z1638,Z1638⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6973,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3642,(R Z7736 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z268,Z4064,Z268,Z268⟩,⟨(R u117 Z1064 117),Z4984,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1902,(R (R Z5589 u100 100) u107 107),Z1902,Z1902⟩,⟨(R u117 Z2863 117),Z7189,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4247,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1210,(R (R Z5103 u84 84) u100 100),Z1210,Z1210⟩,⟨(R Z2078 u100 100),Z5741,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 Z3203 126),(R Z7357 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z667,Z4416,Z667,Z667⟩,⟨Z1479,Z5239,Z1479,Z1479⟩,⟨Z2402,Z6884,Z2402,Z2402⟩,⟨Z3501,Z7519,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z814 1),Z4623,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1658,(R Z5401 u90 90),Z1658,Z1658⟩,⟨(R u52 Z2617 52),Z7006,(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3690,(R Z7762 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z4687,Z882,Z882⟩,⟨(R Z1734 u42 42),(R Z5449 u100 100),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u52 Z2669 52),Z7048,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4119 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1106,Z5029,Z1106,Z1106⟩,⟨Z1953,Z5645,Z1953,Z1953⟩,⟨(R u121 Z2955 121),Z7227,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z531,(R Z4288 u90 90),Z531,Z531⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5133 u84 84) u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z5827 u127 127),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3333,Z7420,Z3333,Z3333⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4479 u100 100) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1566,Z5290,Z1566,Z1566⟩,⟨Z2461,Z6911,Z2461,Z2461⟩,⟨Z3568,(R Z7592 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3861,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z940 u3 3),(R Z4915 u84 84),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z1790 u3 3),Z5501,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u117 Z2749 117),Z7077,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4159 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R Z5065 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1986 7),(R Z5680 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3031 57),Z7265,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z599,Z4328,Z599,Z599⟩,⟨Z1376,(R Z5166 u84 84),Z1376,Z1376⟩,⟨(R u12 Z2261 12),(R Z6063 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3384,Z7463,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4511 u100 100) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1604 u127 127),(R Z5334 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2499,Z6948,Z2499,Z2499⟩,⟨Z3611,(R Z7648 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3885,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u52 (R u4 Z986 4) 52),(R Z4945 u90 90),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u52 (R u4 Z1834 4) 52),Z5540,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u62 Z2790 62),(R Z7134 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4196,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),(R Z5719 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3120 u122 122),Z7304,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z646,(R Z4375 u100 100),Z646,Z646⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5195 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6273,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3449,Z7497,Z3449,Z3449⟩⟩,⟨⟨Z794,(R Z4592 u107 107),Z794,Z794⟩,⟨Z1642,(R Z5371 u90 90),Z1642,Z1642⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6979,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3649,(R Z7741 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z285,Z4072,Z285,Z285⟩,⟨Z1077,(R Z4990 u127 127),Z1077,Z1077⟩,⟨(R u117 Z1911 117),(R Z5593 u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u56 Z2881 56),Z7195,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4255 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5109 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5790 u107 107),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R Z3232 u64 64),Z7372,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4424 u100 100),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1490,Z5245,Z1490,Z1490⟩,⟨Z2412,Z6888,Z2412,Z2412⟩,⟨Z3517,Z7547,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z828 1),Z4630,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1672 1),(R Z5410 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z7018,Z2632,Z2632⟩,⟨Z3718,Z7781,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,Z7799,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z4647 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z5426,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,Z7031,Z2657,Z2657⟩⟩,⟨⟨Z291,(R Z4087 u107 107),Z291,Z291⟩,⟨Z1088,(R Z5000 u100 100),Z1088,Z1088⟩,⟨Z1928,(R Z5617 u107 107),Z1928,Z1928⟩,⟨(R u56 (R u52 Z2897 52) 56),Z7203,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨Z446,(R Z4264 u90 90),Z446,Z446⟩,⟨(R u57 Z1239 57),(R Z5119 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5800 u107 107),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3303 126),Z7398,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z681,Z4440,Z681,Z681⟩,⟨(R Z1499 u125 125),(R Z5253 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2429,Z6893,Z2429,Z2429⟩,⟨Z3530,Z7561,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4706 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u106 Z1755 106),Z5459,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u52 Z2676 52),Z7055,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4128 u84 84) u90 90),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1115,(R Z5041 u127 127),Z1115,Z1115⟩,⟨Z1963,(R Z5656 u100 100),Z1963,Z1963⟩,⟨(R u121 Z2963 121),Z7241,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4306 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1358,(R Z5142 u84 84),Z1358,Z1358⟩,⟨Z2207,(R Z5846 u127 127),Z2207,Z2207⟩,⟨Z3351,Z7443,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z713 7),(R Z4488 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1580,(R Z5302 u127 127),Z1580,Z1580⟩,⟨(R Z2478 u64 64),Z6920,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3575,Z7602,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,Z4924,Z958,Z958⟩,⟨(R (R Z1816 u100 100) u107 107),Z5514,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u117 Z2764 117),(R Z7085 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z334,(R Z4170 u84 84),Z334,Z334⟩,⟨(R u7 Z1141 7),(R (R Z5072 u84 84) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R Z5687 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),Z7275,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z623,Z4340,Z623,Z623⟩,⟨Z1384,(R Z5173 u84 84),Z1384,Z1384⟩,⟨Z2310,Z6083,Z2310,Z2310⟩,⟨Z3424,Z7474,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z749 71),Z4527,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5350 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u110 110),Z6959,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3617,(R Z7693 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4051 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1049 u53 53),Z4964,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1873,Z5564,Z1873,Z1873⟩,⟨(R u126 Z2815 126),Z7155,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z387,(R Z4219 u107 107),Z387,Z387⟩,⟨Z1182,(R Z5094 u84 84),Z1182,Z1182⟩,⟨(R u56 Z2044 56),Z5727,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7333 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z652,(R Z4388 u107 107),Z652,Z652⟩,⟨Z1447,(R (R Z5207 u90 90) u127 127),Z1447,Z1447⟩,⟨(R u62 Z2351 62),Z6331,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3456,Z7505,Z3456,Z3456⟩⟩,⟨⟨(R Z805 u76 76),(R Z4602 u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1650,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1650,Z1650⟩,⟨Z2605,Z6988,Z2605,Z2605⟩,⟨Z3670,(R Z7749 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,Z7809,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z4655,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),Z5438,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2661 u116 116),Z7039,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z295,Z4095,Z295,Z295⟩,⟨(R Z1097 u30 30),Z5006,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1939,Z5630,Z1939,Z1939⟩,⟨(R u57 Z2938 57),Z7211,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4271 u90 90),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u57 Z1248 57),(R Z5125 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2166 106),(R (R Z5816 u107 107) u127 127),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3319,Z7405,Z3319,Z3319⟩⟩,⟨⟨Z689,Z4462,Z689,Z689⟩,⟨(R u126 Z1541 126),Z5266,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6897,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3545,Z7583,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z915 u90 90),(R Z4904 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1761 u100 100),Z5481,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u52 Z2680 52),Z7069,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4136 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1121,(R (R Z5057 u84 84) u90 90),Z1121,Z1121⟩,⟨(R Z1972 u110 110),(R (R Z5662 u100 100) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7248 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4311 u90 90) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1368,(R (R Z5157 u84 84) u107 107),Z1368,Z1368⟩,⟨Z2247,(R Z5862 u127 127),Z2247,Z2247⟩,⟨Z3372,(R Z7448 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),(R Z4494 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1585,(R Z5319 u90 90),Z1585,Z1585⟩,⟨Z2486,Z6929,Z2486,Z2486⟩,⟨Z3593,Z7626,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z968 u84 84),Z4931,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u52 Z1824 52),(R Z5525 u100 100),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7097 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4183 u84 84),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5077 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),(R Z5696 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7286,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z629,Z4351,Z629,Z629⟩,⟨Z1389,(R Z5181 u84 84),Z1389,Z1389⟩,⟨Z2319,Z6145,Z2319,Z2319⟩,⟨Z3430,Z7483,Z3430,Z3430⟩⟩,⟨⟨(R u12 Z771 12),Z4535,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1634,(R (R Z5356 u90 90) u100 100),Z1634,Z1634⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6968,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3621,Z7723,Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4059 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1056 117),(R Z4979 u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1897 u53 53),(R Z5580 u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 Z2830 56),Z7176,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u65 Z415 65),Z4227,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u56 Z1200 56),(R Z5100 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2058,Z5736,Z2058,Z2058⟩,⟨(R u62 Z3191 62),Z7340,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z661,Z4402,Z661,Z661⟩,⟨(R Z1471 u30 30),Z5220,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2364 62),Z6635,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3491,Z7515,Z3491,Z3491⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4618 u107 107) u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1655,(R Z5395 u90 90),Z1655,Z1655⟩,⟨(R Z2611 u122 122),(R Z6998 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3677,(R Z7754 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,Z7827,(R u65 Z20 65)⟩,⟨Z875,(R Z4671 u127 127),Z875,Z875⟩,⟨Z1712,(R Z5446 u100 100),Z1712,Z1712⟩,⟨Z2665,(R Z7043 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z302 7),Z4114,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1102 u30 30),(R Z5022 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1949,(R Z5637 u127 127),Z1949,Z1949⟩,⟨(R u57 Z2946 57),Z7222,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4282 u90 90),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u121 Z1279 121),(R (R Z5130 u84 84) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z5822 u127 127),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3325,(R Z7413 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z700 u110 110),(R Z4467 u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1554,(R Z5283 u107 107),Z1554,Z1554⟩,⟨Z2454,Z6905,Z2454,Z2454⟩,⟨Z3563,(R Z7589 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3858,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z921,(R (R Z4909 u84 84) u100 100),Z921,Z921⟩,⟨Z1779,Z5489,Z1779,Z1779⟩,⟨(R u56 (R u52 Z2684 52) 56),Z7073,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4144 u84 84) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1126,(R (R Z5061 u84 84) u100 100),Z1126,Z1126⟩,⟨Z1977,(R (R Z5675 u100 100) u107 107),Z1977,Z1977⟩,⟨(R u57 Z3022 57),(R Z7253 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R Z4322 u100 100),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨Z1373,(R (R Z5163 u84 84) u107 107),Z1373,Z1373⟩,⟨(R u12 Z2251 12),Z6039,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3378,Z7457,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z733 71),(R Z4507 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1601 u127 127),(R Z5325 u90 90),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2490,Z6935,Z2490,Z2490⟩,⟨Z3608,Z7639,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),Z3881,(R u12 (R u4 Z155 4) 12),(R u12 (R u4 Z155 4) 12)⟩,⟨(R u4 Z976 4),(R (R Z4940 u90 90) u100 100),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u52 Z1830 52),(R (R Z5531 u100 100) u127 127),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7128 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4191 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),(R (R Z5082 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),(R (R Z5707 u100 100) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3116,Z7296,Z3116,Z3116⟩⟩,⟨⟨Z638,Z4371,Z638,Z638⟩,⟨Z1393,(R (R Z5192 u84 84) u127 127),Z1393,Z1393⟩,⟨Z2334,Z6247,Z2334,Z2334⟩,⟨Z3445,Z7492,Z3445,Z3445⟩⟩,⟨⟨Z782,(R Z4551 u127 127),Z782,Z782⟩,⟨Z1639,(R (R (R Z5362 u90 90) u100 100) u127 127),Z1639,Z1639⟩,⟨(R u121 Z2547 121),Z6975,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,(R Z7737 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z269,Z4067,Z269,Z269⟩,⟨(R u117 Z1067 117),Z4985,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),(R Z5590 u100 100),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2864 117),Z7191,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4248,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,(R (R Z5106 u84 84) u107 107),Z1222,Z1222⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5742 u127 127),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 Z3208 126),(R Z7358 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z670,(R Z4418 u127 127),Z670,Z670⟩,⟨Z1481,Z5240,Z1481,Z1481⟩,⟨Z2404,Z6885,Z2404,Z2404⟩,⟨Z3503,(R Z7522 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z817 1),Z4624,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,(R (R Z5402 u90 90) u127 127),Z1659,Z1659⟩,⟨(R u52 Z2619 52),Z7010,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3691,(R Z7763 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3778,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z885,Z4688,Z885,Z885⟩,⟨(R Z1736 u42 42),(R Z5452 u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u56 (R u52 Z2671 52) 56),Z7049,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4123 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1108,Z5034,Z1108,Z1108⟩,⟨Z1954,(R Z5646 u127 127),Z1954,Z1954⟩,⟨(R u121 Z2956 121),Z7233,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4291 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5136 u84 84) u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2194,Z5830,Z2194,Z2194⟩,⟨Z3335,(R Z7424 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4480 u100 100) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1571,Z5292,Z1571,Z1571⟩,⟨Z2463,Z6913,Z2463,Z2463⟩,⟨Z3569,(R Z7593 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z941 u3 3),(R Z4916 u84 84),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R Z1791 u3 3),(R Z5502 u127 127),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u117 Z2755 117),Z7078,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4160 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z5066 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R Z5681 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3032 57),Z7267,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z609,(R Z4334 u107 107),Z609,Z609⟩,⟨Z1377,(R Z5167 u84 84),Z1377,Z1377⟩,⟨(R u12 Z2262 12),Z6067,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3385,Z7465,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4512 u100 100) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1605 u127 127),(R Z5338 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2500,(R Z6949 u28 28),Z2500,Z2500⟩,⟨Z3613,(R Z7649 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z194,Z3886,Z194,Z194⟩,⟨(R u52 (R u4 Z989 4) 52),(R Z4946 u90 90),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u4 Z1836 4),(R Z5551 u107 107),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u62 Z2792 62),Z7146,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4199,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R Z5088 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),(R Z5723 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7308,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z647,Z4379,Z647,Z647⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5196 u90 90) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6281,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3451,Z7498,Z3451,Z3451⟩⟩,⟨⟨Z798,(R Z4594 u107 107),Z798,Z798⟩,⟨Z1643,(R (R Z5382 u90 90) u107 107),Z1643,Z1643⟩,⟨Z2560,Z6981,Z2560,Z2560⟩,⟨Z3651,(R Z7742 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z287,(R Z4075 u100 100),Z287,Z287⟩,⟨Z1079,(R Z4991 u100 100),Z1079,Z1079⟩,⟨(R u117 Z1914 117),(R Z5596 u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 (R u52 Z2884 52) 56),Z7197,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4256 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1232 u120 120),(R Z5113 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2083,(R Z5791 u107 107),Z2083,Z2083⟩,⟨(R Z3233 u64 64),Z7379,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z677 u30 30),Z4427,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1495 u125 125),(R Z5246 u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2413,Z6889,Z2413,Z2413⟩,⟨Z3519,Z7548,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z840 65),Z4631,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1678 1),(R (R Z5417 u90 90) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2651,Z7019,Z2651,Z2651⟩,⟨Z3719,Z7787,Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35494 ok35494)
