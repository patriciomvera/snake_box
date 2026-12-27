import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s33136 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3219847) (lf 738678306798600224) (lf 155653)) (node (lf 6778429477) (lf 13690830906) (lf 6778429477) (lf 6778429477)) (node (lf 13758980237) (lf 8486529200181396406336) (lf 13758980237) (lf 13758980237)) (node (lf 1958065) (lf 138001998348358) (lf 1958065) (lf 1958065))) (node (node (lf 106507) (lf 15301927012) (lf 7453367408067613327408) (lf 106507)) (node (lf 130304007577741) (lf 94561624293420) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002017000365523092) (lf 138001460928574) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056411) (lf 6051207670890045292552) (lf 2056411) (lf 2056411))) (node (node (lf 14161240211) (lf 954873081494143048) (lf 14161240211) (lf 14161240211)) (node (lf 12953559213) (lf 1008911876090232884) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 138001058529300) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 792708308187611144) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 864774695634288664) (lf 6375612447) (lf 6375612447)) (node (lf 125907840344261) (lf 116555346772022) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273252903) (lf 1103489671851704356) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 828752501322055700) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 10200743943) (lf 6272640672762163413028) (lf 1335435)) (node (lf 11208507526) (lf 12885770304) (lf 11208507526) (lf 11208507526)) (node (lf 1695943) (lf 8412697192288196706376) (lf 1695943) (lf 1695943)) (node (lf 2056437) (lf 1130525565414785092) (lf 2056437) (lf 2056437))) (node (node (lf 7527046280383705464964) (lf 1035922481624170540) (lf 891817186803892286) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 864785690750566444) (lf 4228243495) (lf 4228243495)) (node (lf 1745049) (lf 1130496974085505032) (lf 1745049) (lf 1745049)) (node (lf 1810621) (lf 7010456377123196321800) (lf 1810621) (lf 1810621))) (node (node (lf 116558434312324) (lf 1026937272333533268) (lf 116558434312324) (lf 116558434312324)) (node (lf 139650863194270) (lf 112157300195380) (lf 139650863194270) (lf 139650863194270)) (node (lf 140202699612367) (lf 1103489670912180246) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326235) (lf 8781532959386884407304) (lf 3326235) (lf 3326235))) (node (node (lf 14966841503) (lf 9371900836136794882072) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 1144050653250650166) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 1130500274633703462) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473749) (lf 7453376399873705295892) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9463472261) (lf 11543085067) (lf 882795693897973796) (lf 9463472261)) (node (lf 1400875) (lf 126457528238156) (lf 1400875) (lf 1400875)) (node (lf 1843401) (lf 9150566957436944203852) (lf 1843401) (lf 1843401)) (node (lf 958549) (lf 134705073422430) (lf 958549) (lf 958549))) (node (node (lf 927828394321723526) (lf 3892756487) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 3691421747) (lf 918828889097732140) (lf 3691421747) (lf 3691421747)) (node (lf 52233044189211) (lf 1130534357481406472) (lf 52233044189211) (lf 52233044189211)) (node (lf 2105599) (lf 8781370829800298774536) (lf 2105599) (lf 2105599))) (node (node (lf 10268893333) (lf 126452897759334) (lf 10268893333) (lf 10268893333)) (node (lf 106115288670369) (lf 136347495776308) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101304993) (lf 1130507970409906202) (lf 15101304993) (lf 15101304993)) (node (lf 3506477) (lf 7453223273088327909388) (lf 3506477) (lf 3506477))) (node (node (lf 864779649745617040) (lf 125355869110316) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13490512009) (lf 1144024264971190330) (lf 13490512009) (lf 13490512009)) (node (lf 109412288167125515646877738) (lf 1103512761730449446) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3514795) (lf 6272631657866327261206) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 13422911560) (lf 7305793449980110340134) (lf 1237127)) (node (lf 59926672416811) (lf 139652607492186) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728707) (lf 1117012562409242714) (lf 1728707) (lf 1728707)) (node (lf 2089207) (lf 630578721601978376) (lf 2089207) (lf 2089207))) (node (node (lf 1319057) (lf 9060565050) (lf 1319057) (lf 1319057)) (node (lf 11437512780695877238806) (lf 3892756532) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224362949183415074970) (lf 1103489670241091596) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3416479) (lf 747672311913824264) (lf 3416479) (lf 3416479))) (node (node (lf 1269787) (lf 116558433779736) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 1008911876090232886) (lf 13624729795) (lf 13624729795)) (node (lf 55531981545509) (lf 1130511269347491872) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440955) (lf 6051207677487115059220) (lf 3440955) (lf 3440955))) (node (node (lf 11208532131) (lf 16643981364) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 139646433312826) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 1103486374122078256) (lf 1957999) (lf 1957999)) (node (lf 3162479) (lf 7305793441184017317910) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 548899) (lf 3441021) (lf 747685506053357600) (lf 548899)) (node (lf 94569074278532) (lf 15301640250) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758931085) (lf 7822338331533634011208) (lf 13758931085) (lf 13758931085)) (node (lf 1007735) (lf 16443179112) (lf 1007735) (lf 1007735))) (node (node (lf 1155211) (lf 15435874315) (lf 891817192172601406) (lf 1155211)) (node (lf 8707709976289488486564) (lf 918828887084269612) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1827015) (lf 1130484879457419272) (lf 1827015) (lf 1827015)) (node (lf 2105595) (lf 828744803935240200) (lf 2105595) (lf 2105595))) (node (node (lf 46732801155093) (lf 1026930675263766600) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738356244527) (lf 1116998268757737524) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364451407) (lf 137998642249748) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195157) (lf 909828288926007304) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 7822284261949826400280) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 1035947767908483126) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526599) (lf 1103492970386636836) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457353) (lf 828753600833699860) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597603) (lf 774702707851493400) (lf 747687705076613156) (lf 1597603)) (node (lf 3288653861) (lf 116561655005256) (lf 3288653861) (lf 3288653861)) (node (lf 14966972619) (lf 9371927884122838220872) (lf 14966972619) (lf 14966972619)) (node (lf 2056439) (lf 1130514570432561222) (lf 2056439) (lf 2056439))) (node (node (lf 385041) (lf 1144008872681259052) (lf 1071964470836527172) (lf 385041)) (node (lf 35737416622125) (lf 94565114003500) (lf 35737416622125) (lf 35737416622125)) (node (lf 2040009) (lf 138001058430984) (lf 2040009) (lf 2040009)) (node (lf 69826438225983) (lf 693629116385280008) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256632915856673923090) (lf 1035947770391609434) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 175926223028272) (lf 1026937269984591924) (lf 175926223028272) (lf 175926223028272)) (node (lf 9371954918371161129118) (lf 1130525562327777302) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277089) (lf 8781541966586139164680) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293663) (lf 1008889886529028120) (lf 53330676293663) (lf 53330676293663)) (node (lf 15503777987) (lf 1008911876090232890) (lf 15503777987) (lf 15503777987)) (node (lf 8121032805) (lf 138001058676774) (lf 8121032805) (lf 8121032805)) (node (lf 3391835) (lf 999880488116797460) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 425995) (lf 828755801064947750) (lf 10000375941)) (node (lf 58827026554915) (lf 119860995244116) (lf 58827026554915) (lf 58827026554915)) (node (lf 1728595) (lf 9150611993433217990732) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 138004682096744) (lf 2007253) (lf 2007253))) (node (node (lf 3288473613) (lf 125351036895243) (lf 3288473613) (lf 3288473613)) (node (lf 12013813906) (lf 954857686116761644) (lf 12013813906) (lf 12013813906)) (node (lf 52232909905995) (lf 1103469879031496716) (lf 52232909905995) (lf 52232909905995)) (node (lf 17249018049) (lf 7010501413119470108680) (lf 17249018049) (lf 17249018049))) (node (node (lf 101715094462601) (lf 1144040758518464614) (lf 101715094462601) (lf 101715094462601)) (node (lf 9445602264933595545760) (lf 112155286782006) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1859683) (lf 1130525562596212762) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 7453232280287582666764) (lf 3391797) (lf 3391797))) (node (node (lf 8265006124671624741008) (lf 139649520484396) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13490495625) (lf 1117004865827602490) (lf 13490495625) (lf 13490495625)) (node (lf 7315742797) (lf 138001058709546) (lf 7315742797) (lf 7315742797)) (node (lf 3424613) (lf 7305658333195195957270) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4899020805) (lf 14227767303) (lf 8191246172719034187814) (lf 4899020805)) (node (lf 59926403915789) (lf 136354475212896) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995625029) (lf 9371972933313251541088) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693419988264583272) (lf 6124985639985762959368) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1812111379) (lf 139647305891898) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261784) (lf 7113982004) (lf 136352328261784) (lf 136352328261784)) (node (lf 6241869909) (lf 1103492968776024076) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 7010528434717234380808) (lf 3383707) (lf 3383707))) (node (node (lf 10404368998033136959498) (lf 126454038577176) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1613893) (lf 1116998268757737526) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 134700912672800) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277119) (lf 7453160227091591118868) (lf 3277119) (lf 3277119))) (node (node (lf 11476983971) (lf 13422362678) (lf 11476983971) (lf 11476983971)) (node (lf 981897982156300426) (lf 8486403099391829803072) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438324271) (lf 1130512369932877872) (lf 69826438324271) (lf 69826438324271)) (node (lf 3482023) (lf 1071939182069088278) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 891813892027105312) (lf 1204357)) (node (lf 125355869642884) (lf 17046683706) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695823) (lf 9150503904843137646664) (lf 1695823) (lf 1695823)) (node (lf 1007715) (lf 1130514569895690302) (lf 1007715) (lf 1007715))) (node (node (lf 1155085) (lf 16644104312) (lf 1071961177267748926) (lf 1155085)) (node (lf 8707709976289488437388) (lf 94565113954348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1630359) (lf 720650715021967368) (lf 1630359) (lf 1630359)) (node (lf 2105589) (lf 7453160220494521352200) (lf 2105589) (lf 2105589))) (node (node (lf 10182981059645284720658) (lf 109958276907019) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 69823216672815) (lf 1008916274136809524) (lf 69823216672815) (lf 69823216672815)) (node (lf 12913288357382577569822) (lf 1130493676490096662) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227927) (lf 7453340364479616499720) (lf 3227927) (lf 3227927))) (node (node (lf 10805829783) (lf 8043681219631762702360) (lf 10805829783) (lf 10805829783)) (node (lf 7822338331541218279556) (lf 123152416636982) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846502) (lf 134701181108260) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260747) (lf 765693307493105684) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1409359877) (lf 900803497686532120) (lf 828759099465662500) (lf 1409359877)) (node (lf 7046832167) (lf 126457259802696) (lf 7046832167) (lf 7046832167)) (node (lf 16040845519) (lf 1026930673317609544) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 1103512763877933126) (lf 2056403) (lf 2056403))) (node (node (lf 1187975) (lf 123154362794036) (lf 1071978764487688286) (lf 1187975)) (node (lf 35737416605713) (lf 7527172396562072010796) (lf 35737416605713) (lf 35737416605713)) (node (lf 16711950549) (lf 1130511267736879112) (lf 16711950549) (lf 16711950549)) (node (lf 14093884496544365527102) (lf 6493974564656153624584) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10671562903) (lf 1144034161448697946) (lf 10671562903) (lf 10671562903)) (node (lf 106115691421881) (lf 119853881704500) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401457348640) (lf 1130491477735243802) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3457321) (lf 1071931485487693832) (lf 3457321) (lf 3457321))) (node (node (lf 10625612834976808763408) (lf 11543167020) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 57729259987013) (lf 1116998268757737530) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030211084331) (lf 1130511269750145062) (lf 61030211084331) (lf 61030211084331)) (node (lf 3244383) (lf 8191048005539336503318) (lf 3244383) (lf 3244383)))) (node (node (node (lf 13221666949) (lf 1138742) (lf 792724800862027814) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 14227947604) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107586627) (lf 1144026463994724428) (lf 6107586627) (lf 6107586627)) (node (lf 8121147447) (lf 5903588682303826657288) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940489) (lf 9329000502) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461588500) (lf 9371954890327439704108) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 104576584825608357357961290) (lf 1103473177566429196) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3187075) (lf 6272640657369000624136) (lf 3187075) (lf 3187075))) (node (node (lf 101715094446217) (lf 1144050654123114616) (lf 101715094446217) (lf 101715094446217)) (node (lf 4765294659) (lf 125351036928054) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 1130493677161185312) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 765688909446594572) (lf 3522869) (lf 3522869))) (node (node (lf 2885984291) (lf 13422362676) (lf 2885984291) (lf 2885984291)) (node (lf 50032947060803) (lf 1026943867054456890) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315497005) (lf 1130512369530224682) (lf 7315497005) (lf 7315497005)) (node (lf 3408231) (lf 7305703369191469744150) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4899151881) (lf 14630469639) (lf 999890383721447462) (lf 4899151881)) (node (lf 97318390292645) (lf 136354743648356) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308438262509879316) (lf 1117018059967381604) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17249018041) (lf 7231790284410349322248) (lf 17249018041) (lf 17249018041))) (node (node (lf 5570256915) (lf 954868683447631936) (lf 5570256915) (lf 5570256915)) (node (lf 34638576115755) (lf 109955995090996) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820749) (lf 134699570495500) (lf 6241820749) (lf 6241820749)) (node (lf 3260681) (lf 8191120055436793167880) (lf 3260681) (lf 3260681))) (node (node (lf 86871821664394) (lf 774702702415675416) (lf 86871821664394) (lf 86871821664394)) (node (lf 55531042054213) (lf 1035937872303685686) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 1130494776941264932) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440961) (lf 6493974571253223391252) (lf 3440961) (lf 3440961))) (node (node (lf 15235113123) (lf 15033172022) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 8043735284817523802176) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584176538181550126) (lf 1130525564072607792) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3375481) (lf 7453232287984164061210) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 7305793446681575456800) (lf 1204359)) (node (lf 3691372583) (lf 119859653066816) (lf 3691372583) (lf 3691372583)) (node (lf 6375989319) (lf 8486457146985404858440) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 1130534361105285182) (lf 811059) (lf 811059))) (node (node (lf 81000834017446539126980612) (lf 17046790270) (lf 111063023288394) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 918828887084285996) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568218308758) (lf 1103472077786349576) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2007261) (lf 6125012661583527231496) (lf 2007261) (lf 2007261))) (node (node (lf 954846693886673028) (lf 1026932871938015243) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200686117023) (lf 1144024264971190324) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101321375) (lf 1130500273559961622) (lf 15101321375) (lf 15101321375)) (node (lf 3162395) (lf 7305793433487435923464) (lf 3162395) (lf 3162395))) (node (node (lf 12819095707) (lf 7822338305145354944536) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167501956) (lf 1144039658134208566) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9076870067985174806694) (lf 1130534359360454692) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277139) (lf 101165002719252) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2483134469) (lf 1026904286984699928) (lf 792723701350400036) (lf 2483134469)) (node (lf 7046733833) (lf 116561923440716) (lf 7046733833) (lf 7046733833)) (node (lf 15101173961) (lf 1144024264971468872) (lf 15101173961) (lf 15101173961)) (node (lf 1728691) (lf 134703731245130) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 126453166161972) (lf 1695883) (lf 1695883)) (node (lf 11879686289) (lf 900814490588217388) (lf 11879686289) (lf 11879686289)) (node (lf 16711950489) (lf 1103503963624030216) (lf 16711950489) (lf 16711950489)) (node (lf 9445881521099734106302) (lf 7305631303900850290696) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 18143619768341) (lf 1035953267681312868) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691323553) (lf 1035953265466703924) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843423) (lf 1130496975293464602) (lf 1843423) (lf 1843423)) (node (lf 3260715) (lf 666609717644263436) (lf 3260715) (lf 3260715))) (node (node (lf 106113677910169) (lf 112161729380396) (lf 106113677910169) (lf 106113677910169)) (node (lf 1477237857281671176) (lf 1008916274136809530) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 61030076604459) (lf 1130514568285077542) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375457) (lf 7010483406417541988374) (lf 3375457) (lf 3375457)))) (node (node (node (lf 188423) (lf 12886007872) (lf 909828290939273254) (lf 188423)) (node (lf 11476942986) (lf 125358956118106) (lf 11476942986) (lf 11476942986)) (node (lf 14698586323) (lf 9150593986731289870426) (lf 14698586323) (lf 14698586323)) (node (lf 17114800375) (lf 7231754255613330292744) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805715081) (lf 119855827861562) (lf 10805715081) (lf 10805715081)) (node (lf 65425170161703) (lf 1035922479409578028) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610245001371) (lf 1130500272888872972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3252619) (lf 7231871349203642138632) (lf 3252619) (lf 3252619))) (node (node (lf 10805780617) (lf 10201022488) (lf 10805780617) (lf 10805780617)) (node (lf 13356277955) (lf 139646432919606) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 1130500274231050272) (lf 15504007331) (lf 15504007331)) (node (lf 3506487) (lf 101164465848332) (lf 3506487) (lf 3506487))) (node (node (lf 3422871587) (lf 15033172020) (lf 3422871587) (lf 3422871587)) (node (lf 58829979607107) (lf 125351439925306) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941677) (lf 134701583761450) (lf 1941677) (lf 1941677)) (node (lf 3441003) (lf 891813891356016662) (lf 3441003) (lf 3441003)))) (node (node (node (lf 900799099506311300) (lf 15033491552) (lf 101166479114282) (lf 900799099506311300)) (node (lf 103915460059277) (lf 139653412798566) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916741) (lf 137999045009434) (lf 14295916741) (lf 14295916741)) (node (lf 1007723) (lf 666607518621007880) (lf 1007723) (lf 1007723))) (node (node (lf 14161191059) (lf 1116998270033264704) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909034) (lf 139646432919604) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305045) (lf 1130493676355878932) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 7231916385199915925512) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 864774695634255896) (lf 1302559) (lf 1302559)) (node (lf 125907571876035) (lf 112157300195382) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099008066820014244) (lf 134702523777060) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3178821) (lf 8191075026037589147668) (lf 3178821) (lf 3178821))) (node (node (lf 55528894275619) (lf 16643981366) (lf 55528894275619) (lf 55528894275619)) (node (lf 100344827939107644646129676) (lf 9371900858127027437632) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139654017630414) (lf 134702926594110) (lf 139654017630414) (lf 139654017630414)) (node (lf 3473785) (lf 7305793443383040573466) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 155659) (lf 3375485) (lf 6494001599448057430048) (lf 155659)) (node (lf 55528894341157) (lf 14227767354) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713566560397) (lf 9371972915721065496640) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941681) (lf 134703731900490) (lf 1941681) (lf 1941681))) (node (node (lf 221195) (lf 15301640203) (lf 8191237171017337569328) (lf 221195)) (node (lf 103915460010125) (lf 94561892728876) (lf 103915460010125) (lf 103915460010125)) (node (lf 1827027) (lf 138002266234954) (lf 1827027) (lf 1827027)) (node (lf 1007725) (lf 6124994647185017716744) (lf 1007725) (lf 1007725))) (node (node (lf 7748434236364146507923) (lf 981894679258415176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886450348) (lf 1026926274868150324) (lf 12886450348) (lf 12886450348)) (node (lf 53332690034767) (lf 1130507970007253012) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260687) (lf 855785093397463048) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 918817891968040984) (lf 2080595991) (lf 2080595991)) (node (lf 125908377215173) (lf 1144030862041055286) (lf 125908377215173) (lf 125908377215173)) (node (lf 65428391780423) (lf 1130511269615927332) (lf 65428391780423) (lf 65428391780423)) (node (lf 3260743) (lf 7231862348601457147924) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597579) (lf 10201653272) (lf 6494001601647080685604) (lf 1597579)) (node (lf 126455045701766) (lf 136352327729216) (lf 126455045701766) (lf 126455045701766)) (node (lf 1827023) (lf 8486484168583169130568) (lf 1827023) (lf 1827023)) (node (lf 2007267) (lf 107759992111172) (lf 2007267) (lf 2007267))) (node (node (lf 918828891648401546) (lf 94565113888779) (lf 8191246189211708604484) (lf 918828891648401546)) (node (lf 7449468967) (lf 918828887084318764) (lf 7449468967) (lf 7449468967)) (node (lf 1843401) (lf 1103478674856214536) (lf 1843401) (lf 1843401)) (node (lf 9445858999802391134396) (lf 7305604282303086018568) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1237015) (lf 1035944471588290644) (lf 1237015) (lf 1237015)) (node (lf 17047216286) (lf 1117004865827602484) (lf 17047216286) (lf 17047216286)) (node (lf 140202699612319) (lf 1103490770423824406) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178785) (lf 7453376393276635529224) (lf 3178785) (lf 3178785))) (node (node (lf 8191210140627843104918) (lf 981868288764755992) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027736546106405347334) (lf 900825483422728250) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8121032807) (lf 101166210785318) (lf 8121032807) (lf 8121032807)) (node (lf 3490133) (lf 8191246162823429537812) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000343173) (lf 11543863340) (lf 891802893152731172) (lf 10000343173)) (node (lf 25841543503907) (lf 13691076684) (lf 25841543503907) (lf 25841543503907)) (node (lf 1646737) (lf 8412724216084984234060) (lf 1646737) (lf 1646737)) (node (lf 958517) (lf 138003608305758) (lf 958517) (lf 958517))) (node (node (lf 1187857) (lf 9328607286) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 9150503889449974857772) (lf 3959857203) (lf 3959857203)) (node (lf 51133398278219) (lf 1130485979237498892) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249067233) (lf 6125057697579801018376) (lf 17249067233) (lf 17249067233))) (node (node (lf 88520954929289) (lf 126453166194790) (lf 88520954929289) (lf 88520954929289)) (node (lf 141300197695665) (lf 139646433312820) (lf 141300197695665) (lf 141300197695665)) (node (lf 2105569) (lf 1130511268944838682) (lf 2105569) (lf 2105569)) (node (lf 3522861) (lf 738667311682322444) (lf 3522861) (lf 3522861))) (node (node (lf 1008894837821472912) (lf 126455380754476) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13490512009) (lf 981896874993221690) (lf 13490512009) (lf 13490512009)) (node (lf 109412288176132714901618730) (lf 1130534359494672422) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3539297) (lf 738672809240461334) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1368199) (lf 13691314252) (lf 8191237165519779430438) (lf 1368199)) (node (lf 24741897609229) (lf 125359358771296) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728659) (lf 1144034160576118874) (lf 1728659) (lf 1728659)) (node (lf 2023655) (lf 5682263782215928414216) (lf 2023655) (lf 2023655))) (node (node (lf 1450129) (lf 9329000506) (lf 1450129) (lf 1450129)) (node (lf 136902151184537) (lf 109955995058228) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956382669815962) (lf 1130511268005314572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3449251) (lf 8781397851398063046664) (lf 3449251) (lf 3449251))) (node (node (lf 50031738740763) (lf 119856968712216) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161600707) (lf 1026926274868150326) (lf 14161600707) (lf 14161600707)) (node (lf 59930430971941) (lf 1130512368859136032) (lf 59930430971941) (lf 59930430971941)) (node (lf 3473723) (lf 6493929535256949604372) (lf 3473723) (lf 3473723))) (node (node (lf 11476967587) (lf 17046683700) (lf 11476967587) (lf 11476967587)) (node (lf 120410416455883) (lf 1144050653250650170) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324327) (lf 1130507971886301232) (lf 69826438324327) (lf 69826438324327)) (node (lf 3211631) (lf 882787997316579350) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 792721502327144480) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 15435874362) (lf 125355869642914) (lf 125355869642914)) (node (lf 14832738445) (lf 8043699260418551283784) (lf 14832738445) (lf 14832738445)) (node (lf 974947) (lf 138004682702958) (lf 974947) (lf 974947))) (node (node (lf 1269899) (lf 15436177510) (lf 909831590682116158) (lf 1269899)) (node (lf 8707655931444491223180) (lf 1008900880973856812) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 2023647) (lf 1103464381204840456) (lf 2023647) (lf 2023647)) (node (lf 2056429) (lf 7010438362724686807048) (lf 2056429) (lf 2056429))) (node (node (lf 46732801122309) (lf 1035937874518523976) (lf 46732801122309) (lf 46732801122309)) (node (lf 69823350956091) (lf 918844280247222324) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451359) (lf 1130534358286712852) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227925) (lf 101164197412872) (lf 3227925) (lf 3227925))) (node (node (lf 6375596055) (lf 9371810764144247308312) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 119853881704502) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941383) (lf 1130514568150859812) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162443) (lf 7305658332095684329492) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7158066364012550996100) (lf 83571943850008) (lf 6494019616045590200356) (lf 7158066364012550996100)) (node (lf 2617548809) (lf 119860189937736) (lf 2617548809) (lf 2617548809)) (node (lf 16040714443) (lf 8486511190180933402696) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 1130525565549002822) (lf 2023651) (lf 2023651))) (node (node (lf 647185) (lf 9328574516) (lf 8781560015069509140550) (lf 647185)) (node (lf 4362477615) (lf 1144008871808286764) (lf 4362477615) (lf 4362477615)) (node (lf 1646745) (lf 1103486371437723656) (lf 1646745) (lf 1646745)) (node (lf 14093884496544902529118) (lf 6051252706886319079432) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256632915856673923078) (lf 119853881704455) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 175926223028256) (lf 1035944469373550644) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843297) (lf 134700241584150) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 8191264170624869285896) (lf 3227943) (lf 3227943))) (node (node (lf 35736342700049) (lf 1116976278525526040) (lf 35736342700049) (lf 35736342700049)) (node (lf 15503843527) (lf 1026926274868150330) (lf 15503843527) (lf 15503843527)) (node (lf 7047258185) (lf 1103486373450989606) (lf 7047258185) (lf 7047258185)) (node (lf 3440987) (lf 1071938082557460500) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074117765) (lf 1138740) (lf 7453250308979743342630) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 123159530176596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 9371972922318135263308) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 5460866824533992112136) (lf 2023543) (lf 2023543))) (node (node (lf 2214731785) (lf 126452897726518) (lf 2214731785) (lf 2214731785)) (node (lf 1387172460461703204) (lf 9371900847131911159852) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909905947) (lf 1130491476795719692) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105569) (lf 7305649318299359805448) (lf 2105569) (lf 2105569))) (node (node (lf 10268893321) (lf 136348502524010) (lf 10268893321) (lf 10268893321)) (node (lf 9445602264933595480224) (lf 116553870164022) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6913040483) (lf 137999044902938) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 747674510937079820) (lf 3424565) (lf 3424565))) (node (node (lf 1008911880453030032) (lf 442420) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1646729) (lf 1035947767908483130) (lf 1646729) (lf 1646729)) (node (lf 7315742765) (lf 1130507971483648042) (lf 7315742765) (lf 7315742765)) (node (lf 3457381) (lf 8191102048734865047574) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1677860873) (lf 14228185172) (lf 891803992664358950) (lf 1677860873)) (node (lf 11068262641749675245580) (lf 139653010145376) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 51132995624981) (lf 1117015860944126048) (lf 51132995624981) (lf 51132995624981)) (node (lf 206716307161204) (lf 6493920521460625080328) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5570207763) (lf 900825487650652224) (lf 5570207763) (lf 5570207763)) (node (lf 16644513944) (lf 136347495350324) (lf 16644513944) (lf 16644513944)) (node (lf 6241869901) (lf 1130514566540247052) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 7231889363602151653384) (lf 3178761) (lf 3178761))) (node (node (lf 10404369013426501148682) (lf 10201415704) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 46734143692867) (lf 1144019866924613686) (lf 46734143692867) (lf 46734143692867)) (node (lf 107598678076773038304280612) (lf 137999447556128) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3350935) (lf 8191029990041315360788) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 13690830902) (lf 12013854883) (lf 12013854883)) (node (lf 981896882577490058) (lf 900825485704495168) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826438291535) (lf 1103492971191943216) (lf 69826438291535) (lf 69826438291535)) (node (lf 3359091) (lf 828750302701420570) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 909828290536620064) (lf 1335429)) (node (lf 1368103) (lf 109964048269376) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 9371864833728054919240) (lf 5302214727) (lf 5302214727)) (node (lf 1007699) (lf 1130525565012131902) (lf 1007699) (lf 1007699))) (node (node (lf 24740152582149) (lf 16643981323) (lf 891820490707484740) (lf 24740152582149)) (node (lf 3288719403) (lf 1116987273641361452) (lf 3288719403) (lf 3288719403)) (node (lf 2023575) (lf 1103469878763061256) (lf 2023575) (lf 2023575)) (node (lf 2105565) (lf 8191029983444245594120) (lf 2105565) (lf 2105565))) (node (node (lf 117108257235091) (lf 1117002668079775816) (lf 117108257235091) (lf 117108257235091)) (node (lf 96111964126363120197550110) (lf 1026930672914726964) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321435) (lf 1130494776001740822) (lf 15101321435) (lf 15101321435)) (node (lf 3277079) (lf 8191210127429340741640) (lf 3277079) (lf 3277079))) (node (node (lf 12819112095) (lf 8265042148516679974936) (lf 12819112095) (lf 12819112095)) (node (lf 8412634141899923931268) (lf 1144037459110920246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071983720075411622) (lf 90168208719908) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3293515) (lf 792714905257377812) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483101701) (lf 954846692946640920) (lf 7231916400593078714404) (lf 2483101701)) (node (lf 7046750217) (lf 13422641224) (lf 7046750217) (lf 7046750217)) (node (lf 1695949) (lf 9150611991234194735176) (lf 1695949) (lf 1695949)) (node (lf 2056371) (lf 1130534361642156102) (lf 2056371) (lf 2056371))) (node (node (lf 1302673) (lf 125351036878859) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681342992) (lf 7822320301741961707564) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101239449) (lf 1103490769484300296) (lf 15101239449) (lf 15101239449)) (node (lf 140204310257855) (lf 828750301493461000) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10671546515) (lf 1026943869403299936) (lf 10671546515) (lf 10671546515)) (node (lf 106115691389105) (lf 1117012562409111604) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556818464) (lf 1103472078994309146) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162411) (lf 6051198665889813790732) (lf 3162411) (lf 3162411))) (node (node (lf 10625756950164884619280) (lf 11543199788) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 40136939708425) (lf 1144019866924613690) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930565173291) (lf 1103490771497566246) (lf 59930565173291) (lf 59930565173291)) (node (lf 3277151) (lf 6125039690877872898070) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221798021) (lf 475143) (lf 855785095410728998) (lf 13221798021)) (node (lf 94569476931722) (lf 136353669906516) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107586579) (lf 8412724220483030745172) (lf 6107586579) (lf 6107586579)) (node (lf 8523800679) (lf 6124949611188743929864) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715085) (lf 136348770959414) (lf 10805715085) (lf 10805715085)) (node (lf 34638307680295) (lf 1026915280154820652) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608357357961242) (lf 1130494775330652172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195139) (lf 6494001586253917896712) (lf 3195139) (lf 3195139))) (node (node (lf 10268876937) (lf 94568200896536) (lf 10268876937) (lf 10268876937)) (node (lf 5033730115) (lf 126450682773558) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 1130494776672829472) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 7231916387398939181068) (lf 3359031) (lf 3359031))) (node (node (lf 3422855203) (lf 13690830900) (lf 3422855203) (lf 3422855203)) (node (lf 58829040083011) (lf 123152416636986) (lf 58829040083011) (lf 58829040083011)) (node (lf 13429720636300764741676) (lf 1103492970789290026) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3457383) (lf 792716004769005590) (lf 3457383) (lf 3457383)))) (node (node (node (lf 79791760533807327459983364) (lf 14630838362) (lf 8781650069469870669862) (lf 79791760533807327459983364)) (node (lf 103915728511147) (lf 139653278580836) (lf 103915728511147) (lf 103915728511147)) (node (lf 12544308434414017740820) (lf 1144039658134257764) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153058410315284664) (lf 7305577260705321746440) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10134659219) (lf 1026926277217255488) (lf 10134659219) (lf 10134659219)) (node (lf 34638576115739) (lf 123151745237044) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305051) (lf 137998105378828) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 765686710423339016) (lf 3326217) (lf 3326217))) (node (node (lf 119857371897994) (lf 918817891967991832) (lf 119857371897994) (lf 119857371897994)) (node (lf 55531042086981) (lf 109958276907062) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260036) (lf 1103475378200330276) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3506497) (lf 828750302298767380) (lf 3506497) (lf 3506497))) (node (node (lf 1351717) (lf 15301640246) (lf 1351717) (lf 1351717)) (node (lf 51132458688525) (lf 8265096213702441074752) (lf 51132458688525) (lf 51132458688525)) (node (lf 17114718439) (lf 134701986414640) (lf 17114718439) (lf 17114718439)) (node (lf 3408249) (lf 855785094605422618) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 882793494874718240) (lf 1335431)) (node (lf 6912663591) (lf 123158187999296) (lf 6912663591) (lf 6912663591)) (node (lf 7449731143) (lf 954873079279550536) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 1103490773510832196) (lf 679987) (lf 679987))) (node (node (lf 112711552868493) (lf 94561892663303) (lf 130854232637544) (lf 112711552868493)) (node (lf 3154468903) (lf 981879282806997036) (lf 3154468903) (lf 3154468903)) (node (lf 1843413) (lf 1130493675550572552) (lf 1843413) (lf 1843413)) (node (lf 2007229) (lf 6272586614173472079880) (lf 2007229) (lf 2007229))) (node (node (lf 116558434312338) (lf 1035940073810214988) (lf 116558434312338) (lf 116558434312338)) (node (lf 12886466718) (lf 954875276826345524) (lf 12886466718) (lf 12886466718)) (node (lf 14967070927) (lf 134702523662358) (lf 14967070927) (lf 14967070927)) (node (lf 3195163) (lf 7453367386077380771848) (lf 3195163) (lf 3195163))) (node (node (lf 14966579355) (lf 8412634115505134338072) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 126450951569462) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 1103475378334548006) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375445) (lf 8191210134026410508308) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483200005) (lf 1035911486239457304) (lf 855785095276511268) (lf 2483200005)) (node (lf 7046832137) (lf 119860458373196) (lf 7046832137) (lf 7046832137)) (node (lf 1679561) (lf 8412670172889455689804) (lf 1679561) (lf 1679561)) (node (lf 9224480056518695862450) (lf 138002266128458) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302663) (lf 9329000500) (lf 1302663) (lf 1302663)) (node (lf 12953460881) (lf 9371846803936382615596) (lf 12953460881) (lf 12953460881)) (node (lf 16711753881) (lf 1130525561388253192) (lf 16711753881) (lf 16711753881)) (node (lf 9445881521099733975230) (lf 7453205256490795139080) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 13745439023113) (lf 1035953267949748324) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115557171377) (lf 125351439925300) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321377) (lf 1103478676064174106) (lf 15101321377) (lf 15101321377)) (node (lf 3309867) (lf 675616916899020812) (lf 3309867) (lf 3309867))) (node (node (lf 123705863954585) (lf 116559775957036) (lf 123705863954585) (lf 123705863954585)) (node (lf 13490512069) (lf 1026930672914726970) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133265261609034) (lf 1130525563401519142) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408225) (lf 8191075027137100775446) (lf 3408225) (lf 3408225)))) (node (node (node (lf 319495) (lf 12885426187) (lf 999900283486847014) (lf 319495)) (node (lf 1417261) (lf 126458467762266) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 1026940568922259546) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 7305541231908302716936) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456905) (lf 119856096297018) (lf 11879456905) (lf 11879456905)) (node (lf 65425170161687) (lf 9371981911925203976236) (lf 65425170161687) (lf 65425170161687)) (node (lf 9224371956933029675210) (lf 134702523580428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 7305658325498614562824) (lf 3260675) (lf 3260675))) (node (node (lf 12416458905) (lf 105563317338136) (lf 12416458905) (lf 12416458905)) (node (lf 13624713411) (lf 900825483422728246) (lf 13624713411) (lf 13624713411)) (node (lf 1035953273856082082) (lf 134702523744288) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522871) (lf 7305793435686459179020) (lf 3522871) (lf 3522871))) (node (node (lf 6644097059) (lf 15301640244) (lf 6644097059) (lf 6644097059)) (node (lf 99739700883462732043010058) (lf 1144039658134208570) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 138000118644778) (lf 15906676941) (lf 15906676941)) (node (lf 3457387) (lf 101165136936982) (lf 3457387) (lf 3457387)))) (node (node (node (lf 900803497552822404) (lf 15033171979) (lf 882798992432857130) (lf 900803497552822404)) (node (lf 103915728511141) (lf 16643981418) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832804037) (lf 137999850315814) (lf 14832804037) (lf 14832804037)) (node (lf 1007707) (lf 8781316786604770230280) (lf 1007707) (lf 1007707))) (node (node (lf 10403111059) (lf 918844284206678088) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909018) (lf 918839882200645684) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305037) (lf 1130494775867523092) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 7305703361494888349704) (lf 3260685) (lf 3260685))) (node (node (lf 2214846491) (lf 83569997692952) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 1117004865827602486) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 138001058660388) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 720657311219318804) (lf 3195205) (lf 3195205))) (node (node (lf 3557138469) (lf 17046683702) (lf 3557138469) (lf 3557138469)) (node (lf 13758980293) (lf 9371927879724791709760) (lf 13758980293) (lf 13758980293)) (node (lf 16040960177) (lf 138001461477438) (lf 16040960177) (lf 16040960177)) (node (lf 3506553) (lf 882790196339834906) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 286739) (lf 3391869) (lf 828753601639006240) (lf 286739)) (node (lf 125905692565667) (lf 14630469690) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832738501) (lf 1144019866924957760) (lf 14832738501) (lf 14832738501)) (node (lf 2105521) (lf 138002266783818) (lf 2105521) (lf 2105521))) (node (node (lf 352267) (lf 15301959780) (lf 882802290967740464) (lf 352267)) (node (lf 130303739076749) (lf 864785690750517292) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728711) (lf 138003608412254) (lf 1728711) (lf 1728711)) (node (lf 893021) (lf 6272568599774962565128) (lf 893021) (lf 893021))) (node (node (lf 1220629) (lf 1008916276754251848) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1035933474257109044) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 1130514567077117972) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293455) (lf 882806691161735176) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 981868287690752024) (lf 4228112411) (lf 4228112411)) (node (lf 125907571875973) (lf 1008926169741606966) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808136231) (lf 1103490771363348516) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 738671709728833556) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 10200743947) (lf 828753601907441700) (lf 1335443)) (node (lf 15436406918) (lf 139650862661696) (lf 15436406918) (lf 15436406918)) (node (lf 1958095) (lf 981894677043822664) (lf 1958095) (lf 1958095)) (node (lf 2007251) (lf 134703328591940) (lf 2007251) (lf 2007251))) (node (node (lf 918828891447050372) (lf 94567328989228) (lf 909834883848290372) (lf 918828891447050372)) (node (lf 7449600047) (lf 981879282807029804) (lf 7449600047) (lf 7449600047)) (node (lf 2040033) (lf 1130500272620437512) (lf 2040033) (lf 2040033)) (node (lf 2089087) (lf 7453178234893030866952) (lf 2089087) (lf 2089087))) (node (node (lf 84022336846697872777953286) (lf 116555346771979) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1581121) (lf 1144026463994478644) (lf 1581121) (lf 1581121)) (node (lf 17114587343) (lf 1130512368188047382) (lf 17114587343) (lf 17114587343)) (node (lf 3211553) (lf 8191246156226359771144) (lf 3211553) (lf 3211553))) (node (node (lf 1318945) (lf 9150566928849641881624) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 918839882200645690) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274569) (lf 134702523793446) (lf 7047274569) (lf 7047274569)) (node (lf 3539285) (lf 891794097059708948) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074084997) (lf 425991) (lf 999889284209819684) (lf 11074084997)) (node (lf 32438747504683) (lf 136353133035596) (lf 32438747504683) (lf 32438747504683)) (node (lf 1843345) (lf 9150593979034708475980) (lf 1843345) (lf 1843345)) (node (lf 2040053) (lf 1130534363252768862) (lf 2040053) (lf 2040053))) (node (node (lf 1140957193) (lf 109960223064118) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 9371864818334892130348) (lf 3959873587) (lf 3959873587)) (node (lf 51133398278171) (lf 1103466580496564236) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249067201) (lf 6493992579054663139336) (lf 17249067201) (lf 17249067201))) (node (node (lf 101715631349911) (lf 1117019160485757030) (lf 101715631349911) (lf 101715631349911)) (node (lf 141300197630113) (lf 105557411708982) (lf 141300197630113) (lf 141300197630113)) (node (lf 1843361) (lf 1130512368456482842) (lf 1843361) (lf 1843361)) (node (lf 3309873) (lf 828753600296828940) (lf 3309873) (lf 3309873))) (node (node (lf 1008911880453079192) (lf 11543593004) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1646789) (lf 1026932871938015290) (lf 1646789) (lf 1646789)) (node (lf 1941613) (lf 1103478677137915946) (lf 1941613) (lf 1941613)) (node (lf 3375461) (lf 6494001593950499291158) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1630343) (lf 13690830859) (lf 882796793409601574) (lf 1630343)) (node (lf 59926403964965) (lf 126458870415456) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698569875) (lf 8486529217773582450784) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 5903624711100845686792) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 136348770959418) (lf 1204243) (lf 1204243)) (node (lf 12886417560) (lf 123151745204276) (lf 12886417560) (lf 12886417560)) (node (lf 1810525) (lf 1103490769752735756) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 6494019600652427411464) (lf 3514795) (lf 3514795))) (node (node (lf 50031738707987) (lf 123155503644696) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235342531) (lf 1035933474257109046) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 1130514567882424352) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522875) (lf 828744804740546580) (lf 3522875) (lf 3522875))) (node (node (lf 12013838499) (lf 475190) (lf 12013838499) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 7822320312737077985344) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076833871) (lf 1103489672657010736) (lf 61030076833871) (lf 61030076833871)) (node (lf 3285391) (lf 891795196571336726) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 855785095008075808) (lf 1106053)) (node (lf 125355399856260) (lf 868410) (lf 125355399856260) (lf 125355399856260)) (node (lf 15906480269) (lf 8486421118188385828936) (lf 15906480269) (lf 15906480269)) (node (lf 974931) (lf 1130511271360757822) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 868363) (lf 999903583229689918) (lf 1400971)) (node (lf 8707709976289488486540) (lf 1026915279751774252) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1826967) (lf 1130485978969063432) (lf 1826967) (lf 1826967)) (node (lf 2056413) (lf 7231799291609604079624) (lf 2056413) (lf 2056413))) (node (node (lf 10182836929063844724740) (lf 1035937874786959432) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 69823350956087) (lf 954873077803057204) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913153249393756454942) (lf 1130488178931875862) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162391) (lf 7231979435594699227144) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 7527172385566955733016) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 1144034160575987766) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143297191) (lf 1103503965503078436) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195211) (lf 8191102047635353419796) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 864774700399067160) (lf 7010528450110397169700) (lf 1089541)) (node (lf 7046750245) (lf 123158724870216) (lf 7046750245) (lf 7046750245)) (node (lf 14966972615) (lf 1008916274808094792) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 134703462809670) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 109960223064116) (lf 999907975907491910) (lf 81605370723245044590002182)) (node (lf 4362477613) (lf 7527136367765052981292) (lf 4362477613) (lf 4362477613)) (node (lf 2039961) (lf 1130507969201946632) (lf 2039961) (lf 2039961)) (node (lf 14093884496544902529086) (lf 6125039683181291503624) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10256632915856606773254) (lf 119856096428122) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1441187619047604256) (lf 1117009263874179124) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690051105) (lf 137998776467478) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260711) (lf 909801898499457032) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293657) (lf 1143997876692402200) (lf 53330676293657) (lf 53330676293657)) (node (lf 8486430125394151096454) (lf 1035933474257109050) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121032777) (lf 1130507971215212582) (lf 8121032777) (lf 8121032777)) (node (lf 3539291) (lf 5903651740395191353366) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221601413) (lf 1105974) (lf 828759099599880230) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 125358553464916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933443) (lf 1035940071595622476) (lf 5704933443) (lf 5704933443)) (node (lf 8523817079) (lf 5534653800828964536328) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473609) (lf 126453166161974) (lf 3288473609) (lf 3288473609)) (node (lf 1387172460461703188) (lf 981879283881033772) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232909840411) (lf 1103472078054785036) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105537) (lf 7453223270889304653832) (lf 2105537) (lf 2105537))) (node (node (lf 12416393367) (lf 136348770959466) (lf 12416393367) (lf 12416393367)) (node (lf 9445602263833815416992) (lf 119852807700534) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7181475939) (lf 1130534358689366042) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 828755799320117260) (lf 3473717) (lf 3473717))) (node (node (lf 1335331) (lf 475188) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 119853881704506) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 1103489672254357546) (lf 7315693645) (lf 7315693645)) (node (lf 3506533) (lf 747680008495218710) (lf 3506533) (lf 3506533)))) (node (node (node (lf 40133852274697) (lf 14227767307) (lf 909818391173873702) (lf 40133852274697)) (node (lf 11068532859376786292772) (lf 126459138850916) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 46734814781461) (lf 1035953265735155812) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307144808) (lf 828743704423596040) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1812127763) (lf 900825487919087680) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261784) (lf 139646432886836) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510321749) (lf 1103503963892465676) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 7305676339897124077576) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 136349643374616) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 954873077803057206) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076771388835266596) (lf 1130534359092019232) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375425) (lf 675621314945531924) (lf 3375425) (lf 3375425))) (node (node (lf 15235080355) (lf 14227767350) (lf 15235080355) (lf 15235080355)) (node (lf 981897982089117834) (lf 9371846814931498893376) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13503516619794991923246) (lf 1130514568956166192) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3391859) (lf 7010483408616565243930) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 999900283084193824) (lf 1597573)) (node (lf 3154436131) (lf 112163071557696) (lf 3154436131) (lf 3154436131)) (node (lf 6375989323) (lf 8043735289215570313288) (lf 6375989323) (lf 6375989323)) (node (lf 1007667) (lf 134702925938750) (lf 1007667) (lf 1007667))) (node (node (lf 9887652990688889487364) (lf 16644137080) (lf 107764488405060) (lf 9887652990688889487364)) (node (lf 3288719399) (lf 1144008871808237612) (lf 3288719399) (lf 3288719399)) (node (lf 14967005383) (lf 720650715424620552) (lf 14967005383) (lf 14967005383)) (node (lf 2105533) (lf 675614717875765256) (lf 2105533) (lf 2105533))) (node (node (lf 117108257235077) (lf 954875280248963148) (lf 117108257235077) (lf 117108257235077)) (node (lf 96114251527134608856825886) (lf 1035937872303685684) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140202833862875) (lf 1130496975025029142) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293463) (lf 855758702970912776) (lf 3293463) (lf 3293463))) (node (node (lf 14966595743) (lf 8412616101106624823320) (lf 14966595743) (lf 14966595743)) (node (lf 8412670170696942895236) (lf 1035953265466703926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108012517094375590) (lf 137999715991588) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342667) (lf 855785094202769428) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 981868290710913048) (lf 7305703376888051138596) (lf 4630585349)) (node (lf 3288637449) (lf 136352864600136) (lf 3288637449) (lf 3288637449)) (node (lf 1695945) (lf 9150620998433449492552) (lf 1695945) (lf 1695945)) (node (lf 1859795) (lf 1103503968053215306) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 125353654517812) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 8043681230626878980140) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711852185) (lf 1130512367248523272) (lf 16711852185) (lf 16711852185)) (node (lf 140203773386943) (lf 7010483398720960593928) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 711652314142883974) (lf 1035951068658057312) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115691389089) (lf 1026943867054456884) (lf 106115691389089) (lf 106115691389089)) (node (lf 193520556802080) (lf 1130493676758532122) (lf 193520556802080) (lf 193520556802080)) (node (lf 3195179) (lf 6124985642184786214924) (lf 3195179) (lf 3195179))) (node (node (lf 10625756967207516225552) (lf 105564659515436) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57729259986953) (lf 954873077803057210) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076801099) (lf 1130512369261789222) (lf 61030076801099) (lf 61030076801099)) (node (lf 3318163) (lf 6493974572352735019030) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 475147) (lf 882806693175001126) (lf 1105927)) (node (lf 11544125578) (lf 139652204838996) (lf 11544125578) (lf 11544125578)) (node (lf 12470404363979179180050) (lf 9150611997831264501844) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 8523800631) (lf 6493884492663606050824) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456909) (lf 139646432886795) (lf 11879456909) (lf 11879456909)) (node (lf 34638307680279) (lf 9150611975841031946284) (lf 34638307680279) (lf 34638307680279)) (node (lf 104576584816600607743361050) (lf 1103475376589717516) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3219847) (lf 828753600028393480) (lf 3219847) (lf 3219847))) (node (node (lf 12416393365) (lf 10200973336) (lf 12416393365) (lf 12416393365)) (node (lf 5570601027) (lf 7114014774) (lf 5570601027) (lf 5570601027)) (node (lf 15369789603) (lf 1130496975696117792) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 792710507210866700) (lf 3408183) (lf 3408183))) (node (node (lf 6644080675) (lf 14227767348) (lf 6644080675) (lf 6644080675)) (node (lf 58829979623499) (lf 1144037459110920250) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941733) (lf 1130514568553513002) (lf 1941733) (lf 1941733)) (node (lf 3359083) (lf 855785094336987158) (lf 3359083) (lf 3359083)))) (node (node (node (lf 684626317392527492) (lf 14630469643) (lf 792726999885283370) (lf 684626317392527492)) (node (lf 97318390292621) (lf 15435907174) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726246480931749908) (lf 1144040757645885542) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056315) (lf 7453151213295266594824) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 1035933476472012864) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 125351036928052) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 1103512759985618956) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 828759097586614280) (lf 3178765) (lf 3178765))) (node (node (lf 119857170497674) (lf 1143997876691959832) (lf 119857170497674) (lf 119857170497674)) (node (lf 97926090784102505085681668) (lf 1144024264971190326) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099008066820260004) (lf 1130496975964553252) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3522881) (lf 7010483405318030360596) (lf 3522881) (lf 3522881))) (node (node (lf 3557072931) (lf 15435874358) (lf 3557072931) (lf 3557072931)) (node (lf 59928551710733) (lf 8486457142587358347328) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911055) (lf 138000521297968) (lf 16040911055) (lf 16040911055)) (node (lf 3424633) (lf 7453340374375221149722) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597575) (lf 83571943604235) (lf 891800694129475616) (lf 1597575)) (node (lf 30239724199971) (lf 125357211287616) (lf 30239724199971) (lf 30239724199971)) (node (lf 7449862223) (lf 9150539933640156676168) (lf 7449862223) (lf 7449862223)) (node (lf 111830139851395718072385586) (lf 1130514570298343492) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 774698310208405636) (lf 918828887084204043) (lf 7305793463174249873470) (lf 774698310208405636)) (node (lf 4228243499) (lf 1026915279751790636) (lf 4228243499) (lf 4228243499)) (node (lf 1745097) (lf 1103473177297993736) (lf 1745097) (lf 1745097)) (node (lf 1941725) (lf 6493947543058389352456) (lf 1941725) (lf 1941725))) (node (node (lf 954846693886673028) (lf 112157300195339) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17047224511) (lf 1008918473160097844) (lf 17047224511) (lf 17047224511)) (node (lf 17114587355) (lf 138001058545686) (lf 17114587355) (lf 17114587355)) (node (lf 3244315) (lf 8191237149027105013768) (lf 3244315) (lf 3244315))) (node (node (lf 12819095703) (lf 9150503878454858579992) (lf 12819095703) (lf 12819095703)) (node (lf 56630151028807) (lf 1144040757645852726) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273498697) (lf 1130496976098770982) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391829) (lf 7305793440084505690132) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630683653) (lf 1116976279532273688) (lf 101166076461092) (lf 4630683653)) (node (lf 1333122667527847944) (lf 123158993305676) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 1843405) (lf 954875278302806092) (lf 1843405) (lf 1843405)) (node (lf 991349) (lf 1103512764146368586) (lf 991349) (lf 991349))) (node (node (lf 1695879) (lf 136348770959412) (lf 1695879) (lf 1695879)) (node (lf 105564995944592) (lf 7822338316140471222316) (lf 105564995944592) (lf 105564995944592)) (node (lf 1117015867118911640) (lf 134699302060040) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 9445881521099197104318) (lf 8191075019440519381000) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 18143619768329) (lf 125351439925259) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115557171361) (lf 1117018059967332404) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101321377) (lf 1130500273828397082) (lf 15101321377) (lf 15101321377)) (node (lf 3375405) (lf 6272631652368769122316) (lf 3375405) (lf 3375405))) (node (node (lf 123708011454623) (lf 119858310889516) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490512069) (lf 1035937872303685690) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133265261609002) (lf 134701315325990) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3440993) (lf 720658410730946582) (lf 3440993) (lf 3440993)))) (node (node (node (lf 581639) (lf 12886040640) (lf 101166210678822) (lf 581639)) (node (lf 26941055131685) (lf 14630600794) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 1035947768177016922) (lf 14295916691) (lf 14295916691)) (node (lf 2040055) (lf 7453115184498247565320) (lf 2040055) (lf 2040055))) (node (node (lf 1187977) (lf 126453166161978) (lf 1187977) (lf 1187977)) (node (lf 11437512784544503578662) (lf 1116987273641803820) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956933029675162) (lf 1103486371706159116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 7453232278088559411208) (lf 3293443) (lf 3293443))) (node (node (lf 12416393353) (lf 109961363914776) (lf 12416393353) (lf 12416393353)) (node (lf 14161584323) (lf 918839882200645686) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 138001058627616) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 882782499758440460) (lf 3359035) (lf 3359035))) (node (node (lf 3422904355) (lf 15435874356) (lf 3422904355) (lf 3422904355)) (node (lf 99740291179273090748661770) (lf 126450951569466) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676909) (lf 1130534359763107882) (lf 15906676909) (lf 15906676909)) (node (lf 3539307) (lf 7453340372176197894166) (lf 3539307) (lf 3539307)))) (node (node (node (lf 900803498022609030) (lf 15033524320) (lf 855785096081817648) (lf 900803498022609030)) (node (lf 97318390243469) (lf 17046683754) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832803989) (lf 138000118751274) (lf 14832803989) (lf 14832803989)) (node (lf 1007675) (lf 5682272789415183171592) (lf 1007675) (lf 1007675))) (node (node (lf 12013723795) (lf 918844284475113544) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957843482) (lf 954868679756480564) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832804045) (lf 1103478675661520916) (lf 14832804045) (lf 14832804045)) (node (lf 3162383) (lf 7453277314084833198088) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 1116976278525100056) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 1144026463994478646) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616135) (lf 1103486373316771876) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162439) (lf 6125057704176870785044) (lf 3162439) (lf 3162439))) (node (node (lf 6778363941) (lf 12885426234) (lf 6778363941) (lf 6778363941)) (node (lf 14832738507) (lf 8412724209487914467392) (lf 14832738507) (lf 14832738507)) (node (lf 2105583) (lf 134703329247300) (lf 2105583) (lf 2105583)) (node (lf 3539321) (lf 6125057710773940551712) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 548883) (lf 3416479) (lf 7305658338692754096160) (lf 548883)) (node (lf 125905692565637) (lf 15033172026) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906480325) (lf 9372062987713613070400) (lf 15906480325) (lf 15906480325)) (node (lf 140753462198448) (lf 138003608961118) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 614411) (lf 15436144742) (lf 891809490222497840) (lf 614411)) (node (lf 6936768500368374268044) (lf 900814488306352172) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728663) (lf 1130480481410842632) (lf 1728663) (lf 1728663)) (node (lf 1711434936395595868) (lf 6493929528659879837704) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 46732801122323) (lf 1008916277022687304) (lf 46732801122323) (lf 46732801122323)) (node (lf 35738356244535) (lf 105560230330420) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701903) (lf 134700107366420) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326223) (lf 891813890416492552) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 1143997876692008984) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 1026940568519524406) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798886) (lf 1130512369127571492) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342663) (lf 6494001592850987663380) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 10201686040) (lf 7305658340891777351716) (lf 1597587)) (node (lf 126455045701766) (lf 112163608428616) (lf 126455045701766) (lf 126455045701766)) (node (lf 13893198023) (lf 9150566955237920948296) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 1103512763743715396) (lf 2007219) (lf 2007219))) (node (node (lf 253969) (lf 1116987274916986924) (lf 999906876395864132) (lf 253969)) (node (lf 1450033) (lf 1026915279751823404) (lf 1450033) (lf 1450033)) (node (lf 1843353) (lf 134702523547656) (lf 1843353) (lf 1843353)) (node (lf 69826975227967) (lf 8191047997842755108872) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10256524826167014998022) (lf 1035947770123173978) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738356162593) (lf 1008922871206674484) (lf 35738356162593) (lf 35738356162593)) (node (lf 17114587295) (lf 1130514567211335702) (lf 17114587295) (lf 17114587295)) (node (lf 3244321) (lf 891787499989942280) (lf 3244321) (lf 3244321))) (node (node (lf 35736342749209) (lf 9371927857734559154200) (lf 35736342749209) (lf 35736342749209)) (node (lf 15503794375) (lf 981890277923356730) (lf 15503794375) (lf 15503794375)) (node (lf 66527500738633) (lf 101166210834470) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359067) (lf 909808495569223700) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221568645) (lf 1105972) (lf 1071946878650482724) (lf 13221568645)) (node (lf 58827831877675) (lf 139651667968076) (lf 58827831877675) (lf 58827831877675)) (node (lf 1008919579920498832) (lf 1026932872340865100) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2007269) (lf 134706147213416) (lf 2007269) (lf 2007269))) (node (node (lf 2214731789) (lf 109960491499574) (lf 2214731789) (lf 2214731789)) (node (lf 3691405347) (lf 8486457131592242069548) (lf 3691405347) (lf 3691405347)) (node (lf 51133398212635) (lf 1130488178260787212) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105593) (lf 828752500516749320) (lf 2105593) (lf 2105593))) (node (node (lf 10805780631) (lf 1117019160754192486) (lf 10805780631) (lf 10805780631)) (node (lf 9445602264933595545776) (lf 109955995090998) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248821409) (lf 1130514567479771162) (lf 17248821409) (lf 17248821409)) (node (lf 3375413) (lf 7305658327697637818380) (lf 3375413) (lf 3375413))) (node (node (lf 1008911880453079184) (lf 136350985551916) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490495625) (lf 112157300195386) (lf 13490495625) (lf 13490495625)) (node (lf 7315742821) (lf 1130500274902138922) (lf 7315742821) (lf 7315742821)) (node (lf 3391845) (lf 828753600967917590) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122313) (lf 13691347020) (lf 7453376409769309945894) (lf 1122313)) (node (lf 26941055082509) (lf 15033253984) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 1026943867457142880) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583272) (lf 6051198663690790535176) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1543675923) (lf 139647037456442) (lf 1543675923) (lf 1543675923)) (node (lf 16644571321) (lf 125351036895284) (lf 16644571321) (lf 16644571321)) (node (lf 6510321755) (lf 1130512367516958732) (lf 6510321755) (lf 6510321755)) (node (lf 3547567) (lf 828755799051681800) (lf 3547567) (lf 3547567))) (node (node (lf 10404224882845061103626) (lf 125354526933016) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15235375299) (lf 105560230330422) (lf 15235375299) (lf 15235375299)) (node (lf 59930162274341) (lf 1130525562998865952) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244351) (lf 7305586274501646270484) (lf 3244351) (lf 3244351))) (node (node (lf 15235063971) (lf 12885426230) (lf 15235063971) (lf 15235063971)) (node (lf 927853687049044106) (lf 8265042170506912530496) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438324303) (lf 1103490772168654896) (lf 69826438324303) (lf 69826438324303)) (node (lf 3309935) (lf 999881587628425238) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 882806692772347936) (lf 1138821)) (node (lf 1026915284114751620) (lf 16643981370) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854107422429315212) (lf 918844282260521032) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 1130512370872401982) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 1138794) (lf 104465953521726) (lf 1663115)) (node (lf 8707709974640019669132) (lf 1035922479140732972) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 2023623) (lf 1130488177992351752) (lf 2023623) (lf 2023623)) (node (lf 2056381) (lf 7305586267904576503816) (lf 2056381) (lf 2056381))) (node (node (lf 10182981044251920580612) (lf 109960223342664) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823216705591) (lf 981894675969933364) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 1130491477466808342) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211543) (lf 7305766411889671651336) (lf 3211543) (lf 3211543))) (node (node (lf 10805829787) (lf 7822320290746845429784) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172896167502018) (lf 1026943867054456886) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846534) (lf 1130525563267301412) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244363) (lf 747678908983590932) (lf 3244363) (lf 3244363)))) (node (node (node (lf 872488965) (lf 900803497418096664) (lf 765702103586127908) (lf 872488965)) (node (lf 3288653833) (lf 125357748158536) (lf 3288653833) (lf 3288653833)) (node (lf 16040714439) (lf 8486529204579442917448) (lf 16040714439) (lf 16040714439)) (node (lf 2056419) (lf 138001997692998) (lf 2056419) (lf 2056419))) (node (node (lf 1187979) (lf 109960491499572) (lf 8781650087062056714310) (lf 1187979)) (node (lf 3288702993) (lf 8412580083304722071596) (lf 3288702993) (lf 3288702993)) (node (lf 15101239497) (lf 1103489669972656136) (lf 15101239497) (lf 15101239497)) (node (lf 14093884496544902398014) (lf 6272613635771236352008) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10268893331) (lf 1144034161180262490) (lf 10268893331) (lf 10268893331)) (node (lf 175926222913568) (lf 1144030862041055284) (lf 175926222913568) (lf 175926222913568)) (node (lf 193520556818524) (lf 1130534358420930582) (lf 193520556818524) (lf 193520556818524)) (node (lf 3309863) (lf 999873891047030792) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293649) (lf 11543150636) (lf 53330676293649) (lf 53330676293649)) (node (lf 1646665) (lf 105560230330426) (lf 1646665) (lf 1646665)) (node (lf 61030211084363) (lf 1103489671985922086) (lf 61030211084363) (lf 61030211084363)) (node (lf 3211615) (lf 7010456384819777716246) (lf 3211615) (lf 3211615)))) (node (node (node (lf 11074183301) (lf 442379) (lf 7305703377987562766374) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 126458065109076) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5704933395) (lf 1117004865827848268) (lf 5704933395) (lf 5704933395)) (node (lf 8121147495) (lf 5682227753418909384712) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288604689) (lf 9060565046) (lf 3288604689) (lf 3288604689)) (node (lf 11363716796102272647188) (lf 8412724198492798189612) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 50033349713947) (lf 1130493675819008012) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248821441) (lf 738665112659066888) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805780629) (lf 139647305891946) (lf 10805780629) (lf 10805780629)) (node (lf 1597507) (lf 123151745237046) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 1103472079396962336) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 7453250294686092181516) (lf 3506485) (lf 3506485))) (node (node (lf 2617548835) (lf 12885426228) (lf 2617548835) (lf 2617548835)) (node (lf 58829174317131) (lf 1144034160575987770) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315693613) (lf 1130511270018580522) (lf 7315693613) (lf 7315693613)) (node (lf 3539301) (lf 7231916392896497319958) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4899086345) (lf 14228217940) (lf 8781559997477323096102) (lf 4899086345)) (node (lf 11068532857727317475340) (lf 15301689444) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544308438262509879364) (lf 9150621013826612281444) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130745) (lf 7010429355525432049672) (lf 16712130745) (lf 16712130745))) (node (node (lf 5570224147) (lf 918839886428602432) (lf 5570224147) (lf 5570224147)) (node (lf 136352328261784) (lf 105557411708980) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510321741) (lf 1130525561656688652) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 7453250292487068925960) (lf 3227913) (lf 3227913))) (node (node (lf 120407194820755) (lf 139648178307096) (lf 120407194820755) (lf 120407194820755)) (node (lf 55530505183301) (lf 1008916274136809526) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304034852) (lf 1103473179177041956) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408193) (lf 6125039689778361270292) (lf 3408193) (lf 3408193))) (node (node (lf 12013887651) (lf 14630469686) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 8412634137495366893632) (lf 1679437) (lf 1679437)) (node (lf 13503584176538449985582) (lf 1103503966308384816) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3252619) (lf 828753601236353050) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 101165808025632) (lf 1138823)) (node (lf 3691307043) (lf 116561118134336) (lf 3691307043) (lf 3691307043)) (node (lf 7449731147) (lf 8412670170690432434248) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 138001460822078) (lf 811091) (lf 811091))) (node (node (lf 9887797105876965343236) (lf 17046683659) (lf 108864000032838) (lf 9887797105876965343236)) (node (lf 4228259887) (lf 94561892745260) (lf 4228259887) (lf 4228259887)) (node (lf 14966907031) (lf 1130491476527284232) (lf 14966907031) (lf 14966907031)) (node (lf 2007277) (lf 5903651732698609958920) (lf 2007277) (lf 2007277))) (node (node (lf 83572884127876) (lf 1026932874287022156) (lf 83572884127876) (lf 83572884127876)) (node (lf 96114251522628260181950494) (lf 1117002666804314164) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17114603743) (lf 1103478675795738646) (lf 17114603743) (lf 17114603743)) (node (lf 3326231) (lf 8781505937789120135176) (lf 3326231) (lf 3326231))) (node (node (lf 10671579287) (lf 9371846792941266337816) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 125351439925302) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720617126) (lf 1103512761596231716) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490125) (lf 891813891221798932) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409392645) (lf 1008889888475185176) (lf 7453277329477995986980) (lf 1409392645)) (node (lf 7046832165) (lf 139651399532616) (lf 7046832165) (lf 7046832165)) (node (lf 1843407) (lf 1117002666804592712) (lf 1843407) (lf 1843407)) (node (lf 1859763) (lf 1130525565817438282) (lf 1859763) (lf 1859763))) (node (node (lf 1302667) (lf 126452897726516) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 8486403088396713525292) (lf 12953460909) (lf 12953460909)) (node (lf 16711950537) (lf 1130514566271811592) (lf 16711950537) (lf 16711950537)) (node (lf 9445881521099734106334) (lf 7231844327605877866504) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1253401) (lf 1117015861950873696) (lf 1253401) (lf 1253401)) (node (lf 141300197744825) (lf 123152416636980) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025212065) (lf 1130494776270176282) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244331) (lf 828743704692031500) (lf 3244331) (lf 3244331))) (node (node (lf 87046201075363972919787536) (lf 109962706092076) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729259970569) (lf 981894675969933370) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076801067) (lf 1103492970520854566) (lf 61030076801067) (lf 61030076801067)) (node (lf 3342687) (lf 828750302432985110) (lf 3342687) (lf 3342687)))) (node (node (node (lf 73735) (lf 1138746) (lf 891813892429758502) (lf 73735)) (node (lf 94569476931722) (lf 123159932829786) (lf 94569476931722) (lf 94569476931722)) (node (lf 1745107) (lf 1035944469642133588) (lf 1745107) (lf 1745107)) (node (lf 7986798647) (lf 828739306377019400) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187981) (lf 105557411708935) (lf 1187981) (lf 1187981)) (node (lf 34638307581975) (lf 9371972904725949218860) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 1130496974353940492) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 7010510420318724866056) (lf 3227907) (lf 3227907))) (node (node (lf 101715631349897) (lf 10200989720) (lf 101715631349897) (lf 101715631349897)) (node (lf 5033746499) (lf 136347495383094) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 1103478676466827296) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 855785093665898508) (lf 3424567) (lf 3424567))) (node (node (lf 2886000675) (lf 14630469684) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 1035953265466703930) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941709) (lf 1130525563669954602) (lf 1941709) (lf 1941709)) (node (lf 3391851) (lf 882806692101259286) (lf 3391851) (lf 3391851)))) (node (node (node (lf 7379382255801213173892) (lf 14630871130) (lf 909828291207708714) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 136354877866086) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308438262509764628) (lf 1144050653250650218) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1040507) (lf 8191020976244990836744) (lf 1040507) (lf 1040507))) (node (node (lf 12013707411) (lf 1035933476740448320) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 136347495383092) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853197) (lf 1130534357749841932) (lf 14832853197) (lf 14832853197)) (node (lf 3195149) (lf 7010555456314998652936) (lf 3195149) (lf 3195149))) (node (node (lf 981871590588432522) (lf 83566776467480) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926681079912863791333380) (lf 1026932871938015286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 1130500274499485732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 7453205263087864905748) (lf 3547567) (lf 3547567))) (node (node (lf 29140078338083) (lf 868406) (lf 29140078338083) (lf 29140078338083)) (node (lf 59928551661581) (lf 954868681233039424) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718415) (lf 1130534360165761072) (lf 17114718415) (lf 17114718415)) (node (lf 3449251) (lf 8191210137324945391642) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 1105931) (lf 909815092638990368) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 126456722931776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695947) (lf 9371900862525073948744) (lf 1695947) (lf 1695947)) (node (lf 2023669) (lf 1103503967650562116) (lf 2023669) (lf 2023669))) (node (node (lf 918813498284261508) (lf 1026915279751708683) (lf 882809987549134910) (lf 918813498284261508)) (node (lf 7449468971) (lf 94565113970732) (lf 7449468971) (lf 7449468971)) (node (lf 2040021) (lf 1130494775062216712) (lf 2040021) (lf 2040021)) (node (lf 1941693) (lf 828747002958528520) (lf 1941693) (lf 1941693))) (node (node (lf 116558232961156) (lf 1008922873824018516) (lf 116558232961156) (lf 116558232961156)) (node (lf 139650863194270) (lf 1026932871938015284) (lf 139650863194270) (lf 139650863194270)) (node (lf 14967070879) (lf 1130507970141470742) (lf 14967070879) (lf 14967070879)) (node (lf 3277083) (lf 882780300735184904) (lf 3277083) (lf 3277083))) (node (node (lf 14966579351) (lf 9371864807339775852568) (lf 14966579351) (lf 14966579351)) (node (lf 12027628456416746422278) (lf 139646433312822) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7047274597) (lf 1103478676869480486) (lf 7047274597) (lf 7047274597)) (node (lf 3424597) (lf 882786897804951572) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630814725) (lf 1143997877296545816) (lf 855774096133701668) (lf 4630814725)) (node (lf 1333122667527831560) (lf 125358016593996) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1679505) (lf 9150539935839179931724) (lf 1679505) (lf 1679505)) (node (lf 958565) (lf 1130534361910591562) (lf 958565) (lf 958565))) (node (node (lf 1695903) (lf 139647305891892) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 8412634126500250615852) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 137997836943368) (lf 1794139) (lf 1794139)) (node (lf 17249067257) (lf 720650714149552136) (lf 17249067257) (lf 17249067257))) (node (node (lf 18143619751945) (lf 1117018061242564708) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115557105825) (lf 1144039658134208564) (lf 106115557105825) (lf 106115557105825)) (node (lf 1843421) (lf 138001058578458) (lf 1843421) (lf 1843421)) (node (lf 3457325) (lf 6493992581253686394892) (lf 3457325) (lf 3457325))) (node (node (lf 123708011454617) (lf 123156845821996) (lf 123708011454617) (lf 123708011454617)) (node (lf 1646791) (lf 109958276907066) (lf 1646791) (lf 1646791)) (node (lf 109412288176133265261412394) (lf 137999850209318) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490145) (lf 6125057705276382412822) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122439) (lf 13422878792) (lf 1071957877524906022) (lf 1122439)) (node (lf 26941055131661) (lf 136354072559706) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794259) (lf 9371981937213971415130) (lf 1794259) (lf 1794259)) (node (lf 17114783975) (lf 8190984947447971807240) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879587985) (lf 7114014727) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 1144008871808679980) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956933029609626) (lf 1130507969470382092) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3318163) (lf 8191102041038283653128) (lf 3318163) (lf 3318163))) (node (node (lf 6789122479188201341064) (lf 112160387203096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15235326147) (lf 981890277923356726) (lf 15235326147) (lf 15235326147)) (node (lf 59930162520101) (lf 1130507970812559392) (lf 59930162520101) (lf 59930162520101)) (node (lf 3391803) (lf 891789699013197836) (lf 3391803) (lf 3391803))) (node (node (lf 6644129827) (lf 868404) (lf 6644129827) (lf 6644129827)) (node (lf 99740291233317385855918090) (lf 1144040757645852730) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906480301) (lf 134702523875376) (lf 15906480301) (lf 15906480301)) (node (lf 3244397) (lf 8191210135125922136086) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1138699) (lf 15301640199) (lf 101166881767472) (lf 1138699)) (node (lf 103915728511117) (lf 139654620758136) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295802005) (lf 138000521404464) (lf 14295802005) (lf 14295802005)) (node (lf 2089211) (lf 5903633718300100444168) (lf 2089211) (lf 2089211))) (node (node (lf 12013756563) (lf 954873081225707592) (lf 12013756563) (lf 12013756563)) (node (lf 11585104749883086422042) (lf 981890277923356724) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1008927827197329612) (lf 134702523645972) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3211535) (lf 8191147077034557440008) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 1143997876691976216) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 1035944469373550646) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 1130507971080994852) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211591) (lf 6493992585651732906004) (lf 3211591) (lf 3211591))) (node (node (lf 3557072901) (lf 13422362682) (lf 3557072901) (lf 3557072901)) (node (lf 15906480331) (lf 9371954901322555981888) (lf 15906480331) (lf 15906480331)) (node (lf 17248936113) (lf 134703463465030) (lf 17248936113) (lf 17248936113)) (node (lf 3187075) (lf 828752502127362080) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p33136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19fc8b791530646088405b80bf02f206840cc8013005207340f083ed22be1b5469e8cd91aee371c6f88ded099a098c4de46d580b246e48ae8acd0daa097412f8cce959b0a6402c8d8b1aca351c71b80cf083a2b348c581391a0945763408cd71aea34e46ea8dd704ce45728afc19d016e45dc8af8d14a2fb018c8a6917ca38b0d3418e51c1a38202b28dfd1bf0159470e3f78710a3831c443f78700a37f1c0c87b81248e8b18bc31484210b1d1b7e05687010db21c4409642b3815a1c1415986df0e8946f68de8d49031634328dec183030e34a28ddc5b91a4d46e604180851a7146de0258208a2b702248ad51b58ffe1c328d4c0410139462e02c918aa34704dc03a517da2fa46360318220a2fb1a3c345808923660a24009918ca2f31f9438f4acd846a097436a8e0522fa32da36ac29f010a1a0420b85b9159a093439a86d50dfe02b40678d31099a359a8afc025230200a434080bf034206741f68d191a2234346938d2904ba16e42668acc9b07360c64d83b31b0d440e347868b22be440c04491a3235245e414491b383d209628d8c57b074946be33f8333063946a68d18d991b8608b472451798cfe45e418e51a3a206468c8af827704fa012c6ee8df7010a0a4c8b980bb02f206840ce8199032639146978d4d1ada456402c80cf015a453c8d48dc2a35b0c9418e51a9845e330403a8137230d466e368870d024d459e02f8074a207440c05b91aca20733dc8af91a7232e35b406380810d1e1a2c8d48ddd051e466c8d680bb034206740cc8e451a5e35348b38137027a04e4881516780b245648b39187015a0a6c1108dc2a35b457c8d3867f2359440e6858cc1009e440a8cdd15f234e19fc8cd91ada2f20c7a8cdccf722be469c8cb8d6d004a46046a691a91bba1a3c345828f03c2370c14d805b0052031c8b380810d0202fc0d0819d07da39146978e3f22b203b4266919aa357200438d51a999ee457c8d391971ada031c8b3808104b61a0433f827104b236640128029007246046a680950dea1b4438c91a9063e02fc0d0819d07da39146978e3f01da13340b451a9a2be45e48d3c68f0d1646961468291233f02348cf51a3a2be1a3c345867f015e02cc18f82b501ae0a348d0c291233f078c12c519d8ffe1df28cdc169015a1c6c8ccc8010dfd465e0c9867f232b0ce418f515fa2be382a8c9c71f0fca1e428c8c7230365461e0768059230d457e33f915f1bee0ccc18f918f81660af28afd1771bba457c12e8d9904be33dc0258089231b454c04e518b81da462605691878e02461636c91838e22049a8c0c199227145fe025809ca2fb054403a470990021c228afd15f22e719fc191515f8d0218c431481a1033a0664722915f22e545ee40987eaa2f30ccc7055177811a09528bac40107d143be04790eea2e738fc8b8d1010931458e0ab804100e91f5e40387d684231a048b1420b8416004c108516f8cfe45b619a831ca2d71a048b4c08b02e5459e0bc868102f605f46a68d2f22cb022c8b1c0fb02ed458629581b4a2bf3534340915d899a26f28adc049013945663408419082a455e71991011c7d455633f80bb0645454e33f915181660c8a8a7c063229b0784110514b80be01ea8a4c47f0239451e345862f0c4201140238576a28b193435690bf0ccd450e00a91418052082289fc04721b944f60688078a2771ab4374c8110dd2200e4018686a2731a0489bc08b02ed430632690c08eb71b042f986b88dcf1b9c3ad46e185f61d743af86e90dc21d1c3f88755059619a411682dca23f447c3ae513583d607b431d466b88e21e8c33586e58dca1fea899c64f0b42199a898c64d2245444e889875ca25f1fcc3a4c8070e911b8e3fa86e30ee20ca2896c1e7005544ae374876ca25319543575127835a0caa892c76d0ea7204c3a951238cee1aba3a5c74b06561b8c3b851219022447e4098746a23b0b34878c68721e21d2a88dc63d0cd5446627b86a2a22f175c351479f8fee1e7a88ac67f0cb21ae23d3c8130f4d444e40987f0a2231b8c3ab82de8ab7156c31d510f8fee1d2a886c2bb0181156e01280270ab5442e29787f50fee1ef2884c6bf0ce5441e32a830d05b9441600880270721094e04681e304a5440e02f80db00e9151e1b08546a203023c213836107d943fe08b8025041943f633f86c506021a8a87dc0b5017e070a87cc78321ef1f9438950f5817202f401550f38d0e1f24878c7f71011079e0f281e70c7543be21483eca1db056c25e50eb80be03840ac83cb00ed43a621880c0a1cf036402f815700e9434e06c805f02b2434a0e5c14f097907160e580b30389439633f8be0a1c7017c06d80788a8f023c21383e48a83151c2a086a2a1c332dc2668cba8a6f06540e081c30d9e14dc35150d1811e0d6c86850df884201941dd83590759437602f80dd078e01e286dc1950a7a43662118528a1af017c21083c10759435602f80dd21a70f1c03b50d187f6107c1f250cf8d0e0ca440288070edd4336275867b07aa172426886870f4e432e40988028b7f19ec2e483d50b7d432631e86690ad6431e3f987c7900e1f1a862c26d0d0e1cfc3f4880aa18719ec27583d509a9430633486ad217f1fc485ec813102142ee31e85ad0cd942e631e86510cd5117622d845d005542de31e866b0c1e0b2a85ac67d058a0c1c17c50b383d2089a333c63d0ccd) (ReplayFast.packedGroup 6 0x319e8e1872698b71f9439c4b91856e08225b3c04f022d2d0e69a8b4181aa09f415e4b3b8112035413e917e966f1fd43b84b318466352a583c2371a952ba64b5810914a126a639d800b0f6a1b72334c66913471a1c3f9880710091cc63f487308d5f27dc3578a0d061e19fc53e494b8c5218c40a38498919f01d43b6c01102e91d763f287028dcb02cc05d8d048cd718f422584e90cd51b6637287a28d5f28343ae867f0eda1abc4a5916d16ce0cd469891530d022e2c33f8b9f119e1b641918d0d034235242828b91094e128c4bd807d2455252e4a5875d8d5e2ba464086af0c4218bc33a868b05860bec3ae88130e8e0b2c0f982010aea2e5a370c64d0cd11abe3b686750cfe0b1435781f30dc20c7464091f9160d1b863708dfb129745cc0cc8d3e8dc319fc4a58323129645548a983350d5e07cc5a18199033a06846988d0d1a921b8417589a3027204f48ae8c8e8dc3195434086750dc1252e3578b430caa1a0433a92331a82252c6f183411abe45ac0cd8e1316761b8617189a90dc22cc428284a7166d2cee17581f3017602cc0cd8e13134631ac09e915d1959252e045868f0d021a24153923106951ea640387a88d5f2d0c32a82c50cea2cec5a0864305f61d743b0876510261fdc3bb87470eae206c16582dd040208ac62d894b18e21abc4d482eb1bf632a48a9914700e9316e33a91290c4218bc34585750d02316c28284a518cd2d065a18b3b168219d491b91292256205291bc681166214142528b369677195433a863d0dc22cec33487f32257201c3af921a96771884317868b0b5215d459d46e18c7a0b143704c6ba46e04ec0228cac96870b1433f8b430c8619d417d875d10261d1c310862f0cfe1a2c895476d8c4218bc33a867f0d160c9418e8c810eda0b1417d875d10261d1c635912b96860b2c0f982010aea31ca635c675058a0bec3b087f70eae44ac88389ad8462385a4d4c67f18ee1a046308505094e31aa4d1c6810cfe26b44d18505094a26a291bc1390276357c8738caca46b1784303476d8cfe0c9418e8c810cea2ba416182fb0eba204c3a3876d05960ca411b8e168feb1fdc3fa52339a82084468f5231831e05ca3cec8070f3948b632182c30599439612c8dca980b0c94602922d21c948be5d78c058cfe48bc183830f180948be33f8b9f06162d9a895d21b065244ac3ae522d861a2d52915c13d191d48a616182caa44f384420b8e18a44b022c12a5223831e45aa108c19704214886045921f8d02487607a8174a4370b1418782faa3d7034c8ad48119026204489851c59a7216e46a3518181b2050c03a407b8cfe01ec19150e1a1c2323a67cc6810cfe436a03dc07b054e064c8e243c3884a030203dccf900f647348b786d923d645dc8dc86810cfe455418e8323064a06848c08d131b3a0f0c6dd805905260acc8fdc419082a47ea8c0c221002607848c0921b197e08d46ca46d98cfe1b628e6c67f22db0664191407b854e33e403d830522da473290dc2370476327c64d920d83c208228e6c5e10cea19fc4d789c91366271c32182c32182193411b86ad22420b2a67cc305239a178467c916d241948660678ccaa41b19d433f89af1392271c1188643218145b633f82e3063933e6906916f23020044021804522da485c4a9822919f204e4688518180be460290bc061033a04d2906c22f241947ae8f58d0d02f6343a90ac05b0e061cb405685eb043d466612680ad23321cd2399c7ff0e65473615391e8999f47346678cd6a427034403a521180be0374907c3c100f944f620d84170822017c67391dd19d60f04020913ca41b08c465f520b8d0237548808dd0a4131a041f48ce707de481e0178096a40b075c2c2821ea40708a41178c9aa39b099c12f8d74a303037403a516d808a458e1148d50a2c3052403a46ef8fde1bba67dc681196e440465a407b8cfe01ec36cc19d06451b4605684cd0dfa36ec36885290e46458203dc6d50db20f0c340867f1a2601ec0be818b1aa6436c6dd46d980fe020c0428d371b3a06648e643c38186033c0668d53193e017c8b1407b8daa344c02c910323fa0a6433f80ad0e021b64388878100f645b46a9407b80b247f48c08137027a04e464f8cfb00be010c03d83c3079236d46d88dbf06a215f41d25181a302480602c8126a3ff16e46dc51fd8d02105c20d91fb9b7244046da46df80b21b7a8b1c0cd0192327c8b18cd2a30303940769180a3f30b2c88f82faa3ef204c3ae51f58afe161471751f381c215140e45181a30234da8f8c0bf0645339e340808f22020fa42008ce6a3df033c0668c96a3db190c165912f0cd147ae0be81831a6147a634586890c0d333e12e8ccea3cf36e42c28e288def200437b517b8d0234dc6a3858522023512865c61d0d0e432c3f546e98dd21aba3e2c56b0c3a45ec3e251e581ae45fa8f1c8010e6947860bd80ad012e477e37e87ff0de946a604491a8a2eb107c8ba51dd882e106c71451db8e0202b28ecc7ef0f01475e02d805d1b6947560e68258a3a737a48e8c585239d45d6044868122e9471634786890cfe47128e7c3570749473689c91cb804a09628e4c681082e106c8e3cded220237a2108c08b042145f68808e2a8dab440c8be86d50d1e1a2433f91c522bf19fc0c98322a2bb01d4021804519f134160218074959b023c20f80c08dab469c8bb80630d02)) (q (ReplayFast.packedGroup 6 0x6546dd812322be36b41e98d370d0218a431882f522e231ac5d351718bca354c8af8dad053a06546dd8d8322e236841a08da8a2e30f4c69b808302f202cc05b8057019a0acc12d825f04ba334c8bf8d7098d713348b88db88bcb17946359187250246bc6d4528198d617948c3927f9b4208ec6df5187a30e08bc93dc2331be9481e027919b82aa045a8c3c1a1235e381c8c3822b1af5461e1e98d3f010604f40658179017e02dc02b923d1b9206c48c3829b0e5202b43f2841508321bec9048e0498d7466c90385e5027a08cc63583d31a9531ae0768c6aa4e70bd4189519ba336481e6d6920719a60f4c69b813d02f202dc02b872d05ea367412c924903c63684932c2351ae1481e1e98d370106179409e80cb02f202dc02b81b10e5a1ca417a87e51b3a1bec93082548e5b03b404192648bcb19fc19285e5063a1cb48cdc2d7240e0f4c6a080ed027a032c0bc805724e601cc8cd86eaa4e702cc05b802d005e00d466f92731c19439605b81cd03ae4392903c1a502460f4c0d183af240e38341d992798912383a903c3d31a8203b4041813d019605e405f80b300ae049c38687ff0dea1c8c0d9852b088e0fbc204920719bd49ce204809e8e5b0c9433f85e5063a36b4183830d0e5949960b39185a30a1c72396c67f14211796192813d01960f4c0bc80570bca34dc041922b0e1a1c4c3ff87e50dea1c0c39680ad24ca35c411c8dbea4cb0f4c69b8083064a032c05982ab1b422cec15e8cd324c3096c598c02f01291cb605f86810c5e18a433f91fd1b06370c6dd85f9034236b493b8c0507ae36e488085948bcb0f4c5988179045e04f40658057010648ac38987e50e061cb42f2822b24c117962f29264a4e315ec2fc5265845608cc938525b9bba48f46cc45e580ae04f40bc922b0e261f9439c872d0e06020c06580bf016619fc0eb829b015a087c2bd82bd0bf2096c126824b24b6179417a81a11c3149860bc80bf0cfe494c0eb829b015a087c8e4857b248717e46fb4b4387a608bc1158b431a79487e14e82931bc547ee05f867f0826105c7158e45198716342fc43d39986066c1e98dbb24c6363c11c8e429c5f16e471b4cc387a602dc3408cc31c5e47e46ce4e2f87a6360c0cc8dad24860584357817900ae021414e80ad0e021fbc3c08e2f1b7216e46e18dbf047618046d051b180ae00d41db80729c5f0f4c6c180bf016e015c340910107da36d41a7835b073e0ecc6d84d838d0247ea661c0bf016e1a0433f8cc3082a107420c91590bf216349308e289987330c6c187830fca1c4c90f8e2f247e46c49325267854a37728d8ce2f1b061e043f7870102c21abc0c7817900ae019c042829d015a032c8f78d5924ce16e493d4e2f9b061e043f78701031e06640bc805724c649cc6bf8d51010a0a7406580ac9b0702ec71791b1229a02fc05b805700ce1a046c5910107da361c1a7835b1b060e7a939d23f24c635d28d8ce2f24cd089e8d88226a4cf02fc05d80b70d02088401483ed047238ea717d23f02c21abc71785b924c635d4932c2391bb5498e05d914c9c5f02ec02b8221044a07842bd91cf1c5e366411c8e489c5f16346c382391c5d365611a823b1b29497e1d983a0998708446618d19047634b2661c211033634a492f81991a3e0f4c689923f1a2a0a740c78d0f019605e402b8085015a1c143da87e70176330c68881e1044615ec93386a90be1330e1088cc2a4c30fb40138174998708e469643d382c21abc0c7819b033208440bc80b700ae1a049328d0f1a3e34a406582a124be49cc9309263015a330c37e86ff005e1ffc40086f50da608ac688923d1a2a075c1e95273842249941178d18a4cb063c033927924ca032c8f78d58a4cb49e493281610d5e063c0cd8179017e015c117822b1ab2494c92d87e524e549f620e9158a4f718046b65279831e08ac119926b24ca0584357819b02f202fc02b927124b61f940c792731ad549de340867f171a0c2c5a652759aca44046b152738e2605e402b813d025549c66ca923d1bb549be3f28768a4db355491e8d50a4d7032c6b552658332499416b92698466385a932c19904224994117925ca4cf180469752658422498c661802f033634a492f81991a3e0a840c78d0f019605e402b9261015a1bfc40086d30dfa1ffc37a81610d5e02dc340821707a705d410880bf016e1a0401380e507da002c69383d3012d498e108822b16763442930c085010234549248cc2a4bf1a0420a84191a4e440469251f9a3f2096290fc199031e357c09e817900ae487c68180e7024d487e05b921ea4bb378c16b8d18a4b70a6c0eb80850cfe1c0c39680ad043e15ec2f285f922b2391292cd1c30e39495e6028baea4ab1c14125873b8f6a1cea929cd77233e371a928d2511a9948f60f1923ca4a30bd46ee524f87da37b2926c1e30519492e07992168f0f1dac3c35249811209d412a51dfa3be02b2923c04b04ee078c10452458dfe02b2921c0cb2446354a920cdc705ea378a91fc08d236548f6046827104ad48ee15b828ca4730bd40b3523780ae031404a807324631bbc37c522b81da04928fcc02502e94576042824a8ebb1d7405646e18c7a1b823a2c5f50e8905ce0458681057a02cc0b95147855a0cba3b6c08b0d021db2895c30b06513416347868b04b20a3a640c8150ebf201c3af4c6b80ae032c0be81b1024a) (ReplayFast.packedGroup 6 0x38ac72291011c5d4a2e1e98001247e46e40bc8057015a1c0c3f28769251e077c05984cd22ae1aa49458314a5471a04300927d1c5647ec92f51578d02455a950c6811c1e384c88084cd1c214a7e90584cd1bad4a762dc8e10a53703b468a52999b960a7c70c5297a522494a8d6c13d235a06c268ed2911a394a563548510a5270fbc1f4529180ae04f4093528f97f600041cd80bb0c5e18a4946c58f04494a2e19282bca513000491f83d324571abc8e28d4c87c316e41f0472d87a6000491f8d3902f2015c0cf8d15027a48ac396830703614a1e340867f0d5213345305267853a499a921c39b18ff18a4318849897f718040ef424fa35e381a0efc00107a605e405f80570cfe2fec69e81df1bc6064c0ce81a10daa356468c8df10bf2330c09e80ed0af637d46f483b50832049c87c83a283bf000491f8bfb1b8e0f4c69e80bf016e1a0417a81df239237dc6618df51bd20ed42098ded07d210ec4ff41df800248fc5fd8dc7053a0f4c69e82f518fe46e40bc80bf00ae1a0433a867f015a1bfc400871b0e6a1e349218de9220237b49278cc31bee16e45f08bcd04a2093c1ee86a7098e133c0ef81dd0ba2432a661c67f1985493e14e82f5000e00240b683d904a1490e1e98001247e46e45fd8dc7053a05e402b80ad0e021fbc3c080bf016e1a046fa83b524860e841a78357249d490e05f867f0af615f49215285827a1cb293fc0290441498e1cd86290c6206440ca84988bcb105c34085e5083a498a93bc0ed02cd49c612e8aaa85ab0b6c16a90caa4c7106c0ca8ce2a4bf440471b51dda3ba38cc2098e3ea4a7384c0cf8d1ea42b1bf4056517da47e08ec6ed5159847638ea6cac23b1c2d2a8619382f51541363e90f82971b952fee00092631b2900065fd927f0c020002635c0cd0c0235625fdc001045e08cc3008df496631a0420a84191c2206ee8808e0e800306ec0ce800100d301a415182a51b5901a66e182a11c31000690a81bb0322067463580b700d2370c6b68e191c8a00046ee825903c608ac6cc400187a63534041817900ae456405686ff10021c6c05f80b70d020bd40b3816b0002133471f83e907de47848ba8cf680d348540dd819d18d60f4c34080691b76384c6a48b311bae0bd45fd84170836338e8be8e3697f72cc46eb81d707a635240418179017e02dc02b8681015a1bfc38088010fde1cd43c082510b7238dc88083ed1c560d3c1ad858524be3882598c0b704b2078c1158d8e80d348540dd8191033a05e402b868f0d0219fc344841d16620d2c0349271010602b438087ef0f02338c9298d531b5a36e46d086a917f5494e117822b24a52fee19384cd17f549d62668deca4e30f4c938406996620f4c03492719a6e08bc69e4b31883a48541e98179017e02dc02b868116621abc69b9271237234e48e280ad0b7244041f6870122f635141a7835b0fde350c3c0925ea4e30f4c904d23d045634d2598c41d242a05e402b8083015a1c043f7878100d2338c38187e50f661bf43ff86f50376067405b92710d5248242668dd504aa492412d8b3119d549c604180b71b960954924825b1662337a904c1790a2136c635484cd0a2135ae340867f1b96375435484cd18bd338e05f80b700ae1a041e683ed00520d3c1ad82591b9e3674938920a80d3107490a817900ae020c05687030fca1da438087ef0f021bfc400878d0e361bf43ff86f5037606440ce80bf016e1a046b5910107d20fb41f7834f06b645d493a8ce300d24822671c0831b62334c01a809680d3020c02b8585074201a41d991e119c549d602b8d531ac63584938c58524bd35ae041841d02f249c470884cd0b7235aa938c6810cea19fc35482f5179e0c5c5f084cd099613042db85b11b72320c936c2d905a6432a6bdc6811af6357a935c5b9179948560dd8191033a31ac1e98681019603340628d311abe359c6b68d59199649248ba8d551af735945a1c2f50b7213345e641bb83762d0a6b5c3e1000e05a2635c1bb033e2d0e68982331a5917963408417083649d20ddc5e518d62d0c0dd8d6a8ecf096c12a41bb87a608cc6a58233045608bc16b82a102f202fc02b867f010606ec6ac926b24da075c17a8b5906261d9c3b487ef0fca1cac90a821f24e235b20ddc22b045e0b5c150819524ee06ec17a92531af60d044f34d7b9b9248f46bd41bb8d0206ec5a652838b72372a940c2b722ed457e0ca81a11abd2d0e5a18d6b98d617941198e1722be35aa3f6c8070fda18728c3c72f0f6a1c540964b4398d617945a1918724ef08cc7215187832a08cc6b54b43980a0b5c93b82a1060a0c9409183d30a02068c8c38b43061614142a28b4e968719fc46a850102460f4c0bc80570d1a1a04314868b0c6212648808d47082a0f545be9281015a1b7c38080050fde1cac10f8b430af6437c20752818d0244041e980cd018a34f46639249238a18046a65187860a048c1e98501034649dc33f81bb22e30c2c4fd41bb81da020c0bc867f16b2142428286df169e06ec251897700da2d1a635c5e502460f4c34086290c6234dc6a9915f032a36b46dd917118d645fe340867f24ee0c1c1868bcea2e317946a981951b76360c8af8dad07a634dc0418179017e02dc02b868122e2367412c82550052096c1f68db9099a2d7c15b8da1019a0a5c1594b5f8d0219fc5af8bfb061e2e9a8b8c5e51aa6))) (q (q (ReplayFast.packedGroup 6 0x460e00091729aa3370c1178df69907107c1f649a9805e026218bc4cd1b7219fc35482f517c216dc2d88c830982132c0c386750e061f943b4926d062d23a66bd84cd1c7e000433f9183236e26a4473cdd50cfe0bd435488e911ce03040718d50a36f35ec2668e3f2306375414f927d030e020c02b91b7015a032c0668d651bda465c70882f50d522f7e2108e290cfe1d1471d857d17bd46de6bd84cd23063754000867f13521c143da87e71c7e0a7c93e86a9084238a471f85f10afa38ea8c2ce3f0c5e18a433f9184a30713348c151858b32479c5ef5183811a46cc12c8db903c608ac6c543d1811e10ac34083d09af735ec3008df10476390a8acc3331c0d388606680c519b1358e3408d629af713340008681084a35846b1c08f07a30fb400e83d09ac318048ac8dec83bf023412c801b03bd35466f68dd5060a1a3c344868b01c2035c6b2834b1a3b33ac1468aa184be2a821e8c681011e0f441f441df8d1e1a2c046825504b203040f181de9853001c1cf4bfb803a03024d4c3231c210f4e12e807a87a310fc06041df81ae0a42093c08d04b200a4340842b07d901b6212862f0c5219fc04691b3006716542fc400187a6077c06680c5000234f466391750c024a22000c1df018a033400080bf0d0200cc0c981951352339c1e88c6b185201b47098e371c8a0bd4935406d98520f440ef80c5017e26a4673803303261a0433f8d1d179a2f3c03686a9253901b668e817907a6000491f91b907a200cc0c88193185202fc0ef80cd135231ac5fd871d0fde1c4469780ed1c66015c3408127077e01b45db4d1d8066064c05f800103be03344d48c6b18520bd470c80c519ce38442dc8cdf1c1e0f440598681077e15146128447081238341db8e16985302fc00081df019a26a4635923f1bba00cc0c98dcb032a375c35481911a2a03b46e883d1015605e402b86810cfe14441df87b118521fbc036918298d7330c3008de887a326a40198195017e00040ef80cd018a0f448ab81932542339c6358e370d5233ac714923f253e0bd4059867f077e15145e08447081238741db8e3a98d726a401981950002077c06680c507a2455c91f929f03264a8417a84cd0b7238ac0ef8195018a33bc05f80b3077e15145df8447081238841db8e429353498c019472da2ea33ba2f2cdd719ae13348ba8dd487a3180466c8df122ea49d2019c1df019a032c6ac8033235e3572019c1df0196031466591751aca000491f8d550bca35b42dc86811abe00cc17a8353179a35841e88409178d00ce0ef80cb018a332c8ba8d65000248fc6aa85e51ada16e40668d5901520f4c8dc8d5f1af60bd46b3819f1a1e03b40198d5103c209f48db403380ae00cc0e889a904a117960ef80cb18d5077e00083d3017e1a0494781df1a8a4404661928883bf4a3c0ef83d3000248fc8dc8179017e015c2f2872d0322064c0ca9267254602b437f88010e3605a4927929a97f734bc70c80ed05ea05b2396c5e5251e0f4c000923f237205e405f80570d0219fc5fd81a1033e499c68e8d6322021cb4927871b10021bfc0569239244e0bd45e78bcd230a179c6b6524f82d205ac07682f51a3d1cb605f8001251e068493383d3247e46e40bc805725161cb40564e019a3e349c92783e09a3b02fc0008bfb1986358a5fdc001247e34745fd80bf251e499c881829f03be46bc6e44d1d97f600040ef928f254617941e9923f237205e402b80ad24ee46bc0ce910307a6000491f91b902f2015c05686ff10021e342f2868124fe38048808d1d000e03b41f08d269a3b35741e98001247e46e40bc8057015a1c043f787111a3938069478e00a4ff000491f8dc8a4ef1bfc400878d0e3646e40bc80bf01661a040b58169000e143c17a8e0f1c3244041f08e108a1f1c0c3f287b30dfe20043c68dcb1ba2482c6eb8ddd07b61aa41f7850f0a560efc223518b8d5238ba383c7070159179694781df07a6000491f91b902f202fc05d80b700ae1a042f28191032606549509267253e4a8c17a80ad0dfe200438d918b220249dc8ddcd29099a349a8abce45099a455a8c5c6811c561334714927f07d91796947800102f202fc340918b0342067c93391bb252e358c8808cc3244e0bd491c91850bc948e669784171a4d461602b92849ac7067c0d0928f07a6000491f91b902f2015c6b18d25247203b409e9184a52f48fc6e88cc32515499e933829d053e383c6618e18a4cf48fc6e58dd11986499a8ddd18b033e068494783d3000248fc8dc8179017e015c34080ad0dfe200438d873524724404661872d252e059c00280ed04a246ec6975297a3161cb438087ef0e220684280817902ca0bd494b8d5e8e5b1c043f787110dfa1ffc39181a1000248fc6e5872d1aa948e66928dd11c1e03b491c45e58bca35b294cc7ef0dad4a2e90584171bb946b69339298a3174a3c0ef83d3000248fc8dc817900ae19fc94f92a32516068c9529103053e02b437e87ff0e46462c69491ad1acd462e000923f251e4a7c1e9928b03464a94881829f03be4a8c8dc81790d02133495391011aca462c69352a7a51e0f4c000923f237205e46b18d25231704f48c552a583be00041e981a3235e4a3c05f8cc31c014a2e00081df251e4a8c91f929f07a646e40bc80570d02067495082f5053a02b437f88010e361cd45fd8167000a092c128825b2516) (ReplayFast.packedGroup 6 0x1ecc6358de91bc637dc0c2824f09124a546f84c6b8376378c0c2808300ae24c46fb82a5015a1bfc400878d049e0004340867f18d648fc6e3892d24721cb2635d25b1ab924c60dd8de3030a1094935923f18d6371c49883b51be949ae0dd84251bc6061412780830002015c8ac80ad0dfe200438d81df248205aa8a4c0512291498617a82d71699471e34091c6a32f00040ef4d5d873618a431785990d0219fc6f18da11bee37c4614c6a90b0a317a498c08300ae06ec90f80ad0e021fbc3c086ff10021c6c120824f248230a2496cde325a237da0ddc24f00021a0433f82a70376018c91f8d5d0822465c63592611c32038c06089310bce24b2930d27d049e4a6c715519787362fec30091dc9abb00046ae81852566465c67c892e9abb000433f83231aba06ec91f8063054e093c00092d718d64a0c935926125b14a0e70c80e317f64a0a930c68124c14b66340867f1bba372c35480e325794b5e2118425252e4adc96a92d11c554b562108e0ea5a31a0433f82f50d522f3a95bc425084238ca94bc4211ba13576000867f064635728eac0ad25921bfa6aec1bb247e093c041800100ae18048d680ad0dfe20043c692b723aa020c02b81bb247e4a5c30091ad015a018c12780010d023574930c2f511b6498294bc1bb247e020c02b9297084a46b405692d10846384a968c6ff10021e3421281bb247e108c3965297837648fc12780830002015c21291ad015a1bfc400878d252e4ade6e58e1917f646dc70852978106015c05686ff10021c6c12792cd1ab949ae91f8063049e00043408e2b252e2fec94582f5179a236c2dc92771c5138ae3408e2b1bae391488082f524d638da8eac6ff10021e340dd923f24b61cb612780831c8a375c3968e37236f0d5c1f04d5d8e061f943d9824f252a46da497c185030e384a0ddc0010cfe0c8c0dd4929800219fc18f8333232e35720ddc24f00021a0449780e323aa10443009227125206ea8eac92f01c6093c041800100ae475470992b5084605ec3008069125202b47078701092e1fbc68f8711256d475649780e3049e0004340818723aa180470c89291c1e019488092839c22030492fc681011a4a0c49649299c3236b4340862f0c520e6c2c28599124e24a406051d5925e36b40418057083e10842128e111c1e01a470c83570b0a02b438087ef0f020e841da8e16925f093c000892f25361044340860124fa391420d841724be4b0a497d25b125d462e15b8254925f093c00086810cfe4754300918b1b76370c35480e3125e4af649880c0a3170614041805723aa180403480ad0e061f943d9824f0d0219fc95e910125a24b5417a8bcd23162f3a96ac06500024b3c0c2824f25294af612780010d0218bc314867f0b324b0c95e8585124e2f2c62f82f525a71aa4967d2c11bad4af637f88010e3606141278083259d4756212806923aa10846c351d5830a020c02b80ad0e061f943d9824f0c5e18a41cd8599257a06140418057015a1c043f7872b0172093c340867f25a216145e58c5f05ea0c3c3548dd723aa087a968c1850106015c05686ff10021c6c12792cfa36e4b3617a816aa5971dfc964c8010f194b1e04680c0a58b023c1f44c29985205b2961c6810cfe38ac71986a9179e24bc17a8dd12583023412a92bf8572030295ecdbb252a370a6c3c24f0d0219fc7158db51c661aa45e782f51ba248f41158d86a57736749248cd2a573337c9248dcaa56f03b4948470d8e1a1ffc8c852b58d0219fc86d8d5ea56719fc0bd83231abd4ac634092af811e0fb28aad15501814ab616b92ab8b722d52954c06301814a9e340867f21b63562952c6810cfe436c6aa924919954a8e6ee924919ed00ce31786290cfe00ca931c71b0e6a498a94ec327175d4a6e340867f000210444745297891238ca949ce33092e34ba36fc18501061b7a931c2f5053a061404185b924c54a3e00083cd2416106c1e88ddca51310a4944528b89123742944c0010d024a1633f88e8a4ff12246da5265811a09640f19264a4ef10b4930c0e30181093e127925b80021a0433f9239884623a28dbcddd011a46cc6e1822b24b501b6470806d1ba123861cd841311c1456614b82a11b4135ee340867f000210c4474c5390a5123860368dd48dbf03b416b86de849f35ec47488e124721cb4709824f22b24982396c72d010606148db472d818a1cb28dbce45053e1a048808e2b0836023c02b80ad0dfa1ffc37a91b71be245d420f910319dd48e647488e11bae023c8d98dbb236e4982470cd7b11d23914000862f0c5238dc91c80c3019603340628d671be233bc8cb80891c2649246eb85b905ea238406084211c56163c72192758afa2f72936cdbb1c8a18bc3148e2b0b32499e2c28bdca47323a471b92392306384a127cdbb049e1b528acc0010cfe456418f52399af623a472284170106015c0c282a5015a1bfc400871b0e6a48e491f8dd70b720bd4931c251000a059a91ccd7b11d2391420b8083030a015c15280ad0dfe200439a8dbb2472375c2dc82f503ae094291cc8e91b7635ec72284170106061402b82a5015a48e4930c22f1be1493e2da90caa473023437e87ff0dea23a4041924904aa4984677510384be440a8dbc00117f5440e94989a89ac736d42be8dbe97f7023c3408bfa91d323a4000841f1ac52fee20f80e317f60fb270cd1031c31)) (q (ReplayFast.packedGroup 6 0x4b2000c00122d605dc0028d3d0476352a0ddd21f1b1e371a0bbc0050d5e0004340860105a6350470c808b02ee009c0dd85b9190638420ddc1bb05a7180400082d3247e45ac49442d391d20014000868105a60b64047910107da3514013817685b30b4c30088e9000245ac00280011a8a249c03292c085a7180403488e9000a000402b868111b60f3404783e907da0fbc0148027069e0d6c89c8d431a9a34dc8bd80350766106c1d2877d0efe1e143ff88010f6a1de4369872f06ee0dd412c80050d5e171c2a68c7900ae19d48dc8d3903ae4814005823304560b64169844f0f89249e002922a91d30014357800111d248fc4968927256d24b605e8601247e24a434080b9000205dc01282230c5e18a41cd858e9253001435780011a9a2fec8e24927a52e16e45fd84211c5123a60008bfb11b71804000916b000a1abc6a68d372412471236ac5b91a290f466ee85851b390f3e1508d9c849f467437541bb800a00043408d411b96022c8e5817680df06240c68d2904223522035cdd5247a362a002c001000a030c066806b00de388404481bb0daa49ec6d041bb884a4552037c06b000a032c494406b800a0334065824f07a201ac03792a7125a37c2037c083049e0014055806b07a206ec70c8001079e018c94192d517f638448db878f0fde1e041ab805700de0e7a0ddc001049e00141e78bfb00d6030c34082f5179a236c954842303764b4471741bb8002093c00283d101860f3c34088db2552032c6b68421084606ec00243cf879e49a46d643df9b5a3864340862f0c521664707858518b90f3e0358241049e00141e880cb0d0219fc17a8bcd079e0e6c88083df25a216e471590db1ac90f7e1e88dc307a208cc72443cf8d02093c03582f507a218bc314859917960f44340824f179a19fc5e785e31b86086c5a6406b800a03340358e211b8e02248d983cf1b4101ae000824f000a03141e880cb0d0219fc95192a525720f7c031923f1aaa375c96c86a90842252c03589a687bf001406292bb01964a941e892a30002093c06186810cfe0f7c46c92c300ca4b3c35492bc91b31a0431786290cfe0e6c2c28599124e4b4c62f43df849e0f44340862f0c5219fc21085991b0e161462f83df0d520ed472143df8d0210d461143d1800a0334061824f00021a04212860107be38846f1808905ea236406043cf800a033493d41dfa3561dfa0ddc24f0d0201ac4a58984800b460c00281bb049e1a3c340867f0d12077c1e7927d0e5a0f4417a8bcd179e179c72290db069635b4470c327174d0f4600283cf24fa4a6c70943cf83be0014208800111c2018c66183d1079e383c2098e10879f104400083d1049e1a0417a8d61179a236c1e780c1087e2f0a470c00511d2238459892791c2523860dd824f0d1e1a0433f868919ce342c470822f1b75342e00288e1045e360a474c8e103be001420880010d0219fc20c8d0b11d2384a685c0050832104c0dd824f05ea4a6c120868f0d021a2c71b9175051a33bc679c25f154923860dd8de3000a093c34786810cfe1a2447091c7082a37c4673d0db19c70d2c5afd17f16bd238600281bb082610646f692891be1077e00281bb03be49f439688e10836105c94d893098d70c9c5af49318d02338a470cddd011a46cc1178dc28e5b47246fb41df800a06ec00081df0e5a482c20a8d7b1bad1cb694788e083bf10440ef43df83be371a002d183126206ec127808300ae1a046ae8c6b247e363c05686ff10021c6c39a878d19e61cb46a880051c32383c8808e1124be16e41f083df00120fbc126825b04be337c06b80a2800b4b5c6c78d5d01061a0417a8bcd11b605b400280e901da092c12d825f04ba339c6858e0125a216e471584971c5135463968cf31aba020c02b8931037631ac91f8d8f015a1bfc400878d0dfa1ffc37a824f0d02354470c91b71c22023c8ba841f2206337a6a8c72d19e635740418057126206ec635923f1b1e02b438087ef0f021bfc40087350e36093c340867f05ea2f345e788db02da001c00280e90496096c12f825d1a16178c1d24d0b9a1633dc6cc804f24b51cb66798d5d0106015c49881bb18d648fc6c780ad0e061f943d98dcb0e5a3774127928b252a38aa396cc6b247e372c6798ddd1aba020c02b89310376363c05687030fca1ecc37f88010f1a093c34786810cfe1a248bf8b5f0696436c94a872c99e735740418057126206ec635923f1b1e02b437f88010e6a1c6c8be8d9500c6093c04180010d020bd446d816d000a092c12f84250182035c11d8cf298d73574498808300ae31ac03480ad0dfe200438d87351aa237a48cb824f04824b5c0348d5d01061a0417a8bcd02da0014125825f19ce08bc8ff8dc29bd335440dd80011bd24b546fa4de99aa23574041805718d601a405687030fca1ecc1278de91b8649fc8f24d5198d624c41cd92391aa20bd48cb4d518c5218bc2cc81bb049e1a0433f8bcd179e2f2c2f18d50a4b7035c04e5239926237a49328d9ca3cb4a546dd4de9845e24c2635cd5d126206ec6f4921f18d6465e1178dac98d7020c02b80ad0dfe200439a871b1262093c34082f511b605b4002824b04b6097c12e822f18d537d60ef8dca9bd3109449881bb232e08bc6ce4d5d830a05ec95a892e98d7334c8f28d709263460c0dd808300ae378c0c289311bee0a9405687030fca) (q (ReplayFast.packedGroup 6 0x367468a82d70f890fb63008033073601bc05b819f07da0f0446d801304b2166246dc0b3017601e22ccc6810b320bd45029157118716e450648c18d022d545a685b922ad16666ee92871bad0fb60008cc1250e32ea035c22d00d50f463408b55169a0f545a44033810601bc05f91d7006647741e88e111b5a386470790e506ae16141f68d1f01da16642dc8dcb257248f46bf8039134d16663148dad017e00cc70c8e0f0b0a18bc2cc8a7487db36b405f80331c32383c2c286290c5e1664340812324a6133452d43d18c5201bc05f80330c5e166405b867f07a236e471f91e7125a02fc0198e3f23ce18a431785990cfe067c71b86a914f10f4603780bf006618a4317859923ae020c05b88c111b606545b283d1048248f412a825904b607344618b891b6a344c6a992bb1ae20d5c0768039018e002c1f6809497130b5c688822d1a59230e4fa8d6323ea27d21e8c6290c5e16641e888c31b6a36746df82f50b7249d25b2c6290c5e16646e18d2f1c660b5c724858113e9236e63f88c180de02fc01980b70d1e1a240c8819f1182236c1ef825902860d242088b5e925b349c16b8b53173a0bd41858dd523162d92461c2d7125a0bd468a43d187a21de617a92aa87bf1de46eb406f80de023412c801b130a01bc0468259003600041ef8c8f01b603043008d4d1a6e350431786290cfe16646a285851186343416b8b9d0d52108c6a448c387be0004647806f011a09640a18d3e87bf01bc046825900362614037824111864ae491e8d7f007236b402d8601244e38647088083011a09640e68e0f06ae16141ef8d1f01da269e00586d310021dfc8e743df800232b4037808d07be0962461c06f011a096400d88c3130b038c21080c08287036c0a148c380de023412c801b124e18a431888c30931252e17986a72195230e037808d04b2006c49388c2925319fc4fd89e50616279a493c0e311d3108c06048c38c0201bc046825907be2306314862f0b320004340867f193e330465a90e1185232ea1f6d2990df10f7e012801b029604d20a1c01b00264582049d1df013101be3178629012601bc9158185030624bc7088dad1b96386468f84970b72166470783df0b0a058c5ee406f87da35040c4806f028634321f6c185030624bc68f8143892e0fb2049d1b900021a3c34581430c0248ac474892700ca024c6568e111c32036c2dc83c100f20114020828f1afe337c13189c4879f0e6c34092a114b9024e1e7867f05ea024c6dc8d271c7e016c0eb80ed05ae2d645aa85e3230e087a049c2f5079e1a0449480db012623045e682d30b720b5c6e148c185ea24a406d809309120f62389c3d91c562d7c96883411c150f6626691bb05ae36ea049c2f50d0223044618b4d16aa0f5c16985b907b203b46e181d70dbe04b438987e50db61ce4005824b005a024c12d809d19ed249e47486010c5218bc2cc89270c521804317859911d248ac0a182f5129636e46938e3f23ce0b5c5a9494b91d2180491582f5028631fc494842301b6017c340867f0a52129c251807c9263279418689fc925b0b5c6928d2f05a6499a494c001193e32349568cc091d318049158143079e0004340867f1942372c6ea8d9d1a2a377402f80db05ae105c1e8839b0f8a1b7c86d83c11aaa031c66b88df808201e23e2c6810cfe375c94f877d8d522e321e8cddd18fa1a0431786290cea19fc6e8859907a22d4c5c48b9d1736143e17984cf098e1a9c2da85af21950c5e0008681193e323465690e124c1050e2878601245623640a1850f0c0248ac4748929092e0e6c46c83cf0d020c5c70892a11c3216e452e4317892e0e6c91591b90efa237c6dc8d651262016c93e92d1062e0f0405687c5018e33aa46fc2f5092e1a0420b85b911be2f3426692631ace200437f80ad018e33bc1e087c48efb0bd424b839b0d02455c5024143828601843be49298c5218bc2cc8929124f249c70849298c5218bc2cc806105ea24a46dc8e291c7e46142c288dd221a2eb41868b529253123446dc2f50cfe236c2dc8be10d5249b246dc6290c5e16647198e45099a236a474c50f0c02108c47449279b5a383c70c85850b7229d2474c42111d2384471b8e3f05ea1aa48c248e991d2384c72282f50b7249b2474c6290c5e166426692d711b60f7c2dc8e1891b71a0417a92d11796370c2c08e4891b30004340862f0c52327c6568cb719820bd42dc8bcd21c2125c2cc926719691df609a801123011c6e38d84cd00024b34656450f8d0219fc300850f21b60004650814301b634e40308dd7241e1de236acdd51bba105c6ce805b0e021c0c3f787e50f021ecc36a877d1bad1b566ea8ddd082e1b5469c47799bba18bc3148dd10b320f446b5450f9baa18046ee84171b3a016c0008ca101b634e41e791b90d0218bc314867f1aaa1de428780ad018e335c04480410f8a0f042c891f51ad6375c2948439013d1f1602080db00c201e2287cddd082e367402d87010fde1e04287877d892e37441ab83d10749143e37f88010e36377420b80011942036c6ce8dcb1bae13340b488d9000e143a3bccddd0c5e18a494b842308420f446eb85991ad51b566d88dca879f0f3c14e829b1b590f3e1e78dca889f3814208c4cd1c0d0fb621880328003460c00043e98822104c6618e0e85b30c9c0d842d38daa34ba0bbcded1b8e16e46fb400585ae) (ReplayFast.packedGroup 6 0x94634086750cfe0c9c12888db190a0bce50c89fd144a143c51042518d02230c722421f8d121a3c1a5915900021a0433f8ca51b4235643968df711b637c410f804101a2108c38d8528843f016c0c2808319b2031c05687010fde1e0436f8d19092e474a0dac08d0d1e1a2c8d0825480d31a243478033069601ac094806902ee017c0da808901a223a20dac03300d61a24347834b02521a2c14681b504a201a4344868f00660d2c8ac86810cfe108c294852b07b106d6347868b051a456434086750cfe377463e8d9d1aaa016c19381b5143226d44fe8a251442139c26785cb05e61a9c9274177800233046508c970b720bd494e412982ee490492b406b862e1a2c347803300d6023412a825903c60a4410f80d3002619fc05f81910bf204a487585e4862f1a2c347803300d6023412a825903c60a4410f80d300360f0a10fc06b011a09640f18033043e36e46f6824b8452362a10fc03300d6023412c81e30036004c31786290cfe092c05980bf0bf20c5c0cf81290e561792094c57b039a006c0099159030a00043178629194a368468c925d00b603b410f85950e5e0f043da80770e2a04dc094431781661a24347834b0036004c31786290346237c2f28595078204c403b424b8d161a3c046825504b2078c148801b062e092c2f2c0012406327a18bc001194a092e06883c280d700cc0358db91bda08c471d406b80d600cc1258191032a01bc2f288d7062d01be019806f0e2624b2037c68f0d160a3400086811942371c6ce8dd71a2a133416b806f15360fb4667424b8cfe01ac05f85f9016602ec019868f0c5e18a4344834b00d2067c12585e505ea1c14020872b8b2a0f0403c47058002327c6528c97191a0c9c16b8b4484971a243478033069601ac05f867f0bf201a40cf8b5f0af645640c280830d160a342f282f50e6a092c128cd531542334a125c05b03ae092c10f823105ae34b2125c1d700b61cbc39587b50fde1c1439b825104960f5c12f921901591cd66d0925d13c917966e38d9d0462376a072c68f0d160a340008ca10bca3292034c03300d236ec26688e080d700cc8ac8185010600040728cb71b72375402d81d705ea01ac39a804121ce381239acdd51bda1a3c340867f0d160a34675825f01922a941258aab0e6a200437f80ad0a12436c71b406b9baa0bd40008cb700be37b434786810cfe1a241a58d65064e0abc06880410da210c403585288e37017c03546d18d022e9c33f8bb3000232dc02f8e370a0a01ac5d442af9baa37b4347868b1a39039601986810cfe1b4486d875d125a1c4c46b86810cfe436c0199159030a020c0008c9f062e438465d805b03ae01bc20a871b028a200437f80ad00c20bd40c28083026a03940b6871f0fca1ce4157824a8e270bd40199159030a020c34786810d160a344d3871304be0324552889b155213341eb8dbb015a075c92a49a780021a048708cf3190d24b617a86810cfe436c000868f0d1632946f884cd00de0fb41448d77154a098c66c88d7808243aa3aec6810cfe436c8ac8185000232846e38d9d1bae016c20a84cd00de1d74460c04121cd1d760008ca102ae1a0433f90db1bae03840418cd7019202b438187e50f66070c295850c8da310940199159030a020c34786810cfe1a241a5875d1b3a36846a982f5064e033c46b8baf174e0f5c368475d80d21a04212928487b3016c1ec81b48bcb000464b8aa1190d0f6617a867f126228420dac18501061a046e38cd71aaa032419381b51442286439483d70eb9052638180ac80d3016c344868f00660d2c8ac81850106230402f80690082179417a88df11c213346b38327019e2ebc1eb80ad0e061f943b4927307b2052470348e18d121a3c67148df9be2236e2668b5e8bcb0244344868f0696371c6aa85e518d505260a4921280d31a3c345828d11b60bd403488df099a359c5508cee91bf1a045d38aa5064e097c66540698d0201a46f848db8d02371c6aa8dd7064e230e2668a18918300043408ca1194a325c87082f511c11f160ab92128e271a3c345828d0d02336467784cd154a333c03783ed808a439a037c68f0d120d1c5af406b894e128c03b4069899a2812019c00100de02dc0bc80331a82351c6478d37010e016c15086012456353491e924904aa096420b8d35198e096c009803900d2024c06390eb1a6101a60008c8f07e243746a1403380de02dc000862f0c5200cc0358cad0c0201a46e5825900521f12034c06b0c02489c70c806900de36b48728e11000232b40198179016602ec2dc83ed0e26457c1e088df00b60004656808319be031c05686ff10021cd403c824d008a098c6bf4713800232b40d18dfb02ae0d0417243ed833e0f3a035c60107da36e43898d2705ae23040358e3a918338fc31786290cfe0bd45ac8b550bc616445a9471387da00cc0008cb71c0a052490843ed8c0201a4019806f016e18bc31483ed0e260654460923d2492096401487c5010600043408c9f191a330464b8c9b190e016c16b84170072031c4fb91e107aa27ba460c3ed0c02230417a88c31b8634bc16b89e491831a0433a867f1bba31f46ce8d1505ae27bc4f289f70a1e27ea389c62907da1804019839b00de02dc31781a30e260964014877d0f8b164486b477d80021a0433f8c9f191a33048708cbb05ae1df2389c7c505ea1c4c46047c59bba))))) (q (q (q (ReplayFast.packedGroup 6 0x4634009923f04a2034c044868f0d1646340f08289013909460008ca50d1e1a0433f868b051a436c4d3424b80da001491f814300c637240008ca101b237546e3868f0d1a1a2c0ab83ed00ea0a24020804719ae333c6e7821f881e0fc44dc4143800a018c0368601247e087c347914f0d1605dc147804101be050c03a417781be018c15e812902ed087e91f80010d0219fc66090db049505de06f806300ea06e4110822500421d14954414382b201b2094c01304410396014839680db001491f91b9028601b470891e91bc6357c067817b000232b491f81bb0cfe00cc1f48e0f00ba0d5c05687010fde1e0421285f90af6385c1d083b1227e3832036c6890d1e050c1a58005247e00040368cb71aca0abc020812880db00140a186890d1e0d2c072806d043e0bd40bb812980c604a210fc6890d1e0d2c91f8dc71bba35541938c7d0d0219d433f82f280db00140a186890d1e0d2c0728185247e06ec8dc80630cfe00cc21280dd0bf215ec03682f5025205de34686810d160104023840f140a28341ea8a008253037412a406d9b8e35540368dd11bb6033c02e8357015a1c043f78781074208dc1d781291ae9039691f80010d0232846528c9701ca0bd40bb832700662ebc5d38cb507aa2e9465f843b08122e8c1d88cb08287001491f80630002188431786290d16050c300821f195a38446e58e190b720944707858f1c2e088c2be801303c243746bf85751c1a1594636421f8c02050c002923f00c60004310862f0c521a2c10f8cb71baa38fc17a82511c52163c71d82230afa004c0f090dd1b1615d470e856517ad087e3008143000a018c3178629043e036c128858f0446004c12ac3cb00f1094621180db0d1a1a2c1e08079001e01040239277081e1464223421fa47e46b403180010c4218bc3458cc11942105c2dc82f524c620043f1821f196a17b465f857b0446437c0f08cb10ae6326c2b28bd8843f105c00085ed0afa32fa0a1c005247e46e403180010d0224bc0a18cad1c22372c6af8e1301b6105426686011c3246b42dc892b079e383c8db878d10021bfc05680c719be490c020814b00e9068e05687030fca1ecc2864143800a48fc0318001043e32dc71b8dd505ea180471f86a917be239c70281a30286088210fc0050c0248fc031862f0c5216641cd928c806710bc6614005800a00cc69e8d370462352a034c04721a90016002803300d236b20dbc05f0253011403c4069935a378a002c6810cfe001486d806880df19fc1e8830b16f901ae26784c7219501a6002806b006600040348cb71c7e38dc354806f036e3812037c001196e04a41f68e0480d301bc002800100d2236c65d8e07036f036402f808d02ae0fb40db807480d301ac037821f04a2375c17a85b9180a01a2128c06f11b5092e0008ca121c24b4465d421f91b63912037c005006600043478689068e01bc65b8db91bda0fb412541299b1637b4347867f0d16375414482f524e101be34480330d1e0d1c002800100de04a464f805f04aa06d2094c129036a23049239202825302340008ca501b2055c1f68129036f004c0208d0504ad04a60009167194901be34480330d1e0d1c0028001025201bc0db8c9f1b3a235c389406f8d1200cc3478347000a01ac34580b3032201bc3be83ed051246a20dbc03300d6001409481b7082e087c12888c10ef9095602087c484a3001420b821f01a6022403580610182094446b88d884a310841ef421f80b600cc002812900d645640c2808300de1c4c66b80c90daa02b20dbc0010d1e1a043458cc11bba494472283ed099a0a246cc825d154904a64968dc6800b01ac0199159030a020c347867f0d120d2c00280b7025236e46f68e3f1aca016c19380cf043e38dc0cf8d27245e0b5c5a28b6b05ea179c6ea8767056504a600280b70d121a3c019834b00d606dc0cf812904aa06d413b82511aa6458c6ac425184b62d7c26384cf22b206140418675062e0c9c067922f07ae0f642da85af087231ec68982d504a110e602d82b287b3370c1148d98862f368492e892884a32d7c26384cf0cea19fc18b922e82531a24347834b22b204a41288d531aaa35b468782d70ef109465af818501060c9c067922f07ae0b4c02c80ad0e061f943b482510b721b7c6ce4251830a370c6ee82d724e506de344868f00660d2c12888de80d31a045d38baf099a16e472240058d121a3c019834b00d645640c2808300021a0433f8005196e36e46f68e3f1aca016c19380cf00d2023410f8e37036a02442118529036e1ca43f28703227a02b210fce3f0cfe1aa451240699bda35941938001196e017c344868f0696375415782f50112010406888e90da10016019806b0d0219fc034821f04a206d400284230a52000464b80d100821c6a18bc5b50b5e2d144a58b6a800b02348ac818501060004340867f064e033c0028dc3193e47f42118529036e1ca43f28703015a01648eb84971a2500160678327011a061404186810cfe016c0028417015a1bf43ff8723062e108c0db8528862f061404180cf00b6105c05687010fde1e0400086df191a125c8e88cb4800b016c0678327011a061404180010d0219fc66084230a5206dc39387290fde1f943888703015a104c94980ed000906de29580d10082017c0db8137013e10e403b4251806601ac344868f069609446b692871acd) (ReplayFast.packedGroup 6 0x473a3abc081246d1d4633b90c08e8b013c87f406d82fa01b23a1c06513091cfe0be92908e6f02044d447358cfa486a397c00121c11cb602782088e5719dc8a247298cee44a2039c05700e5170e33c85c28b8319e42e045bd8cf216f22ddc6790b75134633d84d08adb18fc2b641678106059a04cc08101310936042824c82d3020c0b4416d810605b21d0c05d07410256040809487bb021c1ee439f80ba0e7a1d2c05d07490e8e02e83a282d7020c0b5412d80b204b2095c0590255049602c812487b7021c1ed40978102025a167c643059d0b3632182cc85a3190c16844738c8211ca23bc64108ed11d6320847488e3190423842cb8c860b2a355c6770d550be633e82f889ab19ec26a44d38cf6134a17fc67d05fd0bf633e82fc85f719f417d466d8c7a19b2237c64108dd1ab633b86ac8d6319dc358456f8c7e15ba2b4c63f0ad115ae31f856a8e471fdc3ab471f8fee1f22353c8070d4d18863f786208e171fbc385471b8ffe485238cc7ff0fc11c563ff878a8e271ddc3ba47118eee1d92382c7770ea11c0e3bb87428e031f043df46ff8f821e8a37ec7c10f2d1b7e3f487da8dbb1fa43e946db8fd21e2236bc7e90f951876409861c8dab204c3ea46d38ed61eda368c7b50fcd11563f284548d7b1f943d946bb8fca1ca22ccc8010b311ae6400877a8d0f203c34346b7901a1a1a353c8050d0d1a2640586868ceb2024343461d8fd618722e9c7df0ba511563cc845480171b7400546738db6002a310c6d700151666369800a82af05ec0ab457981a201048b345778c8648a22bac67f0eb515ce322910887cb023c1f240a581120292050c089014114ee323857487cf023c1f343eb811e0faa111c06304450896031822484af023412b45198cfe1af2287c67f0d71138e33f86b689c319fc35d44dd8d02137226fc68109bd136e34084e0899f1a0426d43ad80ca0eb209ac061026901de02f807680fb017c03e409f8112027a04ec0890139028e04480a2898f191c2b944b78c8e15e224bc6470aed1206324848080f3017c03c444f8c8a19ca0b8c08b02e105d6045817488731a04271406f879a01ba12cc08d04b110460008cfa87db011487143e9808e434a1efc06321650f660008cba87a3000465b43cf800232d21cdc00119610c9e0008ca4862f000465042f38002327a16ac00119350b4e0008c96855f0004646425580023222128c001190d092e0008c8e844f00046564221800232fa10fc6c30d4506ee2ed86a282ef01840c88145026905ce12d820882af020c074816682a31d343f4873e82870c0414441298082034402f91a281ab065429d81c2815b14a422f84e080eb316c38f406f800a4734002867f063a4a0403786af000a46bc3408a5d000a19fc19181a1082101be00291af1a7e001403791af0cfe0c743408dc9056e281412389bc80df001433f8323034246bc20840338ed61e52016c7ff0e3100160168039000a1db402f812901660952016c005244600b40028161000200cc91f81bb00de48cc6568e111abe378c02c817d015a021c0678d0301ce04e4094819b02864622037c005000203540168033247e06ec002807500dd050e20a91fa825345ac002406f810e08440008ca523de323464b80590312488464480e7027245ac0cd8cbb082a4622019c02d000a08440b08001006601bc9198cad1c2236b46af8de302fa02b404380cf052a340c073813922d6066c7098b31231101be002800100de035603a8cb680df001401686890d1e0d2c037807582ba1db402f8075016645aa056c0f502a21b9489c406f96be058435783d7010e45641088033011600043408c9f194a47bc6468c9705ae062405687010fde1c44036921d191101b60738139024900b60029223005a48fc031800502c21a3c344868b02520d240b986af229a0884147806d002603540374129805a018c00281610d5e08840098025227202cc036815d00e901b6016923f000232dc65086010b723302016c005244600b201cc001195100b6002802d1c22022c34091f902c21abc6e585b90c023862016c00501161a048fc80050c021a3c3448039069200b406d805f0eda01e40b086af042210ec7028b5f05a60f5403682d71b3a16e46e1406fa42612ac03c406d80de2d7201cc02d02ba036c02f808b0d02233a019c05900b6344a016c1610d5e084404580010d0219fc64f8cb7192e323402d82a1010e05fc16b86011982105c2dc8ca1244a48f4924825904b6326c6438025018e00e4049913907aa066c5c686a919750016002923f00da351c91580331a8a01742098357025205dc69e8d411a7e000464780d9247e34e414e91b900c6055c1f680751a6a00440168041008e09740a18cc71a86343406483f10312024a0bbd23f23723504698817f0066351402e8d39053a34f406780ad0e021fbc3c0806302ee078411341779a7a2c1c69a412980da001491f8601245501b60948dfb0252001403681771bc6000465680d9247e372c70880630d1e1a34345815707da01d46bf82890082011c12e8cdf043e38320bbc001195a036491f80630d1e1a2c8a78177051e010403a81571bf504a6036800500c6092c094825116be33e4227425181b2055c03e81c5096e0bba0a1c063032204d2094c24b000a018c03680d90d12050c347834702ae04a403a424b84960bd40a1806d000a)) (q (ReplayFast.packedGroup 6 0x9a41328f4c9a2334446984d398c922daa69bc2cd1a6b1c143fe911a9a6333ec4214d2f8bc2143a696c089001e0234010820d051d34a62b5874d8dae1d3267dc3010112023415b8cfa9a270b041664d1190ae0984689802104b6003c1048d290042463404690211a2240ac118902e9a230234010918d06663442694c1fb1095349e31e830f0ea134960df82ea9a3f43c42bb4d119a22214268ec7f30e9215da68cc54d0ad53456047808b0a2a137a689c247111d34468168fc105ae4082687c44b08e13416047808b09ea3412413c827109604244374d0d88e2342e16687a58e0a1e92682c45909b533be007802104110986130801f016e33bc09a4d0391ce0a3a67dc5d9051933be256889491571b7c2de42619156215c677826099f30a3c67bc00f00420832677c30509ca1a4c4288307061e217444c86610a1e33dc677884299ef17841878899060a18f433e85751116223c2a785cb048e33ce5a685bc84c322ac42b826110a20b1431e84e519de210c65f888e99df1a8434e8089011a48ea675c45f0a3a10e265fc67d197d098642888ab09ca1a8434e863d10ae19f40918089011a0b14328885d05be1d54391875f0d4e1dc485a8329054e098414688429157214442b80b7003e04d44558cef094233aa455c48d0926215c09186cd115621446718305061e138444c48ab858a0b0c4554cef99ae21da671c65119c533ae0918651058a18f433e886f10ba112c274830705be1d543af87ed0d4e42d42d9888e902f444440b4ce78ca20b146714cc18e0a3302671c2df19bf446c66cc6e70ff9335e047808b19a7117c26d4ccf805e01cc918873699970c0415b834c97af2f5c2374cc78d420d32661c63d0cce1fcc3e386a70c2215aa660c7fd0ccd32fe2e58247100647dc17c41ef83de07c431d4cbb83c2088a65bc41706ae16141d24cb587ce4abc658c4f716b932b611d905c99530a840c691da994b03240678e50994306640b840df81be327e0c980c09937434426e847b0a7e12f264bc32b0ede1dc43a487f5216d245e0228076902320443f84909a18e199a2b6c54d0ad923ee48488fb06e2245a484c37306da2422647c9a32171162621784e286cb12241b284e30b120eb2646c4cd07b53226027811c990f16341114167830603b40b34c858e021ada2f7c5b90bdd320e02c91888ed3039c0c187690e3a059a15ac0d902b201da04dc2b50602177c04d828c98ff0a4c0e8825d04990e8620d857d074130162138c0498fb3dac2448f66825705f48e0812a8f7b13b429787bb0f7a1e743fa847708e20ec4306866698f7126c251839098f3443c3b84c6d8a12179c3554c6ba17a1aaa633c54b0ad52066380881898bf1b243514c5d89f21a8a62dc6c7089d048607a817082370484008811a98530da42374c0586c20eb25fdc71f0fb10e662ea86a2871f0e3c00a839897bf1b1c3514bdd85821c141654bd78dfe1ada5e7c50509ce14c25e6c5c715492f2e3ce87c70ad2185c2374bc388b2120217ec30b05f92ece1c38480975f0b0418682de975b1a2436f85c086bb18d429d84c700a60d741c8473d8daa1cf25d4c387092d2e9e3b0910f24592e9628084dc973b15540154b9b8dfe1fec88d4b898c9a446a5bec7f322352dae36686a296cb15542a9802a96bf11642674b5d88be137226ac4e909a92d5659b832a8e071c0c1374b538cc213825a6c6df0d112d16343860922350bfe40182c323ee0bfa598c51d09c12c1e16182fe954b021c04289a89543268c88d49ad8fea446a4d4c54d0b81135622584d4934f022406980c0930b0044104494b89ee136a497c04d013d24b64978183125924be4978faf03163fda497c189030a06347d8453d81c214f2496c187030a3f7a495c6f70efd23a60ca80e111d124a68da86f4924f3f4c1da8fd091cf191c10648e18082027a46fc019226d236e28d845f099d23660cb80fb02e11f2e04a87cb0365235e0c482d70249230622f84f30a26133a2a0c18f02e10a0646091eb00920a0413f81c5024219242a048cf8bf61a8a396c1e70e59230e01780968b1716242c5863a9183037c8f580490502027c09084fd0c920cfa44dc3cb00f90d8e1b283630c750d161af8390867f0d1419f86a2902710841d6480f879601e2406c5f709c5202e22584d090131b341a4480781660c6a402c061033a0302400c33b0d451b0e33086c30a2e13823ffd231012d1fde0cf81348fdf449419447eb89ce19d23f4c6050c061a8a29ec53d038d1f9e27e86a28fcb068487447e383661aec33947e186a20e7a3efc1a1124d1f6e02983908fab067403083c28fa706cc04b87cb8dee1c92385c70b0df11f2616182f88f8b15dc88f82f88f8300a410647bf85961d243b783288f6f43dc33947b58842111a141c28505061a8a3d9c40b013d1e8e19b86a28f330d641c8479798ce48023cac71b23211e36900925902d11e2e00d820885ef0bdc86547898c8a0ba23c0c66109c51df60c180ed24010a2e01b8094850f0a2c34f82868ef71ad41904779a1e615b23bbd1c30e7d1dd60bd86fb0d7606c4192831a8143035c20480a08edb0d641ca476b8df21da68e192008ecf1a1c389832a86bf0d7c1ae863a8ecb1b0c330851709c51ce60708446825b03b409643138e7249bc18940938102024a374c6770dd11d7606391e087c3021c1f0475b882a) (ReplayFast.packedGroup 6 0x36c61d781c900c2385c09b8db1076612f470ec47f1fae04f48074e179c2e208a70cce19076e0ecc84b4e19a1260ed484a4e178942383a709c0651c23018c82b8233212d383e00c800d023d3836040802f012e1be437a91c30e36086409243998c8e0e62705c54d1ac335843364e0788ae381627e8bb29c03198c6d04dfb8c9a1aaa6fbc27f057904ae16b82a1025537d600e800d0bae17541c94df182aa11fc25e482b8cbe20aa6f6c585110d37a696583da9bc70c2c8984ddda35605a26edc019001a045a46fc35707b5134e05d88de8613112c237879b0f4e47dc269815703620c2417c4dd781760cc41904dd58fe6373e3a482ca9b9308042bb4dbb85ae46fa6ccc2030b9e15ba385c0970e16043a63ec6c70a3131ae2ea84c69087173c421467180c2017c338490f8dd646741cf490b8bba43f2482c5dd0d4523d608484768f7f0b043df48c580ca018c02f8edb204e08d482748598e9a0b2a0e4c06100be231409b849f1196072408e8671865a19c4736806100be20be09c8e888ce30184196805f1d650cb6196813d027e3d92196cf7302763eda0e4c8c5026e0cb425481c90ce2232c24f848b00c601844178859027e04ec7de82331f65216619688c509520724245849f0ce204dc465811d105e01846dd885910bd20be09b811d11960194031805f003a00346b18e651cf239a47398581120a20bc1d88e71072a368447a81ad1269241602f80631cd20cec1188e6a823b0064006811c8ce302f405d85290916191462d86710d0202f4058844711e644620e4c49f039123ce05e80b10bae111a465c0bb0162070a0e4c65d18b6231432e806500c2126431a80630b2a072447981370032003408e88cb121e04ec09e8f789197018402f8e9312163af20e4c8f3026e02ec058806500be006400681c9066a04746358f251e5e24144654c6b80ca243c09d8f9b1f523e8c16b88cb8b02232a487c06104663f9a485c1391ced2416030805f1d260b5c78948ff84663ea2479c13700c6018402f8019001a3b7c7e5813b023a3e32475c8eb20e241a42be907291d723ac856857f215d23ae2c085852161231625688228f7331ac3dc48ad8cba345244cc30d0e520ca4389881a90f308a4780482f920a20bc0d688ea90b304f409f8f6d076a31f2416c0e7190520ae03280630be6165a196c4ad09520cb435f80bd0162018c030882b088e36642eb86070bc217cc4168071118a22b4485890f0582086c32b854f10b23f348288587027608d444c87d090b302ec058806300c208ec7e2813d0386372a416c0bd01621afc22385d71b32181c2f9864500c6017c00c800d10f2216446288ad105a127c47f811d021239a243cc0bb0162018c02f800d00363c047978ee10d6a08a476782090602070c1a5485980ca018c02f800d00361694465882d1da63b6c11b83b11d863b64104840521f920b6030805f04623bfc74386b505ae3bda415c82b105e1afc33f8645017a02c4032806300be111c6cc85d70c0e17cc41d821b0b4a41448358ee1046a0ecc24f8dc920ca1014351432d865a216441181ad10f114ce1188ec4865b02ec05881c90cb20194031805f0a660cb4475882d00e23ae47568ebf0b0216ac47a8da111e514ce6e78836865b14cc3e187130659373e032806300be24140388eb91d5a3afc2c085ab126a3684499432d8d7e018c02f8dd51d7e40246e7822f0659375635f806300be37547568231065a3ac26eac6bf0476372c196c32d0c020c1488a4dd19d5a08c47584dcf80c6017c6c58ebe9b9708cc11d90029b930064006811d00be006c18082091b7e371e6b188229b871c042994dbf9efe3e1411d8e669b77018c02f8f7b1ede08cc7324db99f2639ac1198f868f4b1e949164db580e23aca6d8c06500c2017c7ec8f07027a40422b9c6590ae536b6117822b2061368603280631b3b15442ca4d998d92180488a8659066615ca681c69b1a05365687a83ac9b1f10bc1d64d8ba01608bc804480d8d8220326c3c6b50bf1360e074816889af135c89b4d7fa26a46323c9c3dd0bda1b443c94d7b899a05b2096c183025935de23083670c75236e27b83e311b535d60c180ed02721e326b8c0d100f135b65aa866c9ad710ac1b383e69acf1a2436f85ba8dab1b543a34d6593b6259c0848a4c9ac7211c084886a9ac31fcc3e385689abf17cc32f84e29abb193c3334d598086452a6aac54d0ad13436306860f1a19354e22f84cf180a12626a8c193258d35362a884c69a97139c28284d086f30de41c2802a9a9301340524d478c86347a6a2ced520aa0ecc82b4d43a09241642dc905e9a83086c82e4d3f8aa20e9c2ca4d3d99f60992698c65b1a2b1b2422748998e920b3a132c26510ad15d632f85748b7f16742b4426584ca16fc44a484383fa15ba2dfc6c91a22146632e844e84d300848c6426590a2210c13282691a0a21f443b8d11011e023421e88671a7a223a134c84304ca34c443e886f0d9a09a421e886684d309a4162863d0cfa13c440186d5111e091c65f8305061e226468a8877089643342df85010bc21462698cd1110860994047808d10fa13cc27d888f048e21dc69888669a7b091c698c3d520ed323e37f846e84cb210c42882651a0a21dc273863d0cfa323c134c5cb111d099668888510ca218f433e8089011a21bc276884b22361fcc3a486a70aee))) (q (q (ReplayFast.packedGroup 6 0x17c00180b100c200347838e8f01ce3bfc75c813902fa48048e187271e323d340638ddb1cb53d36295805f00ca0184747817d027206ca78cc05f00ca018474780031e0e3bfc75c817d01ce04e4900870f075e017c0328eb9017a02c42238f4d006e00f472d84091e313d361f786f700be01940308e8f01ce018c76d80551e02396c2048f1908023d347918eed06a63c927a6c0b1001a0274031806500be3b6c7a682751d9608a477d4f4d8162003413b809c9e4b02140eb85989e0b00dc780c0c7012d3bfe0ad8e71817602c471dc545038524ce05d801902e1247e00e800d09f2247a48ac00d00360a0c10445b5806e031c385411d8c6a1202001c06500be000c49989150b6a018c02f8eff1ce23b6478f815504623be4300811d1c5e127c71d4eff80be006400683b1233639e275ec4bd1ce713f422b8480922b24cc001806500be38fc78345b58b6a39ca206c5430d46103448a4e6380ca018c33185949c8b0a547224e498baa122e1d7848a9c8b0a6c7724e439d1a38de1d88e949bb710f404f49339bb60edc499800300ca386403285b51f49376e03280031266424c2da8f9c996f1fe433649338006019470c800307660ed449981551f3d24ce00183b3076a376c7cf48018a1a1b4c38b400380060e761d7801d001a02f4058812b98f6111a001c003003200341ce812a88e7018402f8181031639fa095c12b08e638dc1da893286870d0c40040938546024a499ce3707de106403180611f1e3db41fd840903163e9c79c8e43196e24ca721c0c5010e018c7c7805500361dfc8ec86f723b61cdc14d825b04ae3e4271bc05f07de106405d806300aa006473483fb1cea0d5c73c85810eb61dfc96483db097e133489b8e629c57091c85a46d98db219b2710c06500c218d4707c62b093111ce001847300be01947158e728007019471080031c1d385e38282d080070ebc710812b0006017c00e800d07220fec78483ef1e160d5c02f80631daa106405d8055003216043ad877f25920f6c25f84cd226e3a7a001c12b08320ebc00e800d1c420e44204806300c20ed470b8fdb20ba3d640c580c5000608bc83f400380c641740308fdb003a00341c883fb21320154300909b023a0a8c65b81370005388602f806508fe38847364e0f9c1e3e5a70ec6390c5a126269ac667225e0b32687c0bd003a4ac48b78004909b0b5c4264937854e08bc462492190221b8248fc4fb07212456058800d013d23ee00e800d0c92191c1ca43d387a60c5a458c06f07a1122e47d891506de24820edc4e91a1d04ae095848b03b51ef669a922c88e711fc239448b8936383a239c15502390e7623f8155023104ae0ed812b075e01840e489371c6e0e7449a85a10c9e199c3f987490f3a122c1d987bd08e612f441b88cb1c3911ce250891f08e6186c16688b0891704ac1ce8935039224dc2d081db00be16d4785439d9c6e04ac0ed839d0392017c24585b51c7f3c2c1d88f04891724dc1d7805f1be2122c785439d875e019400e800d073a386423f8e0107291ef60aa87bc9c6f076c7078e37025612843de4e3783b6019402f8e3e9b630ebc05e80b1088d076e09581db00ca3e8c7d28539039224dc245c5a10915076e09583af017a02c403181db07660ed47cf8f8f1f5214e422383ef07f63e9c6f489350b0a24ce71b8faa8f7b01c441b41db83b612940e441db80be018c7348e770256076c25389371cf21604245c5a7126a380449941db8a72390a0ecc1db03b21872095c05f0a5604ac0e48db11cee390c02f80631cd239dc0328e730a5607241d7801d001a12842458e790762160473883951b421ef2001c78323b243dc8ed80032401390e1d780bd0162111c1f7805f097a13f4703845709020fec73a805f00c639a40328e731cf237a42c08751128936c6295812b00ca017c6d88e3f8b6a3c1a71dc5e100ca018c2be85930b5a2512717cf3107623c826d8cddb0256017c0aa8db11e15388e2a685c70ad536c61d7805f0256018c76a81c9003a00341d885811e0a11fc1ca8e010f7b25143de8922927342ec41e48798aa214ea3a8c5a10b4e24e22f5c8791dc116d60aa8dda825716d46d8812b073b0e7403180650b260ebc0e48df10bd60ecc8328601045e42122f5c06300ca164c83586010b2f08bc843439d80ca0ebc0e48061076e0ed43a88df102aa428c7f0848b027a36842cb412b8b6a36c41d7839d02560edc2f58751839201946f88155119640622f5c3b7075e072403280611be205547f0813d107a168441d412b80ca01847f2806320d642b40e4805502aa232c80e80cb027a20ec41e881d1aba193c3f887fb217a1c0429784e7106a147441f91310d5617ac095439d8b6a36c41d781c900c6018402a83b3076a38bc71d90651c46429c0aa88cb2036032c09e8887107a20742c2839d025642a484f87510d6a20fa71dc5b51b620ebc0e48df09c5f37c47f145b5875e072405e80b100c638bc1d983b51f1e3ea47cf844707f60fbc7d3841306ae37a471d8fab054616143c989450b5e16d43de866d12461fcc1c387c70ad224e271dc0631f1e38de300822f1f2538ce3a482d09bd30d5c20980bd017615ec4158529097e37a41d24e2f80ca38ae0318f8b04663e922cbc83d0b4e20e22c9c5970c56164a714c15b119536c60328db11c433e5c70bc3b51f3136c66d8814f1195) (ReplayFast.packedGroup 6 0x106464142a180be3adc1d88336839f14fc3864173879e01b438582c70132056c09b800301ce018c02f805502e611b42098357039e3b6475b8ef91e1a0a540be80cf1b75073e073806300be015401e82a11d5a3ac475a82950312235c16b91bf0e1e32942cc8f25039e3abc9238eaa854300f4073806300be01540be848b1dee3b4c46b82d705421c3c8df85991e4a031c0e78ee51caa491c762448b81ce018c02f848b1dae0a5c10b448b81ce0862236c05f0f2d05ce1e7806d0e160b1c04c815b026e000c073806300be015400d81731d763b7478d8efd02fa0d4401e80cf073a1bdc2cc8f25039e3bbc766825704b609dc04a8e5c82e7026405d817306620c6a10cc17d0431085e0be8216881b082424b41d990d60db44314173879e0d5c20980990fd201b438582c702b604dc00183af017a02c40b9840d088e23cc1f7840f122a13dc27e803d0762134c435887308da0dc433d8881091612b40be886b0c8201b409b800301ce018c02f8055112238043369201110e1fc4387864f0dee166478081d91ca5122e02f80631d5a3ac474b8ca5052a060c416440d8fd214fc2a184b3081a1a8c21e848a922b018c02f80551db23adc0928e588917018c02f8e491db23be41188f1e881b017c34b8647195e103c24541738826039c031805f02e614e42068cb91926327465188c5831608620b9c3af017a02c422388f3081605ca19bc05f1d7d05ce05d805f02e61a8c19b86c106411fa605d917300091e5e78d83b11e591c362a186a28e17020c04080bb00be006438581711c9d1c2e04180870162017c0068933013e1004752439d8e1e4802184c1b302fa039c3cb42c780da0f3c032806300be18042c98e2f110e15f42c28ee082e732f41d88cae80db01b41e783b50132056c031900900da0f3c1da83b30132056c0b9901b076a00040ad83af11f637d413f8405045640043f4827b1cb505ce0368099079e056c117817284ff02f4058801d001a111c259839082e70ed4805406d879e0ed41d98003026e039c1d780bd01620154065817d00da14fc22383ef080a102c1fe88c5045e0e747a9908108263832036c3cf076a0ecc0018001026e02641d780bd0162006c036822f058e111c47983ef02e61ddc20083090c02181471290a521521a8c20983570b0a0a8c3c9827f0b72095c83d43098eee42120b9c3af017a02c422383ef00aa08bc1da83b306120e747a98173045640ca1cec17d0196039c3008f5d2152106c7064309875e02f4058844707de23cc11783b50062000447d89150e1e1bdc780822b1eaa1fa472d827b1e850b1e0658137003a003429585390966092421e8390849305f4073870d126e429a036c3cf076a0ecc0018137075e129c0be80cb0062039c05e80b100c6015422383ef073a23141fd8d231e9641b4780870b08260d5c37c86f50df6470c310802d0e2a1c6c35d893700da0b1c1ee83db0366092427383089a4702040438f48918b018c832439d817a02c42238063081241920b9c0cb0062003400d89150e1e1bdc0b9809486731e74237421d899a35d210cc295042f033c641412b8d821a8a04cc099000604dc0828e710ce102661e7805f013204ac71f40998006017c030812b1d12039c1e787771cae00dc1ce83ef07f63c241ab80990e1e085c0c189331d3d0266040806300be3b5402a801b0dee166479281cf1dce3b1c12b825b04e202640648ef4842f04ac02f800300c237dc7444125806e0204073817d1e02031c37c86f52386188438d821d024908560be876b1e0104ae1e783af017a02c403283b5025603140658e191eb2405c2048545088d04ae0328e19075e0f3c1da80bd01620074006821521320fec0954215879e0ed4001806320ba08bc83f822b207a01847ed80e700620154043841306ae085438788d7211e085c80b806d02fa348c10c91da842f02ec0588545118908560308fdb00c6417405880550b323c9410b821520f246fc138817d03120af480b8339211d38460be8df781ce48026edc181036524de0c59200879f376c03283cf1c21231619c81c6903f1bdc04b477781620034204809e879f3bfc1e7477584f61e2a2cbc3b71c350f3e6ed83cf00ca018c803823320390f3e6ed8003027e032c01883af017a02ec058806500323a3c22383ef118a1ddc2cb8937079e13f427b8405226e207c4358775076e0dac6fb86f91e023d7a6fbc03100ca018402a8fe51a47470c073806d042e18823bac0bb00ca01847ad8fe11ff23c0407387750df242748e188d6926f0ebc03280610c8e23ec6918e1b19ca039c38583711101165e05e80b1075e111c032840908160f3c70d83b71c590f3e032805f079e1fa411980650b2d1dde05e80b1075e111c6ed80650006018c3bb8f47081241841db906a8eef018403280631f92039c05e80b1088e0fbc0188776918b23141d780bd01623a3c22383ef1bb6000c018806500c6018449b8fc91e8e039c3bbcf010eee1be249bc3af1d1e23cc6ed80651c2608bc1158233126e421c13d9042926f1a8434d806500be0f3c3c58e5b20692456073873e918b0ebc74788f31bb61a8434d869500ca017c1e780b11c26245446283431bed231649b80651189103629f840c9e0f0194006801b11ce3612747cddb000604fc2538822918b231411590348f1700343c54e5b81620d0c15e4ddb80ca)) (q (ReplayFast.packedGroup 6 0x135e06b809e89a7065429e448b81a61eca236c0c50e6d0fe63408175004e45a405f92af0332001210ac19b04290f3e3608d5e877301046b8426f8102021444688410772220a051c0a304de020404385d90baa21241e7820b1e810f3e2ea85d907f10e7696283e708b20d6c240426f84de028c0408085109217642ea820b07f23cf2137c8490bb209bc04c839d07de095c01483e70856109c33c85c5010e02142c98889079e153c2e040a39092035c1ce83ef0bb2028a1fcc20103f6227a137c39d0b8a021c040808508da175449e820304de1d0437e83f906e60dbc492849d122111ce0418085160d11b62ec88a2879f190c5a6439d8baa0e742eb8918873b175c1ce43b9954a080c38187dc873b17642e28081010a2274101891d04de1cf45524339804a004410642c781ae028a151c51d16b90a86027811e84f313a413c427f86e615b213cc4f11475085608084d683d3052c2bc40d181a223820b9c45909b904860cd8120817b1564015409983d2095a048c091135e08044e0409183f607f44ed406d802a045a030c6630b1d01562e68568803b173486440038006007403683cf075e01541d983b5042a36c4048806100be0abc032806311e61a8c2fe8fcd1fd2164c6f6409180c210147f14055803a0ebc05e80b1088e01b4030805f000600741e783af11e601542028e4280ab017c03080631d06322c15780650d4617f41508e94800701b41e7806100be000c1d98e368007026400e8e2900c2017c03683cf00060ebc05e80b100c6015400d81731d0639fc0488e8d088e1ddc1f783fb1c9a3a4401b841306ae3c0437a871507b612fc2698e7d0eba0a6c12c8e8482e701841da806500c63f34115822f1f861dd4493401d80da02641e78003075e05cc1d983b504f21a7c00e4279842a14fc2a1806100be0abc3518df51fc5085603088fb1a4100761da85390a8a018400e821503023f9a10ac061017600647dd818702e23eb200ec3b50a8a01847de83b50766018400e8fe300c21ddc79d401d827e032c34d80310a7e14ac030805f055e018c3e987cb07de096c72d878b003a08bc11a8fbe803b0ecc030801d001a31ec7e741738a721514030805f00da0f3c0018e9308e608540b98e4c842b1064030805f016200343bb809f12663a341f784011cfa0d4474880e9099a0f6c8c9816882e7018402f806d079e151429c8e9308e639fc2958003075e02ec00c8037018e3a541d88e8d02e6096c04a87cb1ac605c437a813708f212c473e802d1936360c2668e9082e7017c036806100c63a0c3c5822d1d010246030805f003602140408e851c9a09e412b406d81323bfc0368003012204ec40e83cf076a0ecc0b980e7020a0ebc05e80b100c608542238e73097a072480d906503161064065822f1906421415186012151092627e8480842b000c048813b079e0ed41d981730a5614e480d80cb0491024600183cf013201b40b982150272024408283af017a02c413f84bd08ae120427e844684ff127c0e485011c42398c13f421989d2112c2374173875e01b404c83cf000602f4058806300be05cc10a813b04320ce424f82c7073a3ab42c089450ea20e1c24d8446873b126c46542c7875e019403185930bfa37d409d83af0672127c23d82c711f6018c02f801d001a1a8c1ce83931b42197c6eb82e9067a3ab44268eb4873b0ebc09d833908f20194030805f07de198c24d849911960fec6f48eba8673007400683951c0209fa163c05f1a1e0b4a13fc06300be086413f85811dfe3ab213fc923021222da10cc05f1dfe3afa10ac06d104505ce1b4806d0006026408283af00be04e40b9852b042a12f441e893908f61fcc3e382191c0e20e42d38221108620a417785df060234e210cc1730a5636c210ac06d093e371c0014173800604e40368837094a000c09c806d106e0ebc0be836901ce0f3c00e800d107a126c1ca883324021c5c369821502e6446c20c850d0fe613a42258338842b192c3278da1107505ce1d7806d000604e441e849b106600740068395123e20740be836901ce0f3c032806322361fcc3fc87f10f3a1b6c85e8173107e448c35585e108360a942c98c831076032c2be83b882e7019403086610a2e368424c8d53089220d4274846e824b00dc3e940918936371a036c3cf00060264036812502e60ebc00e800d012212841ca409184320ebc0ad813700ca018c02f827f07de0e1c0488601087a164c1638215192a324475d8ebf1d82104c1ab85810546248c49a879309da16bc19bcc850a690b1e03180650b26017c7708ee30afa221a048c09100be08547588ca5058e060c0c48e971d6a006465042c7806e039c40f839c842b00dc07382148433056c09b80e700c6017c3bb8e5d1ca2394c0438413058e086472a42c780be018c3bb8e5300ca398430082a18b02164c4434173875e04941fd827e824b01b404c815b026e000c07383cf075e02f4058805f058e05cc150817d024a111c1f78401066e39643b58f04866f0ebc05e80b1088e10041f7817d01ce017c01e83b1073a1bdc7808e6083b3189430f8498824b04dc0ad870b0542039c295853909660cdc1a8803d03b205f402f83ef0802049405584190fa6397a092c06300be01542368ed3024a3952236c17d01ce018c02f80cf0fa6394c4628e5e866f05f4031805f1db23be478e8295019e) (q (ReplayFast.packedGroup 6 0x2c3a7c8c3711821302e1b9837118153e2e366834a8e1b18f4730870d1731232e79d88ca9d5f19e42758eae9eff041475a4e5d9cba15aa05ec6630c76155c05e4da18ca236821bdc37b090136862a685c71b411e5e3268796996f32dc2b54da18b5236827bcc6c10be60f3c3efc7df0c0d1bd638a86f49edf1b042874cb78dae32da5bec65116f93dae360911691470b044514f6784022a523dcc7b90a613d7e29e8f5da24232a27adc5d70fb93d4e2a685bc9a33080468c4dd78cf2375a68ccca90e9a34627a6c2031943216468c48ab8d12153445545878436161a06cc0d900f92b066508ac0926b18fc49a4d0b8582342a6b3c1091acd3d2e263805304113d2688d90bf0d593d1e05f84469e8317842808d0e9e7b18f43864f3b88524b12792c61b1d1d3c6625d82e49a17042468581da9e13014c158d14107210aa615882a902913c0627784ed16351aae35388150d553bfe21483e69dfb04240ed4ef98a02138277bc5d510f130f62ea853a964319445904bdd8a020f3a590cb9b04312b26885911a957b2af42e885c915912af661e85cb15792a465ee8b2115213b9e22590c29dcb004c01483909ce319e47384b45968a1c1416586150c1e2a82766c6510c9e2dfa762c2c10ca20b72760c2ad06513aee214842b1a1d1c2e31e870a964317445904eb58c864472465d101258a232c24c4c618cf619e46304b458ffa2d12439c873081d3abe40187a7218504ae32385d502553a7e1c3835b07cd31463268d3695bb2b742e485cb15892b7656f85d118a122de45b85c90b962b0a45bcadd0ba2313a224c4490c3622da74bc5d50fb93a3e0fd82ca909b176c42648b7916e1202744c1f323d939fe0f382089ce319dc33d8c629cc707ec6544e618ca225126ddc67b1b75343e35f8d0e9cbf1b846e7d0c90fe618646e74e5d8c1e2162416c82d0cd9396e2ea84b69cb31d346334c598b9e3962622ca6f0b9e2712620cc4109d6139c6224c4198b213bc6204e5984062b4a72bca6909ce297a72ac9d909ce275a728c63d1541392650c84e7143519a631e86689c8704146894e3f86b626b2719c64d1c6538de2ea8d4c9c67193c53c4e2f835a25b2714c5c70b962702710ca4509de29a270dc30d2172235c3f8852d217a1ca270cca6309de28fa70bd0b91731384e50d84ef1429383653584ef148d38064ec84ef13a50d9e2ea836695a7190c5694df58b92171c61d4de99bd22922371c6e30ccd37b688586e09bd3139c52549098b8e24246aa4c8f8b9e1a9a3e6cc8f0f99375e8798d549bab1b443c24dcb86e211ba6e3c053072936ee2258bd696fb0b043f68b7c9b630dcc5e54da183fa43226c5c4e909da295a6bdc41f258935c6084883e9acf342c23b4d63858202441654d5f802646326aec4ed13e1352e16086570c392e7625b853b07162e7219bc1ad066d2f5e3208bd69a8304244ae4d39887628d2691c5e90bce039c10b4927924e42e2690c4ed13b1343e32c84e29a1b17846b34d039afe1652665c20319530b041654ca59c2e1a1a39ec6b70dfe1a1c382873c9943171c6504367805200541b34c478a9e178c2dd4bdd8b9617245444ad397ba1a1a560cad30b9e17345604ad395a617446234ca18b96172455f440d8052095a1b3c36706b6103264acc91147213bc5254c9189e213b451e4c8b8096027a642c0d705192c1e327894488eb0b0458342cf8f9a1f3c38286ff08ea0b3a63dc2a70511317e2cd8d5c907f343441f4bdf802a027a26bc289051a012c26b4bad8ca227ea23ac61b08e92d4e2e485c718912d362e485c7147d2c1e0f982ca95db107c43183e6954b080463349ad883e0f9a4d4c6770c9a25163218aa090671724419493d86c2109c1f349398896220249ac6790a9a171c499d0f30ad5249e1608dd4916719e42a685c71acd1cde39b88b2924b1544491c6630c75247e33f86610c7514fe5fd853e923b1d8432689ac92330c043e549158c7a18fc59e49118bf2181a47dc6c116a523ce18387928e831afc3a048d7861a1e4a465c0bf0269231606e8078916f041416648a382120b3244fc5c7135122761778d789123195418686ac910f1b1427148818cf2153c32787ed0eb521ce21992ae90bf10ac42f41f183e20962435d2af10c70d9c1ad84c683e307c40f1853a90bf096401492ae909b0e046a64843832e459241fd11b0fe61d243ce873c907b1c0429a483b9baa19b241bc551106d20e6256811a906f196c2c74835821225ba419c54f0ed520b671987f29053112c6a5481f88c618ea40ec63509312046084895a8fd3014c10645c18b82287a3eec64517bd1f4e00a820c8f97191462f47b3960e447c2bb47979022446a2e1c54f0bc6170a3c9cb5521711e2e31e864116591dee0c780c08eef16846324775821225923b5c67917591d7633b86a70fe61b823adc7f30ccd000e001885e8e6f18fc39b4757835a25520f7c1ef04b11d460598259004a05c23a0c65909c11cde33c85c70e6d1cf6238861b05990bfe33e82fe8e6f15345d6470d8cee1934550470b934619b2381c64d0ca22bb237ec4170f250d9624783648db7031c3e54125818e0492369c6971a0517f66e58d8a8b83168c6a0457980b632a213fc5c704fd15b60c38d7a87c3105c1f0456980ba1d6a2acc02f0ead150e3668cca8a7f171c2b6453d861a1ca2286c1a10ef5) (ReplayFast.packedGroup 6 0x45de52984ed14d145ce34291158b5244528b7c4ed149945ae50284e91405087e33f821ea2cb28142738a06a2c715541028ba8a2c314743c050c1861643047eb4c8783c2321a8afc021011a003c04486d304c945662e68b7ca2af19446608ca8a2ab0b9c704514d966a07f454547c180a61f041ca5145840207ec56751418c320b2a0f1c647008a08340f1820b0d361a5c1dc83ed0519093e12790e09347268c62f51198b9e446289ec0d7125f10244975139831237da6ebc5c71bad2d563288b54a26b1494406476d8c8e19243b6512994a604244f051258c8a28d2891c2011f51161e32b85869fb741747ed82d7211d31ee18390b50652090463d51218cfa433a3e2c2c30f89252e4a5911d8242133a88cc20316f92f2e5e5875aa22f12242c943a78be6197c1d3858ea22b08045be50b38bba14ea3efc6c10baa1f7a828c6610a4e138266cc30f0ca2168c8148cd90dc140a610d90b28bd740a42f58ecea05340a4117822b207140a6814823520a10b56347868b05120b52888c2930291442e2438d7e9cbf19342e78e5ea213192434084f50d45440e2828dfa95072a9c1008a82a1ff3f841ad8004a1570c3c16282f8a133176c25b5089a1121604829507f8cae086c84c506fa06240f483f822920b940c68188237045a4132818d03104624092833d0ab20ce15f483750ab8b0215fc85550f5802a01e259ec1fb03fa2cf2879d0f315ce07ec54e50f3840207f454050eb808a39fa873c93f114e080c45e4faf84d2030204ac02f012905fe0bf8faea06b00bc0394f638022439a735c2c505f50dfe7b190351cd5083e029802b06fe083a873c02707250d7e014802706bd226e06e889a9f1717742634e5d94ca25a40d68a1e9bd328dc51685051455375611c8e689b9f289453581ad12dd17b62be83a51baa17b23dbc05900b60b820a1c5d902850f9617083e500b21eda661c4f505452df65be860b1cb92df66e786668aaf190c5be420f80a6083a1c2c3a70cc6154471b8ef7070a48342ca43a98aae0ea42ca45358c7e330c305860912650f9616e82e103124802189c79d0f7614d2178c42907c9077617881dd06264572638c54d0dae1b7c6f4856a989f0c0415b8f8a9157014c7f4485f8c7e22aa40bc655102e1ca22fdcc710b9a313a139c1932329049e093885f04e6189434c84dc84e717fc2fd842b10be09648bb802904e644641f350e5a26a088a819c03101d2032c0b4903300e5438e0c58df6a1c3104c1ab839ea1bb03a40bd8168828b06440a281c2a1ab0f2c06e85391f913d8e09f813d1ec54306860876e82e713d40b950d38bb243f277cc3051df1432e18390b6a18f446c861c83d0ff543063af90b681df03bc0738470a16f0b0c17d50b3858a0b72858c1610e6942be1c18c6a8ce30bac33850ad88be147424c50a9827604e475f50a38cfa0b0c30e509b8e9219f4161861d0d4e13942245099858a0c1c16e4c678b8e1f1c3eb8c671bd337a40f982410511424e2ec86cd056e181a840c5d51ea70e0c6a64e11827238422ddc5c70b7537a62e38f52825719fc0954d8b9b1637a26aac5c71aa92ea62ed8ba88517031c145451389e6144a7ecc5dd1fb1326e33b8be0922b190c48a4c8f878a326a40cc63f191d14be2978819224541ee2758674a0f3010c03b47df879e17cc3ef8574a0ef3de42ba43c381c20f0a5aacb550ccd41ce2fb80c087c70f8c267507186320302836c5050e5141a6023914aa0c30224047840e8beb022c04784da80c30eac2fa8060a087154c1bf84c69b7712dc29d855307212fae2748dba97d32fa42f18beaa06b04fc09c8e86a06746ac3764977861625da816c3eb00093f662aa82050a753d667ec8c069cdb155461e482f84b20a3a136c24704d9144e2898b5c8dab40f47ac826320f10cb61968eb3105e39b2128c2471f9a1b542de407b864e01ec128502b8586402a5f0c67d0cf22f82813c3ad0a5212625e3c5d10b962f1a307c60f2245207e331881e9fa70c2c7e94fe9811e3fa2810c6950c0d402e18582fa87a7086457f42d5864e00141e982d4a00f02b426f436786ce0f9a7a3c0b31e8d3ede7db8606a007014c2634ff986ce4aba03dd17700f6097c18b4f4b8c6e07947a540fb832e03ec09a4ff7833244da4c2c02513093fa61ad802a8ebb18f43ae4fe7856e0a427f2c2b704b20a221e9d17707a53f8695880048e971d2c16544cb8ebe1fb426582fa8f17190c3c5442d885a0eb27efc655175d3f665f1830717413f5e185832a9fa73b0463c85769f973bfc26d4fb19f96181a5d8cfb117613f4658c892716e93f3e1858b469deb16e437e433789de0cda6d6cef51d8e36b48124fcd83f615da49cc63d12712a8631e8e331541028602680a09f6f02d42fc48818c7a220277acfb71de93f2e21284469f93108c2234f498c9a3d227e0c60d08dd3efe0d68fbb89de14d25d8cbb1061e2da27dbc23504523b527d9cf0b20fe08bc82e42ff8c860bfa4c3c307130d3bd68268dad1de90d7e164835e9f630c341858b5681f303dc07c863a9e333c642274fa39f4641341198ef49f570b0c1608b4e9f5334743704f5d9eba22427d2c21b220d1efe18387be9f4708c411d8ed487ff0ffc3514f9f8cc616427cec5a716e9397e1018e5e8b7715342dd4f9b861a0ca27c8c3731f213e6628b83ce9f2f0b942274f938406)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39e41178f8e874703fc0b8412d874608c473440ad8bd6144409680ac8a670c347e745118bd608dc11c822d1da50f6e2e68ab0863f036c0ae807c815f036c02380788067036c03e4017802600a41ca400f8042003c05780170cca34f4019825b057a0c7c111820905ce40c218fc0330a66096c0e0c00f00420f6a019c857002e16b43d885330066223c2e48791121a10ec48d40338a661af400b85ad0ada1ec433d863d0382250c77b80331175070669e87b10a660c7c18a88f7002e1af42d6856d0f6219ec31e808f011a008404582231142243421d88b91236347c0e083d5045a412c17a8ff0863f1af400b85ad0ada34f43d885330cf618f405b831f0a22252477b81f31a3e22fa288c6bd002e16b42b6867b0c7a200c8fb87a70d4e205469e87b10a66193463687af10ba005c28881370d7a16b42b681650cf618f435388150ede023c03f830b22423f5c89882ab042e13341308fdc8f5f1ebc41888f711da42044784831811e022c18582fd0d5a16e47fa47af9dce13543d7830b05fa16e435648278b923aba3d8c5a3002d0c562f983148e43115c491456d897e1c842b647af91de23dc42688ec8f23218442688668d7b21dc299884b0d7a005c2d1888a8d7b005c68285ed0c7a3bdc0f9888f0b5a218442688670b922d1225dc5db097515a685c91132169144642585110ad21af4390c87709d610ec43346bd9a0a17b643784f109da219c21e887c8ad315a4430456d89d6139c47e843d120d15a62d680168a23144468280170a66175425d8877111e219c33d85c90c7a2d1458381f31dee222a299c0170b522212288c017104e20fc43744bb89fa0e1c83043db84123bda18ac65f0aa216448a78ef6802f005c44a40b98d0202e405b808f0116401a00bc0170046007c0078021062a12a46ca4315895a196c62d831505c90e8e119823b1f0d0c566888d3085af18fc45941dfa31a16420e0c67d0c86022404691211a3e0a9c0f9828682cf403409e8fd4802f005c69e823b0472217442b88510f7e212a096c233047608e481140eda3b24382064c5811e5100ce0f98d1e802f00cc06480b9016e005c0578faf1b3a196c44a40c99a7a00cc06481c10172059c36381df0cb204b42fc80ed106d077e78c81de83830704057800f00f2459c67d84bb02cf0b9c0b341c1815e34f415e4167816e0c6c010822311a623e44728947060e4222064c0c9016e34f418d40c9912a032442b40ed817217e4010822302ce2532064c03301da070416b80c90baa09a2064c0c902ce250a16bc08d01163bb48c18ea282cf16040b342698aa2196c2ca914f10f10706256857303820b920efc88b0b4a21820e0c089011a09942ee8301051900ce076803282db02dc0b640ed81da22520b6c265063503b6057800f095201e2056c5331d8500ce0568ecb0066059c2c0894701da05ae05c85f882cf02e42fc80210446023c76e808d02cd00ce0108223011e0234019816b1dba059e0b38ee30afa250a0b5c581128e03b62c0808f0046003c04684a9093e24341ca83b11dd63c6c790829b08260d5c2dc85ec806700cc2c0893b128e12a40b540338042088c01980ed128d05ae2d5890c81db008c00784a9093e24341ca83b11db100ce01082230066098474140338042088c35282691dbe1ad40468ed101163a6476b82f5053a060c076808f1dba104c0448e530d4a017405b80af00fe00cc0b583af21c21e0c8ec90f724de476c9008315018e04dc19281c11d5905ae011800f02d616741d8893f03be3b620b5c913118e12b424f8831115e342c4804033811e3b741ab841301163a64011800f02da1c7439091d9006605aa134c08b1d32060c0478edd06ae104c011800f099a14443d887af23b24b240b5c39f07b60ebc1d883ef07263b62096c6610042088c05b8323019223444a1894f11c616041878ed6819309840108223017202342fc80c9025a059c2c088cd12920c3c46e41679da216e4771412d9dd216e478b40c98042088c0478f111d223b7483382d7119902b68c280ad016e0c8a056d1851d96023c0448023001e023404589511d92461c74580ad125a032473e8e4d1d0a3a4c74884cd08320d5c09683db07de0fc474683c5072504b626682f50f2245e40b540c99d92461c745857b011a022c0648ea71de20bd4096808f1e560d5c20983a4819315ec0478023001e0234045841901923a9477782f502ce0e941d18351075e3c6c0efc49f0729059e045808f1d4a04b63bf91ab02cd03262bd8089011615a43bf91ab025a032472782f501da15b2096c5690f061af487b8419031202340458e9b01da133409681df061e1442064c57b0ad2476420c818900ba01fc045829d1bba476c0648e9d04d218042c94e8b8af6023c0458f111d4202b47458ddd1e25461e05b801f029a04d2056c539011e02e40118fe1016e02bc04580ad0a5213dc25484469bbb060c07684cd0ad237743bf4ec98cb6316a4a8d18512a222f449f800f0042234c472820d061e080476441df811a022c74d8ef10ad2077c2b651858be600848c68592a3070bd47874ecb801e00841068ecb10960804442518188be10e24a6cf290afe3b6a41bc08d1dda023c7918f290b72253441b8942973b176c5ce517f8052009c164517d8bb6131a3eec5d90fb9047627e8387023a2ea268cc5c71a3145ee50384ed1405) (ReplayFast.packedGroup 6 0x1c565dc8b6f17ce432c58846fd82a63562369c04522951b463658c5c8c23171c42f45f18c86433a1c4c389049117be30890c88ab319445c285ef0eca15642f7c64d0ca22e322acc64f0be6296a036c02700d9142e52482678212275a12ec2671eaa3d0c12e8f5089a70adc1a3448f831e070a23ac4590c9a12041b4890884d709ac0a882ca88db177424b441ba1e2398a03ac07502d1105e12390aa87c311d477b41c7826e046c196411f823e071c186830f1301099e133907504c640e2133c26704be40ba1efc5391d7a3f2211ccf3907be08e472540db81ba036a1efc5111e6d0e861fd893c81b70f0487a90d680bf017c06d80c08673021414e91da856b004415a40799abe01e211cc23304723cd48a78f328573052c034428f87f638fa13ecec118f23a3a13ad135018109ce2e785cd158909c65cc8c03060e2f6a0f1c1e316c60c3c5d541e3861a0c2c5a841df891e121431d41c7823e261c4c5411f90ae25fa072cbb11eb102ae41b89a08083254c4dd8109135d006e360905080130adc0048041003621f4649815b0012329c00dc2b7003601046ad804382b2226a020c0090672192415b888b00860102049c3510741010615b864505ce33fc12d804119b60024445809300c6346a049c28b0df2470c7084041856e002444582b9008222cc3b640438086047a031c14b1135006e322815d05dd002600482b70c8a0b9a004c8bb00c6039413886d30c8e19242ec8009110a014c21d83968013191c0728cf700c6006c0ef80090126180467a841d083633b478388e88127077c00480ab056e0ce400d80e50126018c13886d304b6333c1f781e30c02134c0e38e3d083a38d20e3c41707e2389a004c06301ca09c4369864719ee006c34c8625057200243008cf1038e33a420f89ad255e10ec139818f032a1372139c6230c3e1d0c954858f0fd1071e3008cf504e2188c6788cd50c8e33dc30f85b9038e1d0c672858f0afa32ec4a087e9086a11b20e3ccf50d32187c3488625031e064c0ca8cc509ba143c66e8ced0d5213346314009856e0ce400d80e50126096c0628009199d024e3228649026e0bbc644888f027622e468d400980c6039413886d30c8e33dc02b82b707de002466a8ce10c02021401a8cf119ea26b414f8ce906a6024c09b80730dd6467438d83a102f21d0c67240938c8a0bbc66d400987de018c07282710da6006c19c864505720adc12d81e301260fc46e686011c4e002409b82ef1bf900262dc829f005e020402b80730dd61ccc38a87190e36134c12685ef1c3e002428583e0812700bc04080571ba6180471c8e3d053e09cc09b80730dd61c6c0bc81c70882024a139c64505de380a0f1c6990c4a07361f38eff07d602fc0b884dc81cb018c66681df056e039409b825b0ab10396322889c8127191c89285a9145d018e0e6827d04ea35cc044801b0c0203940ef8d97053e024c6c2841b00c5024e13e82751ae6022434c86250125073613e82751ae6022400d86990c4a0ae405480ab0c02077c6cb892f00c6024e03284210e8621dc47480df031e36242678d8d1afa2d0c69940639b0218046cb8d910c3e1a446c28351074215f4407878500c61b4447485f109c6363435482731af9006e15b801b019603146a78b4119910146028811e803703940ef86010c46187c2ec801b0af616442c783bf229e360491f8d970c8e1a6c324828f1ae60a7c43b8d8906a616e46188c1b06e61bf200dc1df0c02015c32386450036018c65d822307be36446cb8029039a35cc04988131b0a15f40f140938c02365c14f808504b610ec21a89ad08da36240bc85b9082e466200dc1df0c020adc4078b4104e21b4c45780930036003447348af902621bc3f4c6470c8a22bc0f1cc350b5230ba049c60101ca203c13882b716821b4c02b825b087610d41f3846d02f2078c7128e4719e238e46de803507e2105c04941e383c608cc6e041e383c608cc6d78cd11b3636dc14f835307e23bd20f1c3bf115d039630086470c46187c32481e3071e0eec2c780e504461fa4407cd91046635ba072c6470c92004c072446d8c8e1a6c15c85d9257e4b1c0448cf883c7077c15b85d904b60fbc21d8409110a09c46c88ccd005e11b437c86ef03c50ce632282b705ce203c0128647067235e48c6822b1b4922ee11c8e08917306448f9488f8c8a0bbc67f480f8572203c44748b3895601e2407c011101d22be457857f0b0238c2457cdc10afa36ca447c2b7111719141738ca68edb459c43e41e38c8a01cc09b82391139077e15b81e303be1db2442c6470d36192414786d31b8d1db632282e710de37fc6fe83b5227e329a0efc1e3075e188c30f8645056e18041738dfd0eda437c00981de83c70adc0f183b710dd078e15b886f0c8a0adc1d882e71bfe078c653487d8c8a0bbc6534877880224f2437c64522a91b4e01480150da5078e1d782b900f2176434d83b903c60a3c00a86230c3e1804409923f0b2117be14f85ee90cf219c81e905d04563c2a433c867046608b47634867a04a08e476a486192d2293c08489dc90bb3e8c7d9485792ee25e2428c6c71f2d17f62fe8dd11d7d20de41a89e290633d2c10547b18a2202b23d7c7af1ffa08cc75547af847208b4756479186160c345a746bd8d8e19742f5c44f0adb12b417240b98a5202e4060451182ba226a096cdb9025a)) (q (ReplayFast.packedGroup 6 0xc040f5831d0d422dbc183895505ca0fda16dc655061e1a843cb911b0a021fcc5ae875f21610926180807703d6117c35082490602279c16d84a506250b6e350807705b60c040f5831d16de07145128301061e046c17283f712b50b6e25682db06270c0451142db860201dc0f586a108be09264f3865122361fcc3f88a250ebe42f4187873516c61ca20f5c6a116de27f43428249139a1a1416d84ad140607ac41f831317c507ae4f281eb14190c4e18982c10caa34dc5074313969620fc5ab42db863a046c0e281ed05b62d645ea8dcf1a260e4c3a742db83da256434282db1eea0c343c88b4b07261d3c166861b062611c21c9c68510790b6e0d68a0684930c7425284a705d209245708b4b16ae09ee0f6883e8493273408d82c103da3d947ca82db061a2be45f141ed940604244ac41eb8582284442a8a07141e214c1868ce31e921e5c46b818b1c22179c2f481af2381059e18382c5102e14f203bc49f06020b9c180869512be0c7403b849d0d4207ac0f6813709362dbc0e281671ab20fda0f6c1e30b8e277c0f68a7d168228320f5c27b039a01dc25081ea83db2ec463b41eb8d420c0434a895f09b60c7408f82490e8a40ec24e8d591e061a3c1159053044a46340f581ed0e410926233845f0492126c5b78403038a0e4a26dc46708be252c26d88c10492128446c81c500d20cb4204839292bf147466185b58cc21626270819910ed0fde7ca900d02723f521c9c31d023e3e548068fd51eae039c2da427b893a127c03b81cd08be0c043508589093612840e2827b09020414522839307ee373c6098b250b4e406c2b3882c87ef2e243f98749140248b457d8b1d168a25ca1c9c99b17de2f146258b45188509ee18080770d4209ec24d84a1038a073424f8b6f0b1211fc1ad8393008e0bbc19689731336267c4ce8b41130509ee22f87b9111e3d8c240407789420c040e6827b070e127c2c480770a02291c5228797142a0c2c1868b4880ef1a844d083010936071413d847f16de12741c3838d093e07341748e9f016a01dc196895e84f71a8424e849f08be120425083010d3e12dc263827b0aa20bbc6ac8cbb10b9073622f86a10d3e0fbc5c681cd208612841fb8481098e2dbc3dc893d1dfe383a1fbcb8d039a1a8424f83ef0b120c045d7847f09362dbc0e283f6975f11fc1c686a1093e12742c48b6f034a0c0412d831d05d2452c196811f1faa3e54708870f0dee0a2c89e8f5688ef452c19643f7863a0ba4806811f00d20cb211cc95d142606b451641cd971a17240e684ad0236277c574823907ee1d3c9168a0c87ef172434286ff08ee294211cc6a10d361a3c34a869f06d20fdc11c84b6839b2e945c685c907de117c350869f039a2ebc5dc84b703e6131c2a989ad11a2133c28e8a7c9773172450641cd97720fbc22f86a1220a223c1ad81cc97732e945d78b8d0b920f1472d81f3124e27da5d7c5c914f52eae173885c974b17244ef4ba386161e5a5d0c45f0a3a0a8c33084e1123e06641d1428396de354a11cc28304712e362e685c914dd2e16180865d0d2a17aa5b7c48d11b22d72138cde314e5078e0f1827096c705845d2458988be147466186611342236449e84988a4b14942c44af99a6e2be2447c88f09b52d7e07f8174969f0c3c394425f82f6097a49fc5cd127d24b6070892c968b06b44a348bb82f622ea5a1c4ed1b951c86324872084db172c1364b418b52448a415c82b0ae92c461178cac91bf104c46f4951877e25423f4c6cd0fd10dee27e837a80f7469c03d4a5b818a40d20a1c2b702850ea633183a892a717644a949a189ea2d7a37ec3cb0df9262e3309134899719f426549878bb23f92417c5d9105d26062e38ca092f3190c5a249778b963d32415c82b1ef1254e1808fe692a310844834801900237da1ddc3bb0f69253e027912c84bf031c0d9409584be02524a6c3bf0a8e144c3da40938762024a4a4c4ef06e62f2a4a3cfd7166e2e224a1c7f30ebe39aa32bc65720512506290880c8a5f141429748cd8bb20adc4668fe6847b168c10d823c89f713ec10f493f89e236c249dc54b0b0d24163238904925b109464f46d18c921b42491ca911ca124861c38e3689a70c0436684d282cf059c781407981ba01e248dc63f0c82305a489c0fd05910a1e12c8286921b02148cc49078a8a1ce247ed17f06c511f623e811a91f340147e3813d1da923de328866891e308042b547c98cfa0b143f6452d924214b46b640758f92402c03a8c7e8ad7190c34486870dae1c142b548ef8b9e080c3e387490ad745042b548dd86163cf45c487970ffa14b446e48ed861623943cb48dd8e263f5a40bc817102a206c3a4875f0e26237491648e58a0214b45ae81612181238e32a830d0582190c33b86a70d0e1ba475a87550ede1c442828baf11bb3f5c6ba900a91a334745c448cf89da2512466c20b041a176492648c78ada0b9a1e4c3c9071d22fe0be81b28bff17fc46748bb827e40ca45cc109142d22ce2bb82d10212280a457c5071bd9006e838801b20e522761c09098911f05c40ba819b099d222e01280291dca2e741ca488596160dcc586487d9f82446a43bc31b09c1217e42f8bc1061a2e8a42fc307061e2fb242bc4151919203e2d3866c8fd30c042ec91088f734474669478581a61db6024809e8e6719847b7471b97622e8238cc5050f71) (ReplayFast.packedGroup 6 0x8e407781210d42072413891771446283c47189f884e319dc13884ed154109c65018a1711da26a211cca0700ca0c0403a807701de192c331812114d2299466c89f0824329ac53f8be113c6233c52a406580ea0c04077807708be1a8403284dd0a02048411c8a7f0f1603bc34f89e314d628445128a550cfa13b446786a71a8e1c2c583860d102a07cc53c8bd710f209c211cc1210d42117c03284dd0a0201d418080ef00ee08e4250849d1b9e18f422f8a6b13c62844512896f146e19f419b8a4714fa11d408284811c0e0da453985a71c1511d69168dc30e9d0d8650889fb05cb0b0c3288d36847303bc53f412180ca01d418081210472288a0b3c167141d08e6350845f00ea13742808a0f097e059e4f0816713f10486090830113fa0484180812585b6279a090c6a108be019426e8501024204945d18af2824b048403b88dd139904863508121024a23b470d89e4824b1a8422f806509ba14045d18a06824301dc4d4406580ee117c35085f502c20194280851b0a3e04840b8801905ca18f41b0867704721a9c40a8dfb0bc2049211cc075060203bc350823913b2281c50d8de3190240aa11cc64d08be13bc23a8a150726128424e84811c0e08e41b48a1d0b4e2424510447589da11d44e689d5168a12844aa447589de193422f88ed22f62804250849d0902381c11c83691412169c4848a0c86c30b9434d868f08be019428f83a30c761524090830101de01dc35083611c1a29ac2768a55093a12047038a3706d229cc2d38d6086c30c040778a11060203bc512830101de0d844f142718aca09c21b0c67d00ee0c0407782e50c7a200c8fb8161039a42da172c075060203bc53f80650a02058403a830100ee0b942508a0f144627848608e2f14d10b9633b878b22ee1a9c401881523ee283c511830b0c1e402a0e4c9e1084e278a032c45f0d42133c46c8499127a117c46c8499077e1a8446c8d53060203bc22f8c9b039205bc267849906c201940b0807500ee17d434f82e5122a14f423a858b14e117a647288e28b17162c2f3870c8b172f445fe81eb18d111d60778c9b0b1629a423a8bd517fe2e4c8659113217111d67d586a11e7a2e2432687f31a6e1d7c08287150b4e17a48bd847517a517a60f582db16c1162e07784bf0d42162c2f38a0f13f2288c53f88e502cd179e2f3865122361fcc3af85e91422432c51245e98e6a386c4fe45e793ca27ec0f589e68b17200c33a91f70fea162c79e866d1cc23e722c5c58b16ae1c6c85b458b941e1cd48658c068a7b1a7c22f86a10bea133c46c849900ca0d840e4816f1aa60b944ed830101de0c7446c816100ea01dc22f869b0d1e0b9c6bf89e30a7a2e2421387f315ca2bcc580875f0b130c1c735453d95d62c5c2d58fda884f273446e89ce85cb2e742a88fd91156131a0e4c45f0d42133c46c8499084e01942fa869b0d1e0e8c1df8d530b16049634a869f05c903be3508695024901d618086a10d2a197425280750a3a16241514075839201dc1808075139a0c0403b81c900ea127c321917b142227f433b88030ea627941608ad3061a441c11485f080eb1a7c33e849f00ea38044f189d9109227544e7830b0c821d143b390cf10061adc3aa8815035a47dc37f89cb058a14f432a8891216a0b7c283829f01de085a03ac49f097e12b4321867d00ea28e450b8a4b066e258203ac2c30c8619f46488d4710061a1c75a8791217a47dc389810710c2042441a865312b60c2c37486ad22563f5c0c085e300e9072603b845f06021a8434a869f093e12b42528c9b039217a4391873d0f220e4c2768a6b0eea179c91687470e9242f48fb876f205644ac0b082a709ba140491a86b08f230b0c6a38eb503e621e41008d648e7b1d143b7895513c6276439e89ce8e8b190469086a68e47275432187230d0e1c4c52a8a171496258439ec30b224d1c8e1c982c314aa292c4b085e7035a1d2c0f98879040229322f4ca0322f6273432081ed0e79072634a84a90cba1a845b784a511b6117c2fa869f1aa6140428f81c9257e24422f3c393061645ea2dacf7b1cca08ec7b8455b9ef642a47de44db8746156c0b84403858608044c04393942e13b450d4239946e284c51a8239128e27fa172d2bf0c0d09265fa85e317ed07ae48e902a80ef0c04350869500ee049628e85b5054501de03b830103d6092409281cd860e45c2092c301039a01dc0f582e50586092418e86a116de0e4c0d284030a56144c46084a5094e0584174811b216e0fdc7ea8f950ec202ac0be81250fea3d5c5c484db08022dea201c0770806292c03b82490726100c52a830103d606b44b089ed095a0b6c529440387260b94180807703d61a1425f84031b9e12b41618a7f13f620fc67190b91aea250a201c39305ca0924180807703d6117c25f86a1080606b42f390b702c21374280816712ae12b43cb89f88bcf0c0403b81eb05ca0b0c12487610fea136c4ab84ad171227e226dc75f0ede1d84391910f08e332a488382290651100e16184bf13e2059c280818116ba058486587610e22443c391881b059a3f7c4488139083a20021c9c30100ee07ac17282490d0a117c25f86a106561dbc3b9875f0e0242dc0b0851309ba14042988a6b02ce27c2172c9cb060201dc0f582e505b6278a172c2e5062712b44f042e585ca12944f042e58602071403b811b0492))) (q (q (ReplayFast.packedGroup 6 0x1fcc3a48167059907ae85c89e483b714cc5e04111908e01944eb884b00ea27644e68301139e3954085866504f6278c33081db038a255417781ad03d604420edc06513ae042c4e590b90fe61e740ed84a113a907ae7b9849d023507560c990508223099c34f81110fbe168c2d68b14822320ac2d185a91671042e08581111395042e08883010216279a0d7c64f0b46199a085c10b093a04440d789ec839b1eec3b781ad049a449a0d7c10b022204242558956821707341618065047209c4083810b03aa0c2c4a38ba31712141c0f5827b035206bc3f987fd010605a4438875f0e2645e417c91112255075651b8a610896075453985ad089619b441d87f303e61e7410c836908da154453e888114f107562d386d91685042e032811113de09c4085810700ca01d40f684a11b160734161867d0222112c14d866d10761c2c3f981f30ebe1e74239821906d2159c16d836b06da07544fa89f30aa211b20eac66d03e61fcc31e825b0c9e22043f6854903aa11b443f86210ba50b6e517846d146615444408a3085371a7c00785ad10560a1e2d18a3084f714145d1427183da128408889ec84cf19b43fd87010d2a35b4126cef90a6108e60f684a100ea292c03a81ed094228b40328d8b039a0b0c33e8a57089616b4336870b0fe61e7410c883b06d207cc2b38a6308da299c2a8888114c907b60e6867d0c7a019435081ed04722d140d6824d04ce139c138832b192e35b43b387710ee6158c3fa8701145e29cc29891330a020f3c5364271968a0c14138866d2236193c13d85a7146e15d4518427b94e615d45364271835a430a133c1050a1628ac52c880f08ae12042d387f306d21f1c6aa8a5c849b08e40f6810500ea019412682671b16139c2778e071475099e0d6864f218d09360d68111020a199403a8065097a27d44f786a108ae12041808075038a0194347855105de41a4390832d16be12347f59015099a323c80942398222255a0f6c075022227c20e6c9e502230734088806500ea459450289cd164219ec22589271cc20da42b3855703e628242a4846c839b0c0408889fd00ca01d48b28695140e280c2508959217206b43fd879311ae1c041828a110a62198482881cc83af153c2c341cd8a0221da088c07500ca0c040888e490cfa19440e68a19139e112c4938e610aae446c0f9855f0a921fcc50e879d185211b20e6c3010222285c350830100ea04440328457144204143288e490cfa39442e385c9142e28745d98a1482230b14328825b060e073485c879319c61fcc3f887fd0272039c0be8e110ebe1ea43a987130e1e470c85a8e6b05ba0ca48f187090e4e02146ba829b03ae033c10b824d03660f5c27384d1089608a44938110839b0c1c16290b90f26338c3f987fd027206040738e110ebe1c4c8e190b51cd60ca43938085052635d406782170a0606ca0d5d1b51c21069e89e828683470cac59b86e0824b04942634165906e29520b1c0dd088206da092cb65040e12da077c077126101d6253807480ef0734512830f13cd01d6295806504b61294251849b0f1601d403b86a501de069c326911b02c61fcc3fe896312c22564412882112ba04943af879d0e26072410c810b05860c2c4688947225605941b580cf0345069e52f812114a6072450741638c9a446c3f987491166058c8b5827b1405058e326911b0ffa1c4c3f9875f0e920b0c185922d03d6251c5d1912b05f23d24084850b02c606ac28484c10532074443484cb135216cc48640ef93ae27844ea89d10c9a446c3f9879d04320db421e89d280ef01d424d84a3094a019434a807713ae278c4f089d5139a2744330851709c203bc335864f079e2772077c95501de0c143fe8713065604e467389ca80ef129425180750936019434a81a714aa280c52989610cc2145c27082c3060a07b403b911b0ffa1c4c195813919c627b203bc64f00ed07b63de864f079e293a0d3c52b034e297c4b18a050ab2099c3de41a789d2069c13d8a0e834f07240d3812083931e940ed41a7858613a4295883f106a042c08481070cc2145c27088251042257418280ef0fe61ff43a4879d0e260b2c10c832b06520dac067875f03470bec17c816303a21f8a077d13300ef0f3c43040758936129403283011432285c51189cf12b613a46b84065860201d40778065093601dc0d18a25144627f44e7895b058622e462841a3894e019203bc065094e126c28981610a560c0407784bf00ee069c09281a303da04240f58a54834f01dc03284a70a260584295830101de12fc09281c90347278c4e68849108a2e241858ba3128e1ff47a4841d034e06ac38981a3053244aa0e4c30101de0194289816100ee0d8462881eb02cf0b044f2412592de25540f5895880ef01d4032849b094e128c289830101de01dc53f4121a25225b203bc11b063a0ba45d8896d1f2a23647ea83f70276150415a8f0280cb0c0403a807700ca198c0908167039219dc11c8125084e23744f28a0b061a398429685a1093a27fa092c1c9060201dc03a8167024a27f211cc1c9060201dc03a8167140e0b6c4f841c9860203bc535830101de289418084bf00ee01d407780650c96059c0e481cd142107264f18a25142227ec33e82c31cc21ef42f387931aea338a0b3c0ef14fe29a435089e1144612fc0b38a0f0bd227e2090c0650cc6192c03a830100ee) (ReplayFast.packedGroup 6 0x139c62c469587b634f451780550c92176486984e5017627a428488f687b728d436080550cfe28bc35285c50d2a1a841ed46958cfe1b042e685c50d2a289a352ca2f222a2742350c30305b51a5603282da8ce3168c617466b8cc22cc2325ca2d09de289a141c51d050505b60b685668c833fdc82891368c670da4307c4490aad18360ce84988c17126c02a45f1a2e623c20c1c2bb0037262c00d40038006060a077c00301dd0836001820c8bd3000c4a74125800604922f3c0031259174e001888a817b000c05e401b8006006a2dfc003159916860018c9e84eb000c13a459b80062d9205cc0030171162e00187de841f000c1074567800641c21e1c0030785159600190728ac7000c7f4455f800635422acc003258d037e00180de8a83000c95f453f8006269a29ec00311d114c600187e48a5b000c88640c180060302015c0030055144e2e38a328a17178418287328a13166c4158a3089b71f442c344d186e6263203acd8f0931015603a80550cb22504322867f09a213dc22f851d0e820f3c26d8439127a0f9c24c8027095a485a268c4d100e9136e0cc817108ca136a283c373144d015603a80550a0713dc268c51d0a05015651480750982141c517851d079e02ec48d84d10cea1fd402a891b023230dc1958dd680ab317c6068c2b0b5201521edc5cf07b5141e03a851509e6140e1e7828289a317342e38c0e8507198414144c189e2289a23ac4ed145911b62ef90fc86d72f5c3068e5085ef177c48c405589e20dcc1b5860b0c1a1f3402a427f927e1d6a03ac00300ea09fc69e898b087e006a13fca2900ea175c4ff82f71456112c48d8a2f01762744518827f13d10bde00190770aea02dc18d427f8a96352c3a38dc880eb289c514800305ee246c278807506e611b42608903184a11d461190770aea17641828ab504fe11bc30d8cbe84ff1e8436b8f9304fd11d62608c2506e613c42cf8dd688db2edc23a8bbe80eb30842258075079e14048668c3080eb308422584f1185e30c42a7846d00ea343a236c3d50b9202ec68642f7944e246c05d82f7184230546138c0b0b9a13c433a87f50f3e21f217bc4d1123613ac17b85cd08da306c4808c1d07aa15343b582471566140c2ec882b183111b62e680bb08d90c2e1ea830a8a0702ec4d142f789d6134448d80bb182e30cc2258c310b920f5441390cd0a020f3c617864f0a9e0bdc41944d197762edc5da84c186e617345f5447587aa13ac1b9844b04321e843cd86df0f4e16ec7a084d088db112c1b984f117ad117685390a5099a3fea052c0a51a9201242404119983a3e4461940bb8cf228ca058c66116ba003607d8d5280070034254800280330d441ba400d8006127422084ab017602c40e188230032003408c8670843f192427c821e885713d45e144278f5e400475f822b2011107620586a287ef19ec83d43798bbe0a42053c0a700e50dae2e6894886c31724385433783e614fa195c32b18de16ac61a432b8b4a167c61943298c6e18b431986391a050c4e2aa81e10a75006e00d90710e650c2e6aa82fb97f616ea17cd16f14c50ba68a2914c841b022c3bd4189810a02040438f4e830711742404045808a08320bfc17f030605f40c48fec82ff05fc0bd81851f7105fe0bf8fac85cb10ac1f340ef811a43a203bc0ef00ee284216ecd1d0ccd0b6e32487e6859b42e485f88908537167c2d48a7684f707f47b3427189e228a2126ca5309e229120e4c19d032220248c741258bba04947ec837882cf08046e481118b3e396203ac50121990196350806500ea042c0b3824d02222e1472b8a69141e29dc33e82c304e2294c13d829b020a0724916429b853629c42e38a7a853712844b681ad141e381c5228fbb13f21f0c1838713224d09ee53486430d6e1c0413d8a711d6a04142508e0712da3efc522427b8c8619d438f8a771efe152c22b849d090228d41b485be84e32e140858a0f0cfa01d40b38a7700ca395c126827b04e229c42cf88f084e309ec5c2810b141e19f403a80651cae093413881f31a8d09ee5c2810b049a283c088816714ee09ec0f9857703931d1c3a981c884f72e14085827b14e209c613886ff02162e140328a5f0d3e08641b484b684f709c437f8065170a042c52f844b00ea29a42e68b431a722912138c759170a042c507811102ce29dc0e4d07f13f10446032830114320c0408581c90222288a0e4c10b0602288c180824d13fa12b440881c884cf0c1c3f7907e849b2e14126410182ea45a44218101004e02fc1d68498849b042c4f041eb833645a20b3c06502ce042c52f81eb095a258a0f5c06502ce042c52f84a914560c0450c807514ae275c50282c3026e06b403881c503d62964100874b060e27ba0f5c13709521a7c43c849f02361b4c2858e6482cf0c0403a810b03d609342738167038a099c50789f912da0ba418381ad224e40343b9831d0e022f7429842678d2a0c040f586631f2d093650389d914d2259424f8a4b047304240e441eb80ea042c0f584ad14d107ae08583130602042c0b3869f095a2254173882b141e27e4183831d14fe423c2828f5f046e22620b3ca23095a279c4e7895b1a16044624f8a16821704440858167245a1c143fe90bb0222059c08582e503d612744f441ed93d617344f941eb8216044403280751b1620fc0b382e513d9059e088810b03d6)) (q (ReplayFast.packedGroup 6 0x116a2f7cbc715510e161c28a3a8ac318cc4f3445b924e0da42b0860e86cb116c1b245d38c86428a24ac66309290cae338832a812b031404a45258c1217ba23ec0210ba5116e330852486fb154c1be437b88b60dea0a7c14f08f91e06321909a8e33139c38c477b89da19a23b8c301130d09be3f3826e8c2319e430845ef8d0617ba2e9c0130ba51d6e3d8906e853b190c6a541dd853a07723abc67d1a8d1cf650e8967035a298a319c9f1035a255a313c75713b117a616089768b5319b43f987490f8e19e42a686331aa909fe0858a4304fe29422d1c5d90da115968508f150766427a291c37106de2662234c63d0a9a2424234861c817b1a0466b80bc8a1b27b427489ee859b178c1664435820a10aa1deca4f09da29921c2c4e714790a6e3ad8a4e8413275427889d283c329442788a428217078424e810a838f0e0c72d416f8a4e1e02099c6510c9e2e52085c1e10886042c21a81e0823f0c042ec877b0285042e10485d903c2003c085811f1056110400d8777060a04cc1c2816f0bd20a6c3d387930b462e520b7c00f024a04ac21d802707ce05bc27f41338d82176400785410aca181a08fc20903c20ef422083850cca0bac3b881c5001e0494008846522ce3f64111811f038e04cc2a0885c823f0c740e2811f0f4e4032232cfd9231a1f7a1dec209070a1994175877107790ca63138328877b1994175811b0fde0c747ca85a91ac90e1625581e08413078424e8208857b0ef424c420983c20e14104873d08861754360800f0cc21ddc15e86070faa0f141df850d103a31aa0b7c4650a4605bc21c47778d8241442b287328e7b0784104800f0c27110c00d438583c211041c287c315821cf43bb86130f991dde2d4916e8e9f172c626420983c2110410483850eed17a62d4874e8413203c0f088230706396c8578555070a10ec10484e50f2108262ea85e90411203e0f083850876203c3c847cd95821f32411c3850eee0e143e18c950f233cf42d18790904327ac2e489f68e7b16a439e481b958a13bc56848179e022c9c2788b1c902b35744f6480f8b523862404ca4d09e228fa400c801153a171c54f48018b96173c5cb47ef8b52078a3f3ce2918891f964f584ef13e11f6e33b8679173d0e160f083850fb51f8e4f684f113d51f7e3318d3e8fb71f6c0f085a90876110470c47db8fb61f7c2e585cf14dd1f6e3ed87df8b5227023edc7db0c7a16a43528675221e398c4ed46138ca216a430947db8b5227ca3e6c5a921e625e457347c388760782143c5d10b922b620f0c5ad03c20a1a3ddc36906d507860f085ad0692154485981f313d2249c4e840d381a60a323cbcc851f6107860f0849b001e0d242c585ad03c224843dd8ef703e6192c3cb89e88f771eec55885c915711eee2e585d1181d1e5e05d863d10061a1c8fb87051952277c5438b19082e2bc216dc5df05b51e2e66f8ec48c2f128417546138d4a39421b5c61306d507861a4800f0b163bdc0f981e10c2e2e242d687f30e921f0a0f0c34903c23bdc0f98e3706d2003c2c5878b0b5a11d47e8864d17121e5c3f9861b0e920b2c4e8478b9fb23bdc71b8053087a46343dd4617965e249c5c141e18f16003c1a4858b1dee185c71b80530aa208240f08f9f0bc216b45f28c1f059a2db2309c61308dd1ef62768a6a817b117c05e478b86923bdc0f9800f0b1616b43c58617183e2db460d8ab30f7a1f0e5b68ca916191ef63a391f7082e2ed23c5c3491dee38dc02985d50f79185e1a48ef71c6e014c10481e10b5a02ec0f983690aa218f47cf878b0bc211d430b892713be2a1c2e5836a8f7b3f6418082b7231a44f414681b50ece1eee1d483908c2f27dc6ae89b10b9627944d8824717ae185c679478ba28610f43c547b98ef60a221a4c5a90b5a28ba0dcc6cd068e0d240dc852c82ab053c0aa834888f3191c2b884788f5f34844ea47a78b4639723d2c51d09ea354a3d1c38722f91e8633b867918e90cc619887a28eef168c53c45e980220e343bb90430c8e003c26386350c5e18ac2f441a79fb2069c25b407b80f600123cdc1a10a511e5e5cd846e8f23270c2e88a408f17175463587db0a7511e623c863a8ef7322c1464777801e12dc29d838d0b351dce31b87728eeb1b4c83484b68ecf1b343b3437d86fa31aa3b9cf4b0a751dc62a1800f0edf424c2f384d28ed710fc21980c08ecf0c0420283988eb713c452045a78b4e1dda3acc4f30d451d3e2d18c008e8b1b342128601088608341a546a58cfa1a9214dc66505351d0622b84988e7b168c63246718b5216b4338473588b213d43dc47298a5a181a391c8d923011c7e05980b50a511c6e18088cc80f722c403d458f886a163a38ac69f2041163e22180c0892b18d424a858e8e1b00248c743f787ee292237fc64d09ce141456446e98d3a1a4c30345e98bd2120236cc4ef09da30ea35bc67722751ac633b867918e51a9633c8bd88983118405e447588ea28a2138c4c104e23022350c2c11d111a5661684ef181d182e0f98f5c8a671d4c7624513a0da2f3c284c305034a313a1edc5c718e1058618790bd23ee1ca42808e6b02c205ca0edc1db10be2d6a0edc1db060e14cc5ba405580aa127c51a8a2f0a260f6c69e86950c1628bc02a80bb0d4227a44e889b718b2446432585d70a111a863f48a2a8d2b1a543058a2f017627a44db8a2d13a2) (q (ReplayFast.packedGroup 6 0x2c0d18315026e06a403285d7087a194433387fd0e261fcc3af89d903fe281a0d4c6510cf21dec33387f10ea61fcc3a4807716aa06a407880ab139903c63af8651058a162428582df01e2112c3c6431580ca175c3288679062a04ac27284f70cd2194433387fd0e261fcc3af83d318f6142c0f9844b22ae275a1e9c9cd14162814160893883ff14348ab41a3894204dc0ff81a2853b0ee476a41a38ca2199c3fe87130fe21d4c85e87f30e9221b44ea8a551a260c347cd81a31122348c7ef41ff80ca128409b8315025613dc32886670fe21d4c43689d5149e29241609157110207d40ff821b08a60a72005c1d703f200fc1e9843d0ca2042c33c84a1001638a433443d383f210f4085803f03f2075c2eb80650ca2199c3fe87130fe61d7c33c84a1001619a42e38a0918f607cc8ab89da80171ebc00582f883af07e401f810b03ae128421e83930cf226d4124c5cb0e15075e0fc843d098a00fc25086790ca2042c1c9845b095e289433386690fe61fc43a4879d0f5242f412484e303ae15ec71b83e106d20f4a271c5e30b5e0f84580882915fd09265f88bf30492440a257c4a10ca2042c18a84af0cce075e3fc86dd09c6075c58244e38ff21b743f9874903ae0f82257c6c10cc20e4c2f0873309c60c1428084af0cf2194433386690fe616bc3d4853310162bfa299c7f10ea61fcc3a483e104363b12257c65115fa2fd4333821b0a661fc222dc4c500ca07e427b812b021600fc32884a1072619e433386690fe61fc43a4875f217a289422d80770d59116e2d885e321562bbc1f0cca903e63bdc50f424995fa2fe41f0824888a3153c2f1858683f300fc25381f887ef17241fb444d8bb234b214ec45107c907e632881f90cf200fc09b810b06aa325433485c913a642e43f887530fe61d2433c86510582455c68981f300763bdc51c810710ca29040fa854f053a086c22683e486ab128401f41f986aa194408581f90cf232545a6866883f312bc51f90b90fe61d2433c86510b8e242422d81f8895f19e42e484af11ee15a42728e010b523862257c679095d15a633c8df511ee205c00586328ac313bc334435582160d52286c1f318f5142e328863d0ad216cc3e444f18b922a8a257c5c909e223da232c9d309d6275a166c4591f9605ca01fc03f13ee00fc08586510cce0b343f9874913be115665481fb13890b3601f866505da0b34032810b0ca2199c3fd87010fe61d244ef8ca91a2607cc100810515d229bc08e85dd095e1152166c03f144108fe1008ca8807f00fc4ab810b059a00fc23289b1139619b43fe87130ff21cc4156914703f608fc09f882c88cb00fc0858465047a272c01f850b0d0a35c44f6450b821600fc33c870b09ca205428686cb0d02019448244658cca0bb423285d90a1511960e2866505da00fc2b0810b202d0cbe2e389f2847b272c11e89f2859b00fc4f3423d8a9a171c1008cb6845307cc082811c81d7154439040ab8ca232a437182291d8900fe01f810b01d602ac166832f12aa042c32886670ffa1c4c3fc8731135e212c4e882ad00e23e6c11e89e30b162772197c0ab065e194433387f30e92344c731849b00810b362e080ab865e199417684650156255405585d513a201c43ba8f0a8157194433387f90dba1fcc3a48ca91a2607cc77b849b10c2153c2c382cd0bc216ec3b280aa8b77228c3b28a5488cb194433387f30e92273c2ea84650a17019425744659a26204445c8988865f199417681c508ca17042dd81c50ca2199c3fe87130fe61d2433282ed195207cc77b850b065e08a411a90051d66088c009914a8b83194433387f30e92273c73189b488cb071433282ed08ca07cc2e091570b75170623281f30ca2199c3f987491952273a232c665097a3bdc0e285d50ca2199c3fe87130cca0bb423286310c4e019419785c11ffd18c60e286510cce1ff438987f30e9219941768ca90a160194318450b8ca2199c3fc86dd1cba153c166821b0b0e373c285878a8c630cbc2e0c2a704520a2491f900488cb273c32886670fe61d246898105023a0d56709867906c22852075c4a3007e042c32886670fe61d2433282ed038a405c23280eb0c4e32a46898e6303e6071c02040eb821600fc23286510cce1fcc3a4867906aa07cc2e08ca92102213454880ea86ab19e40e3889d06aa03aa232c66505da071480b84f903e611942e091570c4d170633282ed1976170227cc3c51cb512be27c86d10c6212ba01fc6510cca0bb408586670fe61d2401f86711aca344c4ed46718936071439e90168c671b64629463180d200e201fc4c50216199417686330cca194433387f30f8e388c10086310b8e19e401f88f68c630bb431846338216194433387f30f8e35542e387490cf2126c22d8631838a16ee3139016807f10f4104400b8ca2199c3f987c71c4635543eb85c70fe21d4c3af87490cf22514665803f0015131608586510cce1fcc3e38a1d1c4608044e744c3840207f454244af8da218c401c8481095e3562234cd7505bd09fe13f8a6e88ab25ac5338fbf14850d562e585c9155907e670088f681d719441c98668807f171c85c87f10cf2194416084691289002e01f8bcd0a9a19e432882c11a2607e42ab87b706aa03ac00586730e76115426184c50b76227c2c4829f22b9183e1d98f0a88d711ac44046099a82274222dc8f709ca) (ReplayFast.packedGroup 6 0xfe085827308aa0824700803e84130c042ec82b70286254c06882090da248fc2f283268413082401fc03f13a511560df89da84e7042c0df84550aca1584139827b0b62149440d856b152915860df84550ac2159437087f31cbe19dc70088188ac306fc22a85650dc21fcc3a484df0cee15842f88a888ac306fc22a85650dc21fcc3a484df0c9a19dc2b082e916fa2a2a2b2c5650dc21fcc3a485c10b522afa2e0c6e10fe61d2432686770b8217442b082e9166a32a45c745c1959e13bc54e8677158223da2ddc74d1b31115622a85bb139216c62d888ef13c516c63f985b08b7711540df8565967e2e642b28ad68b67194466045b18cce44643814455893606fc37087f30e9211544e084df0b621d7222ac6e10fe619dc22a85b11031115640484550eb916c68b982088b532c7c7318b768b1306fc539457d8dc21fcc3a489f31ac6276a2b4c0dd1f61137e2e785570b9a08fc544446f9b2236f41158cbc88d745fc6bb429b8116023c26f41e183f63ea20e3c4250bf106fe73681bf0ee2002a0dfc10b1dee071c0df8ecd0cce1fcc3a48568837f39b4005877103c2071c0df87e31dee042c14d83691cb50a6e14d87f30cce193c4fa429b8e921e742378f25136107864e581bf9dee39b4111800b037e0a6c0f08a90853706fc08581c7041216c20dfcef71cda088c00581bf0216194433387f30e92398c2d481e1856e254c06880ac837f071c0df8c950216194433387f30f3a1eec72d41bf8582194477b81c7021606fc0f0829b08d634d20dfcef7038e39b4005810b08823cf42c486510cce1fcc3f887530f3a28dc53c8a4706da086c2b2857d1d8a27240df8305189d16263b885878d86262c222816c838f071c00585870cca254c0a182b7077248fc30b8dac8b0f161c4d885870b7616244dc84ef021616cc47b45bb8b0e16a62d489b88b0f042c2dd85650936161c2e885cb16f116ee085849b1c022a442d845b98cce1fcc3a48e631d1e1f9430a86688b6719e433e8aa88b0f19b489785868b6318f433687f30d4e19e44ef45a98b9227122c4c49b137d161e0fd8e630fca25e22bec96f13c623d452a419b833603022b4c9d51376398c4f6456583f6455a1e9c6cb07a5156e36783d28aaf17342e78a988a932f142e88aa689e317bc5e384f08a67336454c450d934a0f544ce450b829a1262283c67f1ed51406353875520fd13ae5a985fa89d319fc0f744e383fa0daa26dc59f0a9a319c26d44d1a0023f0c09e8ece898b038c22344c1817e05c2257c45f123d04661f0811888b718fc3bc437f8fee485c270427986fe3dc4758813b1f69041e31e86690cce078413c87f5020d09ce139845a892f1ef452a44698b9a1a1a0d6ca23035a29a222dcc4b0ba22b5a170cc3718220f5461341ff85c207fc73c44558ba228fa21ac4350ac9114e2228916889728a42838a2e886b10d478683b5213910d61db83b11e1d103e4c784d113290fde07d848d02e50eee75983bb201d0f9633b86aa87c30f8462a836d06e231221f0c36f06e230fa095c4dd025610e21e9c6810eb10eee1d9901086d718fc499435592c213a44b1434d9c66199a157c5cb0cd1092e4c889970a0a264a108c17b02fa092c10882ae868f232c01383ea865f038c1dd431592b20c1e187896e85f7133479642e18ab604fc09e8f6c85bf086c4b442c5903e1304015427f804e0e5211ec34d0bce0d1a114d2c51e7620320ffd0a91d29075e0eb854283f313f420740c981923b6c2be8ee283eb25f44bd897112fe172c3ae41d799f61dba0d4c405068903262bf80c883470ecc835412b87fa26b2091c2fb1c45047608e812b0762048a095ceeb1e4216e478d41239e463ca42dc8eec823b3cb477985b91e61045606e807c822713bc2758a56820f0fdc51c407780aa2c6201fc5cd0eb9002e01f800b13ed00fe01f84a7024601dc083800b102a042c005803f070e044c0f989f109ce272c4f784351059044e25d811d1752044c08a859a8247002c085823c80ef19e408580770e16002c2e589b080ef002c4e5810b0016041c1aa812300ca19b43f887f30f3a1d244f6807708de0da471b89f50a9e279432785d280ef186c22582cb13de07cc27b8ef7025627d44fd85e300ee1caa091c00b0cf2042c197870a820f002c3f2810b001619e4410870a80eb29442768a668017002c03a89df0ca2042c33387f30e921152078d119138901d6328800b021606a433387f10ea61fcc3af89df22ae07cc1608d3500ea041c09185df14a2283433e83070b1223cc078846882470b04328810b1a6a08a44934107801629bc328810b0cce1fcc3a4823f13bd02ae33e88f680eb068c00581a90ca2042c33387f30e92277c1aa868303ae17746899157007607cc16087f10ea600fc09b888d14a203c40838ef714ba29d405581f504363e94255845f060a0b841f28a7d0e66048c1a786610a3a01d20d1c00b06aa0784521800b034629420ebc00b007e1944250827e8353002c51041a38ca2042c33387f30f3a002c01f89df1cc20dac1b684ab0175000e08e838722c6081c00140f188962c842ab83690a92125a005c1d7021607e401f81370942002c21e81a3137626fc32886670fe21d4c3f986790ef603c44d941a38ca2199c3f9875f0cf2172c715917b11ed03c63af83070b1223cc0bd80f0801700fc0fc81d70216))))) (q (q (q (ReplayFast.packedGroup 6 0x32c01a802f00e61bac37691b50d7200641ba9057000e124439f8fc6805f049c7a281291daa031402b8081005e401409b80e30a8a070c06a81790326414c0a783af077e0f1482b858920aa0d441cf91d923b60a9414b905f0c0241320a7c02f200a038c09b8545038636940e28da902523b540c88fc702763e240a78f470bae0cfc1454129826e226a093c02f200a04dc0718e3b02523b5402b913d20aa00bc80281371b5205e40c78195032606447f7905b20a63f1c041813b1f120a043c2904d07de1004066829720b20d4c20a91d510ad045e24d811a80df124482b402f826e00bc44d8ed4805f045c7a28067034a0b4c82d8181027e3e2447c80f3019604dc92580fb0922415c2c482d506f63fbc829802f0102416c02b806f0fc241648ec833923b6412414b82a5209a049c82f411780ce069409f8f89009223e40798137022d0dee8a49054862f415417cc3b720b90bde76a905705e30ed482e42d5a2923512169c48d11f10aa6244905a854f06040be905b091a3f1a071c0dd1daa038c145cb11209909f6189918c84cf342468386a283c307ec7e941678d52411203ac7af02ce0be464a843b08ea20542d58d1900e9059e1338c9509ca07848bb917b1b161a043d782f706f6059c24b881500ea105c3b0910f1cc5078613384e51b161a04366839906020dec3d7917b02ce125c08581e084cf099c005917684cf059c24b881507260c343d782c1051609f41bd917b04ce0a9c38a85e10c16069a145cc9509ca362c3408f5a84cf32542ed88150f7e099c0f988790779059e2f6816705f2162c2728d8b192a10ec14141678f5e32542eb85ed10560ef4342816722f5091e3048a28848718bc2ee84c7070210243478243015e4692121c3fb00f5084610882d2844f139c29742139aca007409041f789b20bc20edc6fb07e60fd420a8087018e0a2c0a481b103ee090c15490c480df0d4c1f888570dea025a006c4f7001a32c2014c59b22f9009e1058d910047008c59e82011525008e59e8ad4800300540138023005219fc3408001118a01bc8c682f300b6076c00283d111620c748a991f104b23fdc0438327064a391416a914304b647a429885a1100a0f648de91ef082a0aca0edc015004e00a41e6856308220e6c1d8822080df00544628039002a2314014918d05e601bc109861a80df005446280290c4e463417986810c5e18a433f83a9235e0964458806f044e0c5c880841103b60bd42ca8581056e1abc1238ab68753189c00a88c504620c9a109c2130751189e00a88c50441186e5a3821b177915660d0855884db122413442518b9609420a8c2ad03f609b40a88fcc8c2b18fc3218b12840f27e410d8a768057081c102802a8bfb26140b845fb8baa2bb20f2c1e5122517c62f885fb1e4e08c476d45fb847608bc83545f1a10e3bec119904e862b0c544ab45ef989e0c0406945e780ba021c20991da8987130c58181fb155d1796254807d229602cc00881348ba7174c1d883b71d710ffe3218ca487fb0ff41ff45d3a0320ed475b45c1a47e02b22dccd7713590b7e16f895684ff004413f427984f207fc09685fd047608c409c8e828b6706fc2d8c387213116a63498cc68b13415c20c905a81a7034c3dc45878d0213dc17b4565930a2d9a167c2cf0add15861c790408aaf08040fe8a8689db080449a437b89da26fa036c06d06f514fe1b88b1a86d7173c101836a8a4b1d744ba44ed89da26ea271c0bf0bf10f8e29083e2889300a43e9403f841600fa0dec5cf09c5007600e800a81e3019416d401d821603c400e85250c9213f40de85df21fa2eb400e81bd0bbe149427e864921fa03c42ab853f0a9a19e448483690cce1fcc3a4801d09fa18fc22487ed058227ea29fc01d037a177c29284fd0c9243f429f41bd8ac244640de8651136106f62ab8561223214944d9854d0b8e06f433345618aae272c6d089ae8a4b155c2b08d190a4a155c2e38679102a1c2a2b0c5250aae171c33c87af11ee272a2abc9df13ee08048ab453f81e2278a1edc43f003503c6370853f01e20c0400e85df0ff20adc1ed85e1212515262698d25189d14fe4fb89df0dc21fcc3a4823e81e31b843f987c70aba024471180f113bd14d64f884e713dd149621e801c8a4702448ab401d8216007226fc6510d42115200ec4df003a11540f9915713d5137e4e9801d8216007422a81f322b1007608589cb0ca211540f989df0a9a0072181c0650605115601f800a881f2e9458f43858cfa0daa166c523081d09ce2cf893a8227044c1c241ed89ea0b320d3c5dd034d047e15b811e815719843d2403f821600fc055895319f6035c00d40ab815609cc0f6911484e7115470081bf015607b413981fd0a6909ce54086510cd214d433e81fd150507b626f85b30aad02ae22a81bf1c3202ac0f6865116ee2a748798b510ba21d5a0f6c1bf1c3202ac0f68e190cd216e413941ed9c3207b4055ca8d163e2b9c57a85d1015511562c3803e84e719f455341ed8a92199c16187f30e923a3c4e0403f821600fa0dec9090fe61fc41b48780807f06f40f6803f148e173488a41ed8b1206f601f81bd222a06f437087f30e92173401f8b41047e2d220dec1bd0dc21fcc3af81bf1c321d740df82730286090450490ab03d906f61398953094e19941758543037a10dc29f403f807e278a104d1510695) (ReplayFast.packedGroup 6 0x60400c9059000e3e24017803520aa00f401b8059075e0f2c1df8ed520ae032c03986ef0bcd016601a9055005a006482c80071f1201647a283f11e0a1be437b91c3012603a482b4059806e00d40168181003241640038f8900b2415c03685e7012e470c0478d4480b300dc00c9059005a10540c08087092203a47e390f700b201bc0a44097806e00b40c0801920b201b407685e6812700dc00c9059005a10540c0808700ba01b4922408f83d2055a037c0cb053900de05480071f1200d482a803d0032416401780371f8e01bc76a849120ae35140b4406f806e3f1c037904d011e412414f860120bd023e01b8fc700de413401a9055003241640038f89011a180482f82a520a606743a1905703d23d141f8905d1e0a24ac049406f81c60a5c149829920a6412482f808d0fa900de00c9059006a41540038f89005a38440378ed5006e3d141dc80071f12039c00c9059082a00bc1d783c102e6415a037d0f70de202a401a9055005e46c482e4035805a06040d280071f1200bc01a83af00de3f1c0738e110e1e470c3848727011e02a445f81b10a5644fc76a815f0062043c1558467209a12f43028518811f00b40378fc7000e3e240738035075e006482c84150302021c0178c83042e032c82680af1da901be01a913f1daa41741da806e806b00d47f7808b011e065c04b82b91da9025e00c9059000e3e2401780e30062032c03986eb233a030421080d4811f001c7c4802f1f8e023c76a8031019601cc0d586ea811f006482c810d028100d6016801920b2001c7c484cd1176437476a871d00d2470c0a58156805b00b482d848920ae00d482a83b120b900d682d8423006a14e40718447005a006482c848920ae10247a2808f00d2052c086408f85e23b52016c02d20b501b606380cb053a3d12016c48920ae006482c8007005a3e2201ac48920ae006482c80071f120ebc016c48d21c2023c7e340198032025c1544019806a3d140169005000e3e2406f9055007a00bc03683ef02a63b546a28018812f00b48028181006a3d140038f89083e031c01780e3077e12440748fc70e1e0c2437b852b0496111a01ac4010069023e87c8e10806b00b480280df20aa001c7c4802f01c601b41df8547180a1ed42158e37094e0b346b2402d81c600b47a28401083e2f7c1f3402d80863b5406280071f12037c82a803d011e00bc0718545012e351400c83ef006a12ac247802c812f001c7c480df20aa00f44a8848907de416c079809682e724dc38b87870fc105a6127807281e71be48e180e9800e3e24017849101e5037e1e283a1083e0fec0368907200901460038f89005e038c0c58df70e1e083437b8f05200900b60038f891fde3b54074802f01c625346a28a5b0dd61bb401686f700a205a425f8d7a80a3038c0c3818520b6414c214855f01be0142086cfc7006f05f40038f8901ce01640638037010e00bc0718da31b4e3844184870f238643dc29586f70e121c9c782810f021a0fbc1f8846720aa011c1e383911f920d3c82d81db0ce5054e12586f9238605cc0a98fee82e700bc3be80631f8d054e0038f8902a612340abce111f8d054e0038f89005e038c82d81811bee3f1c0cb85be80db107c071815700da3b541e590d5088e416c0b9815280db055c82b80cb02f61bac378919d0d7600bc071819f20aa4174049905f0c020a9c82685bf032601b20cfc41f005e038c1ad83c503ee111c82d852b1bb505ee06580071f1200c482b802f05e201ca0abd057000e3e240178fef01d205ec0ab8ed50062032c0cf87270e4a1bbc8d5807302d2072c6a2419fa0ae055c76a80cb000e3e240188fef02f6107c01780e3036614ac22383af078a01cc82a86eb233a46d4122877d0fc23f1c0cf858882af3fbc20f80e307964354223905b02ae23847a2424b800e3e241f784011e0a3d12122c0e30b7d072e25f90d08327033c16c41738a5605cc2a2900482e7001c7c4802f01c6060406381b30e4e16fc8e181971bee3f1a0abc0071f1200dc040841900ba14ac01780e9030e151480280c704be1b6c3ca872504b646ac0b48157097e09141f5840d209103ce8718fc6812b13346c1406d8332414a003c007094e045a028d049012a413200cca5b018a1ffa003c05101c6001c200876c800f001c37e8ed4800f3d1400c80f51fde001c1d7802f14b61bac8da80f300d9006603380190542219a028d059000e0ebc01786fd077e3b5482b812700a1054e0688f44829f3b540178a5b00a1050689e8f44825310c406040519e8a217459d8866800f001c00c8838806b038c1f783f11e8e16fc82c400780a2415400c84bd0396054c0a090051daa3f1c01a800701f3007451a4035803212f40a98ed500a20c5a003c035019600bc07180730dd61bb48ce91b50d721cfc003837707de1ed47e490570b121f82028c0f90032014207cc0f31f8e03d47f7802f0efa1c3c37b8019220a0fbc13f80f9097a072c0a990051daa032c20488c31e8903e60718da51b5212b432e907901f215c4433406d8efa3f1a00cc02f01c6006423f806d093a1ed42238fc920b6268437e8d450942262c12540d5a1c2415a036c01901c6107c24e844680330fbc23380e308fe128400c847f09fa175c0e181c501aa063c0c984d302e601b48f588728033415437e8ed500324012093c3570826243c52d401985f2)) (q (ReplayFast.packedGroup 6 0x35625689548097127c436403790f62154340804b006e0354272814704de212206ac087010a035439b89de81ab020c04282fe806f012c01b803b0106021417f8848807713bc432403780961a04041808509ee161c7ad84ad115a0cec19e80371136089401d807502360bfc5b7827912a9012e06a86810096161c3f3404b8b8a2b0415b89190602012c12c8013033a122c09f404b856e0c040a1804b051903562e2868101aa161c15b8fd915da069c12c804b0311035642085cb1119028e44988490146215423982c30ec2443c74740a381461b1442083012212213c43680d501eb12b441240d590aa228c88f84728147045c05140d38c9212f2055c31904e9029e25083f70155012624f84570cc219fc032804900161b1416d84a10c920bac053404989420122054c0650bb20adc67d8c8500350126175867f00ca012436282db0cc2115c32480a789d2176415b80d30a85012624d8661093a019422b82ed038a012407d819f01aa176436080a9221203d41a38477014d067e00880a980ca176436091090c81012624d8181038a0bb433084571986067c054801300ca013c024882e830f01942ec898b030d02a61c483470152404a0cfc64908ae330c24d8661093a01940cf84fd0a0d067e0c081c505da0d1c053901305c2452c6da419da49a0a42016c31d0059029e17681c50016029c0c09012832f014446941938bb20adc2f7418f8da608820c5ca3503020eea0c3c541052106160908f72830306b44b6417d8a3a1c8c856417b8a96167c0de41739aca07f4020416d99fe34043514129832a04a20b4cf1d20c608bc8414163823623ac4308e7711fe3e320abc22d1ba902762dd8cca809b0e3c1ca804d06f1012e14280d70096322c04e840b1231054e4ab89ed0212272a0a7c33d0a6d05261838956828f0c043ee414187ce223a09fcc4f0e36454404f41278a960daa08bc49f00e9043e75d83e6821b152c11f82010b3e34a2057c5d3015d00ee45685b11c0e00ec4c29206820f052c2f240038976000a080c4f707c503ce28584bc81e307ac08040ef8d02000481640ed808e28ba074c1c70c0d00ee0eb82b706021774323824300760bac48c8c6b081618d431581ef0519038e3668259018d037e7438e95046e08c4740914f1d050356360867f01e10346323890a800713f400140c786020adc3cb40b18a2a0f3c253851509e6128c05840c59c5a0ecc71240afa03a406c1d98ebe812b48fc8a78288808f10f432385d5008e0f4c4608065086e0d9a023c4a5012a10f405485d5087a2bb404a84a7008e02bc24d811b024239d2057c5d5087a2bb404a84a70a8a02bc24d811b02423dda057c43d0882129c04a80af0baa2bb44b6813f027a28d41da849b02363e842488f68815f15142ea843d15da02bc80f80471e5a0254253896d027e045c7d340af887a0254054ca7b14be0f5452240a78a1a26aa04ac0950a8a129c00582eb0a85025621b800b088a02540b686c2812b029c719843d015e126c0df8e7103e6042c33387f30e9202a404a40af814e38cc21e81bf03e6129c24d83550216199c0fa87f30e9232a45488524814f126c05740958216025405340af8baa154404b8e37087a06fc22082b08153041c55e81091521029e16889e2812f400c29d4047888210f42ea8647012e058c29d8e5b0c5e18dc315804709660d1204bc44108a601a472d40958dc21fcc3a482d108ca2a443ae409396fe2cac7318ac6811f153c12840738ba219d2037c647124901b613d8ad703f62cfa035d0fb120d014610d80068087089442e403d9a9a21e413480530f3100ee1218766806f175432385511dee09a441881de806b190c20d4031a1ca02b2017ca7701ca4224847402d81ca403200cc21b13f1001e0188ed5000e415417c801920b600c401780e921ee1bc40a74019891200ba003c02f005a401400c9059000e3e240718421006a3f1c4978f450912254482d83ef031603a4028870f1fde46ac04a4035892200ba018c02d00864012017c02d200a15140169005005e06440718147038500be01880351f8e006482c9057007a438401b870f2592237c25f802f20b613347f7802d200a063c1d782b5226d00be82b801920b20d5c2098fc7006a00f41d280370e1e4b2446f84bf0af600b480280e3032a00ec077904900b2414c01781eb1fdd00be0038f89005e0bd43b440598862361a01dd057003241641ab84131f8e00d401e83a5006e1c3c96483dd0a9e237c87083af0062001c7c480e700ba021c0718da31b4e417c2c185af036e409401d859903a601640358fee80b3006482c802d200a065496488df097e45a201bc01920b2415c7e38035007a43841d78357082600c40038f8901ce01740169005010e00bc0718df7126e1df489c817920b63fbc82981b7204a00ec01b83dd0f1e18840e890490abe45b42909168806f038c04585310032369401b403d800e3e24073801920b20d5c209802f01c636943bf8783259243dc1ee89370efa44e482d8fef20a6022c29880379a8608548b686b309d100c67e39057003241640038f89005e3b5401882f7006e438201ac0071f123f1c00c905920ae104c01783ef006a41541f88f4501a23b546a2803d0fc200de3c1878721ee1bcc0538df6806b415c0169005227a3d1401a83e91da900d600c9059005e0bc4093402d805a) (q (ReplayFast.packedGroup 6 0x4ac4318438800b020c00580051fb21774173801914ee088c0cb802d063a201c360866104ea007c043863508c61184015853a803f020c7ec8005003200b4173800b044629dc0cb831d0cc2201c13a819913162014024867f003e191c1b183ad024a118c08184ab023500b61738223000e002c53b819711f60394017908f013e15fc848842f0a8208c483e401f9fb218e4316863722fe0b247c580fd057a204c70e401981060b9c00580051fb2177432385511c6e3bdc1e7866300c2025c0f9831d01ca43fc846908f06be003c01582c508c603fc07b80fd057e32d421c8ff31f2a3f5484584cd14462ccc6ba874a800b3f6404185dd0c8e007c0168019016e02fc0d0851f10d6001435e800b01ca0b9c8c68007211e027c2a880970589027e2718a770afe424200cc02d003e011c00c855100c214a4340819e8033020c35e80192166154c0168fd90106002c18e84f904460b9c216802e8033020c35e8083003100b60328fd9010617740a085271316002c463918d063615cc2ba8a77032e150400c8288803f02a4016801f016618dc7c5809f0092149c3b581c28167177431b81e50a7502a631b913f1f15027e3608083030a04942c7800b05ce03dc0ca815e803f3f6400f82c8805b020c01684ad05ce00b42568fd90106002c18e84890652088c017402d813e020c1778047038a002c0c0802c813f18b40418850803332ec173800b0031004e3dc82590026027c0ce40838166424c05482b70d9a0c0467d85dd0c8e069c13b81b50d46020c202876b1c6e138a041c5dd01063f6402380e2825339ec73786a91ced047e1dc89528167020c2ee8301056e0a3436680470c8e05fc0634083888610ec08f80a92126109467d81250022110c02c82b70d9a0c042ee843b008e191c04f81b50d4613fc7a985f880b30adc36683010bba191c340808300b2110c7ec82590f71016636685dd0c8e0c043408083008e031c84980b31dee117c02c40b3840a096202cc0a9016645b402c8439083e17e2059c0b30d9a0c0434086470106313c0238cfb1e8e071a059c6cd06021a043238083189e33ec22185fb21261d14094918081531b34059866b19f60c6405440b399f6006c0598049008e191c869876b09fd05fe121841c82e30c3416087130e0a1b9c23840c380ea030a06fc67b0fd5030e1018186815f167c27640878a4e18348284043806e002c33086c1118e113c0e0818b003329dc00c8006806f00dc0e885d50ee60704053867f0c8e1984132801b0166110c15d876b068a014c056403783a207040c580a70d8217540238647096e131c6778985228618d4315913503ae076c13a803701860ebc1d6843f15da131439c81e702e205f427f8043095a0dfc13c82df03a6068a021c325015e1b0430383af0cfe12f409b80430be204b4198814d02fe06c439391c31c22037c04383b31fc5079e463804283b71b04059905103aa006c402800b118e113c0af40378baa131c31580a70d82011c01b85d5096e33bc263862b04ea44d40c586c10a5a110c30385e1146228cc4ff89d1011e26da01bc00b118e113c01b84ab146907462ea8661227e19fc32384b7098e18d487541c18baa0c4c111818b8382162a053c6c10baa00c405383032211029e01880470016029c24f88b7188231840c588d3114e00d445e418b893e011c018800b0cc219fc22b86470b16439424e818b0942226c0e28181084d062e2c58031008e002c22b898b0cc219fc32381e7130a43ac8a1820f075a128424f81c505da062a053c921070e17544c58e73093a029c7fc81f9087e456a0b7c5d50a76011c1f68568806319840b7838d08ae09942c5801b0576037433f864703a200c20b7c5d50cfe191c330845702de1cb425b41d7809e07420b7c04702de17dc132801b01661dac221873908ae120424f84a104ca006c15d82eb0b51068e83281a31dc1074e13c85a512d105be13285d50d82262c0b7872883a319fc73f41cd92460b74278870a839710f401f41c78786424a0e1d1051dca0b220dec20115c504be517801d025e091c24f8a348007000c2bc41bb8006320a0d9c0030e0d06be00191da835b000c159415f865a057c4b641aba12a183c84b41a593b21f14503419f88be01ba0cdc88506de14fa0c3c5cf0ad502a600d80a901ae467c0c341858cb23c620a0c5d503e104fe00e8a58822f082c22a40f58b5613b2051c6910d360d2c3c44087846608ec3008fc4808b067402240859dc23c9c2c28f30810713dc0dd4081a28626140a0407f8846066a01dc59f154900de177811b038a06040c24003800600dc328864d007500de01b911b000500ee01b800300fe007446a88c90b1606bc444403790aa1fcc3af803a8007213c424803710b6000c42082c10102021415681fb04d5000e449849f1092000c041808710ea21b426a87ad0e2211cc42a403b88e62122001c85511262124051800310da042407a4003827e045c44b8849014604142398761221e1d7c058887b11261afc32c84b5104a073401d80031b92220a0c4c63f08d104fe0418087010a2154446813f0bb21d8c36f8bcd0b86220c444887903e61ecc424413f806e020c042885505fa216a08bc03710b5012e0d080b8806f00dc2528892806f00dc44984ad10ea012c4248087010613543d5879f1dfa2092051cba708e500de05180371125) (ReplayFast.packedGroup 6 0x15419283011466153c2f180970132161c5878081145e18542e3861105ae200c1f286b7099218740c682b709b6077204cc06f001a28cc02a80971616172401d85e3010a194c03b8a2f0c2a184435b8241060a064a04bca3300ee02040578a2e80ab025c02a89de812f01bc0068a2f012e167c3e8803b00ee24d422881bc812f01bc0068a2f0c7e015403b80bb0d4e171c4ef4055807615ec03789e9058201543aa87d11f4a2fa4139807280ab27a40378749047e01ca01dc06f00e6015458c8643187201dc05d85c70d121b5c01d4093860219140e74085810228bc0428a8700ee02ec0bd408580de003403b80bb145e167c09389b681030034037405580de003402a407793a227fc037800d145e0b0c342803b04022162039c00d145d00d64e8869f0d3a1a2c0378085006a1a74345806f0d3e3d6c513403580e6025c2ab855d0416190c2e280bb0cea23c41ff910f0b3e04141658619057e116c1b980350c0601da01ac373012e00d4037849f15660ab450b407787de01bc03b903707e20b1c79f40778d3a1a2c32285b9083e0e7432d809280e70fbc04040358d3e01bc345869d0fba175c0398ab900ee01cc2e2806f01762dcc2528695006901de4ef807380ee1a7c34e868b00de026404d85d70fba2adc5b88b151cc6443c6068ab70c8602ec040807281371a7c34e868b00de167c042409980de1a74345800d028e28bc105855700de003434e868b0d3e3d6c69882e3093e0e3c123811b08963e0a03bc06f0d3e1a74345800d1eb6051c51780770416155c04d865b1a620b8c4ae809f01b20d0476780ad013202847c2813b1f8604bc0bb40a18f0a09744db409f85c61a743458147001a082c3229001013e02846ac81071f0a04e47e140a189a2442c056409f8d3e1a7434580a0813701bc0068a2f0d3a1a2c0a38557041640f4171806f0d3e1a743458147001a082c5178557207a01dc322895d0136027c050c333063e17fc81f84d1208e12340b3409f844a1d6a04dc0d906820894056407780de0034517805500ee2dd42f48aba812f1a7c037868b0d3a1f72042ce97145d020603782710962192a037ca3500de0074076406f81f228bc0378a35021627a432886670fe61d2403a89d10c96390c703406f80de28d408580bb13d2194433486670fe61d244db85cb1cc6277a037c0f9000a28ba02cc0750e15013600e89da8063002c00fc0310106007a01bc5cb1d1e277a018c037003f007c69e8612805b371c026401f803e0c042ec844d056e00b462783190ed611548cf84d6805b007c180844d0d8a07540e3401f839600744ed802d003a04cc02a803122361fd42d68523003e007431e8b871002037a018c01d026627642d38acf171e199c3f987491cc500b601685f3212500b6132882b0bae15d469e865f08aa00fc8cf83010bb20adc64280aa80571b14287843f0acd007e28e802b0062007400f802d007b042c22a81f322ae27ca018c6c509ee11b414d8030805b00ac00e801f0d8a22d401684f708da00c6312861f0202137427085670ea2026a016c01d003e2b9c32886a50162276458f84ef081e3942015c01f022e13dc15183cf09ee099446c86610c26354a00fc01f0c8e1b1425591610cd60c64016802b09ee0a0c2a88ba0805b1984675817d07460d94257402b8cc2191c33f846b05c9007e015801f0c8e02c433286c5097a147422f803117421a74016403188760164362866b063245846b585fd19d500b633086470cfe131c31d81e5057900ae0df801f016219940158381097900ae84c81be803f13d40688030803313d422c9143130a020426081ec801b12a432e801f001a1754015802d0ee6010c363864718fa19bc136849f007a021405f81a109c63f8400c860700de0d0c1c5809e810b003402390d880df00ac0218047001a00f438f85d5005a43bc63e82e3093e120c13688130eea12343378647096e131c129811b0c5e053c211879b204e138c037895d13a228a44ff8239145501be21a831503fe01c42d2811d14e900f600680470baa00ac13680430a36147c00c843f09ee02e200cc6c7008e175422384c51f6d003625684a9003210cc01e86bd093e00642ea80470d8e025c042802b005a1dcc037826918fa19bc006822500861dd42fc8de902c500662ea86c70d7a00ac0168773008e025c042806f093e31f433787750c8e02841ae8019068500f635e80970d8e00f4042c3330a3100f63638519007a10cc35e803d0baa00ac0168fe1012e191c1a1877300de02143ba804312b210140a4843480df204c1d584851fc201ba01ec5d5005600b40548813093e00f2054c6bd012e191c2ea877501420d0c3378047093e0d7400cc49901f60062042c49f0109028601c91af01dd021601585d50d7a1dcc01680970d8e191c28c8333010a154413480611fc2077a042c5d5044a00ac01688130142025c300877500e20212050c0970c021b1c2ea802b0d7a025c28c83330eea010c03880a1151e2b1c0548ada8143277403880a118ae31d4054c109023604a2050c1fb0f42172c430804700ea0ffa042c0c90109025e25485d5093e028401e8096814312b463e85d504fa19bc01587731136191c04b8d4d0aa2165405083fb00f6077a04fc68d0351025e01580430baa1b1c074402d802a450c821837d1b7500ae04186bc803f1b1c2f5401989fe)))) (q (q (ReplayFast.packedGroup 6 0x199c3f9874900ea398c3ed870b0b9627da01dc9c51392270c22889b0806f1fcc3ce87490fea18f400782191496037c01d85cb006e277c1608b80807700c437f8aca8033007c01d85d50ee600642a889210016042c366816f044203aa00cc01f0baa410c332803b014e00d42d9800b0216204c01e8019036e15c430b81aa8033007c01d80a70b66042c0f98e33008e1e8c00c8c9b0226073201ec6cd05763eda01dc01f0cca001200fc00b009a00ec01e801d003e00fc3f987491aca344c4f9403d8936007401e800f14c6007c00e86ff14e500fe5c48e16807b007400f8a73007a1fc45c4403d941227cc0b08a728077128401d803d06921f9c00f801d0d6210f402c403d807e00ee026803b003a00f201dc03b003a298c00f801d14e62e243fd87010fe242f42ef830113e6012c289800e8097000c34084f716d500ee00e801f14e60134085801d13e629bc16086e10fe61fc485e84df00061d7c32683010c7a177c2ad8a09001e349c5a7830f215616dc26540218cee190c02a400f8042003c52f402786e200d2010c00b001e297c09f800f14be007c530864d0cee275c041804702160084085853515360abc5c54021a2ae07ec4de400f894a12b424f807512c6275c254803513de29241608d6706e2003452c40099c6e3bdc0418f088007009c00485110005002600183cb1c12002432280d3006a000c34c86470d361a443248697001e37fc1d88dfd0dfa0fa40a583c902da356c68d83ef00ce38444948f04801f002432280d300061a6434d86910d2e10bc37e8159029603740b68d5b1a36111c70883ef0e1e1bdc78283b919b5002632386450c92110421e80351c120e3c6fe810b07c1000e010800f0006002434c86910d2e181c21184410886012a010c03b004201e4655403b8076003c00486990d22191434b86250c0e01742fa82a30956015c175806c80bb0024348869b0006017486d834b00ad0176007800908860084323877719ee02b201dc003001e022c221807e804f002434886970c0d008601d800f004e188c30f86910c4a021c1d382230042163a01dc00f0882110c001842300121a6434d86910d2e12ac303804b017206541a580a30075015e323864500c5012e35a804a801f003c013803500be191c324800f0f8200246518c99046e32f2013c4890005003e0018489006a018400780091bce08d40378d84801f00d41da80091be608d40378d908007009c001805d00121a64323861f0c8a1924312807700ae0e3c13f83fb087a133c0798df1092205d40078d571bd633f468b821d1a75003e00186490c8e015c02e86250c3e19141c7843d01e60d646e3800f047608d46c840578006003c02b8035076e0ecc00486910d2e01cc3038e2d045e08d46de8c871b2101ce0048df280af00246f2823b1c49009e0078e41001208ec6f7400380ba003c00480031bde08ec720400380121a5c3488607078a0efc2208443075e076403980271bca379c6f0835108320e7c8ec8003019605146ab4003831a015c0048339000648fc6e2402780ae033404084190476389470a87e1031a0a5c0134081847638b2039c2610fa9017600780091bbe08ec704400f801e07641df80090d221a5c3038cbd00ba16340398c9c80bb32f432386450655003e65c800919461a4432286490d2e02042488cb300ba106404284bd075e110c1e28607197a32bc00787e10faa1e1c6558297031a06cc0678c9303220f0a042c6470c92110421e8035071e017e02f8cbc810305346534079801236ac1178de0800700240c68003035e0a5c6cf40778c8a19242a290ec80e700241198231194501be02980090c8e1a6c324869704161124473839708120672036c0090d361a4411e40679bfa102466d406180ce031402fc05f0b2e32ca02fc3b1076a32ba01dc6470c8a018c6fc40278f0e06ca004c6470012082c32280271c1235e40858022804f002402f82bb22be188c01d8061018201cc0bc801b0c8e082c34c869b0d221914324869706660d041758137094e12ac03a8027021636446958d691c2a43cc03682e902aa0c7c18888af04ce32f407380cb0375009e01a86470012082c311861f0c8a192401180270c0216448c6807908fa32641db8d8080c7039400e81e280bf0024386864505ce191c1058d790046130c8798031064201b41868df8804f191c32280268077191c004805f011a02240078cf7007636446ec8cf10062098c0b588a5115222842f18e4680bf01bc03b806300be108c3a181d880c7018c037407780de002434c86470d361a4432286490d2e463c039807701021b94109816c810302fc34d81b90342036c0ec407780de19140ae82ea80e71a6c322813105d60722037c009044a01bc322864704160bac6538d790456001a037c2250012191c322820b00de0cac237406f80de0894323800904161914300843b007e29dc0118d6f1b2215fc6cb406f8956191c322832b10dd00ee00486470c8a003c67b90e71b2100d601a84a500dd00d603784ad00de01cc037803b093e2744100855d12ba00d43228247023601dc51380810d0213dc5b785870f9604541058e671f023d841a1833d027a16d2040c075040202ec1ff85c716e6306c6858c2480ef0804168870500ea02ec0c4403b80de00ec2b68ec880ab05c4343403b946200d403780bb00ee021412d803b0ca6) (ReplayFast.packedGroup 6 0x1e2ea80030052381c24d849d093e115c82180070942396c71b8c6b090200d431585550d2602d405f881319763ec41ef8741026a0c8c0088b9105da00ba003c5d5093a127c0148e07093612840608007009a1dd403581fe800f00f424f84a108f6175424e80291c0e115c2498135004a03f40038c3d0c5e004c0528099009a095c36a825d007e0bb2003c479000e063a01ec0291c0e126c24e8f46806b000c26285f90dd100a624e849f00b212840238029006a0bac01e80010ac900f60e280bd000e405a01ac5d52086011c0278e3718d6155401e8813006900f600186cd007a2e447d84029870e12ec02c804f0052004c4c2405988fe396a01ac2ed038a02f48079011006a1bf475940238882126c02c84b9008e000400480230132173c021843d017215bc3e78705008a32a403740398bb200e200ac027002a28e202cc49b094a02ba029cd6500860882028cf2f05f63aa2026c49f000f12740034049801208040374007800e010c0044007808e001c84083871dee44fc024914f00da08c4026832f10ba0c9c033404d8b2618045d54049800e44f42ea8ef70aa244fc0008831051e01ec3904007893e02ec024849f01760e0c0034035876600d2025c071006901262d28034808716ac01a403b876e00d2007c4dd001d00e60498000805b051c000401f805a126c00f402d816610f400fc02d015602a403a801d08b23814082801f0d0a248403c873501760f3462387d9221e48b4037402d801201d4015c07900de127401a85ab0806007200fc00300ed006e25484ad022900561b780348027003400240078b3e0022001c0070cb21b042f58007093e000c69e83da8017399c1198f7c8007001c32c80030d82144422740038026001c0068015044a000c00584ff00a6082c05640139a7a060a001c0070952001c00d80030cb20054360867f22c2004c0be40038cb219fc001810e803710ec281401380b2363a003c015044a004c00082e7002a0314003401380de00743308099002a02ec00985cb0036029c0408151011e021c2f08887084600aa00dc0150176043402180088027005405d86c10026027c04280a30036014417380010142398c3a387530cae0c1400e86611a5e023a00dc0150449004e00980050085004e00a80bb001224542e6801b0046000400982010116023404b867d0a01006e00485cd002a02ec08880090b9a005405d854b0016006c4ec808d09de167c1c2401b801208fc2bb8080802b17cc1e7865f0cfe12540259116802702a4005c43d094a026c25280b1001e00741ea84a5003a011c00484411f321d9401a800b017617842ce81228017007401a855d01621d947cc849b001e178405d859d001610f405b830b013e080c050400b806a3e6405d859d0162003c24d86610a2e15742ec8065009a03c411480b7071e1172000c5d90602000415b843d088a004a000c001010601cc00580b900120adc36685d9003a007c2a69093018e3ec42f0824101ae16f419b89528017002c000807306020adc041802d002a44f438d400b800201cc0058075006a020c004801b06e2022407a801c80170c0404185d90016047a00dc3010d9a17641cd803b0816020c15b83010bb20a34366839b007613dc01c800919f610fc219801b0092134c2af854280930904007815b247e0d2c182855900c205a428280768073000403984bc80031fa418085d90092168c10f801d00e61524000800f06020adc19285d904b6469c8f8809507724abc01c832705e60f4419a829500b60f5c8f782110359012615b807306021b343f480c90092003c8f891510f36111c16d83f9234e45d41dc872e8193134c627815b05d501ce2ec80728013002453840c58012081a060c00912d902f60048180805f002401740bb801229da011c009004502e60048118816f00241f040b380120932057c009024102ae0048e568153002471040a78012234a051c00916f502860048ac2813f0024591409b8012291204cc009138d025e0048b08811b002457b408b80122baa044c0091659021e0048b68810b00245e4408180122d5a03fc009144501e60048a0e80ef002453f406f80122782022c00913f100c60048a52803f002404184ea803b002453d400b87720fb40224009803e007400585d5001209f43ef400b80de00c464d807700ea002c00e810b010601e403f824900ea326c719810b01022f1c3854081821619a456e85d119b22de203fcc9b021601fc56f8a9f19b22aa203fc34d0ff21b7403a807f06c214cc562407f9556114454b40799386326c03a810b0e160a1c3a74077808e007200fc49d0011007600e801f006229cc085801d0af9007e2ec801f001601ce18082b70876110c009406f8876002201bc03712b101b61798007006a16b42d28a7700cf0b9c2a88083187a175441880ea80c70db401a4061834a08044ec405f8bae1b3401d405d893e1582001c00308d5016600188fc80af000c1fe405580060cc2029c00321a5013600184fa8097000c6bf403f80060d0a01dc0030d4500de50181091399006627b800e8013002c00f8665000a042c00c80470baa00ec77b8e3700122614029883106d200fc01b866c807f000c27b80bc8077007c33280050216006401880471c66199c3fc86dd0076277c4ee89e308a2272a01dc10b006238cc33387f90dba00ec08580311c66)) (q (ReplayFast.packedGroup 4 0x3c00c838f163e018c78f40138006000432e8d1501aa12a402584a513b212b4003811b000a39e478f801302ca066c28280188043000425280d5095a12a4003811b003e008487d80d91a220044000833d00121b240258e7901c21ce429e8013041a015c02880188023000425480108043000406a801f095a001c08d84a90a2207fc008c001008600344ed4005800212a40038005080e1014008401f915a0002005c1570015004e000800705c6004c254801c80270004254800100221a7c1718009000e00342ec805f1aca082c0b9801500b9004600082e30012001c02a8919002600440a98037003a0004001800d02ca082c0b9830f207d00760008043001a3592008c001001200fc48c82e3000e046c008401389520002008c12d04fa082c0488dbe8013000425480010c523454171868f0cfe0044000800702360034004401180021b24019807d01b20822004c00700a60952002c001001a0e3a000c00700de0014000800903f60262004c00900ea00443ab80788013011c024803100de00440238009000a008c220801f0086009c167400580fe001403780990006008403b400580060012008c0110012171c00e401180260042010c1e100f100160028009003a171c0378045003e01fc0108076802300742e58098800f127c003802b0011) (q (ReplayFast.packedGroup 3 0xadc00d811b0026453c096801d000a003a00bc0010016007c17180070236003400d82b7002600148a7812d1aca0074013800fa0ca42141178f1e8017000400680910002002c00f820b05c6001c08d800f003a00ec2888e66801f000400f820b05c6001c08d800f1b263e140118d6501860102005c001003e082c17180070236003c048802100d2005c0058f8502a6359404e80408017000400f82e3000e046c00e918d00150086000801f05c6001c08d8f83003a4102009c001056e006c2e081428023002401c400f8002003400180d50952012c0088021091a121c25289d9095a001c08380fb1e5e004c5948b3f0a0a) (ReplayFast.packedGroup 2 0x18001000e0012001c003118d000632e8000800f1b1c0004005889e0002001c0010952000400f82e3000e046c004800b002e000c0068011212600b400d82b70026292c2f0914f025a054c6b281650caa001400a80190e32142411340058002001c00f82e30016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33136 : (runProg 6 (evenMask 217) (s33136,get4 s33136 0) p33136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h64 h78 h84 h87 h90 h91 h93 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33136 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R Z7409 u116 116),(R u1 Z5 1)⟩,⟨(R u20 Z879 20),(R (R (R Z4968 u14 14) u78 78) u93 93),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u104 Z1954 104),Z5638,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6544 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4098 u14 14) u78 78),Z7706,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R (R Z5193 u90 90) u91 91),Z1118,Z1118⟩,⟨Z2187,Z5918,Z2187,Z2187⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6750,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4476,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1541 126),(R Z5345 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,(R Z6132 u28 28),Z2401,Z2401⟩,⟨Z3385,(R Z6837 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),(R Z4813 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1750,(R (R Z5469 u91 91) u117 117),Z1750,Z1750⟩,⟨Z2623,Z6370,Z2623,Z2623⟩,⟨Z3645,(R Z7085 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3973 u14 14) u78 78),Z7489,(R u65 Z29 65)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z4987 u14 14) u78 78) u117 117),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5681,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2950 121),Z6620,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z296,Z4236,(R Z7780 u116 116),Z296⟩,⟨(R u7 Z1146 7),(R Z5222 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5984,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 Z3209 126),Z6770,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4566,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R Z1604 u87 87) u91 91),(R (R Z5369 u90 90) u117 117),(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,⟨Z2441,Z6202,Z2441,Z2441⟩,⟨Z3449,Z6862,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z751 71),Z4867,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,(R Z5508 u91 91),Z1788,Z1788⟩,⟨Z2674,Z6408,Z2674,Z2674⟩,⟨Z3712,Z7152,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4055 u14 14) u78 78),(R Z7544 u116 116),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z5007 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5730,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6702 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4313 u91 91) u93 93),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u57 Z1239 57),(R Z5264 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2299,Z6028,Z2299,Z2299⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6792,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4694 u117 117),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1649,(R (R Z5413 u90 90) u117 117),Z1649,Z1649⟩,⟨(R u104 Z2495 104),Z6260,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3533,Z6953,Z3533,Z3533⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z4931 u14 14) u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u104 Z1851 104),(R Z5531 u93 93),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2744,Z6446,Z2744,Z2744⟩,⟨Z3763,Z7203,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4076 u14 14) u78 78),Z7605,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1080,(R (R Z5035 u14 14) u78 78),Z1080,Z1080⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5833 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6729 u116 116),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4406 u93 93) u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1365 u28 28),(R (R (R Z5313 u90 90) u91 91) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2346,Z6070,Z2346,Z2346⟩,⟨Z3331,(R Z6816 u116 116),Z3331,Z3331⟩⟩,⟨⟨Z599,(R (R Z4741 u14 14) u78 78),Z599,Z599⟩,⟨(R u65 Z1698 65),(R Z5436 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2570,Z6320,Z2570,Z2570⟩,⟨Z3593,Z7039,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,(R (R Z5583 u93 93) u117 117),Z1897,Z1897⟩,⟨Z2825,Z6498,Z2825,Z2825⟩,⟨Z3818,Z7265,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3876,(R Z7421 u116 116),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4973 u14 14) u78 78) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1963 104),Z5653,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2938 57),(R (R Z6562 u28 28) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4103 u14 14) u78 78),(R Z7734 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1124,(R Z5197 u90 90),Z1124,Z1124⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5960,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3195 126),(R Z6754 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z456,Z4490,Z456,Z456⟩,⟨Z1555,(R Z5350 u90 90),Z1555,Z1555⟩,⟨Z2415,(R Z6164 u116 116),Z2415,Z2415⟩,⟨Z3413,(R Z6842 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),Z4828,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,(R Z5483 u91 91),Z1756,Z1756⟩,⟨Z2651,Z6378,Z2651,Z2651⟩,⟨Z3656,(R Z7097 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3982,(R Z7499 u116 116),(R u65 Z33 65)⟩,⟨(R u20 Z971 20),(R (R Z4992 u14 14) u78 78),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2018 71),Z5686,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2954 121),Z6632,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4252,(R Z7817 u116 116),(R u7 Z305 7)⟩,⟨Z1184,(R (R Z5231 u93 93) u117 117),Z1184,Z1184⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5992 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3231,(R Z6777 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R Z516 u43 43),Z4632,(R Z516 u43 43),(R Z516 u43 43)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5376 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2451,Z6224,Z2451,Z2451⟩,⟨Z3472,Z6868,Z3472,Z3472⟩⟩,⟨⟨Z768,(R Z4885 u117 117),Z768,Z768⟩,⟨(R u107 Z1805 107),(R Z5514 u93 93),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u20 Z2681 20),(R Z6412 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3735,(R Z7170 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4059 u14 14) u78 78) u90 90),(R Z7568 u28 28),(R u65 Z66 65)⟩,⟨Z1036,(R (R Z5013 u14 14) u78 78),Z1036,Z1036⟩,⟨Z2083,Z5741,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6712 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4347 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R Z5273 u117 117),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨Z2306,Z6042,Z2306,Z2306⟩,⟨(R u126 Z3303 126),Z6797,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z580,Z4708,Z580,Z580⟩,⟨Z1655,(R (R Z5420 u91 91) u93 93),Z1655,Z1655⟩,⟨Z2507,Z6284,Z2507,Z2507⟩,⟨Z3564,Z6965,Z3564,Z3564⟩⟩,⟨⟨Z809,(R (R Z4936 u14 14) u78 78),Z809,Z809⟩,⟨(R u108 Z1859 108),(R Z5540 u93 93),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u62 Z2780 62),(R Z6456 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3778,Z7220,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4081 u14 14) u78 78),Z7615,(R u20 Z157 20)⟩,⟨Z1095,(R (R Z5040 u14 14) u78 78),Z1095,Z1095⟩,⟨Z2141,Z5842,Z2141,Z2141⟩,⟨(R (R Z3093 u28 28) u64 64),Z6735,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4420 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R (R Z5323 u90 90) u91 91) u117 117),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u62 Z2354 62),Z6078,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3341,Z6820,Z3341,Z3341⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4746 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1712,(R Z5441 u91 91),Z1712,Z1712⟩,⟨Z2581,(R Z6342 u116 116),Z2581,Z2581⟩,⟨Z3610,Z7047,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4954 u14 14) u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1921 u117 117),Z5593,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2840,Z6508,Z2840,Z2840⟩,⟨Z3830,(R Z7292 u116 116),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R Z7446 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4978 u14 14) u78 78) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1977,Z5661,Z1977,Z1977⟩,⟨(R u57 Z2942 57),Z6580,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z247,(R (R Z4114 u14 14) u78 78),(R Z7740 u28 28),Z247⟩,⟨Z1128,(R (R Z5204 u90 90) u117 117),Z1128,Z1128⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5969,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3200 126),Z6758,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z463 u14 14),(R Z4499 u117 117),(R Z463 u14 14),(R Z463 u14 14)⟩,⟨Z1571,(R Z5356 u90 90),Z1571,Z1571⟩,⟨(R Z2427 u43 43),Z6180,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3425,Z6850,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z736 71),Z4841,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1760,(R (R Z5490 u91 91) u117 117),Z1760,Z1760⟩,⟨(R Z2661 u116 116),(R Z6394 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3666,(R Z7116 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4004,(R Z7512 u28 28),(R u1 Z37 1)⟩,⟨(R u20 Z977 20),(R (R Z4997 u14 14) u78 78),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2023 71),(R Z5694 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2959 121),Z6650,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4286 u90 90),(R Z7852 u116 116),(R u71 Z319 71)⟩,⟨Z1196,Z5247,Z1196,Z1196⟩,⟨(R u108 Z2280 108),Z6000,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3235 u64 64),Z6782,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u107 Z526 107),Z4648,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1633,(R (R Z5393 u90 90) u117 117),Z1633,Z1633⟩,⟨(R (R Z2477 u44 44) u64 64),Z6236,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3512,(R Z6883 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R Z779 u14 14),(R (R (R Z4922 u14 14) u78 78) u91 91),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1821,(R Z5519 u93 93),Z1821,Z1821⟩,⟨Z2723,Z6420,Z2723,Z2723⟩,⟨Z3753,Z7185,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4064 u14 14) u78 78) u91 91),(R Z7586 u116 116),(R u65 Z70 65)⟩,⟨Z1049,(R (R (R Z5017 u14 14) u78 78) u117 117),Z1049,Z1049⟩,⟨(R u57 Z2100 57),(R Z5749 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3022 57),Z6716,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4356 u91 91) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5297,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2316,Z6050,Z2316,Z2316⟩,⟨Z3318,Z6806,Z3318,Z3318⟩⟩,⟨⟨Z586,Z4732,Z586,Z586⟩,⟨(R u1 Z1663 1),(R (R Z5425 u91 91) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z6296,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,(R Z6980 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1876,(R Z5566 u93 93),Z1876,Z1876⟩,⟨(R u62 Z2792 62),Z6468,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3786,Z7241,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4089 u14 14) u78 78),(R Z7630 u116 116),(R u20 Z161 20)⟩,⟨Z1103,(R (R Z5045 u14 14) u78 78),Z1103,Z1103⟩,⟨(R Z2159 u44 44),(R Z5858 u117 117),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u108 Z3116 108),Z6740,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u1 Z405 1),Z4432,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1458,(R (R Z5328 u90 90) u93 93),Z1458,Z1458⟩,⟨(R u62 Z2365 62),(R Z6094 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3355,Z6826,Z3355,Z3355⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4769 u91 91),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1726,(R Z5449 u91 91),Z1726,Z1726⟩,⟨Z2596,Z6352,Z2596,Z2596⟩,⟨Z3616,Z7071,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4959 u14 14) u78 78) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,Z5609,Z1931,Z1931⟩,⟨(R Z2850 u56 56),Z6524,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3858,Z7326,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,Z7461,(R u65 Z25 65)⟩,⟨(R u20 Z922 20),(R (R Z4983 u14 14) u78 78),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u7 Z1995 7),Z5667,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),Z6600,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z270,(R (R Z4120 u14 14) u78 78),(R (R Z7757 u28 28) u116 116),Z270⟩,⟨(R u7 Z1139 7),(R Z5211 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2241 107),Z5974,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3205 126),Z6766,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z488 u78 78),Z4531,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1589,(R Z5362 u90 90),Z1589,Z1589⟩,⟨(R u107 Z2434 107),Z6192,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3441,Z6856,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z745 71),Z4849,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1764,(R Z5498 u91 91),Z1764,Z1764⟩,⟨Z2665,Z6400,Z2665,Z2665⟩,⟨Z3703,(R (R Z7135 u28 28) u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4026,(R Z7520 u116 116),(R u1 Z41 1)⟩,⟨(R u20 Z986 20),(R (R Z5002 u14 14) u78 78),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u104 Z2067 104),(R Z5704 u117 117),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2963 121),(R Z6666 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4296 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1224 120),(R Z5254 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2287 108),Z6018,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3259,Z6786,Z3259,Z3259⟩⟩,⟨⟨Z547,Z4674,Z547,Z547⟩,⟨Z1640,(R Z5403 u90 90),Z1640,Z1640⟩,⟨(R u108 (R u104 Z2485 104) 108),Z6248,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3522,(R Z6899 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z790,(R (R Z4926 u14 14) u78 78),Z790,Z790⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5525 u93 93),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2735,Z6428,Z2735,Z2735⟩,⟨Z3758,Z7193,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4070 u14 14) u78 78),(R Z7591 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5030 u14 14) u78 78),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2115 121),Z5821,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3045 121),Z6723,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4390 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1359,(R Z5303 u117 117),Z1359,Z1359⟩,⟨Z2336,Z6060,Z2336,Z2336⟩,⟨Z3322,Z6810,Z3322,Z3322⟩⟩,⟨⟨(R u108 Z590 108),(R (R (R Z4737 u14 14) u78 78) u93 93),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u65 Z1689 65),(R (R Z5430 u91 91) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z6308,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3578,(R (R Z6999 u28 28) u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1888,(R (R Z5573 u93 93) u117 117),Z1888,Z1888⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6486 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3805,(R Z7250 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4094 u14 14) u78 78),(R (R Z7650 u28 28) u116 116),(R Z190 u84 84)⟩,⟨Z1110,(R (R Z5050 u14 14) u78 78),Z1110,Z1110⟩,⟨(R u108 Z2164 108),Z5890,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6746 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4464,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1469 u30 30),(R (R Z5339 u90 90) u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2386 126),Z6116,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3375,Z6831,Z3375,Z3375⟩⟩,⟨⟨Z705,(R Z4800 u91 91),Z705,Z705⟩,⟨Z1741,(R (R Z5460 u91 91) u117 117),Z1741,Z1741⟩,⟨(R Z2612 u116 116),(R Z6362 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3632,Z7079,Z3632,Z3632⟩⟩,⟨⟨Z873,(R (R (R Z4964 u14 14) u78 78) u91 91),Z873,Z873⟩,⟨Z1949,Z5616,Z1949,Z1949⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z6534 u28 28),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨Z3862,Z7370,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3873,Z7412,(R u1 Z12 1)⟩,⟨Z882,(R (R (R Z4969 u14 14) u78 78) u93 93),Z882,Z882⟩,⟨Z1957,Z5642,Z1957,Z1957⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6546 u28 28),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4099 u14 14) u78 78),Z7709,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R (R Z5194 u90 90) u93 93),Z1119,Z1119⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5930,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u62 Z3181 62),Z6751,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z436,Z4484,Z436,Z436⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z5346 u90 90),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨Z2403,Z6136,Z2403,Z2403⟩,⟨Z3386,(R Z6839 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R Z4815 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1752,(R Z5472 u91 91),Z1752,Z1752⟩,⟨Z2630,Z6372,Z2630,Z2630⟩,⟨Z3647,Z7087,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3974 u14 14) u78 78),Z7490,(R u65 Z30 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z4989 u14 14) u78 78),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5682,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2951 121),(R Z6621 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4239 u117 117),Z7800,(R Z297 u78 78)⟩,⟨(R u7 Z1148 7),(R Z5224 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5986,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3210 126),Z6772,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z493,Z4570,Z493,Z493⟩,⟨(R (R (R Z1605 u87 87) u91 91) u93 93),(R Z5371 u90 90),(R (R (R Z1605 u87 87) u91 91) u93 93),(R (R (R Z1605 u87 87) u91 91) u93 93)⟩,⟨Z2443,Z6206,Z2443,Z2443⟩,⟨Z3469,Z6863,Z3469,Z3469⟩⟩,⟨⟨Z754,(R Z4879 u117 117),Z754,Z754⟩,⟨(R Z1790 u43 43),(R Z5509 u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u20 Z2675 20),(R Z6409 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3713,Z7155,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4056 u14 14) u78 78),(R Z7550 u116 116),(R u65 Z63 65)⟩,⟨Z1024,(R (R (R Z5008 u14 14) u78 78) u117 117),Z1024,Z1024⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5732,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6704 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z334,(R (R Z4316 u91 91) u93 93),Z334,Z334⟩,⟨(R u57 Z1242 57),Z5266,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2300,Z6036,Z2300,Z2300⟩,⟨(R u126 Z3293 126),Z6793,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z577,(R Z4696 u117 117),Z577,Z577⟩,⟨Z1650,(R (R Z5414 u90 90) u117 117),Z1650,Z1650⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6264,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3534,(R Z6957 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4932 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u108 Z1853 108),(R Z5534 u93 93),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2745,Z6448,Z2745,Z2745⟩,⟨Z3764,(R Z7213 u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4078 u14 14) u78 78),Z7609,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R Z5036 u14 14) u78 78),Z1082,Z1082⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5834 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6732,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4408 u93 93) u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1439,(R (R Z5315 u90 90) u91 91),Z1439,Z1439⟩,⟨Z2347,Z6072,Z2347,Z2347⟩,⟨Z3333,Z6817,Z3333,Z3333⟩⟩,⟨⟨Z615,(R (R Z4743 u14 14) u78 78),Z615,Z615⟩,⟨(R u65 Z1700 65),(R Z5437 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2573,Z6324,Z2573,Z2573⟩,⟨Z3594,Z7042,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1899,(R Z5586 u93 93),Z1899,Z1899⟩,⟨Z2836,Z6500,Z2836,Z2836⟩,⟨Z3820,(R Z7270 u116 116),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R Z7442 u116 116),(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4974 u14 14) u78 78) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1965 104),Z5655,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2939 57),(R Z6568 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4104 u14 14) u78 78),(R Z7735 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1125,(R Z5201 u90 90),Z1125,Z1125⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5962,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3197 126),Z6755,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z460,Z4494,Z460,Z460⟩,⟨Z1557,(R Z5352 u90 90),Z1557,Z1557⟩,⟨Z2417,Z6168,Z2417,Z2417⟩,⟨Z3415,(R (R Z6846 u28 28) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z723 7),Z4837,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,(R (R Z5484 u91 91) u117 117),Z1757,Z1757⟩,⟨Z2656,Z6380,Z2656,Z2656⟩,⟨Z3661,Z7100,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3990 u91 91),Z7501,(R u65 Z34 65)⟩,⟨(R u20 Z973 20),(R (R Z4994 u14 14) u78 78),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2019 71),Z5688,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z6644,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4256 u90 90) u91 91),Z7822,(R u7 Z306 7)⟩,⟨(R u20 Z1187 20),(R Z5234 u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5994,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R Z3232 u64 64),Z6779,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4633 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5377 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z6226 u116 116),Z2454,Z2454⟩,⟨Z3501,Z6871,Z3501,Z3501⟩⟩,⟨⟨Z775,(R Z4899 u117 117),Z775,Z775⟩,⟨(R u107 Z1808 107),(R Z5515 u93 93),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u20 Z2682 20),Z6414,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3737,(R Z7172 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4060 u14 14) u78 78) u90 90),Z7572,(R u65 Z67 65)⟩,⟨Z1044,(R (R Z5014 u14 14) u78 78),Z1044,Z1044⟩,⟨(R u57 Z2089 57),Z5742,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z6713,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z339 7),(R Z4350 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5276,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2308,Z6044,Z2308,Z2308⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6799,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4714 u117 117),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1656,(R (R Z5421 u91 91) u93 93),Z1656,Z1656⟩,⟨(R u57 Z2509 57),(R Z6288 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,(R Z6969 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R Z810 u78 78),(R (R (R (R Z4937 u14 14) u78 78) u90 90) u91 91),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5561 u93 93),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u62 Z2781 62),Z6460,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3780,Z7224,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4082 u14 14) u78 78),(R Z7616 u116 116),(R u20 Z158 20)⟩,⟨(R Z1097 u30 30),(R (R Z5041 u14 14) u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2143,(R Z5848 u117 117),Z2143,Z2143⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6737,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4422,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5325 u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2356 62),Z6080,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3351,Z6821,Z3351,Z3351⟩⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4747 u14 14) u78 78) u117 117),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1714,(R Z5442 u91 91),Z1714,Z1714⟩,⟨Z2582,(R Z6344 u116 116),Z2582,Z2582⟩,⟨Z3613,Z7050,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4955 u14 14) u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1922 u117 117),(R Z5594 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2842,Z6510,Z2842,Z2842⟩,⟨Z3833,(R Z7297 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R Z7447 u28 28),(R u65 Z22 65)⟩,⟨Z917,(R (R Z4979 u14 14) u78 78),Z917,Z917⟩,⟨(R u7 Z1990 7),Z5662,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2943 57),Z6592,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z259,(R (R Z4115 u14 14) u78 78),(R Z7741 u28 28),Z259⟩,⟨(R u7 Z1132 7),(R Z5206 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5970,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3202 126),Z6761,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z470,Z4508,Z470,Z470⟩,⟨Z1574,(R Z5357 u90 90),Z1574,Z1574⟩,⟨(R u107 Z2428 107),Z6184,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3427,Z6853,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z739 71),Z4842,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1761,(R Z5493 u91 91),Z1761,Z1761⟩,⟨(R Z2662 u116 116),(R Z6395 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3668,(R Z7126 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4010,Z7514,(R u1 Z38 1)⟩,⟨(R u20 Z980 20),(R (R (R Z4998 u14 14) u78 78) u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5696,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2960 121),Z6652,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4291 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1206 u56 56),Z5248,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 Z2281 108),Z6002,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3256,(R Z6783 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u107 Z532 107),Z4650,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1637,(R Z5395 u90 90),Z1637,Z1637⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z6238,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3517,Z6887,Z3517,Z3517⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4923 u14 14) u78 78) u93 93),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1822,(R Z5520 u93 93),Z1822,Z1822⟩,⟨Z2726,Z6422,Z2726,Z2726⟩,⟨Z3754,Z7189,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4065 u14 14) u78 78) u93 93),(R Z7588 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5019 u14 14) u78 78),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u57 Z2102 57),Z5768,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3029 57),Z6718,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4364 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1352,(R Z5299 u117 117),Z1352,Z1352⟩,⟨Z2318,Z6052,Z2318,Z2318⟩,⟨Z3319,Z6807,Z3319,Z3319⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z4734 u14 14) u78 78),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u1 Z1666 1),(R (R Z5426 u91 91) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z6300,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,Z6984,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1877,(R (R Z5568 u93 93) u117 117),Z1877,Z1877⟩,⟨(R Z2795 u56 56),Z6470,(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3789,(R Z7246 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4090 u14 14) u78 78),Z7631,Z163⟩,⟨Z1104,(R (R Z5046 u14 14) u78 78),Z1104,Z1104⟩,⟨(R Z2160 u44 44),(R Z5859 u117 117),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z3119 u116 116),Z6741,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4446,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1459,(R (R Z5333 u90 90) u93 93),Z1459,Z1459⟩,⟨(R u126 Z2377 126),(R Z6096 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3359,(R Z6827 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4788 u90 90),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1729,(R (R Z5450 u91 91) u117 117),Z1729,Z1729⟩,⟨(R Z2607 u116 116),Z6354,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3618,(R Z7072 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z864,(R (R (R Z4960 u14 14) u78 78) u91 91),Z864,Z864⟩,⟨Z1933,Z5610,Z1933,Z1933⟩,⟨(R u120 Z2856 120),(R Z6526 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3859,(R Z7353 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R Z7466 u116 116),(R u65 Z26 65)⟩,⟨(R u20 Z926 20),(R (R Z4984 u14 14) u78 78),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1996 7),(R Z5668 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z6602,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z289,(R Z4197 u93 93),(R (R Z7768 u28 28) u116 116),Z289⟩,⟨(R u7 Z1141 7),(R Z5214 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5976,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3206 126),Z6767,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4536,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R (R Z1600 u87 87) u91 91) u93 93),(R Z5363 u90 90),(R (R (R Z1600 u87 87) u91 91) u93 93),(R (R (R Z1600 u87 87) u91 91) u93 93)⟩,⟨(R u107 Z2438 107),(R Z6194 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3443,Z6857,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z746 71),Z4853,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R (R Z5499 u91 91) u117 117),Z1765,Z1765⟩,⟨Z2668,Z6402,Z2668,Z2668⟩,⟨Z3707,Z7142,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4030,(R Z7522 u28 28),(R u1 Z43 1)⟩,⟨(R u20 Z989 20),(R (R Z5004 u14 14) u78 78),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5711,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z2964 121),(R Z6668 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4300 u90 90) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1228 120),Z5257,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 Z2288 108),Z6020,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3260,Z6787,Z3260,Z3260⟩⟩,⟨⟨Z548,Z4676,Z548,Z548⟩,⟨Z1643,(R (R Z5404 u90 90) u117 117),Z1643,Z1643⟩,⟨(R u108 Z2487 108),Z6250,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3524,(R Z6915 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z791,(R (R Z4927 u14 14) u78 78),Z791,Z791⟩,⟨(R u104 Z1845 104),(R Z5526 u93 93),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2740,Z6440,Z2740,Z2740⟩,⟨Z3759,Z7199,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4071 u14 14) u78 78),(R Z7594 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R (R Z5031 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R Z5824 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),Z6724,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4392 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1360,Z5306,Z1360,Z1360⟩,⟨Z2342,(R Z6062 u28 28),Z2342,Z2342⟩,⟨Z3323,Z6811,Z3323,Z3323⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4738 u14 14) u78 78),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u65 Z1692 65),(R Z5431 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2556 u117 117),(R Z6310 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3579,Z7009,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1893,(R Z5576 u93 93),Z1893,Z1893⟩,⟨(R u126 Z2815 126),(R Z6488 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3806,(R (R Z7255 u28 28) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4095 u14 14) u78 78),(R Z7665 u116 116),(R Z191 u84 84)⟩,⟨Z1113,(R (R (R Z5052 u14 14) u78 78) u117 117),Z1113,Z1113⟩,⟨(R u108 Z2173 108),Z5902,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6747,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4470,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1470 u30 30),(R Z5341 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2388 126),Z6120,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3376,Z6832,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4809 u91 91) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,(R Z5462 u91 91),Z1743,Z1743⟩,⟨Z2613,(R Z6364 u28 28),Z2613,Z2613⟩,⟨Z3633,(R Z7080 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u20 Z875 20),(R (R (R Z4965 u14 14) u78 78) u91 91),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u104 Z1951 104),Z5631,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 Z2908 120),(R Z6536 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3863,(R Z7375 u116 116),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R Z7413 u28 28),(R u1 Z15 1)⟩,⟨Z897,(R (R (R Z4971 u14 14) u78 78) u93 93),Z897,Z897⟩,⟨(R u104 Z1961 104),(R Z5649 u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z6548 u28 28),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4100 u14 14) u78 78),(R Z7710 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R Z5195 u90 90),Z1121,Z1121⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5942,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u62 Z3191 62),Z6752,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z440,Z4486,Z440,Z440⟩,⟨Z1553,(R Z5347 u90 90),Z1553,Z1553⟩,⟨Z2404,Z6148,Z2404,Z2404⟩,⟨Z3388,(R Z6840 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R Z4818 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1754,(R Z5481 u91 91),Z1754,Z1754⟩,⟨Z2632,Z6374,Z2632,Z2632⟩,⟨Z3649,(R Z7093 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3975 u14 14) u78 78),(R Z7491 u28 28),(R u65 Z31 65)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R (R Z4990 u14 14) u78 78),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5683 u117 117),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2952 121),(R Z6622 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4240 u117 117),(R Z7806 u116 116),(R Z298 u78 78)⟩,⟨(R u7 Z1149 7),(R Z5227 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5988,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3211,Z6773,Z3211,Z3211⟩⟩,⟨⟨Z514,(R Z4575 u117 117),Z514,Z514⟩,⟨Z1606,(R Z5372 u90 90),Z1606,Z1606⟩,⟨(R u107 Z2444 107),Z6208,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3470,Z6866,Z3470,Z3470⟩⟩,⟨⟨Z758,Z4881,Z758,Z758⟩,⟨(R Z1791 u43 43),(R Z5510 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u20 Z2676 20),(R Z6410 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3715,(R Z7156 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4057 u14 14) u78 78) u90 90),(R Z7564 u116 116),(R u65 Z64 65)⟩,⟨Z1025,(R (R Z5010 u14 14) u78 78),Z1025,Z1025⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5736,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6708,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4322 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z5267,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2302,Z6038,Z2302,Z2302⟩,⟨(R u126 Z3294 126),Z6795,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z578,Z4702,Z578,Z578⟩,⟨Z1652,(R (R Z5418 u91 91) u93 93),Z1652,Z1652⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6268,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3550,(R Z6961 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z807 u78 78),(R (R (R Z4933 u14 14) u78 78) u117 117),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5536 u93 93),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2772,Z6450,Z2772,Z2772⟩,⟨Z3775,Z7216,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4079 u14 14) u78 78),(R Z7610 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1083,(R (R Z5037 u14 14) u78 78),Z1083,Z1083⟩,⟨(R u121 Z2128 121),Z5838,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z6733,Z3071,Z3071⟩⟩,⟨⟨Z387,(R Z4416 u93 93),Z387,Z387⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5320 u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2348,Z6074,Z2348,Z2348⟩,⟨Z3337,Z6818,Z3337,Z3337⟩⟩,⟨⟨Z618,(R (R Z4744 u14 14) u78 78),Z618,Z618⟩,⟨(R u65 Z1701 65),(R Z5438 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,Z6328,Z2576,Z2576⟩,⟨Z3596,(R Z7043 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4952 u14 14) u78 78) u91 91) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1919,Z5588,Z1919,Z1919⟩,⟨Z2837,Z6502,Z2837,Z2837⟩,⟨Z3823,(R Z7276 u116 116),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R Z7444 u28 28),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z4975 u14 14) u78 78) u93 93) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1966 104),Z5658,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2940 57),Z6572,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4107 u14 14) u78 78) u117 117),(R Z7738 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1126,(R Z5202 u90 90),Z1126,Z1126⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5964,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3198 126),Z6756,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z461 u14 14),Z4496,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1560,(R Z5353 u90 90),Z1560,Z1560⟩,⟨(R Z2423 u43 43),Z6172,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3422,Z6848,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),Z4838,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,(R Z5487 u91 91),Z1758,Z1758⟩,⟨Z2658,Z6390,Z2658,Z2658⟩,⟨Z3663,Z7104,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,Z3998,Z7503,Z35⟩,⟨(R u20 Z974 20),(R (R Z4995 u14 14) u78 78),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2021 71),(R Z5689 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),(R Z6646 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4266 u90 90),(R Z7830 u116 116),(R u7 Z317 7)⟩,⟨(R u20 Z1193 20),Z5236,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5996,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R Z3233 u64 64),Z6780,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4636 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5380 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2458,(R Z6228 u116 116),Z2458,Z2458⟩,⟨Z3503,(R Z6872 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z777,(R Z4900 u117 117),Z777,Z777⟩,⟨Z1814,(R Z5516 u93 93),Z1814,Z1814⟩,⟨(R u20 Z2686 20),Z6416,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3741,Z7173,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4062 u14 14) u78 78) u91 91),(R Z7578 u28 28),(R u65 Z68 65)⟩,⟨Z1046,(R (R Z5015 u14 14) u78 78),Z1046,Z1046⟩,⟨(R u57 Z2091 57),(R Z5743 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3019 57),Z6714,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4352 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5288 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2310,Z6046,Z2310,Z2310⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6800,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4716 u117 117),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1658,(R (R Z5423 u91 91) u93 93),Z1658,Z1658⟩,⟨(R u57 Z2512 57),Z6292,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,(R Z6972 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z811,(R (R (R (R Z4938 u14 14) u78 78) u90 90) u93 93),Z811,Z811⟩,⟨Z1871,(R (R Z5562 u93 93) u117 117),Z1871,Z1871⟩,⟨(R u62 Z2789 62),Z6462,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3782,(R Z7225 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4083 u14 14) u78 78),(R Z7621 u116 116),Z159⟩,⟨(R Z1098 u30 30),(R (R Z5042 u14 14) u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2145,(R Z5853 u117 117),Z2145,Z2145⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6738 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4424,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5326 u90 90) u91 91),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u62 Z2360 62),Z6090,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3352,Z6822,Z3352,Z3352⟩⟩,⟨⟨Z625,(R (R Z4749 u14 14) u78 78),Z625,Z625⟩,⟨Z1723,(R Z5444 u91 91),Z1723,Z1723⟩,⟨Z2585,Z6348,Z2585,Z2585⟩,⟨Z3614,(R Z7051 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4956 u14 14) u78 78) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1923 u117 117),Z5597,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2848 u56 56),Z6512,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3835,Z7298,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R Z7450 u28 28),(R u65 Z23 65)⟩,⟨(R u20 Z918 20),(R (R Z4980 u14 14) u78 78),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R u7 Z1992 7),Z5664,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2944 57),(R Z6594 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4116 u14 14) u78 78),(R (R Z7746 u28 28) u116 116),(R Z268 u14 14)⟩,⟨(R u7 Z1135 7),(R Z5207 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2226 107),Z5971,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3203 126),(R Z6762 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z481,Z4514,Z481,Z481⟩,⟨Z1577,(R Z5358 u90 90),Z1577,Z1577⟩,⟨Z2430,Z6188,Z2430,Z2430⟩,⟨Z3428,(R Z6854 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z740 71),Z4843,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1762,(R Z5494 u91 91),Z1762,Z1762⟩,⟨(R Z2663 u116 116),(R Z6396 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3670,(R Z7128 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4018,Z7515,(R u1 Z39 1)⟩,⟨(R u20 Z982 20),(R (R Z5000 u14 14) u78 78),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5700,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2961 121),Z6662,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4292 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,Z5250,Z1222,Z1222⟩,⟨(R u108 Z2284 108),Z6004,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3257,Z6784,Z3257,Z3257⟩⟩,⟨⟨(R Z540 u91 91),Z4654,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1638,(R Z5397 u90 90),Z1638,Z1638⟩,⟨(R (R (R Z2480 u40 40) u44 44) u64 64),Z6240,(R (R (R Z2480 u40 40) u44 44) u64 64),(R (R (R Z2480 u40 40) u44 44) u64 64)⟩,⟨Z3519,Z6888,Z3519,Z3519⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4924 u14 14) u78 78),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1828,(R Z5522 u93 93),Z1828,Z1828⟩,⟨Z2731,Z6424,Z2731,Z2731⟩,⟨Z3756,Z7191,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4067 u14 14) u78 78) u93 93),(R Z7589 u28 28),Z88⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5020 u14 14) u78 78),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R Z2105 u43 43),Z5777,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u57 Z3031 57),Z6720,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4367 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1353,Z5301,Z1353,Z1353⟩,⟨Z2320,Z6054,Z2320,Z2320⟩,⟨Z3320,(R Z6808 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u108 Z588 108),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u1 Z1668 1),(R (R (R Z5427 u91 91) u93 93) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2542 121),Z6304,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,(R Z6990 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1879,(R Z5571 u93 93),Z1879,Z1879⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6472,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3801,(R Z7248 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4091 u14 14) u78 78),(R Z7641 u116 116),(R Z188 u84 84)⟩,⟨Z1105,(R (R (R Z5047 u14 14) u78 78) u117 117),Z1105,Z1105⟩,⟨Z2161,(R Z5865 u117 117),Z2161,Z2161⟩,⟨Z3124,Z6742,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z418 65),Z4450,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,(R (R Z5334 u90 90) u93 93),Z1461,Z1461⟩,⟨(R u126 Z2380 126),Z6098,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3372,(R Z6829 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4798 u90 90),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1734,(R Z5453 u91 91),Z1734,Z1734⟩,⟨(R Z2608 u116 116),Z6356,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3619,Z7073,Z3619,Z3619⟩⟩,⟨⟨(R u20 Z866 20),(R (R (R Z4961 u14 14) u78 78) u91 91),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1934,Z5612,Z1934,Z1934⟩,⟨(R u120 Z2857 120),(R Z6528 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3860,Z7364,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3895,(R Z7472 u116 116),(R u65 Z27 65)⟩,⟨Z928,(R (R Z4985 u14 14) u78 78),Z928,Z928⟩,⟨(R u7 Z1997 7),Z5670,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2948 57),Z6608,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4211,Z7769,(R Z294 u78 78)⟩,⟨(R u7 Z1143 7),(R Z5216 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5978,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 Z3207 126),Z6768,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4539 u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u93 93),(R Z5366 u90 90),(R (R (R Z1601 u87 87) u91 91) u93 93),(R (R (R Z1601 u87 87) u91 91) u93 93)⟩,⟨(R u107 Z2439 107),(R Z6196 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3445,Z6860,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z748 71),Z4857,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1771,(R Z5502 u91 91),Z1771,Z1771⟩,⟨Z2669,Z6404,Z2669,Z2669⟩,⟨Z3708,Z7145,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4042,(R (R Z7529 u28 28) u116 116),(R u1 Z44 1)⟩,⟨(R (R u20 Z995 20) u28 28),(R (R Z5005 u14 14) u78 78),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5713 u117 117),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6670,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4308 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5258,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u108 Z2294 108),(R Z6022 u116 116),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3261,Z6790,Z3261,Z3261⟩⟩,⟨⟨Z551,(R Z4679 u117 117),Z551,Z551⟩,⟨Z1644,(R Z5406 u90 90),Z1644,Z1644⟩,⟨(R u104 Z2489 104),Z6252,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3527,Z6947,Z3527,Z3527⟩⟩,⟨⟨Z794,(R (R Z4929 u14 14) u78 78),Z794,Z794⟩,⟨(R u108 Z1846 108),(R Z5527 u93 93),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2741,(R Z6442 u116 116),Z2741,Z2741⟩,⟨Z3760,(R Z7200 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4072 u14 14) u78 78),(R (R Z7595 u28 28) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R (R (R Z5032 u14 14) u78 78) u117 117),Z1077,Z1077⟩,⟨(R u121 Z2119 121),(R Z5828 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6725,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4404 u93 93),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1363 u28 28),(R Z5308 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2344,Z6066,Z2344,Z2344⟩,⟨Z3325,Z6812,Z3325,Z3325⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z4739 u14 14) u78 78),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u65 Z1694 65),(R Z5432 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,(R Z6312 u28 28),Z2560,Z2560⟩,⟨Z3589,(R Z7014 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1894,(R (R Z5577 u93 93) u117 117),Z1894,Z1894⟩,⟨(R u126 Z2816 126),Z6492,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3809,Z7259,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4096 u14 14) u78 78),(R Z7688 u28 28),(R Z192 u84 84)⟩,⟨Z1114,(R (R (R Z5053 u14 14) u78 78) u117 117),Z1114,Z1114⟩,⟨(R u108 Z2175 108),Z5906,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6748,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4472,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1471 u30 30),(R Z5342 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2391 126),Z6126,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3382,Z6833,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),(R Z4811 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,(R Z5463 u91 91),Z1744,Z1744⟩,⟨Z2619,Z6366,Z2619,Z2619⟩,⟨Z3642,Z7082,Z3642,Z3642⟩⟩,⟨⟨(R u20 Z877 20),(R (R (R Z4966 u14 14) u78 78) u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u104 Z1952 104),Z5632,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z6538 u28 28),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,⟨Z3864,Z7398,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3875,Z7416,(R u1 Z16 1)⟩,⟨Z909,(R (R (R Z4972 u14 14) u78 78) u93 93),Z909,Z909⟩,⟨(R u104 Z1962 104),Z5652,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z6560 u28 28),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4102 u14 14) u78 78),(R Z7716 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1123,(R Z5196 u90 90),Z1123,Z1123⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5956,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6753,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z450,Z4488,Z450,Z450⟩,⟨Z1554,(R (R Z5348 u90 90) u117 117),Z1554,Z1554⟩,⟨Z2409,(R Z6162 u116 116),Z2409,Z2409⟩,⟨Z3390,(R Z6841 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R Z4825 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,(R Z5482 u91 91),Z1755,Z1755⟩,⟨Z2635,Z6376,Z2635,Z2635⟩,⟨Z3651,Z7096,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3976 u14 14) u78 78),Z7494,(R u65 Z32 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z4991 u14 14) u78 78),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u71 Z2016 71),Z5685,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),Z6626,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4248,(R Z7815 u116 116),(R u7 Z304 7)⟩,⟨Z1182,(R Z5229 u93 93),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z5990 u28 28),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3229,Z6776,Z3229,Z3229⟩⟩,⟨⟨(R Z515 u43 43),Z4630,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1614,(R Z5375 u90 90),Z1614,Z1614⟩,⟨(R u107 Z2446 107),Z6212,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3471,(R Z6867 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z764,Z4882,Z764,Z764⟩,⟨(R u107 Z1799 107),(R Z5513 u93 93),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2680,(R Z6411 u28 28),Z2680,Z2680⟩,⟨Z3733,(R Z7161 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4058 u14 14) u78 78) u90 90),(R Z7566 u116 116),(R u65 Z65 65)⟩,⟨Z1032,(R (R Z5011 u14 14) u78 78),Z1032,Z1032⟩,⟨(R u104 Z2078 104),(R Z5739 u117 117),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6710 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4324 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1250 57),Z5272,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2304,Z6040,Z2304,Z2304⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6796 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u108 Z579 108),Z4704,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1654,(R (R Z5419 u91 91) u93 93),Z1654,Z1654⟩,⟨(R u104 Z2500 104),Z6272,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3563,Z6964,Z3563,Z3563⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4935 u14 14) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u104 Z1857 104),(R (R Z5538 u93 93) u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u62 Z2777 62),Z6452,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3776,(R Z7217 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4080 u14 14) u78 78),Z7612,Z141⟩,⟨Z1088,(R (R (R Z5038 u14 14) u78 78) u117 117),Z1088,Z1088⟩,⟨Z2136,(R Z5839 u117 117),Z2136,Z2136⟩,⟨(R (R Z3092 u44 44) u64 64),Z6734,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4418 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5321 u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2351 62),Z6076,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3339,(R Z6819 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4745 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1704 65),(R (R Z5439 u91 91) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2579,Z6340,Z2579,Z2579⟩,⟨Z3609,Z7046,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4953 u14 14) u78 78) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1920 u117 117),Z5591,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2839,Z6506,Z2839,Z2839⟩,⟨Z3824,(R Z7290 u116 116),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R Z7445 u28 28),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R (R (R Z4977 u14 14) u78 78) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1975,(R Z5659 u117 117),Z1975,Z1975⟩,⟨(R u57 Z2941 57),Z6576,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4108 u14 14) u78 78) u117 117),(R (R Z7739 u28 28) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1127,(R Z5203 u90 90),Z1127,Z1127⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5968,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3199 126),Z6757,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4498 u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1566,(R Z5355 u90 90),Z1566,Z1566⟩,⟨Z2425,Z6176,Z2425,Z2425⟩,⟨Z3424,Z6849,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z733 71),Z4839,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1759,(R Z5488 u91 91),Z1759,Z1759⟩,⟨(R Z2660 u116 116),Z6392,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3665,(R Z7105 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4002,(R Z7510 u116 116),(R u1 Z36 1)⟩,⟨(R u20 Z976 20),(R (R Z4996 u14 14) u78 78),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2022 71),Z5693,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2958 121),(R Z6648 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4268 u90 90),Z7831,(R u71 Z318 71)⟩,⟨(R u20 Z1194 20),Z5241,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u108 Z2279 108),Z5998,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R Z3234 u64 64),Z6781,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u107 Z523 107),Z4646,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5381 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u64 64),Z6232,(R (R (R Z2475 u40 40) u44 44) u64 64),(R (R (R Z2475 u40 40) u44 44) u64 64)⟩,⟨Z3505,(R Z6881 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z778,(R (R (R Z4921 u14 14) u78 78) u90 90),Z778,Z778⟩,⟨Z1818,(R (R Z5517 u93 93) u117 117),Z1818,Z1818⟩,⟨Z2722,Z6418,Z2722,Z2722⟩,⟨Z3752,Z7179,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4063 u14 14) u78 78) u91 91),Z7581,(R u65 Z69 65)⟩,⟨Z1047,(R (R Z5016 u14 14) u78 78),Z1047,Z1047⟩,⟨(R u57 Z2093 57),(R Z5748 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3020 57),Z6715,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4354 u91 91) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1312 u28 28),Z5292,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2313,Z6048,Z2313,Z2313⟩,⟨(R u126 Z3306 126),(R Z6804 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u108 Z585 108),(R Z4720 u117 117),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1659,(R (R Z5424 u91 91) u93 93),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z6294,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,Z6976,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1874,(R Z5565 u93 93),Z1874,Z1874⟩,⟨(R u62 Z2790 62),Z6464,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3783,Z7240,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4084 u14 14) u78 78),Z7622,(R u20 Z160 20)⟩,⟨(R Z1101 u30 30),(R (R (R Z5043 u14 14) u78 78) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2157 u44 44),Z5855,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u108 Z3107 108),Z6739,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z402 1),Z4428,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5327 u90 90) u93 93),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 Z2362 62),Z6092,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3353,Z6823,Z3353,Z3353⟩⟩,⟨⟨Z638,(R (R Z4750 u14 14) u78 78),Z638,Z638⟩,⟨Z1724,(R Z5447 u91 91),Z1724,Z1724⟩,⟨Z2586,Z6350,Z2586,Z2586⟩,⟨Z3615,Z7069,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4958 u14 14) u78 78) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,Z5602,Z1924,Z1924⟩,⟨(R Z2849 u56 56),Z6522,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3854,(R Z7322 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R (R Z7451 u28 28) u116 116),(R u65 Z24 65)⟩,⟨(R u20 Z919 20),(R (R Z4981 u14 14) u78 78),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u7 Z1993 7),Z5666,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),(R Z6596 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4119 u14 14) u78 78),(R (R Z7752 u28 28) u116 116),(R Z269 u14 14)⟩,⟨(R u7 Z1137 7),(R (R Z5208 u91 91) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2233 107),Z5972,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3204 126),Z6764,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4530,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1579,(R Z5361 u90 90),Z1579,Z1579⟩,⟨(R u107 Z2433 107),Z6190,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3430,Z6855,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z742 71),Z4848,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,(R (R Z5495 u91 91) u117 117),Z1763,Z1763⟩,⟨(R Z2664 u116 116),Z6398,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3677,(R Z7130 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4022,Z7516,(R u1 Z40 1)⟩,⟨(R u20 Z983 20),(R (R Z5001 u14 14) u78 78),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5703 u117 117),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2962 121),Z6664,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4294 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1223 120),Z5253,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 Z2285 108),Z6008,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3258,Z6785,Z3258,Z3258⟩⟩,⟨⟨Z546,Z4666,Z546,Z546⟩,⟨Z1639,(R (R Z5399 u90 90) u117 117),Z1639,Z1639⟩,⟨Z2484,Z6244,Z2484,Z2484⟩,⟨Z3521,(R Z6891 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z783,(R (R Z4925 u14 14) u78 78),Z783,Z783⟩,⟨Z1834,(R Z5524 u93 93),Z1834,Z1834⟩,⟨Z2732,Z6426,Z2732,Z2732⟩,⟨Z3757,(R Z7192 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4068 u14 14) u78 78) u93 93),(R Z7590 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5029 u14 14) u78 78),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5779 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3033 57),(R Z6721 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4369 u93 93),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1358,Z5302,Z1358,Z1358⟩,⟨Z2334,Z6056,Z2334,Z2334⟩,⟨Z3321,Z6809,Z3321,Z3321⟩⟩,⟨⟨Z589,(R (R (R Z4736 u14 14) u78 78) u91 91),Z589,Z589⟩,⟨(R u1 Z1672 1),(R (R Z5429 u91 91) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z6306,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,(R Z6992 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,(R Z5572 u93 93),Z1885,Z1885⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6484,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3803,(R Z7249 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z189,(R (R Z4092 u14 14) u78 78),(R Z7646 u28 28),Z189⟩,⟨Z1108,(R (R Z5049 u14 14) u78 78),Z1108,Z1108⟩,⟨(R Z2162 u44 44),(R Z5871 u117 117),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6745,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4452,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1464,(R (R Z5338 u90 90) u93 93),Z1464,Z1464⟩,⟨(R u126 Z2382 126),Z6100,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3373,Z6830,Z3373,Z3373⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4799 u91 91) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1735,(R Z5458 u91 91),Z1735,Z1735⟩,⟨Z2611,Z6360,Z2611,Z2611⟩,⟨Z3620,Z7076,Z3620,Z3620⟩⟩,⟨⟨Z869,(R (R (R (R Z4962 u14 14) u78 78) u91 91) u117 117),Z869,Z869⟩,⟨Z1943,(R Z5613 u117 117),Z1943,Z1943⟩,⟨(R u120 Z2859 120),Z6532,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3861,Z7367,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3899 u14 14) u78 78),(R Z7477 u116 116),(R u65 Z28 65)⟩,⟨Z943,(R (R Z4986 u14 14) u78 78),Z943,Z943⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5671,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2949 121),Z6618,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z295 u78 78),Z4231,(R Z7774 u116 116),(R Z295 u78 78)⟩,⟨(R u7 Z1145 7),(R (R Z5218 u91 91) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5980,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3208 126),(R Z6769 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4562,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1603 u87 87) u93 93),(R Z5367 u90 90),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨(R u107 Z2440 107),Z6200,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3446,(R Z6861 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z749 71),Z4858,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1787 u43 43),(R (R Z5505 u91 91) u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u20 Z2670 20),Z6406,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3710,(R Z7150 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4046,(R Z7537 u116 116),(R u1 Z45 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5006 u14 14) u78 78),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5715,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6672,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4312 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,Z5262,Z1235,Z1235⟩,⟨Z2295,(R Z6024 u116 116),Z2295,Z2295⟩,⟨(R u126 Z3291 126),(R Z6791 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z557,Z4688,Z557,Z557⟩,⟨Z1646,(R Z5407 u90 90),Z1646,Z1646⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6256 u28 28),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3531,Z6948,Z3531,Z3531⟩⟩,⟨⟨Z803,(R (R Z4930 u14 14) u78 78),Z803,Z803⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z5528 u93 93) u117 117),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2743,(R Z6444 u116 116),Z2743,Z2743⟩,⟨Z3762,Z7202,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4074 u14 14) u78 78),(R Z7596 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R (R Z5034 u14 14) u78 78),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5831,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3055 121),Z6728,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4405 u93 93) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),(R Z5309 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2345,Z6068,Z2345,Z2345⟩,⟨Z3326,Z6815,Z3326,Z3326⟩⟩,⟨⟨Z593,(R (R Z4740 u14 14) u78 78),Z593,Z593⟩,⟨(R u65 Z1695 65),(R Z5435 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2567,Z6316,Z2567,Z2567⟩,⟨Z3591,(R Z7020 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1895,(R Z5580 u93 93),Z1895,Z1895⟩,⟨(R u126 Z2818 126),(R Z6494 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3813,Z7262,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4097 u14 14) u78 78),(R (R Z7695 u28 28) u116 116),Z194⟩,⟨Z1116,(R (R Z5056 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u108 Z2177 108),Z5910,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6749,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4474,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1472 u30 30),(R Z5344 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2396 u78 78),(R Z6130 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3384,Z6836,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),(R Z4812 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,(R Z5468 u91 91),Z1746,Z1746⟩,⟨Z2620,Z6368,Z2620,Z2620⟩,⟨Z3644,Z7084,Z3644,Z3644⟩⟩,⟨⟨(R u20 Z878 20),(R (R (R Z4967 u14 14) u78 78) u93 93),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u104 Z1953 104),Z5637,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u120 Z2913 120),(R Z6542 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3866,(R Z7401 u28 28),Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33136 ok33136)
