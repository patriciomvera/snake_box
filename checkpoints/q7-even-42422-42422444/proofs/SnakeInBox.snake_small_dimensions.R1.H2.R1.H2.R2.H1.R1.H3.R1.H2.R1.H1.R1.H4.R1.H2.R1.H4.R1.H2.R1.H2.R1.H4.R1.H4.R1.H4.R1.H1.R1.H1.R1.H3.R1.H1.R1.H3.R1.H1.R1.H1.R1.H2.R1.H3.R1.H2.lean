import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s28931 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008926172358901850) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 8412670162993851039802) (lf 15235113123) (lf 15235113123)) (node (lf 58829174300739) (lf 7453250299084138692628) (lf 58829174300739) (lf 58829174300739)) (lf 16175194287)) (node (node (lf 112711552966797) (lf 8486457122796149047324) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 8855419056655101018196) (lf 3288719399) (lf 3288719399)) (lf 12396644407632502292496) (lf 2097390)) (node (node (lf 46732801187861) (lf 9150539918246993887276) (lf 46732801187861) (lf 46732801187861)) (node (lf 134152768102548) (lf 1103478675124649996) (lf 134152768102548) (lf 134152768102548)) (lf 121510733373595) (lf 3326247)) (node (node (lf 18143888187405) (lf 9150593965840568942644) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570650179) (lf 909809593067159560) (lf 5570650179) (lf 5570650179)) (lf 134155788370116) (lf 98959670804491))) (node (node (node (lf 1597575) (lf 1080989262411497483) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 8855473085556978401338) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 7453232287984164061210) (lf 1679437) (lf 1679437)) (lf 62129386946608)) (node (node (lf 81605370723245044590002182) (lf 9150611967044938924060) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 9150666041026793046100) (lf 12819226791) (lf 12819226791)) (lf 15101206673) (lf 3187075)) (node (node (lf 117108525670533) (lf 837768490630168628) (lf 117108525670533) (lf 117108525670533)) (node (lf 34088820293658) (lf 1103492969715548186) (lf 34088820293658) (lf 34088820293658)) (lf 14832738461) (lf 3342661)) (node (node (lf 2214846487) (lf 918839882200645686) (lf 2214846487) (lf 2214846487)) (node (lf 46734412128261) (lf 6980042760) (lf 46734412128261) (lf 46734412128261)) (lf 130857387475110) (lf 112155286749191))) (node (node (node (lf 13221666949) (lf 810733698457960476) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 8855446067257749012544) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793800333) (lf 909818389160312868) (lf 121509793800333) (lf 121509793800333)) (lf 64877763379250)) (node (node (lf 3288473609) (lf 9150395803058917769260) (lf 3288473609) (lf 3288473609)) (node (lf 11879686289) (lf 8855464099248444571744) (lf 11879686289) (lf 11879686289)) (lf 1728707) (lf 3244301)) (node (node (lf 12349259924) (lf 8855274923874838855732) (lf 12349259924) (lf 12349259924)) (node (lf 35738356211743) (lf 1103489672254357546) (lf 35738356211743) (lf 35738356211743)) (lf 141302345375905) (lf 3342687)) (node (node (lf 53330676293663) (lf 981901273039798326) (lf 53330676293663) (lf 53330676293663)) (node (lf 15369543813) (lf 666609717644263436) (lf 15369543813) (lf 15369543813)) (lf 131407411765419) (lf 1116994970222804999))) (node (node (node (lf 221195) (lf 1053928081825644572) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 8412697194487219961932) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 8781559997477323096102) (lf 6375989319) (lf 6375989319)) (lf 66528440295513)) (node (node (lf 1812127763) (lf 8412580083304722071596) (lf 1812127763) (lf 1812127763)) (node (lf 3691405347) (lf 9150666050922397696102) (lf 3691405347) (lf 3691405347)) (lf 1098999269653250196) (lf 3162395)) (node (node (lf 120407194837147) (lf 8265096207105371308084) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389105) (lf 134703328460868) (lf 106115691389105) (lf 106115691389105)) (lf 15772459235) (lf 1008892087498440732)) (node (node (lf 123705863938193) (lf 1080987063388209206) (lf 123705863938193) (lf 123705863938193)) (node (lf 15503843527) (lf 792710506137124876) (lf 15503843527) (lf 15503843527)) (lf 15906480301) (lf 981901273039798279)))) (node (node (node (node (lf 155659) (lf 1117012563415990362) (lf 155659) (lf 155659)) (node (lf 55528894275619) (lf 9150539925943575281722) (lf 55528894275619) (lf 55528894275619)) (node (lf 120410416455883) (lf 909808494898135060) (lf 120410416455883) (lf 120410416455883)) (lf 16040943791)) (node (node (lf 918828892453732493) (lf 8265123215508996046876) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228243499) (lf 8634085149367948017748) (lf 4228243499) (lf 4228243499)) (lf 123709085573325) (lf 1949886)) (node (node (lf 12147925139) (lf 8412724198492798189612) (lf 12147925139) (lf 12147925139)) (node (lf 531458844581576726) (lf 134699570413580) (lf 531458844581576726) (lf 531458844581576726)) (lf 120960977551514) (lf 3260715)) (node (node (lf 17594132365324) (lf 9150611980239078457396) (lf 17594132365324) (lf 17594132365324)) (node (lf 15235326147) (lf 111055640756232) (lf 15235326147) (lf 15235326147)) (lf 57731273482279) (lf 1008905281637974068))) (node (node (node (lf 873787397950718084) (lf 1080990361923141643) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416589991) (lf 9150503900445091135552) (lf 12416589991) (lf 12416589991)) (node (lf 43985633099844) (lf 7453367395972985421850) (lf 43985633099844) (lf 43985633099844)) (lf 1153054011731837136)) (node (node (lf 1695889) (lf 8855491083462813499420) (lf 1695889) (lf 1695889)) (node (lf 62126769446959) (lf 8855446081551400173658) (lf 62126769446959) (lf 62126769446959)) (lf 1728595) (lf 3260675)) (node (node (lf 1237015) (lf 981883680853508148) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 134700912590880) (lf 105015911276699) (lf 105015911276699)) (lf 12913153249393756454942) (lf 3260743)) (node (node (lf 4228112411) (lf 1026926274868150326) (lf 4228112411) (lf 4228112411)) (node (lf 11953940565910645915652) (lf 666609713080860684) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 66528037642343) (lf 119855827861558))) (node (node (node (lf 188423) (lf 8264952078723155656732) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 9150611986836148224064) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707800064226900869260) (lf 909823886718533668) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1859795)) (node (node (lf 5436219409) (lf 954857684640120876) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 9150621011627589025888) (lf 132503030833297) (lf 132503030833297)) (lf 48933972369429) (lf 3244303)) (node (node (lf 32437673631771) (lf 8412580087702768582708) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575611) (lf 134701583761450) (lf 12953575611) (lf 12953575611)) (lf 1153045214430625952) (lf 3244399)) (node (node (lf 10625756950164884652048) (lf 1053958868151468086) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182341) (lf 7453178237092054122508) (lf 125908377182341) (lf 125908377182341)) (lf 1071986469458493610) (lf 1035933474257109003))) (node (node (node (lf 42334217805837) (lf 8412553052910864777244) (lf 42334217805837) (lf 42334217805837)) (node (lf 26391299309580) (lf 9150593979034708475980) (lf 26391299309580) (lf 26391299309580)) (node (lf 14027448519) (lf 7453340383171314171946) (lf 14027448519) (lf 14027448519)) (lf 8121024600)) (node (node (lf 12013707411) (lf 8043699245025388494892) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 134701314785288) (lf 12148170899) (lf 12148170899)) (lf 14094483606) (lf 3293467)) (node (node (lf 102815008776339) (lf 8855392017465150701620) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115288670369) (lf 134703731163210) (lf 106115288670369) (lf 106115288670369)) (lf 15504007363) (lf 1053928083772227612)) (node (node (lf 15101075617) (lf 1080989262411497526) (lf 15101075617) (lf 15101075617)) (node (lf 14027382981) (lf 7453340366678639755276) (lf 14027382981) (lf 14027382981)) (lf 62129856929871) (lf 1008922873824018516)))) (node (node (node (node (lf 548899) (lf 1026943867054456843) (lf 548899) (lf 548899)) (node (lf 10773132750418740527108) (lf 8412724206189379584058) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129207314784459) (lf 7453205264187376533526) (lf 129207314784459) (lf 129207314784459)) (lf 1974385)) (node (node (lf 385041) (lf 8412724189696705167388) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 8634103163766457532500) (lf 7449600047) (lf 7449600047)) (lf 132506252353743) (lf 2105537)) (node (node (lf 117110136283283) (lf 9150593961442522431532) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515701) (lf 1103478675661520916) (lf 1515701) (lf 1515701)) (lf 14832853205) (lf 3244337)) (node (node (lf 121506572181645) (lf 8855491096656953032756) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161633475) (lf 12348751880) (lf 14161633475) (lf 14161633475)) (lf 61029808136231) (lf 1035926877187244043))) (node (node (node (lf 4630585349) (lf 1117021358502264843) (lf 4630585349) (lf 4630585349)) (node (lf 12349472934) (lf 8634031095177303195712) (lf 12349472934) (lf 12349472934)) (node (lf 114912724082885) (lf 8781559990880253329434) (lf 114912724082885) (lf 114912724082885)) (lf 1153054011731607728)) (node (node (lf 1695903) (lf 6862999537914772619308) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 8855464095949909688410) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6107586627) (lf 3178761)) (node (node (lf 1237139) (lf 1053941275965177908) (lf 1237139) (lf 1237139)) (node (lf 104466155454618) (lf 16443179044) (lf 104466155454618) (lf 104466155454618)) (lf 53332690018385) (lf 3244369)) (node (node (lf 6375858207) (lf 1116998268757737526) (lf 6375858207) (lf 6375858207)) (node (lf 15369543875) (lf 828743704692031500) (lf 15369543875) (lf 15369543875)) (lf 61030076604459) (lf 131948911968267))) (node (node (node (lf 1368199) (lf 8855247889082935050268) (lf 1368199) (lf 1368199)) (node (lf 129205167055019) (lf 9150666030031676768320) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 909831583300042788) (lf 1695823) (lf 1695823)) (lf 2040053)) (node (node (lf 11879587985) (lf 1035922479140749356) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607889) (lf 8634112179761805312100) (lf 132504104607889) (lf 132504104607889)) (lf 48384216547348) (lf 3178773)) (node (node (lf 50031738740763) (lf 9150449850652492824628) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 134701986283568) (lf 12819325087) (lf 12819325087)) (lf 6913040483) (lf 3252619)) (node (node (lf 123705863954589) (lf 1026940568519524406) (lf 123705863954589) (lf 123705863954589)) (node (lf 1468216364241534982) (lf 101164465291276) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 15906726117) (lf 1116998268757737483))) (node (node (node (lf 86321394720901) (lf 8412580074508629049372) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304007577741) (lf 8855473095452583051340) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 909820589123387434) (lf 16040714439) (lf 16040714439)) (lf 2105589)) (node (node (lf 14161207443) (lf 8855355984270085161004) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 134703730999304) (lf 1482805) (lf 1482805)) (lf 189124053770324) (lf 3195173)) (node (node (lf 837756402579759250) (lf 8486484157588052852788) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1153027620231119008) (lf 16442523736) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 8634112179769926238370) (lf 94561624227851)) (node (node (lf 2617548835) (lf 1117019159478976566) (lf 2617548835) (lf 2617548835)) (node (lf 1704134) (lf 7453178241490100633620) (lf 1704134) (lf 1704134)) (lf 13503521126143666995246) (lf 1026937269984591883)))) (node (node (node (node (lf 1335429) (lf 1117015860944044039) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 9150593969139103825978) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053955576194228418) (lf 909828289865531414) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 62129454063665)) (node (node (lf 385031) (lf 9150593952646429409308) (lf 385031) (lf 385031)) (node (lf 16040468655) (lf 8855473099850629562452) (lf 16040468655) (lf 16040468655)) (lf 132506252353741) (lf 17248952545)) (node (node (lf 12147925125) (lf 8855473077860397006892) (lf 12147925125) (lf 12147925125)) (node (lf 1531963) (lf 134700107366420) (lf 1531963) (lf 1531963)) (lf 15101305037) (lf 3350935)) (node (node (lf 990878240020267148) (lf 1008908577555300406) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734412128323) (lf 936859778536783880) (lf 46734412128323) (lf 46734412128323)) (lf 131407143297191) (lf 1116991672695062580))) (node (node (node (lf 2483200005) (lf 7527046286976412385308) (lf 2483200005) (lf 2483200005)) (node (lf 58826892337187) (lf 9150566950839874437184) (lf 58826892337187) (lf 58826892337187)) (node (lf 121509793849485) (lf 909828290536620064) (lf 121509793849485) (lf 121509793849485)) (lf 974899)) (node (node (lf 1140957193) (lf 8264952087519248678956) (lf 1140957193) (lf 1140957193)) (node (lf 132503030849709) (lf 9150639022727563657306) (lf 132503030849709) (lf 132503030849709)) (lf 14698586323) (lf 3293449)) (node (node (lf 12416376981) (lf 8264979113515059462196) (lf 12416376981) (lf 12416376981)) (node (lf 35738356244535) (lf 16442523684) (lf 35738356244535) (lf 35738356244535)) (lf 53332622901280) (lf 3277145)) (node (node (lf 10671579287) (lf 1035940071326974006) (lf 10671579287) (lf 10671579287)) (node (lf 15369609413) (lf 7453151215494289850380) (lf 15369609413) (lf 15369609413)) (lf 58830449360938) (lf 954865381221548043))) (node (node (node (lf 1188959098322862084) (lf 954848888547098652) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1053944579064430763) (lf 8486457149184428113996) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7449747535) (lf 909828290939273254) (lf 7449747535) (lf 7449747535)) (lf 8121147495)) (node (node (lf 1204243) (lf 8043618180232095678508) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 9150639028225121796196) (lf 3959857203) (lf 3959857203)) (lf 1098999269653364932) (lf 3227927)) (node (node (lf 85232590957989897477251082) (lf 8633995059783214399540) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362584112) (lf 16443179112) (lf 4362584112) (lf 4362584112)) (lf 6913024035) (lf 126452897726475)) (node (node (lf 10805813393) (lf 1117012562409111606) (lf 10805813393) (lf 10805813393)) (node (lf 12027736546106338197510) (lf 7453232280287582666764) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16175177933) (lf 1008918475777507404))) (node (node (node (lf 112711552868493) (lf 8265060165114212745244) (lf 112711552868493) (lf 112711552868493)) (node (lf 129753983303820) (lf 8265123246295321624660) (lf 129753983303820) (lf 129753983303820)) (node (lf 62128917192781) (lf 909831590682116158) (lf 62128917192781) (lf 62128917192781)) (lf 2007261)) (node (node (lf 1220629) (lf 8412670155297269645356) (lf 1220629) (lf 1220629)) (node (lf 3557064724) (lf 1103463281961631756) (lf 3557064724) (lf 3557064724)) (lf 51683154083914) (lf 3211559)) (node (node (lf 1286173) (lf 8412724202890844700724) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 666609712007053320) (lf 4765294659) (lf 4765294659)) (lf 57181383442500) (lf 954857684640038923)) (node (node (lf 11476983971) (lf 9150449853951027707962) (lf 11476983971) (lf 11476983971)) (node (lf 58829174317131) (lf 7453205263087864905748) (lf 58829174317131) (lf 58829174317131)) (lf 132507192090855) (lf 1080980466318344199))))) (node (node (node (node (node (lf 155653) (lf 1026940568519524359) (lf 155653) (lf 155653)) (node (lf 1017911383730471075) (lf 8486457139288823463994) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 58829979639883) (lf 909828289731313684) (lf 58829979639883) (lf 58829979639883)) (lf 16040943847)) (node (node (lf 774704907479523460) (lf 8634031075386093895708) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4228259887) (lf 9150566961834990714964) (lf 4228259887) (lf 4228259887)) (lf 12396716465226540220432) (lf 17181819070)) (node (node (lf 46732801122309) (lf 8265123224305089069100) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638307581975) (lf 134702523580428) (lf 34638307581975) (lf 34638307581975)) (lf 120410684874907) (lf 3162411)) (node (node (lf 17594132414484) (lf 8486529193584326639668) (lf 17594132414484) (lf 17594132414484)) (node (lf 3615931174303144902723) (lf 909811792090447880) (lf 3615931174303144902723) (lf 3615931174303144902723)) (lf 1099008066820260036) (lf 837768490630152203))) (node (node (node (lf 1335443) (lf 1117018059967332359) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 9150620990736868098106) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921925) (lf 7453250302382673575962) (lf 44535388921925) (lf 44535388921925)) (lf 132507192107217)) (node (node (lf 1187975) (lf 8634112140179386712092) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 8412724223781565628506) (lf 16040452263) (lf 16040452263)) (lf 16174948497) (lf 3195139)) (node (node (lf 117110136348821) (lf 864790088797044788) (lf 117110136348821) (lf 117110136348821)) (node (lf 34088820228122) (lf 134700510019610) (lf 34088820228122) (lf 34088820228122)) (lf 8265136760400524181660) (lf 3162439)) (node (node (lf 4228128799) (lf 954868679756480566) (lf 4228128799) (lf 4228128799)) (node (lf 55530505150469) (lf 5534689831825006821388) (lf 55530505150469) (lf 55530505150469)) (lf 1071983720075411622) (lf 112155286749195))) (node (node (node (lf 107762072780933) (lf 6862999529118679597084) (lf 107762072780933) (lf 107762072780933)) (node (lf 90068884532267570048622602) (lf 9150593972437638709312) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886822541) (lf 909820588183601188) (lf 130305886822541) (lf 130305886822541)) (lf 2007267)) (node (node (lf 5435957257) (lf 837764092583657516) (lf 5435957257) (lf 5435957257)) (node (lf 16174686381) (lf 9150612004428334268512) (lf 16174686381) (lf 16174686381)) (lf 1728659) (lf 3293453)) (node (node (lf 12349341846) (lf 9150422829054728552500) (lf 12349341846) (lf 12349341846)) (node (lf 34638576148511) (lf 1103492970789290026) (lf 34638576148511) (lf 34638576148511)) (lf 140752589652176) (lf 3309929)) (node (node (lf 53330676293661) (lf 1008922871206674486) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377247941) (lf 8781316788803793485836) (lf 125908377247941) (lf 125908377247941)) (lf 129207851638955) (lf 1116994970222805003))) (node (node (node (lf 352267) (lf 1080949679992520732) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 9150566957436944203852) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 792726998811541546) (lf 7449731143) (lf 7449731143)) (lf 66528373178456)) (node (node (lf 5570256915) (lf 8855301941074556616748) (lf 5570256915) (lf 5570256915)) (node (lf 3691405331) (lf 9150666053121420951658) (lf 3691405331) (lf 3691405331)) (lf 14161600663) (lf 3195163)) (node (node (lf 102814874558611) (lf 8412670159695316156468) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691389089) (lf 1103512763743715396) (lf 106115691389089) (lf 106115691389089)) (lf 15369789635) (lf 1026906486007955484)) (node (node (lf 123708011454621) (lf 1117015860944044086) (lf 123708011454621) (lf 123708011454621)) (node (lf 1892551) (lf 792710507210866700) (lf 1892551) (lf 1892551)) (lf 8855504637150434525356) (lf 981901276059746388)))) (node (node (node (node (lf 286731) (lf 1117012562409111563) (lf 286731) (lf 286731)) (node (lf 29140078338053) (lf 8412697184591615311930) (lf 29140078338053) (lf 29140078338053)) (node (lf 129206509478091) (lf 909808495569223700) (lf 129206509478091) (lf 129206509478091)) (lf 16040911055)) (node (node (lf 918828892453707908) (lf 8634058096983858167836) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7449468971) (lf 8855446078252865290324) (lf 7449468971) (lf 7449468971)) (lf 132505178595533) (lf 2105593)) (node (node (lf 14295408787) (lf 8486511174787770613804) (lf 14295408787) (lf 14295408787)) (node (lf 531454995955236886) (lf 134699570495500) (lf 531454995955236886) (lf 531454995955236886)) (lf 990912328639266970) (lf 3309867)) (node (node (lf 88521223397525) (lf 8634112153373526245428) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 909818389160312840) (lf 13624729795) (lf 13624729795)) (lf 61029942616135) (lf 1008905279020367883))) (node (node (node (lf 872488965) (lf 1117019159478976519) (lf 872488965) (lf 872488965)) (node (lf 12349472934) (lf 8265096213702441074752) (lf 12349472934) (lf 12349472934)) (node (lf 43985633099788) (lf 7674755346455666966554) (lf 43985633099788) (lf 43985633099788)) (lf 1153054011731837104)) (node (node (lf 1433735) (lf 9150638988642703196188) (lf 1433735) (lf 1433735)) (node (lf 62126769446957) (lf 9150593986731289870426) (lf 62126769446957) (lf 62126769446957)) (lf 6107603027) (lf 3293443)) (node (node (lf 10256632915856606773254) (lf 1008905279020384308) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911211163) (lf 134700912672800) (lf 105015911211163) (lf 105015911211163)) (lf 1576312652513787934) (lf 3293511)) (node (node (lf 6375596059) (lf 1035933474257109046) (lf 6375596059) (lf 6375596059)) (node (lf 11953940565911115702276) (lf 6124985642184786214924) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 66528037642341) (lf 123154362794038))) (node (node (node (lf 319495) (lf 8412526031313100505116) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 8855473088855513284672) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898132620) (lf 96762929217572) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1859763)) (node (node (lf 10805715085) (lf 981879282806997036) (lf 10805715085) (lf 10805715085)) (node (lf 12953460881) (lf 8855491120846208843872) (lf 12953460881) (lf 12953460881)) (lf 46734814781461) (lf 3260687)) (node (node (lf 50029859676187) (lf 8486367063997741006900) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953575599) (lf 1103512761998884906) (lf 12953575599) (lf 12953575599)) (lf 140752589553824) (lf 3285391)) (node (node (lf 10625756967207516225552) (lf 1080980466318344246) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670172895966150788) (lf 7674539165976971395084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1062978719843958954) (lf 1053947874981527616))) (node (node (node (lf 80999653353768227677749252) (lf 8633913981795782049820) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741830492172) (lf 8486529206778466173004) (lf 24741830492172) (lf 24741830492172)) (node (lf 16040730831) (lf 7453367404769078444074) (lf 16040730831) (lf 16040730831)) (lf 17181909236)) (node (node (lf 14161191059) (lf 8265060173910305767468) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 134701985955848) (lf 12550824099) (lf 12550824099)) (lf 1622166) (lf 3211553)) (node (node (lf 120407194820755) (lf 9150539922645040398388) (lf 120407194820755) (lf 120407194820755)) (node (lf 141300197630113) (lf 134703731245130) (lf 141300197630113) (lf 141300197630113)) (lf 15504007331) (lf 1053928081825431563)) (node (node (lf 123708011454609) (lf 1117018059967332406) (lf 123708011454609) (lf 123708011454609)) (node (lf 13960265924) (lf 76972793987084) (lf 13960265924) (lf 13960265924)) (lf 62129856929839) (lf 1008922871206674443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035951066443415563) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 8486511182484352008250) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314800843) (lf 909809593067274262) (lf 129207314800843) (lf 129207314800843)) (lf 62129856913489)) (node (node (lf 647185) (lf 8486511165991677591580) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 8855464092651374805076) (lf 11879702699) (lf 11879702699)) (lf 15101206733) (lf 17249018097)) (node (node (lf 10537312389) (lf 8486529189186280128556) (lf 10537312389) (lf 10537312389)) (node (lf 16711622837) (lf 1103486372243030036) (lf 16711622837) (lf 16711622837)) (lf 14832853197) (lf 3309873)) (node (node (lf 720662262378037388) (lf 9150639001836842729524) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235375299) (lf 909831583300042760) (lf 15235375299) (lf 15235375299)) (lf 4353927053985891008550) (lf 1053941277911760948))) (node (node (node (lf 1409392645) (lf 1117024657037197323) (lf 1409392645) (lf 1409392645)) (node (lf 1507504) (lf 8855392024062220468288) (lf 1507504) (lf 1507504)) (node (lf 121510062301387) (lf 909815090625413152) (lf 121510062301387) (lf 121510062301387)) (lf 1153054011597390000)) (node (node (lf 1695919) (lf 7527082324569524437036) (lf 1695919) (lf 1695919)) (node (lf 11216124826914795126800) (lf 9150612001129799385178) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 6107586579) (lf 3211529)) (node (node (lf 1302679) (lf 1080962874132054068) (lf 1302679) (lf 1302679)) (node (lf 104466155389082) (lf 134703328296996) (lf 104466155389082) (lf 104466155389082)) (lf 53332690018337) (lf 3342673)) (node (node (lf 10805829787) (lf 954875276826345526) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 7010429357724455305228) (lf 117111747289283) (lf 117111747289283)) (lf 60480320979018) (lf 136347495350279))) (node (node (node (lf 1630343) (lf 9150395794262824747036) (lf 1630343) (lf 1630343)) (node (lf 129205167022243) (lf 8043735291414593568844) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465227) (lf 909834881834975268) (lf 5436465227) (lf 5436465227)) (lf 2007269)) (node (node (lf 14027071633) (lf 1053936877918666796) (lf 14027071633) (lf 14027071633)) (node (lf 8855301943827497320592) (lf 8855473108646722584676) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 46734747664404) (lf 3195157)) (node (node (lf 50031738707987) (lf 7822338320538517733428) (lf 50031738707987) (lf 50031738707987)) (node (lf 864796144299262110) (lf 134701986414640) (lf 864796144299262110) (lf 864796144299262110)) (lf 7181475939) (lf 3187075)) (node (node (lf 12953329823) (lf 1035947767908483126) (lf 12953329823) (lf 12953329823)) (node (lf 12027736546106338197510) (lf 909804095509135372) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15906726093) (lf 954875276826345479))) (node (node (node (lf 112709673787525) (lf 8855301932278463594524) (lf 112709673787525) (lf 112709673787525)) (node (lf 96768634470540) (lf 9150621000632472748108) (lf 96768634470540) (lf 96768634470540)) (node (lf 1712209) (lf 909820589526040618) (lf 1712209) (lf 1712209)) (lf 2105581)) (node (node (lf 12013756563) (lf 9150503889449974857772) (lf 12013756563) (lf 12013756563)) (node (lf 3557179428) (lf 134704133701640) (lf 3557179428) (lf 3557179428)) (lf 1794139) (lf 3227941)) (node (node (lf 981871590655615122) (lf 8634058110177997701172) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1153027620231053472) (lf 134706147213400) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1876069) (lf 837764092583575563)) (node (node (lf 2885984291) (lf 1080992560946430006) (lf 2885984291) (lf 2885984291)) (node (lf 1704132) (lf 6125039689778361270292) (lf 1704132) (lf 1704132)) (lf 110620845065368920025317422) (lf 1035944469373550603)))) (node (node (node (node (lf 1597573) (lf 1117015860944044043) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 8486529196882861523002) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1053962173398221003) (lf 7453340372176197894166) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 62129789796432)) (node (node (lf 385055) (lf 8486529180390187106332) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 9150621005030519259220) (lf 11745452199) (lf 11745452199)) (lf 123709085556881) (lf 17248952513)) (node (node (lf 14295408773) (lf 9150620983040286703660) (lf 14295408773) (lf 14295408773)) (node (lf 34638576050203) (lf 1103512760522489876) (lf 34638576050203) (lf 34638576050203)) (lf 15101304989) (lf 3178821)) (node (node (lf 990879889489035404) (lf 1026922976333217846) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55530505150531) (lf 111056580591624) (lf 55530505150531) (lf 55530505150531)) (lf 130857387704518) (lf 1116991671687872523))) (node (node (node (lf 4630814725) (lf 8633850931400998748188) (lf 4630814725) (lf 4630814725)) (node (lf 58827831877675) (lf 8412724209487914467392) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 7453340377673756033056) (lf 114912724033677) (lf 114912724033677)) (lf 811091)) (node (node (lf 2214731789) (lf 8486313016404165951532) (lf 2214731789) (lf 2214731789)) (node (lf 12953460911) (lf 9150666044325327929434) (lf 12953460911) (lf 12953460911)) (lf 14295916739) (lf 3326217)) (node (node (lf 12416458903) (lf 8412553066105004310580) (lf 12416458903) (lf 12416458903)) (node (lf 35738356244527) (lf 1103492970520854566) (lf 35738356244527) (lf 35738356244527)) (lf 53332622835744) (lf 3162463)) (node (node (lf 12819095707) (lf 1053954470104891446) (lf 12819095707) (lf 12819095707)) (node (lf 13758931077) (lf 7674512144379207122956) (lf 13758931077) (lf 13758931077)) (lf 131407546245323) (lf 1026922976333217803))) (node (node (node (lf 145136138895364) (lf 1008892084880850972) (lf 145136138895364) (lf 145136138895364)) (node (lf 1053944579064422562) (lf 8634031101774372962380) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5302214727) (lf 7453340380972290916390) (lf 5302214727) (lf 5302214727)) (lf 8121147447)) (node (node (lf 1543675923) (lf 9150422824656682041388) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 9150666049822886068324) (lf 3557187619) (lf 3557187619)) (lf 1098999269653364884) (lf 3277079)) (node (node (lf 85232590957988797898440714) (lf 8855355988668131672116) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362584096) (lf 134702925807678) (lf 4362584096) (lf 4362584096)) (lf 7181459523) (lf 128651921014795)) (node (node (lf 12953329821) (lf 1026943867054456886) (lf 12953329821) (lf 12953329821)) (node (lf 1630403) (lf 7453250294686092181516) (lf 1630403) (lf 1630403)) (lf 16175177901) (lf 1035940071326973963))) (node (node (node (lf 95118293049477) (lf 9150503880653881835548) (lf 95118293049477) (lf 95118293049477)) (node (lf 129754184654988) (lf 8412697198885266473044) (lf 129754184654988) (lf 129754184654988)) (node (lf 53331750395921) (lf 111056983359562) (lf 53331750395921) (lf 53331750395921)) (lf 1941725)) (node (node (lf 29139004465171) (lf 8486457131592242069548) (lf 29139004465171) (lf 29139004465171)) (node (lf 134152768102578) (lf 1103469879031496716) (lf 134152768102578) (lf 134152768102578)) (lf 51683154083866) (lf 3227943)) (node (node (lf 18143888236565) (lf 8486511179185817124916) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 909804095508938760) (lf 5033730115) (lf 5033730115)) (lf 57181383442468) (lf 1080958476085461003)) (node (node (lf 12013854883) (lf 8265060181606887161914) (lf 12013854883) (lf 12013854883)) (node (lf 50032947060803) (lf 720657310548230164) (lf 50032947060803) (lf 50032947060803)) (lf 16175194347) (lf 1080980466318344203))))) (node (node (node (node (node (lf 286725) (lf 1035947767908483083) (lf 286725) (lf 286725)) (node (lf 29140078338083) (lf 8634031091878768312378) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979607107) (lf 7453340371076686266388) (lf 58829979607107) (lf 58829979607107)) (lf 131407411994831)) (node (node (lf 918820095555379332) (lf 8855392004271011168284) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7449485359) (lf 8412724220483030745172) (lf 7449485359) (lf 7449485359)) (lf 12396716473473078771728) (lf 2097342)) (node (node (lf 10182981046450943836164) (lf 8412697176895033917484) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 279253416822489110) (lf 1103496267310956556) (lf 279253416822489110) (lf 279253416822489110)) (lf 120960977617098) (lf 3195179)) (node (node (lf 17594132414476) (lf 8634103146174271488052) (lf 17594132414476) (lf 17594132414476)) (node (lf 13624713411) (lf 84668301131784) (lf 13624713411) (lf 13624713411)) (lf 134156258156740) (lf 864790088797028363))) (node (node (node (lf 1597587) (lf 1117018059967332363) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 9150639005135377612858) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921869) (lf 909828290133966874) (lf 44535388921869) (lf 44535388921869)) (lf 132507192107185)) (node (node (lf 1302673) (lf 8855473069064303984668) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 8486511200076538052698) (lf 16040583343) (lf 16040583343)) (lf 132506252353681) (lf 3227907)) (node (node (lf 117110136283269) (lf 918833285130797108) (lf 117110136283269) (lf 117110136283269)) (node (lf 32438948806682) (lf 1103492970118201376) (lf 32438948806682) (lf 32438948806682)) (lf 53332690034767) (lf 3211591)) (node (node (lf 6375612447) (lf 981890277923356726) (lf 6375612447) (lf 6375612447)) (node (lf 11953868503918561476612) (lf 5682263784414951669772) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 62129454243941) (lf 116553870131207))) (node (node (node (lf 1105927) (lf 7527082315773431414812) (lf 1105927) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 8486529200181396406336) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8707854109071898132676) (lf 93464394285092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007251)) (node (node (lf 3288604689) (lf 864785690750533676) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 8634112177562782056544) (lf 106114751766673) (lf 106114751766673)) (lf 14698569923) (lf 3162383)) (node (node (lf 12349341844) (lf 7822284277342989189172) (lf 12349341844) (lf 12349341844)) (node (lf 96111964126363120197550110) (lf 1103496269324222506) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 123709823778976) (lf 3342697)) (node (node (lf 53330676293649) (lf 1026937269984591926) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111747289221) (lf 7453160222693544607756) (lf 117111747289221) (lf 117111747289221)) (lf 1071986469458690250) (lf 1026926277217255488))) (node (node (node (lf 614411) (lf 1116978477548355612) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 8412724216084984234060) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 792726999885283370) (lf 7449862223) (lf 7449862223)) (lf 8121139304)) (node (node (lf 10134659219) (lf 9150449846254446313516) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 134699569741832) (lf 12550840499) (lf 12550840499)) (lf 1720518) (lf 3244315)) (node (node (lf 120407060603027) (lf 8486457135990288580660) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691323553) (lf 134703462809670) (lf 106115691323553) (lf 106115691323553)) (lf 15369789603) (lf 1026906483658555403)) (node (node (lf 12953329809) (lf 1035953265466703926) (lf 12953329809) (lf 12953329809)) (node (lf 15503777987) (lf 909828289194442764) (lf 15503777987) (lf 15503777987)) (lf 1957999) (lf 981901273039798283)))) (node (node (node (node (lf 548875) (lf 1026943867054456839) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 8634058113476532584506) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 8781559987581718446100) (lf 120410282221763) (lf 120410282221763)) (lf 16040911023)) (node (node (lf 139275) (lf 8855419025868775440412) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 9150593983432754987092) (lf 4228243495) (lf 4228243495)) (lf 15101206735) (lf 2105585)) (node (node (lf 99516339626131) (lf 8634085127377715462188) (lf 99516339626131) (lf 99516339626131)) (node (lf 531458844581478422) (lf 1103469879568367636) (lf 531458844581478422) (lf 531458844581478422)) (lf 120410617757850) (lf 3178801)) (node (node (lf 88521223397517) (lf 8855473082258443518004) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161600707) (lf 909820588183601160) (lf 14161600707) (lf 14161600707)) (lf 61029942616103) (lf 1026919680147488820))) (node (node (node (lf 1409359877) (lf 1117019159478976523) (lf 1409359877) (lf 1409359877)) (node (lf 1441958) (lf 8412670166292385923136) (lf 1441958) (lf 1441958)) (node (lf 42336164282380) (lf 909811793433018394) (lf 42336164282380) (lf 42336164282380)) (lf 1085498367919390896)) (node (node (lf 1695879) (lf 9150666010240467468316) (lf 1695879) (lf 1695879)) (node (lf 62125695672337) (lf 8486529214475047567450) (lf 62125695672337) (lf 62125695672337)) (lf 5704933443) (lf 3318163)) (node (node (lf 1252017190627065862) (lf 1026919677798301748) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 102816351084699) (lf 134701583253540) (lf 102816351084699) (lf 102816351084699)) (lf 1576312102422429726) (lf 3342663)) (node (node (lf 4228112407) (lf 1053947873035026486) (lf 4228112407) (lf 4228112407)) (node (lf 13758931139) (lf 6272559594774731063308) (lf 13758931139) (lf 13758931139)) (lf 1621357445551800420) (lf 125351036895243))) (node (node (node (lf 581639) (lf 8486313007608072929308) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 9150620994035402981440) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854107422429315212) (lf 96764002959396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1728691)) (node (node (lf 11879456909) (lf 1008900880973873196) (lf 11879456909) (lf 11879456909)) (node (lf 16174817457) (lf 9150639026026098540640) (lf 16174817457) (lf 16174817457)) (lf 48933972254741) (lf 3293455)) (node (node (lf 32437539397651) (lf 8633941016587685855284) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953575583) (lf 1103489672657010736) (lf 12953575583) (lf 12953575583)) (lf 1153045214430625952) (lf 3309935)) (node (node (lf 10805829789) (lf 1117009263874179126) (lf 10805829789) (lf 10805829789)) (node (lf 1630279) (lf 720652908609404940) (lf 1630279) (lf 1630279)) (lf 1071985919098699946) (lf 1080969471201902603))) (node (node (node (lf 81000833945388945089052676) (lf 8855274910680699322396) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26391299260428) (lf 8855464088253328293964) (lf 26391299260428) (lf 26391299260428)) (node (lf 13893198023) (lf 7453376411968333201450) (lf 13893198023) (lf 13893198023)) (lf 140754200461496)) (node (node (lf 10403111059) (lf 8412634126500250615852) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 16443179016) (lf 12550824083) (lf 12550824083)) (lf 14094483606) (lf 3244321)) (node (node (lf 120409073901723) (lf 8265123228703135580212) (lf 120409073901723) (lf 120409073901723)) (node (lf 869299194036617376) (lf 134704133898320) (lf 869299194036617376) (lf 869299194036617376)) (lf 15772442819) (lf 1116978477548142599)) (node (node (lf 8265006124671624773776) (lf 1053968763756265526) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13960265924) (lf 5903633724897170210836) (lf 13960265924) (lf 13960265924)) (lf 62129856897103) (lf 1026937269984591879)))) (node (node (node (node (lf 1106053) (lf 1053965467167572064) (lf 1106053) (lf 1106053)) (node (lf 10773348927598900822020) (lf 8634085135074296856634) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129207314768067) (lf 7453232285785140805654) (lf 129207314768067) (lf 129207314768067)) (lf 62129856913457)) (node (node (lf 385035) (lf 8634085118581622439964) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 9150611997831264501844) (lf 11879702695) (lf 11879702695)) (lf 16174948557) (lf 17249018081)) (node (node (lf 12147990677) (lf 8855464070661142249516) (lf 12147990677) (lf 12147990677)) (node (lf 1581241) (lf 1103496267847827476) (lf 1581241) (lf 1581241)) (lf 14832853149) (lf 3162431)) (node (node (lf 990879889489084564) (lf 9150666023434607001652) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8338874188302428700867) (lf 909834881834975240) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407143526599) (lf 1053941275965161483))) (node (node (node (lf 2483134469) (lf 6641602571436743295004) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 9150539929242110165056) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 7453232291282698944544) (lf 114912724082829) (lf 114912724082829)) (lf 974947)) (node (node (lf 927837191354318982) (lf 7822230229749414133804) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11216124835161333678096) (lf 8855473103149164445786) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 12470404363979179180050) (lf 3227913)) (node (node (lf 10671546515) (lf 1116991671687888948) (lf 10671546515) (lf 10671546515)) (node (lf 102816283967642) (lf 134704133701668) (lf 102816283967642) (lf 102816283967642)) (lf 53332689952801) (lf 3277139)) (node (node (lf 10805829783) (lf 1008918473160097846) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 7231790286609372577804) (lf 125907840311491) (lf 125907840311491)) (lf 60480320978986) (lf 136348502523958))) (node (node (node (lf 1188959098322862084) (lf 837755296490635292) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 837765199746654370) (lf 8265096220299510841420) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5436465223) (lf 111056983244836) (lf 5436465223) (lf 5436465223)) (lf 2007253)) (node (node (lf 14027202705) (lf 1080958476085542956) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 9150621013826612281444) (lf 1466419) (lf 1466419)) (lf 48384216432660) (lf 3277077)) (node (node (lf 85231410240267290920763402) (lf 8265060178308352278580) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 134703463465030) (lf 1581121) (lf 1581121)) (lf 7181492323) (lf 3219847)) (node (node (lf 15100813471) (lf 1053962166686400566) (lf 15100813471) (lf 15100813471)) (node (lf 1468229558381068294) (lf 76971719819276) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 15906726061) (lf 954875280248963148))) (node (node (node (lf 95118293082253) (lf 9150449837458353291292) (lf 95118293082253) (lf 95118293082253)) (node (lf 129754184655018) (lf 9150639015030982262860) (lf 129754184655018) (lf 129754184655018)) (node (lf 53331750412365) (lf 909820590197129258) (lf 53331750412365) (lf 53331750412365)) (lf 2105565)) (node (node (lf 14161240211) (lf 8043735273822407524396) (lf 14161240211) (lf 14161240211)) (node (lf 3557179412) (lf 16442523656) (lf 3557179412) (lf 3557179412)) (lf 52232909840411) (lf 3309861)) (node (node (lf 981886983952629915) (lf 8855419039062914973748) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1153027619828400288) (lf 16442523742) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 57731139264549) (lf 918828891043889196)) (node (node (lf 3422855203) (lf 1117021358502264886) (lf 3422855203) (lf 3422855203)) (node (lf 1663051) (lf 7010483405318030360596) (lf 1663051) (lf 1663051)) (lf 13503521126143666798638) (lf 1053958870097805396)))) (node (node (node (node (lf 1204359) (lf 1035953265466703883) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 8855464078357723643962) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053962173263995074) (lf 7453205266386399789082) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 62129789796400)) (node (node (lf 647199) (lf 8634103132980131954716) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 8855491114249139077204) (lf 12819226795) (lf 12819226795)) (lf 132505178579089) (lf 17248821441)) (node (node (lf 14295670933) (lf 9150638997438796218412) (lf 14295670933) (lf 14295670933)) (node (lf 32439015923739) (lf 1103492969447112726) (lf 32439015923739) (lf 32439015923739)) (lf 14832804045) (lf 3195205)) (node (node (lf 1302559) (lf 1080966172666970166) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 111056983244808) (lf 55531042021443) (lf 55531042021443)) (lf 130857387704486) (lf 102258474139659))) (node (node (node (lf 10000375941) (lf 8855211860285916020764) (lf 10000375941) (lf 10000375941)) (node (lf 58827831861283) (lf 8486511185782886891584) (lf 58827831861283) (lf 58827831861283)) (node (lf 121510062301325) (lf 909815091565248544) (lf 121510062301325) (lf 121510062301325)) (lf 811059)) (node (node (lf 3288473613) (lf 8633886968994110799916) (lf 3288473613) (lf 3288473613)) (node (lf 16174686383) (lf 8486529217773582450784) (lf 16174686383) (lf 16174686383)) (lf 14295916691) (lf 3178765)) (node (node (lf 12416458901) (lf 8486340042399976734772) (lf 12416458901) (lf 12416458901)) (node (lf 35738356244511) (lf 134701315325990) (lf 35738356244511) (lf 35738356244511)) (lf 53332220182560) (lf 3277151)) (node (node (lf 12819095703) (lf 1080976068271767606) (lf 12819095703) (lf 12819095703)) (node (lf 15369674949) (lf 666609716570521612) (lf 15369674949) (lf 15369674949)) (lf 131407411962059) (lf 1035930175722176523))) (node (node (node (lf 145136608681990) (lf 1026906483658768412) (lf 145136608681990) (lf 145136608681990)) (node (lf 1417261) (lf 8855392030659290234956) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 7674755353052736733222) (lf 6375989323) (lf 6375989323)) (lf 7986798647)) (node (node (lf 1812111379) (lf 7822284272944942678060) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 8855491124144743727206) (lf 3557187603) (lf 3557187603)) (lf 1098995421161226388) (lf 3293463)) (node (node (lf 85232590957989897410068490) (lf 9150503893848021368884) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738289045536) (lf 134702925938750) (lf 35738289045536) (lf 35738289045536)) (lf 7181459491) (lf 810733698323546123)) (node (node (lf 15100813469) (lf 1035951066443415606) (lf 15100813469) (lf 15100813469)) (node (lf 15503777987) (lf 765688908372852748) (lf 15503777987) (lf 15503777987)) (lf 15906676941) (lf 1117004865827602439))) (node (node (node (lf 112710479093893) (lf 8043735265026314502172) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 8486484175180238897236) (lf 1433647) (lf 1433647)) (lf 62127843418129) (lf 140753864851676)) (node (node (lf 46732801122323) (lf 8634031084182186917932) (lf 46732801122323) (lf 46732801122323)) (node (lf 1098979476296319124) (lf 134699569938444) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 51683154018330) (lf 3260711)) (node (node (lf 18143888236557) (lf 8634085131775761973300) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570601027) (lf 720657306387382280) (lf 5570601027) (lf 5570601027)) (lf 55531914428452) (lf 1116987274648551468)) (node (node (lf 15235080355) (lf 9150503897146556252218) (lf 15235080355) (lf 15235080355)) (node (lf 58829040083011) (lf 909808493555646484) (lf 58829040083011) (lf 58829040083011)) (lf 16175194343) (lf 1117009263874179079))))) (node (node (node (node (node (lf 548869) (lf 1117012562409111559) (lf 548869) (lf 548869)) (node (lf 55528357404707) (lf 8855392020763685584954) (lf 55528357404707) (lf 55528357404707)) (node (lf 99739700883462732043010058) (lf 7674755343157132083220) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16040943823)) (node (node (lf 918828891648401540) (lf 9150539909450900865052) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3154468903) (lf 8486511196778003169364) (lf 3154468903) (lf 3154468903)) (lf 14027448525) (lf 17181819070)) (node (node (lf 10537312403) (lf 9150566939844758159404) (lf 10537312403) (lf 10537312403)) (node (lf 531458844581576742) (lf 134699570364428) (lf 531458844581576742) (lf 531458844581576742)) (lf 120960977617050) (lf 3244331)) (node (node (lf 15944663597068) (lf 8855464075059188760628) (lf 15944663597068) (lf 15944663597068)) (node (lf 14161584323) (lf 909815090625380360) (lf 14161584323) (lf 14161584323)) (lf 1892455) (lf 954862082686615559))) (node (node (node (lf 1597603) (lf 1053968763756265483) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 9150666026733141884986) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 7453340374375221149722) (lf 42336231399437) (lf 42336231399437)) (lf 132507191877809)) (node (node (lf 1433745) (lf 9150620974244193681436) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 8634085152666482901082) (lf 1450033) (lf 1450033)) (lf 8855446076609906966672) (lf 3252619)) (node (node (lf 7822230220957683957892) (lf 954862082686631988) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911276715) (lf 134700912541728) (lf 105015911276715) (lf 105015911276715)) (lf 53332690034719) (lf 3227975)) (node (node (lf 2080595991) (lf 1008911876090232886) (lf 2080595991) (lf 2080595991)) (node (lf 11953940561512599404548) (lf 5903624713299868942348) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 66527500755045) (lf 116553870131211))) (node (node (node (lf 73735) (lf 7822230220953321111580) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 8855464081656258527296) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8117504253868195217548) (lf 93465468026916) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007219)) (node (node (lf 5436088337) (lf 918828887084285996) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607917) (lf 8855473106447699329120) (lf 132504104607917) (lf 132504104607917)) (lf 14698569875) (lf 3211535)) (node (node (lf 1269787) (lf 8265006135112823734324) (lf 1269787) (lf 1269787)) (node (lf 11732412989545260630046) (lf 134701583630378) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 140752589652128) (lf 3162479)) (node (node (lf 10625612834976808796176) (lf 1035944469373550646) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125907840311429) (lf 7305604284502109274124) (lf 125907840311429) (lf 125907840311429)) (lf 1071986469458690218) (lf 1026926274868150283))) (node (node (node (lf 1155085) (lf 8264979100320919928860) (lf 1155085) (lf 1155085)) (node (lf 26391299309604) (lf 8486511192379956658252) (lf 26391299309604) (lf 26391299309604)) (node (lf 14027448523) (lf 909828291207708714) (lf 14027448523) (lf 14027448523)) (lf 8121139288)) (node (node (lf 10403094675) (lf 7822338316140471222316) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 16441966600) (lf 12148170915) (lf 12148170915)) (lf 1720470) (lf 3277083)) (node (node (lf 120409073885339) (lf 8634031088580233429044) (lf 120409073885339) (lf 120409073885339)) (node (lf 141300197744801) (lf 134703731114058) (lf 141300197744801) (lf 141300197744801)) (lf 15772475619) (lf 1035913683047514123)) (node (node (lf 15100813457) (lf 1053967664244621366) (lf 15100813457) (lf 15100813457)) (node (lf 15503843527) (lf 101164465717260) (lf 15503843527) (lf 15503843527)) (lf 62129856929895) (lf 1008922871206674439)))) (node (node (node (node (lf 286739) (lf 1026943869403299936) (lf 286739) (lf 286739)) (node (lf 55528894275589) (lf 9150566947541339553850) (lf 55528894275589) (lf 55528894275589)) (node (lf 129206375243971) (lf 7453178242589612261398) (lf 129206375243971) (lf 129206375243971)) (lf 8855513644349823500462)) (node (node (lf 253969) (lf 9150566931048665137180) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 8486529211176512684116) (lf 7449468967) (lf 7449468967)) (lf 16174948559) (lf 2105569)) (node (node (lf 117108525670547) (lf 8855446056262632734764) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526453) (lf 1103473178103300116) (lf 12953526453) (lf 12953526453)) (lf 15101305051) (lf 3211569)) (node (node (lf 88521223348365) (lf 9150620987438333214772) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 111063023042568) (lf 15235342531) (lf 15235342531)) (lf 57731273252903) (lf 1026919677798285323))) (node (node (node (lf 2483101701) (lf 1117021358502264839) (lf 2483101701) (lf 2483101701)) (node (lf 1507494) (lf 8486457142587358347328) (lf 1507494) (lf 1507494)) (node (lf 43985633050636) (lf 909811794104107034) (lf 43985633050636) (lf 43985633050636)) (lf 9445818464107209818288)) (node (node (lf 1433759) (lf 810742494550982700) (lf 1433759) (lf 1433759)) (node (lf 62126769446929) (lf 8634103167064992415834) (lf 62126769446929) (lf 62126769446929)) (lf 5704933395) (lf 3326211)) (node (node (lf 1252030385236402182) (lf 1035926877187260468) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 104466155454634) (lf 134701985955876) (lf 104466155454634) (lf 104466155454634)) (lf 1843297) (lf 3244363)) (node (node (lf 6375596055) (lf 1080969471201902646) (lf 6375596055) (lf 6375596055)) (node (lf 14295802051) (lf 6493920523659648335884) (lf 14295802051) (lf 14295802051)) (lf 1925227) (lf 131950455947318))) (node (node (node (lf 1237127) (lf 8633886960198017777692) (lf 1237127) (lf 1237127)) (node (lf 129205167038635) (lf 9150639008433912496192) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898083468) (lf 111063023042596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 134155586912434)) (node (node (lf 14026940557) (lf 1026915279751790636) (lf 14026940557) (lf 14026940557)) (node (lf 16174686353) (lf 9150666047623862812768) (lf 16174686353) (lf 16174686353)) (lf 48384216547396) (lf 3326223)) (node (node (lf 50031738724379) (lf 8855301945472603127860) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 1103496269726875696) (lf 12819325103) (lf 12819325103)) (lf 1859683) (lf 3342703)) (node (node (lf 106113677910173) (lf 1008926169741606966) (lf 106113677910173) (lf 106113677910173)) (node (lf 56630151012419) (lf 7453205258689818394636) (lf 56630151012419) (lf 56630151012419)) (lf 16175177963) (lf 1116998269764829248))) (node (node (node (lf 81000834017446539126980612) (lf 9150422815860589019164) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 9150611993433217990732) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 7674755355251759988778) (lf 16040714443) (lf 16040714443)) (lf 140754200461496)) (node (node (lf 12013723795) (lf 8486421102795223040044) (lf 12013723795) (lf 12013723795)) (node (lf 837768498751226002) (lf 134703328296968) (lf 837768498751226002) (lf 837768498751226002)) (lf 66526963769429) (lf 3277089)) (node (node (lf 120409073868947) (lf 8412697181293080428596) (lf 120409073868947) (lf 120409073868947)) (node (lf 1153027620231119024) (lf 16442441816) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15772442787) (lf 1116978477548142603)) (node (node (lf 1335331) (lf 1080990361923141686) (lf 1335331) (lf 1335331)) (node (lf 1622212) (lf 7453160227091591118868) (lf 1622212) (lf 1622212)) (lf 62129856897071) (lf 1026937272333533268)))) (node (node (node (node (lf 1204357) (lf 1053965465221333003) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 8855446063959214129210) (lf 1368103) (lf 1368103)) (node (lf 981897982156300482) (lf 7453250300183650320406) (lf 981897982156300482) (lf 981897982156300482)) (lf 62129856716849)) (node (node (lf 647179) (lf 8855446047466539712540) (lf 647179) (lf 647179)) (node (lf 12819243183) (lf 8634112170965712289876) (lf 12819243183) (lf 12819243183)) (lf 14027432081) (lf 17249018049)) (node (node (lf 14295474325) (lf 9150611975841031946284) (lf 14295474325) (lf 14295474325)) (node (lf 16711688377) (lf 134700107284500) (lf 16711688377) (lf 16711688377)) (lf 15101305045) (lf 3244351)) (node (node (lf 990879889489084556) (lf 954865381221548086) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 107758045659144) (lf 1613893) (lf 1613893)) (lf 131407143526567) (lf 1116991671687872519))) (node (node (node (lf 4630618117) (lf 774704901438930972) (lf 4630618117) (lf 4630618117)) (node (lf 32438747504683) (lf 8412697187890150195264) (lf 32438747504683) (lf 32438747504683)) (node (lf 112713566560397) (lf 7453250305681208459296) (lf 112713566560397) (lf 112713566560397)) (lf 974931)) (node (node (lf 1187857) (lf 8043591158634331406380) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 9150621008329054142554) (lf 11879702701) (lf 11879702701)) (lf 1745107) (lf 3260681)) (node (node (lf 10805764245) (lf 7822257255745224917044) (lf 10805764245) (lf 10805764245)) (node (lf 1564735) (lf 16442392612) (lf 1564735) (lf 1564735)) (lf 53332287299617) (lf 3342675)) (node (node (lf 12819112095) (lf 1026932871938015286) (lf 12819112095) (lf 12819112095)) (node (lf 14295867589) (lf 7305577262904345001996) (lf 14295867589) (lf 14295867589)) (lf 60480320782378) (lf 136347495350283))) (node (node (node (lf 1188959098322862084) (lf 918820090991263772) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1053937981860438178) (lf 8412670172889455689804) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 6376005711) (lf 7453250308979743342630) (lf 6376005711) (lf 6376005711)) (lf 2007221)) (node (node (lf 936845490254913676) (lf 1116987273641377836) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 3691421747) (lf 8855491123045232099428) (lf 3691421747) (lf 3691421747)) (lf 121510330671253) (lf 3162391)) (node (node (lf 85232590831888008332066826) (lf 8486421107193269551156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 134704134553680) (lf 35738356162593) (lf 35738356162593)) (lf 6913024067) (lf 125353386082315)) (node (node (lf 123708011454623) (lf 1080983764853276726) (lf 123708011454623) (lf 123708011454623)) (node (lf 1468229558850871302) (lf 76972793561100) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 16175177957) (lf 954875276826345483))) (node (node (node (lf 112710479126669) (lf 7822338307344378200092) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693907596) (lf 9150666036628746534988) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192783) (lf 8781559999676346351658) (lf 62128917192783) (lf 62128917192783)) (lf 2007277)) (node (node (lf 7748434236364146507923) (lf 8265096202707324796972) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140413874196) (lf 134706147213320) (lf 29140413874196) (lf 29140413874196)) (lf 50033349713947) (lf 3162407)) (node (node (lf 981886983952621714) (lf 9150566944242804670516) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1597507) (lf 134706147213416) (lf 1597507) (lf 1597507)) (lf 57731139018789) (lf 954857684640038919)) (node (node (lf 2886000675) (lf 1117024657037197366) (lf 2886000675) (lf 2886000675)) (node (lf 50033081294923) (lf 7305631310497920057364) (lf 50033081294923) (lf 50033081294923)) (lf 13503521126143398363182) (lf 1053958868151468043)))) (node (node (node (node (lf 1335431) (lf 1080989262411497479) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109417990) (lf 9150611983537613340730) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1053962173398212802) (lf 909811792090529818) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 62129789599792)) (node (node (lf 647215) (lf 8855464061865049227292) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 9150639019429028773972) (lf 16040452267) (lf 16040452267)) (lf 16175079633) (lf 3162371)) (node (node (lf 99516339626117) (lf 9150666019036560490540) (lf 99516339626117) (lf 99516339626117)) (node (lf 34088820293674) (lf 134700241584150) (lf 34088820293674) (lf 34088820293674)) (lf 14832803997) (lf 3227973)) (node (node (lf 2214846491) (lf 1116994970222805046) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 1071967769371164680) (lf 55531042086981) (lf 55531042086981)) (lf 127008761233574) (lf 105557411676171))) (node (node (node (lf 13221601413) (lf 9150359765465805717532) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 8634085138372831739968) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323533) (lf 909815091967901728) (lf 130306155323533) (lf 130306155323533)) (lf 679987)) (node (node (lf 2214731785) (lf 8855247897879028072492) (lf 2214731785) (lf 2214731785)) (node (lf 12953460909) (lf 8634103170363527299168) (lf 12953460909) (lf 12953460909)) (lf 1794259) (lf 3195149)) (node (node (lf 10738647188) (lf 8633913994989921583156) (lf 10738647188) (lf 10738647188)) (node (lf 35738356211759) (lf 1103478677137915946) (lf 35738356211759) (lf 35738356211759)) (lf 123709890896033) (lf 3318163)) (node (node (lf 1318945) (lf 1117004865827602486) (lf 1318945) (lf 1318945)) (node (lf 14295801989) (lf 666609716973174796) (lf 14295801989) (lf 14295801989)) (lf 131407411962027) (lf 1080966172666970123))) (node (node (node (lf 106507) (lf 1035913683047727132) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 9150539935839179931724) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 909818390502785062) (lf 7449731147) (lf 7449731147)) (lf 2039929)) (node (node (lf 5570207763) (lf 8265006130714777223212) (lf 5570207763) (lf 5570207763)) (node (lf 3959873587) (lf 9150639029324633423974) (lf 3959873587) (lf 3959873587)) (lf 9003002017000365523092) (lf 3326231)) (node (node (lf 102815008792731) (lf 8043735278220454035508) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362469408) (lf 1103496271069052996) (lf 4362469408) (lf 4362469408)) (lf 15504023779) (lf 837755296490422283)) (node (node (lf 106113677893777) (lf 1053965465221333046) (lf 106113677893777) (lf 106113677893777)) (node (lf 1695943) (lf 765688909446594572) (lf 1695943) (lf 1695943)) (lf 15906676909) (lf 1117004866834595916))) (node (node (node (lf 112711552835717) (lf 8412670146501176623132) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 8634058127770183745620) (lf 3288719403) (lf 3288719403)) (lf 62128917192721) (lf 17248936127)) (node (node (lf 29139004465157) (lf 8855392013067104190508) (lf 29139004465157) (lf 29139004465157)) (node (lf 134152566751380) (lf 1103475376589717516) (lf 134152566751380) (lf 134152566751380)) (lf 50033282596890) (lf 3309863)) (node (node (lf 15944730714125) (lf 8855446060660679245876) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 909808493555515400) (lf 5033746499) (lf 5033746499)) (lf 134156258156770) (lf 1116987273641295883)) (node (node (lf 12013887651) (lf 8265096210403906191418) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 7453232284685629177876) (lf 58829979623499) (lf 58829979623499)) (lf 16175194319) (lf 1117009263874179083))))))
set_option maxRecDepth 524288 in
private def p28931 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11e4214424780c6091a121c0630485056e030815a8d4b1d4435246f38ea21bca3a2c7531a911a7e3a9869e8e331d4c3a344b58e3212d23a1c7190e9d1d0638c87448e7f1c643a047338e321cca390c7190e411cf639f874c8e731cfc3a146f58e7e1bd2357c74b0d5d1cde3a5873c8e6b1d2c39c46ef8e961bba351c7550d451c763aa871c8de31d5437844b58e6e12d2357c7350969004e35780128d571aac00946a98d52004a352c6a500251a8e35180128d3f1a7c0094055817e011c02a4345863606a4144834499cb012c6724d0181c201246804d95833e3652336c6510cd919be328866e8aff194c2bf42ff8cae0bfa647c051191d089e028822689b7195426d45858ca616122c0c6530b01160e329858289c3195427044dd8caa137226cc65509b1137e32a84de85fb195c17e43018cae0c0217dc65705f5329632b8ca498ff014463f4d9d8d1e19f26cdc2a51a45348632e864080ab348402a4d9980562f4a6cbcb7f02fe2dea6cac06101ba05ec0aa4d938ada00a26c8c13b18cd14fe21f853e9b1f14cc6384d87850603141ab82b09abf018c0d4831b1b0e0552375c53518bd1b8e03186ef0dd61d2c3aa87090dc6357a6c6c5e10889362e2f082749a6f06a402583031a6d33d60248cf48daf1d4c36b8d4c80af011c02b4d898d1e1a1238bc6d90e2d361e37382469b0b12fc2864d838bf634d634686868dcf34d43734c1998b20c0c60c4d81892a1112370c7530dc135fe02f80bd04ca00d40354d7d804a0f2a6bdc1b5016935e61f184e88e0b1c1412344858c32121227bc4f70c811c3613280bd0e190876025821c9aef0d5c38646cb84ea021a050c6cb014135d606a8d7388d202d26b8c47101690aee15d80b49adf0af405a46d58e961b526b6c617090535ae24f86329ad31c8c358472599fa1c926b3c0cf0111343e68780a099cb0a1c6724d6581aa1c9e14980b48d8b01841468059808e028436287530d6201640028ce685930b2405a46c9807e0212003c0a10d8a1b243a987510d621c9c02b800707a1358e02882950169358618186fe9abf091c00781549abb125c05a4d5b805601ba6acc6b50e0d355e060845b0d4d355622980471a290f4e02383d29aa70304230858f0d4d354614f825a8d9f1b3c0504d4f808e338a294c5350a513536023812c9a970ce40e346a7808e1a9a6a4c6c50141339e673821c9a87011c6a14cf599ea1c1a6a3c6b50e21351602380570d621d4c36b812c80bb011c02e4d43805e0152689c357056933ce29a84848dff011c689873f0dfe086c007800519e5344e02386b90dba344a687cd0f043d35061f1859e9a7f1b643724cfb8026028467d86a28e171cfc385471f8ea21c7a396c7190e591b1e36380a09a7b0a643144d219a42071a69dc047017201ac02b8d398d6a1b0269bc0e1025529ae55683ff14d508fe031823e9a6b1d2c38446c38e161cfc3614d3383f20a6c12d4d318db21c1a366c6cd014134be16c82f49a5b0b641924d2b83c60dca694c0e702ed349e2d386649a13032c6844d2585b20c82691c46b016933860528ce08e0b028467d87048e071d4c38146fb8ea21bea690c6ed0d6b1d4435a4d0d8092343268fc2d905e534761c2844e8e1f1c1438782b28d7f1d5435f4d178eaa1c12687cd0f0df5342e0258d168def067c0be80a100da1b143a986bc8d5b00fc04346a18dee1bfc35086ad0d621cac6854d1b8d920282353c0a10d8a1b2435086a70d621c9c685cd0b00b134663a887269a2f07dc10e4d1586fe0f62689c055000604aa387c7550e1d344623380b49a1b343405046d98ea21b62687c7510d9134363658ca702551c4e35687129a17001c1e94d09831e3382683c7530dad33e60248cf89a0b012401780bf19c701540508ce30d61340e3a586e699df33bc37b4d01834e04aa67fc7530ded33f63aa86e28e471d4c3914cfb8eaa1b1a67cc0e119ef02843648cf58d4e1b6409646db8db61d2c37e4cf382560154678c6d719df1d4c3584ced8dd61b4e3aa86d299d71ab437f4ce98aa616ca673c6ff01421ab43664259853a0962672c1f704351c3615880a10e1a338e3a986c499c300f40414cdf8d1a17f43414cdd8caa0edc28e84d899b707ec0fe864e9977148465d4cd983ca0b2c1ba4cd780ee113a66ac397089d334e0a7818299a3128c05a4ccf854e0d62335c6510d2619aa666c4ab09f5332e32a84b70a3e045c26d4cc9825204fa663c1c306b533160698374998719443354cc186620ccc1758256997f193c2b8c023004a15c265ec201053e095a65dc1df00ee065a65cc643193932de14e8254996b0a6c12b4cb380261c6c3a9869e8cdb1a2c3364cb1853a095a2a0c38b0a8132be236838b083d29b65368a7194e216942d58a7294e329dc2d38a7094db29bc53685a914d532b615986f70ea61c3238ac7530e2932ae348867c99531ca4653c74b0db5329617282fa994702b401446978c92139a337c6970cdd1cee3a9873a99431464227454188da105a29fc5410a7e19f264fc6570b093276290867c99370ffc27c4c99853e096264bc1f904a932561ff85b69927146433e4c9187fe13fa647c59918fd323607580f50329322e24684a10169322607a8172990f196c33344bd897612f40144c858cce18e41794c8385561882640c2df06720c7a63fc1f90536089a63ec2ab04cd) (ReplayFast.packedGroup 6 0xb40bd80570d621adc370869f0dde055c0e484b11a250f3e14381f7063636c4123417f81ba05fc34f815700da04142ab83cf09620e641c143699abe300a121c28703ee090c60d831b048e1c1c35a8d431825090e14383690dfe0c0c0708deb18a10566071822d02b2090c5c147058c0e1a021a2c46508ae30c43138c2a84870a1c0fb8243014a03340688b7b170e05f40cf834517022e3c09c852916fe0c6406e8dce868b067c14b828703ee03846e7831906891b0e14b834588ea2e3a121c28703ee090c5c08b8f048b04e42948b7f0632091c3848d031b2a04ec5c34243971e0a1c1218b7b048a2e1c0be86c317110916122813d1b2d090e1b080e1052e0a1c0fb806300960d145c382431812090412e82d3173a35342328457173e189c5cc424386c20d1407081a7050e07dc121825d1b4d0d160d38297036e09140bc8345036e2bc414b84511b7e02d45cc80150a7d1b8e2b085828a5306f414b847586c20d4a21ec19f035630fa1a2c28703ee018c02586cd0e16374a122c1b706ca0a5c14381f7034e03846e88dce82b3038c14381f700c6012c1168159019a034406a8b8317262e1c5bd824517320c6c0be86e31b9e091c21e81c90006345c35e86c708ea01b20acc159170508de60c8ce482b3038c14381f700c6012c1a28237048a2e4c5c3831b0dc6091c0e487091a2e340c3638ddd02b10d16071828703ee0d1411bc23701c60a1c0fb806300962e4c18d81a9048e1c1c68b86d90d8e34dc2288b81009e35ea1b4c1a9034e306a11bc23701c50d165c98b87063605ec1238b7f0e0e1b6469b8b8102722e3a122c1a9033e30ea121c17901062e1c01e817b16fd08de1168299050e07dc031804b17262e7c5ce831b0352119438240e3845a308462b8b8b048a2f6401580b904860a5c1a28529186a067c5ff836918b2035462e80570ea21ac435b82370dc21bbc0aa81590392038c60a4c59851631840cf80b90056015c35886b30d6e1b8435f86ef00d6072412e823705a605540ac862701c6317460ac53509f12ffe1b08c588a53308462b8b8b048a2f641a280b9005614a41b4809b00ae1ac435986e10d7e01ac11b815501c204dc60a436998ae09141b48bd88a5330845c58345017200ac5ff80dd06d2026c294805686d330841b48b8a988315442be45298d621acc37086bf02aa08dc0354369868a02e43618c40868b05f40bf8c3517fe04f462c4243971609145ec80b918ae308462d85291842315c5c5824517b202e4015822d00ae05f461a80d102fe2ffc62d81a906360a2405c804700c21ac438187150e8a090c12e8de5068a0b4c1b48c5d0c4e36a21b4c45718bd0d161aa8369068a04dc60c4de5853236a6630846518bd1bae3488682848b08b40668b8b1842315c6fc8c35017e09142948c5b052e1bac0178c408dd702fc0cf804700c2015c35886b70d6a341c37781c90dd6379460a46eb809e06f405a84511a360a2c6308d9b0dd63172689c0471b521d1259dc51d0cf914a621e86b100ae000c0028d12887b0c6c14486e10e0637ec0078246848b02fc0cf80cd02f205ec5ff8c41007a07cc0178083010a015c12e82710d623564381873b013e0a24145824518b631840a78b3b0cfe19f421e8c5f0a5231726fec6b100b537ee18d81a902a937e662c8c2117163104017813b182a069c0708d6c9bef1c1c35a805a8de707cc12086f3042537d625b8cdc9b3706f40278d9a9be700ac0be80549be315842e546c384c61b0a6f7c0a7014a0d4a6f6cca70d5135b66b6805a9bd735b46a14de985b20c7a6f3c0cf032210f40424de581c21d326efc2df064134fe328867c995b0a042c68615195a0872292c525025a34fc0ab4c09833e1c2468b8d030dde377c3634c079812301a18ec31d0611378e0828de18daa1aa26efc1c902ae37762928b9c9bb7015c0158be49bb337546ebc6b100b937560fb87031ba7091c6e8c31906a5373e0aa86e7048d302622b8c089b9b030413f825f1ab1372e060805c9b930d4c15286808beb17d45cf453f810a14fc0f6443f887e021a6e3c5d504e937160d380e10259370e1528d709b831254319470f84fe1c3c1204dbf88ae2e726dec5d30cf932e61dc85dd1972160a6ddcce51b731b6c6804db7866e0d6a6dac31906aa0d4a6d9c19f02f600b402a4db18e0e36be35a805c9b5b038402b8dab8d62341c3a64d5983e600bc6ac82409b53149427c46c3806a07cc03586c30481369e67a82409b4b1b640964d599ab2015a6d1c6b500ad0e1e1c483870c9d368602b8cf11a01367e3478c929aeb1a3c3404d45805a03740d38d449adb1ac4683812c8de71bcc3834d5f82fe354a6adc5630051355e37e8ca70255354e06e8d129a9b06ac67c470d80be1c32673c04b19cd343e0258d0e8def02ec37b4d49819235b269dc0651aad34561408d528d4301343504d0583423412689c2891abd33ce22b8cf28eab0a0c689475388ba34523a8c05f1a751d3e0298d748e9b06846a643d388aa0f4a3a5c05f1ab5016e023805a82ab01840aa421b8096086a037c05f00dd091603182448483018c120415780c2055a0aec06102b90f5602683d480d7017c03543d1809a0f421ecc04d07b10f5e02683d682b301840ac42218096088210fc04b043d04b6024812c825f0124097412b809204aa203c065080d01b602f806c8e8f)) (q (ReplayFast.packedGroup 6 0x2e1e28f851517071fcc384880497030b1c3174b7f80c2018c1918b7b866e1a123a4cb7b0e9220a25bdcb7b0fb6174c2ee882716d220725bdc06500be2c925b4c06500c61cda5a1c2bf06dd2c9623c842a9643018402f8b1d83860612578c4a501691d2603280630bae173c40e88270e6f154c2dc4709895613fa370c04b0e5634646758d1b00160872369c0cb01691b0e289850a8beb106c20f8385194116561bf843e8aaf01243a98ca9025501ae0c0806a8a9700c406080568a8b159c2e2453f8a36066a294c031087f0f6421ecd6900ad0f3e14c862708d6183a1d5c4bf0a090e3e0dc80ed02e10e362f0844c86d7152c33a854486d306b4181812a868b12fc28785048317039c0d9818b02e10c762e88df081eb05c40ba80f50a0909c612f81f30e1d09160408196846f15bc6c942158b2a193a0c7c51f0cf9038e1c7838d0c9d020e37a86aa80ab08b40718055016e02440418b4318462e3405f80c3017230dc6378bdb046e00f40c78de7042a091429f8c43036e06d40f88c690112305a11bcc231886300401681f1046e0a5c0db874f18da31d42c7805b048733bc10e423783e231a40448d91182d02261818d370db6086a041c055011e024405b80e3045a07dc04480bf018602e40418b21183a30ac5e4824317e200f4684818f042a379c12e8245048214fc38381b7036a04f437d8237184d090e0168271052e0d940db824284e3309c0ac8c0f027630920acc30301b6355c672408380aa022405c80bf0122038c1168083179e056409e8be482b32ee40ac8be9036e0d9414b802d048737546fe415983ee0c6c12387070db234dc18e813b06d1020e02a8089017e023c04880e3045a020c1218159187204e46088c3301c200bc1384159852e0d940db813d1baa313c35881588487020c02a8089017e038c0fb8091048630ec18d82470e0e1b6469b8c11027230e21a1c00300b5090e0fb8d0904ba090438386fb19ca04dc09e8c1918f1020e02a808901c608b404180bf011e02441218bf9187200b406e8271852e0d8402d8d6d0d6230440de8dd4848702441b28297036e37543588243005a016a121cbfd02b300bc02d408380aa022405f80e303ee02440418c3b17f20c6c016815881070154044809101c6020c601802d048631e2122c36b0cf9020e09d80910106037401682431836023c6b6424383ee0c6c0accdf7048d020e602808317dd02265c1805501c608b40ac8088835312dc26c415982b22e3c09c8b81027a2e1c0638b9901c20a5c1b081f7011e06a210ac271087d05665bf8b8f0122023c0ac8b87018e2e6406e81f7052e0d841228b81035336940498091016e1c1c3a4824104ba0b4c30886270be905665c781b701ba04ec5c081f70d860c6467a82468113022407180550126023c0488b8703ee2e4c18d82470e121cdc5ce8b9b0a6614aa044c08901c60154048813702b1022607181f701122e4c6a98b7e82b307dc5c98b81063634dc698824681132e3c0448b7f02f62e1a044c13b17262e04041c3031b7501561168083011201540ac8c66832317fc340417f895613e20accc2302b2300409c8c1701c2069c6f58c4282b300b402b86b10dc2308c6a28c17027614a461b83191b29015604180e3011208b46118c6900aa2f6c01580570d6e1bbc35986d30d7e06a40258061051a1ac43a28cff1ac2305c62181f1043a05fc6008137186e05f40e48d8f18e501566348c23019a0a340d48d61182e013c030804b188631d40f8802f1a861ac43598cff0e8a1bc410e84510b1a163c63b8c6d053202d40da8c3718e6115c637862707d231ac2bb821304ba0b4c1aa80551b6605e46708c0081132e34041c0e3045a05640448083042a020c61280cd052e0a1c1b08c1f1a860644358819d1ba9064614b828700c6012c6ac8d4304ba1ac41698745068a30b2041c083033a0a5c143843d06ca3762041c0830486064419b82a717ca30e41ac8df28487020c0c88297050e0d940db8dd50d62376a0c8c1f7050e36c412383190a5206440fb82871b6209041a180630096090c35886b70e8a1bbc61983cf18260eac62a4343805e098c5e28dad179d090e6a18d9900ad06461b08297036e0d4a041c243050e012c031805d0d621d140fb87030482097412383190d6e1bbc1a18c390106155c6014083852e03342288525007a020c0bc81c706aa0b4c1a9868d0321149602781bd01690d0e02e86b119fe0a1c68581f70e06090412e824706321adc377804b00c61d1468380cd052e0d8429482d306a61a340c8834301ba155c0968c10832300f46708191010e05e42ec867d164a2c745b483ab8392038429243439816301c2c686271819090e14b828706ca06dc6ec408982b2090c11680e3011208565e4828703ee36c41208263183d0226613808906861ac410a4343850e07dc67f870319ca0d0c1234089984e2bc460e828703ee022410a86b10d6e33fc38186ef19ca352c12342159a86307a044c0cd050e07dc0bc8c1f1ab2350c12e86b30112020c378871d084200f401f8bf1185230bc0178577042a04041d54af1984a309c1438d610276303a1e7cbd302fa30ca1b4c36917c90c765e28d5f17dd05fe370817e8487038c0ac8243079e04a418e8c508dff174c2e5431d850e07dc6a186b119fe1c0c6728d0b048e197418e4557850e07dc031804b01ba) (ReplayFast.packedGroup 6 0x39561d3871d0d65394e2ef867c9ca3350c35882190e8914a61bc85289c9f351c1594e4d8a2a059c0ca4e4b854e08b2724c34906e5391e28a867c9c8b177c2c24e4380a60144720c55f0b3d38fe2e085c30b3538f61408ce68d431a8410e472f8c921934101471f83e21206147821c88a7147c26c44078902368c39843a588a6108c20383a50e3e1cba0c8c68d032138ee30285670b3538e621b8385082d38c627a815c852306c4148834693af13041c9864e8c630a1c110462d8c5a19cc31847af835a04aa1a2c51308120eaa122c65b048a267432d86591b1235d41228e3913ae1a3c15283510f5e27bc30580b5135e0cdc1a289bd09361524714c1bf06b50d166ba8e310bca18d4714834493af179428c850f1c6226f471489d69c730d244ce4e278a8634e66358c8a848b35d432c865b1c62389c18c8d891aea0a942f283370d1e196432d86391aa627bc3d789d711aa182c71489bd0a3238e40dd81b71a7209144314e398a320d4c05a8e3783d6126c2a44e35832e34a429f4e338da617d2713cd89066e18e42878e270fe538c64f7860313e538be23785bd07261062716c68f1b62151c09b8df09c57078470d4e298c6a3692713c14706410d166ba85e513de275c301834513e638961fa85b29c4717f43404e218cb2198a70fc69d0cf938762a985789c37146c2a44e198b56385e2bd8e158c6a1992709c6731a5519be0db8c5a862f0c5c3374e118cf6383e0cb8195007a021a706c55f0b05382e2a885789c130ba408882fe9c0f179c702c5550b65380e2f0808104ed38061d883c1005135f600b8d7c9bff00fc04542438486015a6fdc65d0aaa19026fcc33719bd37de19b86829be715443204df1896e139a6f5c1e906e9379e1cf85789bcb0e7c2674ddd8bae19f26edc521089537661f183ee9ba70cdc6c44dcf82020bd26dfc65b0cc936ee16b82f49b6703e40cc4db18a2e2f3a6d6c3f707f633ea6d4c5530af5369e27788269b4b0ffc2d94d998aa608ec6cbc3ff0b71365625c850a9b2719ec0cb4d9188e6186a6c7c23b0649165622d85949af70b7c6a94d6985be34e26afc69103d2151a69cc14f06411d2e01580571a721d2a6adc33906b535662778c869aaf16ac3314d5384760c7a6a6c67103ff07fc100864e9a97193c10083349a8b018c13f86cc9a7f03542534d37809607c434f4d318832107c689c5130fe53426032845d0e8933de14681b11a3531ee1878119060130fe298852a987b30fc63d8535187930fe2988537187d33d60dd832b02e133be0688c4e99c319643324cdd8b521992654c68f0a8531ae0278c6a98f3154c2be4c7798fe08b263acae318e70aac1ac4c6f887a0f42636c5cd0ba6105a635c05309d531a606980cb17750c3622a843d07ad0c1618286390619319e12f823e84e316c41384c618b32089a62fc68b198531762558c9a98b70a7405a4c598ba6171a62bcca718ab1adc02b4c5181b603845d24c4f836e02d261dc04919ed30e60d38da50dca055261ac695198530ce03c82769863160c2ee85df011530be13f81f304be0902616c4630b160f62615c1bb06560a741a94c29865632da613c069085d309619b8235065d308e2908081033530862a8857a983f0afc1ba4c1d822a0bf260dc11d061e0bf260cc51709b1305e0738170982b0ee42c14c13872e1352608c4b919b9303e25c84d8981b173c33e4c0b819e129a604c6930cf9301e106826a980b175c3194c03819e021a600c2d705e52ffe28884b909b52ff625c84de97f3017c0318b8a97e3059c0cc4bef8d360b343154be9877a2f9625b84dc97b713bc3334bd98d32127c2a64bcf896e136a5e4c24f06692f162d58664973f15842e24b9d8d3a078c1b84b9b8a2610442824b8f8a2a2e3a5c9c5630b052e262b2802897070184032870890531a6c1668374904f1344409c6370ccd201631a85788ecf15946ad474980c201943b3880517121d9c40288130e9219d4030806509b2136c08584e709ca332c1db8133027215040b98c249027018403287db895213fa3e4c4ef09a2133c07c83970336113c0df84730a791d9e3b38827097e1d2434688290d1e204c33a806500be14142088b250fb51ef625c85048ecf1d2434788130d221f2433a806100ca018c59085b90ece18f419287bd103b059c3f9c4bf0a0d0b2615c82c88e930184032874909521fcc27f88048fe712fc3a447598c0202d23a4c74910262e0c2a1881d0e92204c34085ff0c021a145c18759094a02d40dd85070fe620120f0c1e103a202d25c5c2ab04d120b6152860e903b1d244098b830fe620141a2882917161f6c3a4881317261a042f285bd0b76207469f882c973304040c3481d903a186c2398542903b019402f85ab103a160c1cb842c97271a042378b9297171a045c58505082210245c9c60f054a1a125c5c6810bca01940318b8b0b6e209a5c5c6451b791fce3a4881317060184032870909fe1fcc25484e50a860fa426c4b8380c20194287851717052e2638487f296ff093c2e347918ca619f23a4c74916fe2e2c4028b890f921e443de867d0c8a2c843b38b8f82ce141a5c6c5610afd2e263a48b7f17121ef43c8c67d00c2018c32b8d2d0f212e2e5bf874900c2019438487f30caa19f25c3c24f065d2dfe030806516fe2e1c3b34b7f96fe2c843e44b7f96fe1ef45c4c3490d09))) (q (q (ReplayFast.packedGroup 6 0x15442d285789dcb12ac2694edf8aa2348616b8d209dbb107c1c88caf09c93b56328868b0d0211bc20f8391072635da6abce911aad3b4e01482ed1da3130c3274e9188de122c161862c9aaf0b0c6ab4d778c9e0c9c3424d57818e107c010827b049201e46a6c0b519ab0d445f94539838614e25f6c69917ea19f43378bec981328c439b8a2c97f719446044bf786562fca5fac6990a912fce346868497db191c19840c78156031a50dc7370b6e28742f38a1a96fb0f8c74740ab8812144c040881d16fa065c13d80ab01a207343934b7d903a10240b0808104f602ac16087268157007c055825a96531a4434240c78a26031c3f94b1b8a7a184c3314b15893a316a589c2bf04f521ae6f4886a961f26446ab898495f714f42398cd5099d1f1624b87c490cf27ac450880f820236ea3f7c4ef0fd3040426840c7818e1e2634787888f8b0eec22747ab915a0404550478988121e2458a8b288f13140c289840909da3b8424d80790a921d86068827a818f051c11a83f5018e1f1413787610fde219c69685b9102a27fa3b0c3f5046a24e44be85b90c7a0c92137c409081a09bc40787890ec21fa40808dbb0f55203e125816f0a262bec01483c7089d09be204823507ea203c1374b0d8e6e16e45428891102b18f46e7480f902a1cdc4074b058bca18aa3f7cd2d14291f160638503160a001c1c7476382020be2003c007161e10c42c240158cb2199a003cb0f081208d41fa80070fde2bea003cb0f16360cac204823507ea125c770801516263b543488006808b13bc6ab400780a601440278045161a1d8c3e2810103862fb45fd8bf317ea2fdc5be81af051a118405c800696372c3c204823507ea1e3457dcafb1dc12c3e587840916352dbe31d85b89637140c58a8edd1a9a3b4a58bc10109a92c3e125816f0a26113c20683bb0ed331ac01447638ec61cdc3b447ef8fea1cdc3f747cb8386060a3c6c78d0e6e1e4a3e2c7c50e6e1f2a582cb05162a2c3a1c7c38f09cd2c5605380a504b6008c0b84b1381ce049a588c1c314a12c3e2048b28961b06cc0f64b09858618ca582c0c70a061024276826f84de3b8257dc0d504f509be160827a82d72c14584853515f5031e28181470a261024206823507ea019c1378437086a01fc03c8edd02d6031c3388edf1dc22c342c1864b1da23a42586cee3161a2e6443340c7828e08d41fa825d0cfa194c76f8ee11dc6031c586cd2d13fd031e0a38edf046a2dbc063810110cf34b443340c79dba031c057827d053e0a6c60b81ed16362c3c58b8b1516262c445868465009606c40648d76818f3b7412d80b5004607e40ce81b3024e2c3c5868b17162a2c4c588804b051a031c22b8d7696df3b745b74ee392f21cdc4be4ee1849205b405a4edf8f121d845cc87e882d7019c0b58585028e08d41fa8b290d223b7c39b887f163a28b2594cedd0d092c9e59385310a6e2ca276fc883163a28c276ec29d19ea06ec00e80b49db7258c39b896682d716140b54ed79cde00a20b5c0671dae05aa76cc63f05e93b5e0a3823507ea3b545cc8d2d10d61cdc4344ed5828e08d41fa824902da02d476a8b990e6e1d8a76acb990ed113b6027805309d92dbe18a836e82d7140c5b78023003a05bc0b58c5b1da7096c768c29f0d113b3e2dc863d0aa60c9449d4b6f99ea3b3c3444b27964e14d45b74ecf99ea1a142f2823507ea353401485b70f253b360e1853c880f030c2034e358a3638d2749c46f1d253a262d38ce0874b0dec1d24cf7809633da739c0bf039130fe22b8c3e861b030c1864557835e155a0acc1ad02b1022614680889c631754744406f806a01ba6e0c04b1ce533be0d58e3098730a5c67740e18d1e151a035c0e1187100ce019806a9ad71a646b54cf38bb237023aac0c719e51d4e0628754809b01343a94e5d8a423972765c5a5184131861518c60903b145440e4ec985ca0cba5cfc5d1173d388e3468e22997b16fc65e4c978536325a763c6730d013b1665a822c9d8718ec27f4ec182ce141c75fc64d06693af603080631a593aee2f285b69d730a7c05a4eb78aaa16e270cc20d1c313ad607c82f89c37078c70d4eb38b5619a2758c67b0ce6150a757c5e50d01001e0038001001a31ba756c64b0b3d3aae2b085d10afd31b663685c686f30de41ea4ea984be361a350c46f053e1704307443f887e1a82318c1f70c613a9e2d585a914353a961cf8c789d470e7c6134ea18a2e136a74fc0d501a20daa74ec55f0b351d4654d839f14e500ae0158750825f1b6c0974e9b83e20a3410d4e998972141a74bc56b00513a5627786629d2717046984cb583f232d2748c1ff0c9e170c12d4e8f897e1392746c5d30ada103c2e24e8b8d3239a2744c24f04e90dc60ed869106e13a1e68c83d09d0b0b5c32044818b221202741c52103353a060c680848df31be410e4e7f8c8a13b273ec68d0d01351611f870b1a8939ee0d08e7981b604b273bc1af025939d6155835e8897144c2254e7380c607dc351406f84ca01ba738c23b190139be029804f0c9213b2001c74518761ac400180569cdb07dc6734e6b841a0be2685c2871a1539a62ed867c9ccf18e417a4dab9b56350a732c55f0afd1bde03086f69cc70a346b04e618a3a2f3a72fc00d07b139762f08081089d33e60d38cf89cb712ac267443f8022001421f4e5985ae37ea72bc5d70b05) (ReplayFast.packedGroup 6 0x5bc0b586530cfa001c21b807f1dae160a0b5cd13065605ac21a8685000f001c689416b9a2605bc2898409081a092c063823507ea1d5c0148ee100fe09ec068816b0cfa001e003826e82d7017c0b58817161a3b8a3abc7570e6e1d6a50dcd2f05ea0b5c4cd47ef8386356a3e4c41f08ce113a2d1c10b0051062e0c58546818f031c65787ef0a4202042d187c890d732bc04085210f931f2443581770332065c09b84ea90d7008c012825b0166107a3e4c0af01622c3a3c6c0f91a5d168e3f780c71aae02b62d187c90f1a0204290823507ea02b44358eda8b47168c3e48caf046a0fd450d8d75015a1cdc75d8e070b72153c31a866709de166c55e4ebb958235644f445a3815a168c3e4486b8b7218f476181471d75168e657823507ea3b5450d886b1c0e16e42a786350c7a154c4f58ad50b461a2410b8337060d21ae39b8ada8f9321ac3e48ef7015a2a4277bcef715391f26056886b143635d43e48abf159632844ef47c989de1f2433485ab190e279a3e4cc8713e502b612580810f91008601080ac90d721ac3c646958ca21a5433e4efd898200a2435c0810a420fd476a8ab9153e27d416b886b05e9222e040852111153bc611a87369ddf1394324859a9db71cdc53d4ebb8332397607c82f4994316ac6df4a1b84920204290846f083e00841c88393070a397450d832d0656193c57dc6710d09286e0cb80d3140b073405a488b97e6064466a832b1de207640cb486b8e1203e40a381988f931f241da8ca1015b02b420f47c99cba119c2c18393083d1e36290878d0ca619f40408caf046a0fd476a868d10d6222c3e489690b6e2bec2dc47c98a42194c33e868d1436367c50284ab1d7616dc2dc85e70a9e1f242cd897a9d7725fc69acd591265328629083b5078e00a458ac163020e066250dc9950b6e16e42f3854f19412816290897712da16e431d87c891171484329867d0d1a367c657897312ce264c4be8991095613bc4458e5d08ce107c1c9859b1dfa262a445c397099d21ae29086530cfa1a3461886a08f1b08d41fa8edb07ea08d43c6873710d612ac04085211daa262475d87c91aea25e23c6c3f5046a21ac25580810a423b544c9878d0f9235d44be478d9daa264c4c283f5046a1e342f2846f083e0e1472e8473111626442d5861a91172fcc66a8b1490d725cc39b896e90971a4434047ef818e1fbc245884b10d63c246998caf046a0fd4783873711163b0c2db85b90bce153c2d18a1b029e226a445ca93113e3c1450e486b9e1234cc657823507ea3c1c39b8ab10b6e16e42f3854f0b462ab2425c0c70fde212c4458f09140a08d44358a15866e1a22502ceef1e1208d45068a05144a12ac08084d109de35d450a488b818e1fbc445884a941b053c696488b941a222c53f8b81820234ba245cf090d1a34d414e825b004e107c058848b17020d4a784c46f053e2c3a761cec30b71212e06387ef10963c1e100825b0166107c767c3931dfd0806100857e909708d41fa8edb1e0e1cdc767893b12de053c4254f07927e25cc4278f05829e1c22777c68b0d0a1a0414e846f161f096c013841e8fdf355c0638eef0fde2c3a781c4c300513c0632c8cdc9dfb16a47104b1b963622aa77dc64909c930c61dc8e0c93ab06e44a5c0ed02e51fbe3f786531b3e3024657823507ea252c61885b70b7217942f3854f0b362a1c44089d5145d30c66048a8b110a2754519494b8fde194c6cf8caf046a0fd4618894b1aee16dc2dc85e50bce153c31a859b17b6224a6bbc89709de321c4314c318fde32bc11a83f5129622b42db85b90bca179c2a7859b114d252e1fa82350fde252c08085b90a9e18ec26983970b05252e3f78caf046a0fd477d894b12d216dc2dc85e515f7179c2a7859b12c9252e657823507ea252c42885b70b7217942f3854f0b3621324a5c3f5046a32bc60486531b3e252c6bb86751d761a2419b8afb125625fc32d83590b6e18543324afb846a0fd427781c3190e24a425585b915f6153c21b807f1861252e4a785b70b7217942f3854f0b36252a77dc5b90b6e153c2aa85e51943166c4c747ef8ca6367c60487ef1512220c51889d59df632823f7c6531b3e1fbc44a88ab09de321c43047ef8ca6367c77e8f0102021fbc6dd89de8fdf275425587ee9aef194c340846f0d42107c2af83911aed3c063298d9f1dfa2c6e0808b1a9dff0e142c14efd92fa264c77cc96709de3bca650cca10d113bce6438930994311bc350841f070a3832604c34916512c3e7778d57018e22a6454868f0d0a0d44340846f083e3bc41c2849b00f23282454c23507ea3bcc3488b0f11522c3477c8c090e6e16dc43f85e50d123bee19b8cc69df33be439b85b9114218d45ed4ef98e6e04042dc863b09a213bc43348a991522a7454f8a911def16ac332865b139122a677b88ab113a225445484ef1d653bde0808ef7159a2afc56585ab1ccf399c3324ef793aa12ac08084d109de2c6e6dd89f493ab2ae46ac89d4961f1a441fa8ee31db62c3c77b8b1b0e6e212a58dc7370b6e16e44c489490c6a13bc0e18b1a9def1cdc4c34b0f87ea2c3a77ac46f13ae107a75dc23507ea3aea779c68506a21a04237841f1de20e441c9838500f235dc33c8497089d3bc620f802118b52c3e4c98ee31db624c4277865b161d3bbe0638ed49ddb0ee42c24eeb82023ba60e181889dcf)) (q (ReplayFast.packedGroup 6 0x3742588de294b72a7479887d78abe35023eac31502891f4e7b2817911ce1f4c3eb89b305ae196c17a82f3041608143ea84b10966378a3eac7d514b619046fd854f14b23e362c083e307820ec47c1c59f04463d7a52acf6502f215cc18c87eb0fce23dc5448a5507fe270c16b865b05ea0bcc10582050ab618ec25884b30b721a7c131871b075210b22adcc9b0c8232440d5855b01ba3e0a7c5c5d70afd3e2618a83709f0f1a941028c009f0b08143524b6f87fe10a4216853104c62dbc27c4f8382aa340c3544f819eea32c42c180190cf63dfa7b9ca691ee62aac6488acc9eff06540cc80cb010d39be2eb8e6e9efb12ac6484f7b87fe3b0a7bcc6670c6e133a737cf750afd2e4e1ff8428878f20742ee83b917260f1c2c185651cde3d7a7bbc65b0cb2271a1e3c5210bba006c03e83c70f9139664f18ac91ee639645664f758c9615946584f73955612ac5464f7180a232d47b7cf5b065d001e0038d809edb019c2174f6b990e24a27b4c5550bce16d27b3c96d12aa32444be4f65877a3d427b1cf5b06611ab6348834903b6066c1b980cd0d593d8625b864e9ebf3d6c014816319613d761ff87469eb70bac17680289eb326bc4d68e0713551f263e4844c9eaf2b2c4868c73147d33b614f86828393041467681c89eab0e1420c4f538ca60bac2b2864e9ea3147c08b84e09e9f077c1b94e5d895218fc72e4f4d86663d2e0a38c909aaf355c1794c318bba30c27a4c5dd1939397672e84de9e8f18f41794f4580ce06626d9c0671b653d0e2f2861e9e83396c55c4f3f80d23ba279ec5e50c393cee1558f049e7311e4034842a9e6f0aac30f4f358eca1a22799c6590cb627b2798c8fd1462296c54b82ab08f216a43104f2f8abe1602796c26505f13cae2ee85829e53083460089de9e3703e45e74f19986627d220dcf1b1e32106a793c55515a93c964ec8c33120d32c619a8cb106613c8e325832e9e4303e46dd4f1f8aca15fa78ec39718f13c6e78d8c11000d3c6e00384b90a2202ac26c83850832119c1f84f199bea001a78bcdbb01f2136a78ac9c510762322767c2a71d9d001e0038caf0322107c1c884e499af148466b4f139ab224b220dc19108353bc61cf8e5a9db33bc419a4ed7841a3b5660089d89c0b08346424d5785aa0cba65ec39f09a52c3627789da907708346d4479185aa0cd2194c64b0b35001e1948006893b23bc74388c6865319ec33986770bb21a140c88681083238bc1c885070652193a204c63f05ed001e21c85130d1a1e4421c868d1076001c73e8601081232f43fa849c90770d4434245f59d1223ea24cc9cd138a3a244e340078872144c34687910872144c3468b0d000e126441d85131cfa17943468b0d07ea388c67485f497f706fc6db45f59c0a226a24cc439000e355c1fa8ed50a2617d45fd81010d1a144c76c891d09323b5a76ac5131cfa17945fd868d19d2040476a8f119b7627aa6abc68d0812355c3c98685069e0d4424ec0b5093a3c3a6abc68d1c460fd434085e51aad3c3e16786329aaf33a46ab4f0d8cb224ba785c4ef12f52e262c2857f078e2e22784c337199d3b8634d8ee09e0f0a9c782c1c306bd34f669e86328a07140c3274ef780ce09b2771c9e318662442770c2cd19e53b7616780b49db7321c4204ed9841a1d8a76bcda712193b5641384998932150a413c101104e13bc6dd89da9d9f06fc1af4ec1990e24ba75dc337065d35be1678d6e9d230f8c2724d4d892a18a265ec68d07ea32f4711868d07ea35345474e878cba349a620c20d188138ce26482f49c4336ec4d44d57930635362aa8d1d8d0217942d94cbd811a1a02619c20d18012fde2668c7897eb0e7c39b842d04c63a925f6c5151d812f2e2778c8712492f1e2778c87115d2c3e24f8628913b17942cd483b909e20ec44e820d18022182586c1670cfa191428348a9997a167a135c06904d5222e034842c90d70a9c13a48179b76278a3fbc5a71c411ee623385428f2b0b0c13a478f873e05aa3c5c76b08591e2606780848f0b0a9c1ae476b80ce09e23b2c33706b11d7e0808da68ebb38042c247578eae10623adcecf08311d5e233846f0c5d1a56263816f0a0d17d60808dbb13cd122e23384188907019c13d4007800e10e60558e8e84df3a244c5416b8202031e76c84d2815b040441340ab871611b420c409780f6044c0cc408d8bca33a2010c32f037605ca003c5130812001c66a868d17e60d3c33e864509da0b2461980b4800f0084003886b011a00840568006811b008424580211116001a010c0ab000f001c0468f07004102360108513018e001c0468653046a32ac030809704de05ac69687b884df0184696875e82d7018402f8b98812f1d743c58b210f090086063809700c2017c11a83f500421cdc3f88b990ec9025e030805f0f2a1dac5cc87f680431cdc3c74007800e146434a808d012e008424c88a8812f001c3298d9e8043001c04685190d2a025c4548007011a008428c8e9117da01e42fa4097800e023428c86951152001c04680210a3209245fa8e91036638ca046c7891a25001e7768007011a119c76e408d811a001c0b5408d84de001c65780c70c2202347488757083e01e468e408d811a003404b806100be108421c8bc71796120c74387308eaf001c01082491d223532137c00717ee05ae76a88a9000f092c20685131a26) (ReplayFast.packedGroup 6 0x196c7438c330cca25942d58cdf12d117d619b85f5139228c473788fc8beb154c75f88b511920b5c32d85f50c8212a418481291af13afe72c8e6f124e12641068c791d6f0e5c6ec4e6f9d0e31cc61989651c4625a272cc9451866268a721ca7f1c6717943444d4584fe35126f1cc5f12020b944b5820d180227326a5c68d1a95378611a85e50b6926ae26682f884731a3411c883b0bb2321c2d389ab1b2b17f46a64239841a08e47528c87135935c616784a30c59056e277815b0b563a5441d865b135935765668aab12222fd45344d4b8bb2327268ecf2912f92a965528ce8996701f47414ca5841a3b2a60ec14703292fd61ff8bf4982b11e429e4bcb866e31ca552c3f5055609b40338c7d18f216c41cb8aa51e6d2e5e0338b8a972b0e5c2be4b859a9632c2553c403080a33ea552c473088d29fe2a985b494f30edc7a84a5b890e357252ac0531ae1294e1ef860e92db0834179489d8a3e059c6ca482b87fe326c72d866d8a6210a2189c3130cd9204e1cf8e1c9013177460a480189de19a201bc2e5006d1fd61118d408fcb0c4465247e38162129a172c2e50fbd1f86260864e872b13041ed83948fbf0c4460e47d9828e33323d1cf7f0f4300fc0cc403798be00da3bbc2ab0c391a8e1e08580806f207401b43c78ce60dd211ccc871341056e64389ae806f00dc0ad897712da3d944af84ef1ed5056e7b2803702b625ac1e3895d130208e460489508473264c1ff88c10e12051c7ba8e6f132a11e470382ab131e227430f415b878e00dc604815b1eca08e43518bcb07fe1ddc2778709028e1e4470387f51d811e4664389328eef13bc2eb85850dab0e5c72d46a392a622d44a283ff0d4625a423c82ab1c0e187c52d89648d5b157c5b746a387fe1a347378147192218ec68e42399eca3be20adcf6512c212ac4be895507fe3d9c0a38f751bc21e443fa897a80d717fc2478628806f3d941e3806b006e2a0c55c89071556298c0ad89d905ae08e455b83779c6637ea11cc55f07c6166c2f285fd157611e430f82a7055628e4348834903b60dca0adcf65006e241c55c8a8313b208e42548f53095e12b44ec82d71012202c40381790632300417a820b040a132c35486a31a061acc0ad805b172e2e140b18e0084730b5c2678dfb072e3cbc55b415587c60fc201bc037095605541bb86ad0daa32441ff8c9b028e14c4214842b099a1fd46dd88d707420ffc11c89f105ba3adc13182f68dab1f7c4df82d71bf61e8c53983c10762157c1f18f828da7088c2cf46ad9eca3dcc0a387f51cb10dde2558acd14ea27d416b8c0106ee16047c5857f07822b8c33d8479072e247453a84ab09a603e43568f7f085e293c0a382651f2a33320aac0370956396c268839701f203f408186d50eee1e840aa88f311ae32446fd81470fea246a0aac4ab072e1e840bc8319047237ec3d18c910732326c0a380610a4e055437287d91c863834339867b0d021a140ca81990c1618341a886d28fb320ac7c347a39e5e29ca11cc4ab02f20c644df87b30f6e32441cc83ff1936051c29387f502aa27c43728eb704721a923d0c2d505ae3e047a589be8eef0e5c2558f6502f20c64534881b103224447b983991936051c0d58f8102aa0b541798f850dc91b5601b84ab1cb60e5c4fa82d70b020dde2a7855f0c82197456f40379eca15cc54689cd153e1ff448087ff14be0b5c1ff8377085210ac01b86d50c7612c425985b9075208e465946d5953e32446fd81470fea2a6a1bbc47308f22a842eb868d0c5217942fe85b30aaa2a6a035c3c700d60dda34fc1f30d4a1c1c11f43778f420ddc2778813190e133c1cb86670cb23cbc4e943779eca05e45298a7f0fca1f8447a87e313820b5c32d82f505e600e410287770952037c7a981050da21b5434f86b706ee0df41fe805b083a3d7c1e08b948eef1f8c53f8dfb0c821ddc53e47a19eca29e45538801139e0b5c32d8c8705ea13246fd8641154a1dde2a78f8c80d70f1c03587768e371a7c38d83a680d701ac27784ab190e396c1cb84d101fa040c3d087a309de12ac64886671e5e3cca3d0c3970ae6231c3d087a3828e3dd42c047a18f421e8c277870906f60e9c38d869f040a3212035ca5509561f641ff8c91028e3dd46f0879100d61fd44854de18c6a196c32c85b3113a27725b7c3e30b3501ae2558c9100c2051c1ff8179063201ac3c88b6f05ae190417982f506161574105804b0ab52dbe3fa89dc8f23155475b8641046a1e423ecca5509561f644da82d70cb619046fd854f1f1a299a52ac4ab13be0b5c32d864105ea153c07c85810afe19cc33d85d70d5a2dec7ab47f59eea0f8c2cf84e5196a3afa3e9c5d71cc91dde7b2817914aa1f4c3fa8c090eed1de62f286828eef0ffc18c8b6f0ef21ddc46482d70cb6300417a80391bc618ec25884b30b7204140f98de09bc7300401c82d71d0a15742ad4b6f87fe3cc46f182d705e62dbc1cb85810b0a153c3398d1c9bc70ffc79887a50f4e268c7c9863b0c7e16e417a82f30472082c12f8de31f2b14cc1af4f9387fe326c64885330a62051c1ad84291eea0cdc1cb85831f2319cc3424f318cce18d47bb85b314b7157c44ec3e311391fd63fa83491f111fd63fa8a5b0aca158c2af8f5f1e620f0454e8f8f8bae161252dc7f50b0215fc1e083b10bae3d7c54e8a5b04463cc26f1c4fd09f2)))) (q (q (q (ReplayFast.packedGroup 6 0x127c6db4f5f894236da7abc68f1b1235d41a6834b08d602d406a83749ea70f3c3434f4b8b063c7c7004db79b6e0daa799c0d31a453cc60f58f2886bb0aac1ae47598bfe1d626dbc1e9037e26b46db8d889e530d341a580b49c271a3c1a586830532384a716c5171c5931167ad8029020e058c2618c448793175c1e4858499fb33f4359453f83c614fa78cc1330285318e0db8192989715947c54c498052058c7b14c45826203da621c23b04cd0c8e11a814706452f8612f835897a72f4c624826118852f760bb819697ab2f546318be104c6312a5eacbd504be09945ee4bd597aa09846224cc182ca330278ac1bb02ed3bde11d8d2c9dc70e140144425884a1bda737ce6f11813b261c884169b03131c28a8d810a0e10640b28ca29d8b05842834ec1805e0c3275fc2950b393a5e16c8d529cdf250c11d8992821b04340144e3585ce0ba40144e1f897e3602704c2a3044d381670482ff05ce00a26f1c12306010806100825a9b2b147c25e8029021e136a5f5c0811bb52e8608a830081d303a4075864e940b0764502438d8a420e32015cba100562faa6c0c5150a0935762b085d50afd352e07381969a3b03bc2744ced80ea065a66bc1e1016a01d471a4cc1898e141a612c24f17da30942ea824f18f3020413c4c25849e15842ea85cb0b8e11bc77f841697ef146c70f4bc780ea0b1413b4b9587b60fc2578c5a70b562632552c23515492a9e0b3850a954b0fd42dc4a31923608344c7444388860662248c49115e118961b986250d0523f60038699101a23f46c4490d800e1a3c6c4834f11fb0d4447e490383ba038247ec51b1c4d22a61a48d8890530ffc046c08d1ae9208e48f820d132920461a8815f066120361a786010d051fde249854c8beb16942f385f48fe30d3c676832e8937126c24480b48fdb147c26d47d98a3e12dc78b47cf8aaa16d23cccc8713a11b4e61283588ad70e5c214455d9c4624ba01bc1db006d0f961f2859a8ab7193c27ec5691d2d12ce2ec83b71b010b962b586d2800f332c0034045841a0be417980f90c7a2e5426f4037862a20a2003cc09000e00dc2598045150a0b944bc8a3b103a2a8c4ed8037157e24242558811101a05e418c865b1d0a0b5c600854f0aba155417a820b0ab62af453283e309320fbc2cf833707760eb47b844b39812011401b8007096620742778c8713a2199c72d8659072e37644f244b3945a207453d82e512c6271454888f90fe21fb432d82d71802321c105820509320cdc19f83410f9e051c259835f054e0aac12f8a931d861a341ff8cf314ad12ce0e2853309f613f425984b10f311f3e660833305263b1224cc30706b2085c7254045800e317c01b8a95181200dc62f82e513122b0c48b8ad9103a2acc25580451492209441189eb05ae30046fd82f50416081456a80f901fa337c56d82ab18e60d7c19f8341037e071424c8147154e1c223ccc40319f512660ca8cc1066619d4676404594920cdc4f58c7305ae2b6c6fd8e2315a9001e6048499008a207400382e50f32243445c89030aa612ac466865b1d091e6600382e5093201143cc8d1d0fee24ac744865b12f6199466f85ab12fd1e6617280071a3a001c022849905ca1e6419b8c730f9e1fdc74487d88fef08347358bf719091f66711897a8f9f2784619897e8f33251c61989a682b736fc4e14045800e011462f8acd0aa6056c764877d846a38cc2da4045800e317c022815b9dc62602022c00718be2a3440e8c5f0692290c32b8337122235746398d4b159d001e40e849905ca001c02284ef178e056c11cc4ef190a396c2bb866882b7321c46540458932001c27782e5008a381427787f7190e24c47608cdf0f2216ac71985f4808b126400384ef05ca207419b877d008a381427787f71cb60e7c6438931124a3b040ad87910d1a17646ca415b85561f641ae40458932001c2778349008a056c61982391359011624c82e5000e13bc1a480450f220d24491865b09de198c2d38e231d810116491865b00891df67028f6a800f1264172881d18be1e6400388c1123a241c2a984ab11ae3a1432e891b19be247c1f183ef072e38743be8f5d11e51df63be83bb075a3d6c7b888a9065d001e3cc8c5f09320b943e78c0911fa378c5fa8aa519ae083463c8397146239bc29085d9000d335e5f98994954b2fd466b820d146214845524cd797ea0aac4ae835f0fb3148415584ab037e1f62552ce33154923f662f82e512a2083460089b08f9f317c40e82e511f91e6662f82e5066e0d243cc88e51182235c16b835905ea0a9c07c835b0f6b06fc182c22d027e085c09483048f33317c40e849905ca23f46f1881d066e0d241a8834f0f9e39bc2a98bf5146217643468799041a30cc2be87b5072e296c0358cd701691e662ec868d0f3233cc0358edc9cdf265461989f691fb3c944bb47cf91fa1f3c6f1cf1913251f3e25587cf05562fd41ae81bf146214843ecce6f09a2378c07c8621032a14d43ec4e6f837e12ac2998537199a13e479b81470b622e5c0cb4de389a2133c07c85771dee3a0a518c95d186626fa3e7c9510f9e20ec5fa85a5145229341f18a5b07e123f66398a389153169448d83e3115216822facda90c3a097c53f449998be00dc6f182e5181217d424c8e8911f6337c47f85ab0cca196c464449991fa249c4e484991e2a337c2d589ca91fb) (ReplayFast.packedGroup 6 0x19c432886550cee0a8c14a862b15421324742500783b61f52802c2d70cba01c46f99000a0070a64116500181f2194c32386710ca2195432b8a95131227ac080865d1142400418a8a490fe2287c19c90031c5204fa801c33905ae04a418450018ca2194c4f586470ce205140df81db14921fc46ad8a1e9fff04a40a04b278b4e16a459386710cee3fd4713c2bd0c560a8c1164b27814e3b7427686530ce219dc2778b271c4e2b047f3c2bd0eb218aa713c6790ca619c47f7889f03ba151a593c6530cae2c9c0808fef130d01c67f680711ff20f8c76e8fed09da194c05a8fe719a23fd42778fff1582169c7134fff8ca6194432a8ffd8b5216ac6734ff58ca619547fa8ff78b5216ac5474ff58ca61954787ca930b4e2a6276ec6450266139a668c6710cee3342713c3e31fda13b433c86710cee19142738133016a389c5638cd189463c3a5afc89709de2212593c6530cae13bc080897880e313b407c86790ca6194432a8657164e2a544c48101114228140cd813f02663fd405a83db019e01dc03883cb07e52c9e3228b5f09ce3fe41ef83db07c613b40998b27016a35c47fe4b5f89da3fdc5af44ed8c8a13b25afc6710cee19147fc847107b6139c0998b271ffa334476e8632964f1914273813301f219e43288b270b4a02d45af80d3019e128c0cd88ac96bf0fcc33886510cee02d45af8fff140a034431988ac9fff19e4328819b01ae0b3c4564b5f8ca619c432886550cee00fc06683cb0c6601dc4564b278c8a139c09980f90cf2194c33886510caa2a6c45384cd016a389c502819b00e201dc5648b27019e0f2c5af4ffd8ca2195432b8ffb0b4a2a8408089949ff7194432a8657153604044c74ff98c8a13927fbc6451d213fd6502867903363fa405a4ff38ce219dc0354ff188e20fc27f7c6790ce2127c2a14fed8c8a0f7c2724feb894618ca7f4c0cf07e13f9e33c86711e953f962b385c69f5b179c7d68e069fc7159c30185c69fc30ce46408359046a21aa7efc07504f53f762a98e849fb70ce41ac4fd9854e3e020c7c655031d3f5e2f28df69c2f083470b4fd58ace0f8c7e84fd384960cd27e8c6030b353f3e1068d1e9f9b0e5c2174fcb8bbe15fa1e1c51d078613627e4c6030b393f1e25f8ec8803f009c00f80191edd351e6a38d429f8b16ac44d41c98caa144433e40db81b606840e44fab8a3e3eaa7e1c139179d3eee02084d88a07140c19a4fb58bbe39927d9c5dd0b09137e28f84de9f3b0a7c799421f851a087a72ac5c104ad109e018837b084e395405c80569eaf1a4479486849eab14742704f4b8a86034c2a34e4f85b20bda12ac1ff04a9351e6a382b09bdb0dfc22d83d89b83119c7aa4d1d8bbe160a673cabd151e13bc56a47418b1a1c7c38087410b591b8637083d9001a00446734bef8bae2fba609c5d11f3923c63428d890d2228ea477c04900960c2a37ccdc10df123b618a82bf06de23ae339827491cf176c13a483986163ec40248dec8db31b6473c46c388221b0a3dcc7b90a091dd60f48f5706d50f260608e4f00ad0c4e62f88f30eea0f2447885ab0b5223b447786530abe0f8c172831301d238042c0431391d619ec1898bcf11cd0c4e62f88f3079223c42d488ef0b5623b42af858111d619ec62f88f3079223c42d488ef07c616ac476855f118e0c4c45982d705ca194c3ba83c11c02130c32780f31efe373c41c48eb98be23cc1e488f10b5223bc1f185ab11da157c32987751e96168e2618d1d0c9d0f2662f88f30eea388c47785a70cb223b47d988eb07922fa45ed88e687933ed41ed8c5f11e6388c47785a711da175c78f87751826239c1e485a298271dd462f88f31c4623bc2d388ed1f6623ac2778c129f67175c78f8fb31c02130c7dcc13109cd304e62f88f31c4623bc2d388ed1f1e03e46094fb598be23cc71188ef0b4e23b42eb8f1f0eea0fbc70084c31f690e261f185fd0b350c4e1c4831311e50e263ba8fb911de169c2d488ed11e2175c2bf864b06220e227dccfb911da16ac7dd88f0821338d4014810905f93eee4638fbb1f8312dc7484fbb9f76239a7dfc22905f53ef628b849f0d32150a7ddcc8709de23ac24f81549f731dd42af858107820ec471a8fb786220bea7dac13109d13ece24f83f2993f047426e43898bae3c7c64f857f05fa0e24020810900513ec6183830b035a04b27d7c64d09cd3eb6211861a9f5712f426c4fa9846a37a27d3c59907dd082e1058d1e9f4b0b1c34d8372981710d46054fa388d213927d0c2510492001a7cfc1b301a63442354c37b00761aa21e8c45b033f0dfc1e8415781ba067c0ab4e738a660694739436786ce19f2095c1af02553e762b085c69f3717ec3154f9988f214ea7cbc5fb0b8d3a662888e989f2b0cec1ac4f938ace2dfa7c6c3f50b893e1e73480069f0b0c540a14f8385be0ce41834f8194fe3dd611a82749c37021413d4b7f8baa2dfa406c68d10190e36040838c954f145455344b38a3a12ca05ec69d1c3501be05e806e806702ec0194f738a1e1fca660c515198139462ef8f1e981f14446074dd5809639426d6c0651b5911261438dd4888f112433d84469e5b3cb41af4f718d1e15327b5c68f0a1e15227afcf711aea128424f8f6b1b1136de6db8f5f1ee311ac6ba4f5f9ebe36227b3c60d0d053d7e6db8f5f1ece35d47b5c2a51b36183c1f184ea9ecf)) (q (ReplayFast.packedGroup 6 0x17042ca8bb88ea72de405f8bb30d962ebc30a87530e221ad46a18ba88d9708a45d842b58c2a0ad2076c053016a316c1508297175a2eac5d7806303ee1b2c06080ed1c79408e14784510bed31be04f809106fe2ea40178c6ea043165476ec02f1751370e23c81cb067e0d626dcc2a314a51b2e2c7858d176e370c5e1422184fa0a5414b8bab176607dc1818db9044111665bc81f30b322edc5e08587016e02a401780570b2a1ac435986b917721c0c22c86f10e262ebc13f825f185e084c15985af1dba18641c28bbb0862106222cc0d517761b2c22a8459176e16645e146cb81aa2eec01785870d960c345db46cb81a22e9c05b804700c616645e1828b0d961d1280bc457177d36d613f825f1a8e36d411f40c981922de27dfc723191e31fc5db858707ad3bc60608dd68e5701745bc447588ea2ec2007c7290e56329c675812d001e0872760c0630512346a736c13b176135961408287175e35945d64a3f8b1e2f02064cbaf019200bc02b86b10e4628fc5e1846f07a22ee272ccc6916f235860178d609b8311845df4d618186015a242c0c90909352612f82b2995b118c1eb4c5380c639b2240cbad18562e921ecc3d9002212025facbb50be710c46e040ed811e163468587010e8606c42d880ed177106c630a858d050217c2005c58d0016405a076c19d01da11cc0d88c6904871b2c5d341b188da014c62d8bad03ee32b412f8ba881db18542c6809d033a0a045dd873d176e014c236838b03562ecc0768c5b175a342c38087330e8635242f984210b5e10620d5c1b1177d03b65dd873d176e11b40298615050206ac2c6809d177e06bc0d28ba3174e03b41218cf5175a342c38087430bed090e0538a0480170004005824297ab35845d1473d8c2e0a142c5845507ae1cac39e85f6947f2f042c58ec11751237e365813b174d06ae5d281ab177d1b2e0d28bbe8c4701d40cd44998bb238421e6c191016900ae5f981b70cd600ac24f836a80572fcc0de8df118c207ec0158fbf062208ca189c5db0f2900ae1ed847117e606ec2fd8d3106a201440528f290d1a166463081fd004600640de81b7066e17941e68217028604fc273822901f2049c25484bf19e605e47c5874b07e6188c365827300562f541898ce711be126456c8a6f15662b0c1ad89478a66326a24cc6590931237e5248593947613bc51644999436164c2aa89848627126418988df09de0d6c744853314fa296464d8a9691bf40847448c3312f50c4e46f8a3f147a269c189894691bf13bc72c449991be12645278a3914522fd451a48df959a2a34555898114d20ffc106839f18a512661ad853309322a7c52f8c9b15051266269839f0ea225744df8a75062719747ee402b893200ac18988df204624047788906a047169c4858da711f5237e48b80151225126646f849911f2245c277890891bf233446b84ef1191126646f90231236236c32e82df0931408e744890b09de23ea810c9db13c63a244ee41c7817e071a80fca3510ea04044a848df91ba237c27788e4a03b04cc0a04ec58a2a3b12222c5210889406e18d82468e97009c0fe8f8b079502e605c874aa03301040935017851e016280ac4350155404e19a81bb065d40460ea836aa01f193c19385caa01b03cc0b84da58aaa3692805c1c319a51f4e3e982270459402628d81dd17b140162ba8640a00714840cb50018672354a7fdc3bd1c1a19ec0d44ff38a3636726a6c68d0bb235327f7c23b14fd3f9e161862a9fa3178464e414d8292053467d4edd975215dc5da4725809a1c946774e798ace3f425c4c5dd171139ce013802505dd358e085813102813346668824b1edd3346014816f1ec5302e1278e31010b09e4066808496eb0b7407d82f4964f2c9c4b54b5d8ce219dc3194b5995e2260c2d48986964f0e7c4ae4ae9818603045a7494b9ac6167225ac0c9056110ee0f18546886f12d400941599b1235d465480e106960d34799407183e20a0410e402d95d22d6407c813f02b201c433c86530ce219543228b2b005a05e40bd8b230372252c7f6843b07b6151c2828c0b07e600fc21b83ca88770fbc1f88fe908761b22016c07115ea00b402d86b70dde2c9a5acc07115ea2ba4038802d00b61adc3778b2b16160604593cb751ce62caa574c0710c8a139c09d8b5889db22640808a8c82b301c46688af5005a016c3588d0715d20564276819d036a39e458f41598ce219dc15e862b053e0a8c1528b49167a08c45ae815902762c7a574c07115ea00b402d86b90e263fcc668861101f219c433b813f1656013c57480b5057a2d4c3158753054a2d72574c0f9026604fa39ac6530ca21954278459f8c8a06d427344ed89da3fb405a44f1952a2a842d28a9a80e3190c03884f107c608942cf44f181f201c40538edd09da19c4328867709e21cd45748ffb114e401c5268b271fce2b82593c6510c8e19c433b87f114460ce46398fe112352ba633c86530ca2195432b8ae91fea13bc5938ce713060404481889a964f3fd433c86570b562bc4563810112062292574c6710cee389a39ac6530ca219544e389f113ca13bc2d589dd1fde27ba278c0710ce2194433b8b27200216942788e2713ed13c603890010b4a19c432886770cae13c4713899489e3197403890010b4a154480484f115d216348018af689e300b402d86b70e6a13c42649004a013) (ReplayFast.packedGroup 6 0x1245d28091003a04b402d8bbb1f3e2ee4007804c812b05745d78131174606bc04880d90532025461d8049174a0094011806300ca2eb40788bb882bb0ad4096c131174606bc0008bb7012228fc37040f188de170412d816f083d0126078812d178604c45d1806100022edc048801d000a0a6404a8049016a03545dd845519f101260968bc302622e8c0d3806100022edc024809108a211bc3678bb90e5a067a078c12d178604c45d181a700c200045db804901222ebc15a82210d9e1cb4078846f033e2ee2078cbaf056a04c45d181a70122018402482210d9e1cfc3638d1705062eac0ae8bb106062ecc0788bbf079e2eb41418bab03ee04c45d1812d1786069c0488025000a2be433f852d0a5613cc27a8bb9083e105c2d785bb048e0c641a98363174e19f429a843317750f3e0988ba3025a2f0c5d78bbf056a069c048806100920884367873f004a14b427984f51772170420f4221800237045db415d80022edc6e08baf056a0f3a078c2b5025a2f0c1418bab02622e8c0d38001176e024406c802501660a9414f8bb3175a0c0c18d80f1079e057422d84f31772182420f412d85062eac0988ba3034e00045db80910b22118c1ec8221175e0ad42308303025a2eca110c3d900022edc1418bab0b2204c45d1829304422eb21ecc001176e0a0c5d5859102622e8c06c801d000a0f6405b805b056a0da405a8bbb175e0c0c2338bb317622efc5dc83611ba21c921ecc001176e118c1418bab0b2204c45d181a700c2012404886cd0d9e33ac39683d888c300045db846302622e8c0d3809100c20a0c5d585911a1d0da60008bb702622e8c06c801d000a02dc02d80b51776119c5df855717710a0e011828306d20ad45d783d3852a089a1b4c28306d204c45d181a700c200045db809107a62f0c5e08b790b161a9a1e9c283004638221b4c001176e008c2318e0917850a0e0a3836905420a0c0988ba3034e036439586b10dae2de2141c0010262025414143cf82622e8c03081a701b202446864369828e00045db8131003a001414182a306d2114422a80b5177631a406a8d47174d0da60988001028e0a0c15180950b0e04c45d181a700c200045db80910d4e2de2141c3290b36192407b421f8c2a17da096c297053a2ebc5d682b518a500060008bbb16f20fa45da803102622e8c06c8bbf035e35b2000cbbf00b604c45d181af08ae2de40988ba3012203640968001187508660488c7f175a018c6a742158db618c2000cca7000231520d9c6cb175503c637286fb03ee0c0c10d40ef9cda2e9a04cc74d1781025600e8005016e016c05a846b177502460118af904fa024404c8bc3044e06cc5d180ef01e202520d9c09b01b206cc09641b99cb22ea20d9c27d00460244113858703662edc04f86de836702440d98099178506ce0118c60813302441428e3c812b165c3274091812209f406c8025002e0074011800517560a3c1468281050e2f0c5d98baf175a06745dd809518722e9c5bc809906323d6c1958ba50366095c1648ba90c1e00bc5df85350372131c20f8bb91a8633f467741b98b0e027c0488af90c9e08545db8595080e2ee42108e2e83672eac1438bad0132009400e8017051e2f0c0118af90b7e3b4a04ccbab05022ebc002827d012a0a345d9801d016a0a1c5d68023196e0b141a9409597560a3c5e1846f177211c45db837f177e0a1c5d6828d1766026404a827d01b2008c303825b06320cac5d48ba503e233bc37286a5005e2de20cec28f178600142358d64825f11bc2de8d3081871634147821d0e021d0c81140898b0e16641e98bb680b30a64691404b860604bc10f4005800a2eec80b8b79000a2eec02d82831756012c030800100122e940dc81bb17462ecc62b8368809702245d380051776016c02582831756067402c8bbf051a0a0429a805d0d6e1bbc1ac81ca811300145dd805b00960a0c5d5819d036606dc5bc8ba50d8a2eca02dc0c316f1012e5bc804b05062eac1468219176633c4813404b98a20004025400596f22f041418bab079e02fc5d381b5036606dc5d18ba517660c0c6808089194e001435b805a879f11841418bab033a0f3c5db858f0dc20a345d9902b19e333c402e4c5185062eac6288bbe879f0f3c5dc806505062eac5df846118a3017435886b51a0e33dc8158bb2879f0a0c5d58461033a0fa45da80310e9a2f0c025828705022eb45d785c107c60f3a025c2831756012c0ce8ce300c22e940dc81bb18a11d36147800a88c340945e18093177e11845db874d1bad31465ea8bb28e9b341c381874d1766361c5df474d836e06f40dd8ba7174631443a64d878126027c1418bab033a02c422e8bb907162f540dc8ba51a623a4c2d78bad03ee406a3a9c67b0c650a0e71e8283056b03045bc4283a05206740578b7917822ea40238dcb0d722efc389902d17660a0c6848bb90ea62e8c0da8ba706ae3aa46c382b5175a09745e181f91ca91d4e8168bc1177e40a46838753174e06cc6288e76a05b40a4683902b833a06f40dd8ba318a204b2814c6b11b962de215ac2850569372e6e58e3c9a0306d40d98d00a04f06f40dd8d019a022e8a36fc6df0e5a0f5a812c465177d38f63658bae8ea71b2c3a94d019a022e923a9c753178602bc6a3cbaf16f22ecc1ab8283017e2ea40178d4704ba097c5d681f9191e31fc12b8bb70b0e))) (q (q (ReplayFast.packedGroup 6 0xd9c1a9400d801200445d1800b016e029c5bc8001000a2ea40f8804d0d621adc38186ef1762003c5d78db5175a00341aa8363174e06840e38d0502f20184049400d96f200145d481f1001602dc0538009009a1ac467f821b0e06003c5d78db5175a08740088ba3001a30ac6ea81a71749003e0048bb106c2000c006c06300c21202001c0111746002c0688ba7034202dc5bc8047000500260088ba3001602dc5bc8bb3035a003c71e8b791dba00445d18bb3035a2de4023800b016e00243a286b1009100265d4800900222e8c5d9800d17560c0c74d86fd194e1eba006c00b00962e9c6348063175a31fc2c38b79001a002c05b8d430d621c8c38c80891786087c5e0404b96f200240088ba3001602dc6d5404996f203bc005401180921cec005801101a22e9c06a8bbb177a2efc0d28c3e80931ac4026401196f22ebc7788bbf177a2de45d780bf0e6200445dd84570a620262008c73b00222edc5df8bbd00962eac5bc800b014e034c5d381a50a6601242954011975e012c5d58281009a1ac43918cff147e087400883d4809b2de400580b700b9012e5d7800b014e2de457c804b176e138c66d8bbf044e31842c38bc3178211941428ef10c2a1c642fb404b801602dc5bc8dd7175e002c05b8b790e462ec409d80d707a22ea45dc8d430122161c1eb837908c62ed45e185f308b217045d6400b80162eec026804b16f22ef45df8531017e1cc404c400b809a023c5db8053009601445d5828116f20ad4023800508d2002c05a829f175a018c04a8d1b0d6a152c1f48bb4812b002c0478bb700a611a400280b5054a025204ec1a1174d02560d58bb280172f0c026804b00a22eac1408b79056a02545d98bc10356002a04ac08f176e11a40268b79000a03b45e0404d977e012c0288bab05020ad45bc804d012a2ecc0478bb700a6001422b846508ba2eec5e18bb9054a3442026c09d16f2012c15a8bbd177e115c2328bbb1786366c05f8bb30dda2ec409d804d174d023e047809d0185023e5bc804b056a01445d58281011d030e025805117560a045bc82b50186161c6e0843e8187012c0288bab16f22f042c787491a2a2efa047ca3f087d014602882a31786012c14d8bad05422ecc13e82b516f22ea402cc063008e00bc12f81f300ae1ac435c87030e2630bc11f805b05620cf42f4874480a30144002808f177634445dc80c300b22eda061c08f177601440028d7280b32efc0478bbb00a22f040258b79000a02d42358bc30b160a1469d80591761023e028804b054e00145e080b5011e03c40648bb6811f2f0404783e7176d023e2c38b7900960ad439e8bc308de2ee46aa872d0d76017202dc27f1a91016646f81af1745012e5d78bc10366012c002858d0b1e2f0c5db829914a9012e5bc804b009e0144029805917562edc5d481f1005e015c358872319fe087404f83d6809706cc02d8bc3000a023c39380b5175a012c6858cff0d621caa047c28f16f200140598451011e10fc5db874f1776184c06181f11751023e5bc808f00b1016e5bc8005003a0a645dd80b500b611c42378bb720422ee2064c2a701922ea2078cbaf0c320ad4238846d17862ee411381f9175209c45d6409197521ae438986b10e0603c45d9812b174604ec04881a3174d04ae358870301e22ecc5d486b90e2606b4048c0b7012231fc80b8bad18d23aa45d340f1814e2ea405b8005044e31fc0f78db5175903be05b8056817f0ad46d74099890a2f0204acba3035a2f52049ccf51749023e05f80ee80b32efc5d182b5175e016c5dd800500961d3c5db8093011e01641eb80510b1e2eaa047c7290e5a329c35d83431ced012e5bc80bf174e39b45d182b5175e0a545d5829717660a645e1858d011e012a02cc005016e016c5dd82b5175e01645e1874f016a2edc2338c2d06fe2ee2048c04718fe2eb45d48063051200bc671404387d22ed45bc804700a600145d5819d00862ee40488bc3003a2ebc118854b0d6233fc04c8bb3012a2e9c7ce8bad19ca0c0c09d8ba2812b0ad4023809481330014029801d175e0ad41528f33174e02565df81a51a1102460218bb900a62eac5bc83e9176a11a4239800508be024405a80b718d2090c04c409197822eac2c6845f16f200c400280a701da2ecc04a8bad05262ebc11882b5013206b446f8ba280872eac5bc83e9176a00c45e08043178616340488e4b175e0a4c5d680959a1633fc6fe409187d22ed40188bc108d2014c00280b50e9e296c05b8baf0156015c2d786b10e3206c2021c001000a2be4021404d8a660d5c0e54049800a014c2328bc3003a2ebc22e8bb901260fa45da803100ae1adc37786b1013a2ef47998a5b174e02ac29985af0b82072c5d6835506ae11245d940438716014c00e83e908d208b402182a30052296c0fe81fb1f8e193a00ec0d500b1003e7318baa800300045db8dc1177e003c5d58131174606bc0008bb701221b2c5d782b516f22ea401780570d7608646a7872d0b0e397a007c00f174e00045db8095178616440988ba30122007405f8b78803b06bc370400f82ba2ebc0008bb7012a2f0c2c8801d02622e8c002800f025a0da41818475176500760988ba301b20a4c14b8bad17660c0c10a812a801f02545e1815d175e04c45d180d90632003c14b8bb306060a4438b812a801f00045db8095178616440988ba3035e) (ReplayFast.packedGroup 6 0x327a014c4c700511a4e6bc84c11e0500a626280288cdb27dc5288339144d0a1e34782868c6340642c1444188821b222fbc04d08de2dfa2f8c4c701ed0e562f881a90cf612dc32a85cb03fe0e5408d45f18ada15bc08d45cd8caa2cea2e0c349065d16f648d891f0b4a245a2ddc6911c9116663468f9a8b2f177c2c28e511c0116561278c128b230e5c72e458f87fe19b22c5cd2f10dd1346255814f199a13442998cd28ad3019c139455787ea152e3018544836f06dc342452d9f6a24ba295c54f0a530e5c68e42b3877206e2140c33905be196c183830906b60d643328e7b018a0a0436e8713056616a41c9450188de105a271c3f50b9112660a78230890b248442a8101132d120625b8c18850f1a14654828701c111d619b8d248317062c6d84465942e16a45094463940e16a450144618672377a0b8d00d197e05c222ec4bf08b70e3c3f94459959e2c44456418b83163dca22bc5fb0d01115649d8a01142221a43af8a1e8727377c18f8dc50db6342a08dc10b023600a210ec56704390a1e0698286858f07dc163412f872604ba228c6551ec1112628787b887af008c1eb428f8d3a0a3a21fc5e11dd910f62508092812314bc048443b8b3236e2004c0d5001110ce1888ba0883f159c7e444079fea1cd20abc17b02ad0f9e2e78f96879f14641e743e58d1e069a1ecc5110f790f5e00b8d8087ab14643fb406b8d1a01aa1e8c5df0f290f3e34e8e3680e701cc3e243c38b8a172c2388eb881a30344119438b81963a02141c1bb18b5043e090810f09f9056633286350c7215e417a839701f2137202ec11d179d014662f899300ba264414180510bae26142d38e231315014602e899118be264c0ac897d1c46262c32c805117b6259a028c28300ba264462f89930f26388c4c585a7130a014408580b68507317c4c98dbf126109be15485ef0c3901760ac897d18be264c77c861118be264c137805d0b563fec4c2426f8c22317c4c9815912fa09bc4a68df512b211e430d82831c650dfe2888e8f01561ef21bcc5151f0d0dbe2ed818e858f3f44003426f84de0b1c4b384b706d3212c1b0c6910d0a3a44272834b14a50b1e1b0815912fa13bc16343678596077c1ba43619de60b1a137c26f130a0d845f743438d360d0a1b0c5ff0f2606ac34d826f130a0d0e16883038bae3faa137c66b13260c0c2fe826e86071a6c34042fd8ca63772163c31713250ad603a80d68563046c1df84dc853f0ebc26c429581f23072149c3e31ddd05663478158852312dc272428f8a3610ea146c47306d509f62f0867c84e3194c72941598f2609c413e8159129909f613e8684850f11ac008427d84e22fec2a342718a36143c4b98c5f132609f44a6868504e20a0e19b89311322196c3328c730b56017445e8fb5130909f642789310d0a0cdc1a48d69127d09c624f8eb10d32127c1b58d6b0c5234f4068879320223fc405a4247872e309a121c5df057e09d2118c101030508867ab86071095087e034826c843b180c2a285cd0baa325a10dc51d09b1080e129820284330a8411342158aa2379a0fbc5d3193907c608a814483970cdc6ef41c788f218820dcc5d10dc506ce25f8b9a83633d1c2bd41af8096192436141ad8d263f9a0d5cf2917e5069e3058680834b0ee47d941a19b921a120cfc197007a06520cec43d07a105be11d8f6881d703ac77e415d8622145c08e84db0c9a0bf2096c5830dc6158c3e440e781ce05ca095c03d0f1103c62e5827908de38e2077c5db093103b63b38580819317541278278818711e430d40bf8d1a389a05bcf1f0eb9028e34d85db058e18ca04fc5810c960bfa04ec55f0d4502460488d74813315a41f240918cb6024404c89ce8137178413d40998c16183432d87a91b120f8c27581bd0a4a322c04940958a2e1532049c1e706d5024632c865b13a5023e48f891108f223ca007c00f17c62f5c12f8bde811319cc1b7405d931616a44c84053896e0f0a028c3bd09ba192472b404d8baa093c2e5404b88221bfa024c5d30bc2001a021c5e117d500461528c4e801f003c63282631899003e1328261188d003633a819a801706ec63140098532189c169400580fa3122001c40b0ba61512000c00917561b2c0048bab16f20014000809f001602dc5d780d704fe000c5d68bb718fe31bc2c38bb90a5238fc5fa4009976200041438bad051a2ecc00580a3033a2eec1408baf00222e8c5bc8005174e027c04d80b706c22ea40178d430d6e1aec377873318562efc5d285350eaa36846e18406800b000400580d1175e09fc5d6828517860a045d5809f000a3efc35840058372002a001c00104fe2eb41428bc30502323c5d5400180160004001901718d1000e00080030016035c5d38dc1176e010c5d48b7900062ebc00580b7014e00146a186b10d721c0c3898009175a3aa40258bb280131ae438986b10e32000c5d780011b822edc00580b718fe323c2c38bc317821854159825d196a16bc2f840038002002c06a9017177500060088ba3009202740058049009a1ac438180111746069c5d28009001a2eac0078003175e02dc0538b79000200140288bad00962ea2028ccf503be30aa025c1f31b690126004800d1756003c00580b716f2011c76e8ce2801f002c0538001000a2be4031806500c22eb45dc8ba503f20cac67a8c291a6605dc2ea85010c46)) (q (ReplayFast.packedGroup 6 0x139a22ac107132604c409f4343868606aa075c01108aa388c0758037000e31845018c650b262fec27786cd157e24242528d5298cb31bc2778a00894b319419c8c6e81d7388c22a800705fe2e5463581910d1a176424a8d4d19e602fc1f98c99173608a44c983bb026604fc273872f01d5115622a8011893e06446ba8d89094a00441b5445585fe115418887e5172931ae33386370cb619647bb8c6b137131861888b958d1a06840dbc1b71e31115622a8c8b0322203466a82b5173618b41f983f1172a0f2c116801918c1322e34685d9092a33cc0358c8b1735115671182ff191e199c22a8a0317f613bc4488b8112f12fee4e28a9111f239c45164a038b4e2fec631896509de30cc47d44558cbe115463785a709de280a647c65b0cb23ddc632885f0ebe24ba645c1b702660fcc273813f0986406263cc65b1e1931be50885a7142531ae6f289e498d302ac2f983ee82830c440a04c6593ba169c4ed49659e162592631c9dd09de271a17fc315059a08ca0f8c31103e1047e17d8301023e2612086c3e305ca0264194810d05fd06d61888bec828304740a28141036a07b25f6c4b707c6358c15883ef05ca2fb262dc2b50c5912ce24a83b7096630445ea4bfd9ace2ff262bc6671ef23dda21bc3ff07fa10da62acc8713dd314e16b900098a3321c4f24c1d953230745634c4f817e089a626c8d5137a309c4314c4984761cb2623c11b179d1fa66c483cf14b5102608084090fd130fe61f8f2e988b2c5c4314c3f872e3de261dc691168604240d38a5a987313f42ce419b9326066a616c08103310c0e1678302876b17741da4c2b877a04422f8c1070be130763af88a497ab32bc1f541118b0216143248bd4813f160404f85630aca044260dc0a70166129a609cd3f198a129a49fc11b1d410ed62c283b5127d303605480b103d92ff66ff83f297f7169c4bd890b1f9e284a568c5e51c4929ae5358ad097eb0b0c718498b875e262a043c017010d2fbe25f8ec4812b07a404a43c5877e0fca15ac48f094602d2092c993016a0b2415a4111824a04421d9c51d078a136c26c83b302350f1628e84bb097a046c1e284e0821f147c324810f09b51d4e7dd84da894b1a6474f84a50ea63d2a35bc2c30d6d2fb61d787688f53199c31b87a919092fae19b8b4297c70f7c1f8411182221da22f8c1650be12f86306860b01692f7e1258a0497af2f5c5474bd9913e2a4c3af898697af260c3af889a97ab19ec26c4bc38982156a392c3150e492f060409002977f0afc5dec69d1a551c9634e8dea8a8b181471d846d0a890dbe1b786550a3e1c925ddc397177303e45f24bb79bf2331a5dacf2d03112ece1cb80f909c12d0e18a8b429763069c5d7c10916211176288845c8317145c347818a975b070c766861906bd2eae15b82c101692ea63018688974f3c5434241e1816a07843114ba585a60a5c14c8688974702c43074ba185a21a445d041ab832206aa5d0c7590d0d0aee16582ba872b31ac1ca46a398d61a8a349cc6b0d25046e635811a8b2f31ac2cb43c398d60f0a087cc6b021d0a0e6358282844331ac1104b9b98d635ba075cc6b01d52e266358e2a89fb31ac27e455b98d6156a0d5cc6b035500166358004803b31ac00e401198d600421e6cc6b07992de66358cd08ecf31ac3b34b3b98d63b4a15dcc6b05752c466358f56961f31ac7d54af998d63dba52dcc6b1e51294e6358f308eeb31ac3ba4a3f98d63cca3accc6b0eb102de63580b6940b31ac62449cf98d631124c9cc6b140926466358ee2931731ac6ca498598d638d224dcc6b093525f66358e0492e731ac66b496798d6296a4accc6b1eb525366358f62927f31ac5c4490398d63802337cc6b0cdd0b2663582c883c331ac0f040b598d602d225ecc6b0979124628d8902812731ac0c88d89101a0d44248809301691f862b687e0926336ec07c88df81363b3c61148bd846e2dfa42ac27d03ee2432427c4c71aa51cc625f8730900b178465547f798d60f947ab47c5873e201474a47bd837e3daa3dcc25b1aa20a7434147af828e08d469647a98aee133a3d0c5e118f11e567ec861c8f272014332439385be0ce432d8f8307260c220d6c5e50bb606b20a9c2df0cb619020a8c15102a633ea3c4ce151bcd087673c841f0a8208723aec7051d911d561cf8ee68e9f093c791804c8e9b37fc0dc47458c9a2a9a3a1c50f050d115e34684568e7f193c11bcc6b046d0a1e63582871ae91cf63018f928e770d3c30486828b33173c2cc47358c061a02399c5d50cf91cc676281a081db31ac076402998d62fb45c7824b00511cb63428681066e179418f863d0b691cae2b386031d8e171a10dc3b304350436635811f02191ca634c8b0e8e4f17642e64725981a001a38cc6550a2e367238bc51117f90bf634c82fc8e0313cc20b46fd8bbe063a377c33917c23202376c5e700a1026e040809a8dc7145c2a146e18bce186a36fc3bd03711b7628b8bd88db7077c67646d784a60cd2367c0410f410c3e2ea824f17920ccc323864b0cfa19fc5bf42558c9e0cb412a4109862a3362027c11d061e042402781408213306c326830f0d9e0422263c337165104261588109075e131a367c2e718351b3616f82d912551b2e28f84e08d8b22e427788b48d8734cc13a46bb90960d4a35bc5db1ad51a9e1cf842e8d47046c26e44c7897a) (ReplayFast.packedGroup 6 0x542d585a90026197c05681290286196c3338ce707720fca0a1c129015a00542d48c63081102b600a85a9002602b409481430cb60b5c21b866707e60e5c3308a87110229643a3847907fe309c53e88fb097e1632330c4ef1b9e224a21bca9711461d7c5624143938e217c631810109aa0e5c1f940ad802a16ac2d4865f0252339c3c84015828600541de801307e5005607580ad0d8a03ac00a8b5f01d600542588c0105ae0bd4009812907e60e5c60e81431b9e03ec07f8a5d0ff22a743fd8dfb0952163447f888b040a10da2c6ce511f72240a258c9e109de272a00ac0eb002a050c075855f0b020e5c6438c451395050e0758143025233420a1c143025237d425845759582169c56344b18cbe03ac536848d19d60b5c32d84b70962169c56e87490aa63c5c6dd86410a2203ec07f8c01156a08242ba44b181d612dc32f8a6d19d60b5c32d8ad315ae20842aa8dfb1e2e36ec28880fb01fe300455883ff096216cc2dc858d03e620e22bac3ff09621cdc674883905161be20a1c0eb0286169c0948ac719a212343af8a98815b25a44bf84ef015904a60aa8013825238b4009448d914a169c44f4129802603ac246812915e215d42d48c2b130515d6075801318563342094c48d002615d40948c2b0b5216ac075865f13ca2af444d891319ca36ec53680f91e722ffc5354129802630ac07587210cc21234009847319d637d425b82d7198a0bd434880f90d0a2f9419b83e9061204a42744721891a004c3908c2b0f2316ac2d48c508e4312340758015802a3152246cfc1002502b607587908027004c249865f015a123436285a90b56069467346c5834a3332246c4970926121c6188b11172902b600980ad081310242d485ab190e06944f2440981d6315464385a7034a27a2056c013090e125c2498c3116222eb2009c0eb075210242d4857508e6004c02880ad12ca1b14246884709de2122246c721091a2552390c4ef12a63ce45be83ff12bd15ae49584ef124d02b60098edb002603ac643847312563b34491884b0d2211ac18a8c12802710242d4857508e602b439080131106220443b8b7d07c621f41f783ff0ad5004e23985a910b60b5c33085ab1b76300407c803901f623bc43c8a870e9223ec54b8a59040a3ce461383fd002521e623985a910b6198407588790abe3cbc1f48e410b36085c235830b1992129a43cc5ab14ae23e45488a8516fa3ce41ff8a7a90b726cc4e3848d11911c8605685750e42321c42c472188e6321c4e489c311923b344d1869118121a144cb86af866e3a5a056c4090b5215d423980ad09de1abc42d8879112a224c16b8b7d05ea22242668b928d5f13bc0808dbb18c626d4466848d80d20f8c217839707dd02b620480ad091a16a46438c3f10bd123665b840981d610241d4c48d196a20b2009c0130e420ea2204c0eb08121aa666b8932881303ac4de857508e610246268c6f0cb6321c16b8c1d11de2d7c16b880f16ea297447f8a9d0ff601a41028c271bf610ac1bd83ff0d5e1aa2626c4730abe3cbc1cb83e9189a166c720865b05ae11ac10b8dbb094e0c2c07c8cc981a63322675c9e90b4e27ba4dec57501d611cc4de44098812338e6bb8884881330044f089cb09de102266bc9691ab225fa637c9e118de272a3eac1e90fa926f64de8cd7117e256c4c38ce312d1335e16b8c0119ae08342bb883d02d623fa4dec9e911aa31944318ea3137933967908e6099c73a8c4284cd99ea60dca66bca931b9e227a668caf1130d128625087f68e4b0afc392457597b215d2666c0eb0286169c3498c1d15e132de2d58cb6997f11ac35d4cb7990e329a5ecc315057e08ca2bac5751c5a15d46fa857517b215d42398cb7198a16a42d58983157a226c4f28a451b76331c07c8337197e2f3a662c0eb0cbe29b425b837f198a169c5788add13de2ad460083ff0aee10a2662cac1130e291c44f89e9198e3c5c19b8cbf8cea1a1265bcfc10aeb15d4249843f172b2e54349c3e307de0b941d683bb0ed204c434945758aea39147e583e91df515d60758575172a1234416cd89105a35d25cac0eb0cbe2e545d6457588e615d465ac4a107c636246ba8d9b09d515d61f18bad1d1e15d42d583ef072e32ac277889102d625e2655ca9114ae2e4c53d4ca793b62714496875f10b915d60758bad0cc2050c6458575191f25fc27789688aeb0b5c60085750c8212a47484c8b98ca13bc4f04bad991616ac333865b13b626a45d6885c991703ac333865b18ca24cc4f08c6f8ebe218a5cacb951ffa30742d3814297b30ef4722414397b22b02072c14501ca050a635c2d7133931964e585ab138925f61d7897c891f123c25184b70c5931861de8f8e853f136c14f811a97f706f43424b9592ca169c5c2c97909de258a501c65b0cb22792484cc7f04e903ae0758e23058631dc18946c38d8608b2366c0191c3505a61a88025002e2be44a6824902d202d21e2c2ed098604d40b480f681d70f1466580ea8c5b18945f943c581d637d434686cd032218b405284a3059e18cc33d865507e20f141ed84b706fe2f3c4ac80e717091b3617f80eb032218b4251868d059e18cc33d8df517fa035c5e7813d172918b60758bf3096e189415e82a10459189629284e6894b123c2ff862c839f1a341a681cf0c4903ae075868d060603ac2eb80b700d602fc26180b5026a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f941cb84651c460e4a08ac11518c504ae58689c481bb03ac00980dd025619943348ca70cb2387475b8c6282570ee4075812b01ba004c1bf82e908ca0e5c5f280f91cce210449588af1e7624ca174c6650cb20ba4420892b176e24ba174c4b70562199432c865505d217f41f18d79065204c42ad43b981d604ac06e801307720dfc232839717ca03e473388411256249449984fd998e118c06144659c3a276c4db89e91eba2742231c3371c650ee633286591c460ee44f240dd825603ac0098ccb0cca19a431b86390cb215ac17a8c6305e600e45be8e23096211543d289b30f4e270c4e289c108f2030c70e82091936324431085eb0bd20e6c29380dd055e33ea22ac4ef099a387408f412b81d6004c4d389a11352248c3e2883b1346231422a8e1d072e303c4d283ff17ca37640958f5888ab269c3e28ccb1345038628780e08873144c1d5405d8a3a0172049c699093e404404981a0824b0ad409244378872387a219c5df0322335440682c91fbe02d2214c4930a3232a208dcb6919d21cdc145869e822f045c08d80e785d6092c19a901301cd0f5e34784930dc505360a6832487730b0c2ed868d160a3e02095c2c30bb61a347c0827b0e4e1794095862e87531a34734439393ca38744f642e991a2385c4f242e78a42215204ac69d01290a0628a8bf0844b00941eb414d80c20532078c0f10b8d016613f805883e300643a541b58baa302a0c6c7a1154a0e3208ac311022a0bea0aec27b04f20adc12d415387b210640588c171d3105066a885a0825b1a445d8411f9b7e276a08ac64d1d2104161a8834f016903de188898505f503ae0098dbe813b004c334404f83c6146c6a5853e802b28842d38a1c802703ac00983a9002603dc248859a8027013c2d4809d002a041400981a51371004e02785a9020a027400a8115002603dc63189dd182a06fc4e38c571b4e0e5c07c85851c8a401c09f8673000e04cc0d0401581d6041400a811585ce0412086c69110962ca41ba860b0596296a082c09d009e16a42d580eb13ca041408682e90b35041604e804f0b5616a44f280eb13b604140868c650b361a4c1f1815507de31a41cb8e5b1c3e2742086c04f013a16ac2d48fc113c9041604e804f0b5613bc07b89c4813b027407bcccb096e004c1588c9f023a25f204ecc87013a041402785ab0b52197c67383e307de0e5c349815518d211cc07b8013021a2df4655410d89de25e455f8a651b7610a407c83ff200e2a8c2c984bf154e13f207bc0eb01ee041421b8115062204340aa8693028a407460d8a3e820b163407bc09d0cb6013c2d485ab0cbe1be46738666813b03ac082811f013a005600a8c3102aa1f5c1f186ad183611ac11180f707dd027604e811f985603ac02785a9020a0b9c00a8c8712ca0b5c6dd80f9200e047c5178141025a2a5a0a0c25d1ca23f2c72282810ac60f044e78462825b16a4075800711f6314c231411f809e03ac2d4810505ce005432d84ef099228f432083930a9e11947e58006820b0b9c0f8404f81d605740278105023e00544998ccb13d2272c64587a8823f10cc075804f020a0c44675815d17da054a082c15d01d6013c17380151eca12c47b289cb0cce30fc2c040d18d2615d42778f0e809f013c66580eb02ba013c0688105023e196c6438c8f0d260f8c0aa83ef08e60e5c6dd812d09de2a7452e842907fe2df4540412d95962b0454584c91fb9047e2ba8d5919963c3a082c0d1009e0574075811506221f7c08f864d020a0f741948ead054605141f88fa3132504161888de30ff1034602780d10fae1ab41f18155044608941f7846b01ef115448140d1809e03441dc85dd0a423cac05b86490c96041c098813f0be203dc0c6812c81a303ac0ae82e7009e3d946438c8f05ae15cc0bc865b1b76300401c80d1153a1fec52e8a990aaa37ec06f81050da2341c7d88d370e820ff42d940d189de13245658dfb158d013e0ae80130e42013c0da8152809f004c0ae8311105a0474027814101a20512416c72101d605743fcc5751ab23c3a3f2c691175d1e462438be28e430b9c009415d82ba07c6248801282bb057439081dd03e11c862cd86f981d60ea641683a917c50b9e1738fb685d3146c17446c587ca1a3c6ba860d1711160632c89ee85d30ea465442e78c960b9c17489030b01027e1de809e8cc3291c2d38a4a8b3710dc2c6ccb502a910de0098437013b157c188809d0b020bec1d88984886f054c2d58437091b224443f8d5910b910de00981530b56161c07583e302aa1a4c3f283ef08e635f424684370b2613f45428c650fde280227ec4ef13b60e4c508448d82aa1a4c1f1831118f613f4246859a886f321c4ed8ecd1351054e0758ce302aa004c075843718ca2a4c54e855307c61f9450381530952139221bc0eb002611cc188858707c61a4c3f283ef086e31ec1e58099091b11ac3488c12886f03ac21b8c8b09de29041c98a16886f321c4f08ecd135d0f5624685a91f8904a61cb816a8027004c00a812901d60fc41ef882c815b1a740f483d4802b004c056858d086e00542d585a9002605544c14437815a30ac21b458d877a0fca21bc437015a00542d585a9002603ac32f8abd13ca33946dd8a6d01f20fcc5ff839714d61d1a21bcfc1015b00542d480ad025224bc32d89650ccd10264b18f1312f1050e6ef893a815b) (ReplayFast.packedGroup 6 0xc5434881a7036e0aea01ecbd901ee03b401e80130b56169c22b8774807b00f41158e171b7e231a115c361007a0bfc70b8dbf11aa030c0a6c5e5109500f607b812711260d84277831505fe1a4401e88b312ae256c4a985f50caa358c0db84b700a2302415887050e7e0aec17781fb045500f660480f70d220534457803d106a22c445f845d08f222dc30d814f0bca37dc6ef414d81ee13bc18a8365029a2594426898d08ba11e479c8971184e0fd46cc8397072a01420a6c0f71c160e5c0a68c0f082e01a42b5816f1e7215ec028456b92ea226c5f244178d2203dc4288883055b1c143f2414d9842081c705839b007613bc20b88450ad61e1c06181c705be17b42f7825f055a05321b2c941127a210c49b85f51ac612dc02882b106c9226e07c814f030d07a62a881e886c322540938e1706c1225607b8526912703b4334801308ae3f54423c5ab190e33aa422c8470f8a2112448c2d71b760c2c07c8ffe8eeb2d644f785a1986624622bdc3f507290d9611b84791c16186c1cb85e503523ce433d8f8c83d308342bd412781ee38b418a81e9024e05141b28dd88a4f31e4332412781ee07a43ea80e50b42049a101c56f040509462b68250897715b4293421b8976086a0a8c06102a10e561ca8be480b3030402c44178eea256a0dac891158100f645c88b30f8a22d2010c24f036a21f401e801700361c5c20b864b00422f2220bc04d0bee105a448c89f0ebe2a4a3bac97f0f8a25a23a5c3f5164918c67be8050854b0a941b945a39ce6275a2afc4b70d450dd60ed837482a70f645ff8c0f070a054a043c087009d0f060f1851b1c1d04560748630809f078c28d804f17b903b60768f650229063e348818e822b0f0408a85df0e5239944164115878203b475581150e52194c0038691105a157c5be8e6507c6168c5d381db1b263fa470843c181da3aac147811487630f041d88a048dd7069c58846ad820e04fa1e9c1011ccd0d96072901886c336fc46640ed8e960d0c61583611d561d2c07b831504661dd435683d30032008c0769019028a0d943754775845e10ec23244c3862a1dd21b0c74b1d5635d414383610cf6130c05b48898e5236fa441c0511f5a2132440c1331f0921fe0a7897481e3093c078487d836a00fc06447299d56004a2fcc5cf0bf21ca23f1c0a50fc521e64fe83ff141d21de006819306561a0a430c46b0d0d0e2e1c5813e90b729bc55983ff15b1215630486070169212611d883b9aa63f5c2da482d87c219a2400c69106963d9a1f0c7210cc90f761ee83e08ff7259c22347f9958622840e18a488e632a341cf8a68890736a430a8c4287b71cc420f4311973633ca180c4bf0c9d0bee4eb844c82330a9c24140f786220bec3268301023203dc1ed84e489bb137453b47df829e3dea2cdc59b15b11f5e50f8e71122d1ea630985b28f4f093404242e9844e086417447a58672236a12ccc9904b21a0a1a9c3530d091e5632e82df1be5002e0058684807b06d401e80c88ebb0914332474b9d5601723a0cdbf0cca18d432c8f770af20e7c4dc4731992e1caa393c9e90b5227920d7c461035e3202390c6590cb6318a330c6610b5616a452240159d4e005237fc5ab00291be622b805c8b3b180c2ce46e383660172368c5fb1ae91a7e714836a8c5f180c6ba45fd8b8a1d7432741af846a051c0d74257815e095c80945f1846a3da20a0cd330281173603482688b3b159c62c8c970b39168600c83d28b37287c11d8916882b059c28a84c5082a142a08eca9f023a28222c9c5a50f2916066df812a88cb0fc4232823284a309442934085810a09d22b1cf0f15410f4e11983d3045d156e05780a505a51536594834d069630243f286070d7514fe2558df28a5b33a479385b28a4f103c37f44e9875e12c226ec39f15410f861f0856718d912c61ed83ee88cb11ac69f40e381c613a222ac23b10dd0ee67688bc30ed10e4e52d8cd88653192c2e341598bba173208ec23b1201027e06984a681270f942508b2914a6153202ec32901d6024c4ef809f023a01741c9411d813e03ac04989df022a2184028875f1bea272204fc0eb0126277c08e8159013e0e4e4e484ef0139056604980eb135a045443089df0386004c0ac88d31cea19944f986591c4627b20acc09301d6045408e89df10c201443af89c900260ee208ec09301d6279c0ac80131376277c3e289c9023a12dc26e83970f25056604980eb002626ec4ef89e70f8a272402884b702b1045608a8329812603ac6db411581d6024c4ef8013199620044e440dd903a1cc2049c0eb0126037400981150cca0ca46ba824507c617946c883f0865319946ba86350cb21d0c2f285b313720ffc4e9409381260372174c2a30d05045621480dd85d203740758013022a027206ec32905d2037407580130cd2199432c8c3118c50ca617480eb00260274095856b1c3a399c332839708aa37647bb42e99bea037606e80eb00260ca404e82e9072603ac00981158cca196408a43938ad6199431a86390cb20bcc6318fb51c461ab425885e50c3a16d4061825f11990ca606e809f002603ac06e8ccb08ca0e4c1948e67125624944208f3f115d119600980eb01ba0ee65f480f90cca399c32c852c8727248c733832981f22fa2174c9b309de26d206ec0dd01d6004c33286690cb2045400980eb0cca196406e811d17fe)) (q (ReplayFast.packedGroup 6 0x177c2b2858288db2b6442d8e0688cb17445fb43c388da0f0a207c8ab02022a7a1fdca9b0202229a1f0c901020220fa064c163046e01ec06443d5829e349214fc29f02420efc26f43d3932a16944c7401f8496007a1e7c64d0ea50a7e4c58b0e845712f414f4165802e059410ec1071efd034606880e507ed034606881af892203fa0a2c40f0ed103462b980ff028a16ac53c80d1079e05120c4cbe701722e420a2c0ff0cd229e4072805d0cca3f5439040e581ee03fc14780ff043a06bc11581af07a6004c07f81db062a03940a28113046e06241f1846516dd0f4e05680ff006e03fc0d781db0b4e16ac2b98a79062a051434980f91e1e369c56343cf8ae61a4c42343c182c6041c0ca43939d1a3164129876886eb044c659429583c61a7405e83cf0fee12241c9421d8d2206de15f8176835f03fc3348ccb051e1a440bb81b707c105de18a8374825b34bc14a8d24824f087450240878782021c0bb40ff81ee049c0d7805d007a12341e9812d024e017407f83fb1faa169c2d585a087a7049c02e80ff07f615aa102c20d04cd06be0d7812d01fe00f4093805d07f63f542d5865f0ae60f546dd80f9020239842b1412d81fe15cc2d5803d024e0174102812c835f03fc2d385ab024e017401e83d308f608140d7447b8aba24ca1e9c8511c462132101c0c50e1d06be4a78941035e21fc23040ff9b7e049c23d8e1700ba00f407f8485091a0f4c101448d8ba6093c064807f00f212ec4ac8af92026041442a840b0b91080e70b820311911216093805d106e1cf4670885e81ff13f41fd812708f603fc246803d00ba174c1018e67020212144e0814f0cca34b420b8f7689fb049c371803c891b00f473387931d6603e426683971eaa216207fc03d01fe218c6e78203139511ee1fd812700ba00f4491893308f6248424688af0e7a149a246c8411cea1ddc0e185e51aea24aa23dc8410ba606cc4948665029e18e463c8325082f08d47f1440985aa0e521fdc127007a0fde102805c843b094c57c412d9faa33aa093c127025908162fd8d4c8313169c2d589ef0b4e16ac2d08af0825b06d40c4812d1059080e28e8416836b37d401e4189885200f2094c39717c9049e2a6801281ff0b64635403d807a03b407f812700ba197c22b8fd514d9049e07f80ed024e36fc4db410b85d6080a07fc0f7036a04a410e84090216049c07680ff0042175422b8189040a36fc7f08fd5002908164ed89e90af613f20c4c85d1fc221a207fc10b024e03b429b818901fe233c6df8457122a16a47ea8912831314dc09380ed0386276c6df8457158216a424640ff80d2062407c80ff01f615d422b857b1cea01a4560881f10422ffc5f28ab1072e222c2178cc707f60fdc23d8341067e30041028cfa8af73f54393457586b639d419b8d831b7e27a229bc12701da21746df80ed08ae3f541ea4409824e03b44968dbf08ae3f545ac421d9c5a04a609481b5807a0172094c12901da049c10e840908ae06d42d4848d1faa2f5a246cfd515790876246812901da049c10e448d825203b4093848c825303b409385370aea15ec3688129101e2a4c2d4862f151d04a64e28727025237622bdc6d10c5e2d622bac6d10c5e0f5229bc62f09ef280c332421d843a209c6df89c4843b2e14334410b81ee00f402e857b007a03b427b80210a6e042c22b821d0cc1042e2ea84b70a222ffc60783ab0ea6042c3d389908a6f00f407681270bea15ea27bc0ed024e00f42ba8a3b10e225242bd88e10bea26a46dd894913520b5c32d80690f8e03e407f80fb17ca2ffc1cb8a37190e222c61383fb08f214dc6008a47030a081471184f71072162452245f59292399c07c8bcf0cea1cd46708a448aeb03b401e8127129215ec6d880f90ae915ee07b80ed007a049c4388a2d129204042bac03d01da049c710445d856a0fca20bc7931766399a1cacb8706cb3c24718413b928a385c46e4127807a017432f84170276049c7ea8a70824f04ec09380f7072a36fc4da88570ebe1e4c7338bbb136504ee01e8127082e03dc02e80ed08ba16ac2d3857b0cc604ec2ba85f518661cfc3a080210cb6331c1b283390a22087437f47419faa246239fc5ab107a17540108fe110d917d601e805d01da16ac2bd85750cb6197c61985f5101e070c2b188ff0e7a356c50345f597b622122bac65b0b5603b42ba8897101e2a2c61985f5121d04ee331803d01ee16ac076857b00ba33ac4f088630ebe319409d88d50042267416c82f501f22ffc10e413b93c2218c0e1825d041a01a45fe8bd1179a12dc09d8d788cc700f407b85ab01da15ec02e8661135e2904439865b0ebe28cc61988e30beb00841b28511043915ee02e856b9faa2bc222ecdbf007a1e4c1cf839700ba117473380f91d123f545f289c688bb03dc6ec8526882f00f437c43619e0e1662093c12706c10e566df8924842f085c183436186c200f4317805c86c303dc076865f06c216ac6758b5907aa091440785630a2e0d9616b8f170952401460043619c5a1d02095c34f0d0d049e01e811f8da2017201ec12d062a03b401e80f714060bfc08f8b590e4e08bc10b8890823f03b401e812717b20d8417f811f1b7e04ac4db88cf13ca21744f484790dc23ce461389e707ea0e5c1ca436181da00f450182ff0cc6321c39342ef9406198a115c457002500f6096803c836f) (ReplayFast.packedGroup 6 0x36a1dac26f11ee0c6411f8f6915120e54718864b054e3cf45bf42818a2a0a021d9c5190a3600f21bcc0a70532252a187cb190cf90af63d781988503059c1874205867211720e4c80f115904a63dc827482331eac4ca40e19aba020429085df1ca20ed458a815c8147017452789f50672289204dc1c306be0464774402981ee263c04d802907f5026e71680a301362b82051c0a3159200a44538a4d0d1a2dec663409b813629cc0518ac90052229c52681c91446331c19b80e1028e1f2c07c8e6081c3086c28e8331079e253204dc6110146293401488a7159203840e48a23013610846638337096e1a2427284e708e215044ea874f0666092430740e18146293401488a718222ffc07080f915921f2c0a38e98813700a404d80f707f6263a04dc91b0146293404d82ab15c204a46308ad4825303dc4c78a3105e60be431e80f9025215f2064c51709c1026e07b898f123600a4453809b14e6087c5188c2b15a9026e0518a4d0392288c02983b315aa0bac3698204805307245118029014629341bc8ae112360aac2198ad501ee263c518820506b208d419b8d568053028c0e48a23149a0af4014809b066e0eec1d68bdf0f4100a61408adf005229cc15e839701910a060148ac906f22b845398479057a0e5c07b898f03920a0451142bd81ee263c1bc8ae100522b240e48a23057a29cc29584790ad62b7c140c42f0e8e019c1ff8543156e2a6c14080f9018d15ae15e852b005229cc064c37915c22b240e48a230b260134064856a8b270fd43a3452b88662b547a88750886700a4564837915c210cc53984790392288c75580070b2608d456f852b103a2ada295c3ff172614ac2dc44338392288c0148eab0865164e0e48a2300523aac00387a1014617d452687650b2517d60e48a2300523aac00385a18bbe21aa2c9c02914e60de40e48a231d56001c5708adf15920cbc199864b02ce2adc1ff85290e8d150e0e48a2307ea0ffc44e8ab68867001c15ec2bd0146293449889f086f300a40e48a2306f22b542a18433000d150e34681c914460de456a8cb90bae194c72385610bf6150c2fe437988ae07245118379102200a434680070fe20f361e680a902490de60148ac90392288c346836f1536191c1638a730ea2150c56f8379156e12ac415458f8b1e396a2a1c64b1b060c9c1f3402980520af217ec24b04a62432014cdd30146293428d81c91446150c55b816705fa2b84639891b06b606fc0cf802885fb150c55b851b0392288c0518a4d0d6e0bf448d8ad5041a0d6c0df8eb51c99150e0518a4d05e2150c2c98ad506b606fc2d08ae10d6e28c4179863d0afa1b743a845a18a8629cc2c98ad50b423fcc32a8a9b0ea212ac6f2802d1dc916860518a4d18e6246c2ea882915bd164e0518a4d0a36194c17e8ae118e6246c2c4c5df1fe5150e0518a4d20122b84639891b01370d64153809a839307240518a4d13e2150c33d8fe08a87028c52680f7131e150c4f8857b86720446088835a8a87229c0518a4d13e203dc4c78461028e053c55b8e9917022a6a252c6750ce601d43b0862289170d646f482a7046a239a22ec78d1c52308a17bcdd318e5072648d80f7131e028c5268d1f0dde27c2088c1bf0259028e59480a30692288a051c69102222fac07b898f0d22028c453811105ee177c4f882df1a4a053c55b81c91b9e2a6a051c2bd0d222dec08881db08ba2b847d2834b069a0ad4051445d93e2044417b85df0ca63fcc56481db01e229cc16f847905ea03e46928de9028e08d40c9827500ce0a9c215861f07ea16c418e8ade85ef153418c82f707ea1a4424584bf08b9122e56f82f7156e0ffc53987910fc911761d58e1f0cf21a14286834d02e10bde56a8adf029a33a2088c2ff094a1174453848b1592246c4f88ae10a8629cc034847901ee263c16b811115aa28c417b80f9025210ba088c45d09162b242528ae10a8629cc23c891b114e29cc034842f072e04422a1cdf5094b0af422e83fb87f636ec4f8448b89162adc0568a73094a22a451144a592361174453806901ee263c0a78d5f0a2e2e6454d448b8a1e357a22ec28f08b91196329846488bb246c4f880f7131e0b5c2a68adf000e288c224cd53066e3e2215ec0f7131d079e43281011399075634c854306d6079c808867b1ad60af452a83f081df03bc0ea80f718be263c18a81d5089203dc0d2895d08ba265434682e888bb03dc75580510aaa179c07b81d5062a25447558051045211742da88c1046a177c13a445d85563cdc2d9847308f20ffc1af89810f7a25da224c0f71d5601442aa895103f207ec0fe8e511f1623044ca82ab0bce16d41ac8ebb1cdd03be0ea80f701de317c0f8c3d3131103be346822919e600443358bf3043207f40fd82a1066e31fc07b82290d1a075418a89511302331c42984a5132603bc22881f107de00ac22e40ef8c5635c462d81bb01dd075611480f7112a004c394859916b1062e1f088c08243048425e412b973e150474e40f18ca61a447a4404b8bbe1584612824f037203c4025887c81c3145c34784b9181e03840c58f4b0a860f64224838503aa02d42458855025515d6072805c831b38741cb818c8ad72f24325804c8abb0c5460f45378bce164a27ec20d09f9149e34e84898ca6122227ec0f7126912262ee8c92890b0694076447b88f6177c0dc815c88f7))) (q (q (ReplayFast.packedGroup 6 0x3e45ff822481ff01943b780ff0fa2018402f880b1642206c0c380f9170636c43ff42258ffe2e6412d406598be01943bf822501fe1f4402f8063171620cc0ea8825180e096a032cc5f0472019414082911061019662f80648523317c1128b69104a194c2c4406580ca202a11ccc5f0f86317c148406598be0184032870901ce1ffa112cc5f0f6e317c12d8c5f04721dfc62f806100ca018c1df88310e6e20940708ec3101608942cb43bf98be3af43e182d7184a0a04412880b0e7a1d2432e8457106637cc77382f5095212ac1cb80f909be1ffa11ccc5f00c2018c11c825d000e317c6198eab10490ebe21a8c0287172f2412782ed06660d4421942919d7a096e07b879a847334b43e140ff81ee0c5c3cd8c091d7a1f0a00ac0d10aea3f5412d80e708ae005406280ff073e26d47438a6681ff3a2456385ab0f25005607285750522096c22b80e70ae63f541c58015105a3a242d585631fc2292a00ac0f70aea115c1d780ff077e15cc3e282390b4e16ac00a881d15690efe2ba84570ae6197c1dec4f110590ebe63c8af10cc90e2e32f85730aea3f54068825b08ae29b4073882c84b715d47ea838b04b6034424e438b8aea3f541c5825b01ee03fc74488bb075e23ec3e285ab08ae24621d7c7d911a10e2e12d8e8912150a4612d829085630e5c1cf8f5111e90a462ba8fd50baa173c74489191942234212dc5730cbe096c148820d1c2e004c22b8c8509de0ac47ea84f08563332c07f429181ee197c14880130b56115c0f8429d9c66186a03ec5210ba61114227807d02890a4633480f704b613bc332865b01fe332c493425b81ca03dc07586f91c2e3a2400985ab1faa2b1a126c5131009092e5ce8743069a021a117c62301d508ae2f28c38822f280c5608cdd1579039e274822b022e06a4665867b045e2f94607855f01ce1b0a117c11707e608bc1ef8117090237d41618d3e845f045c1f741ff804e07fa115c117181e37d425b822b03fe1a8a115c4b1022f12dc1588df5075e045c115851103fe191c6f841ff8baa15bc0ff422b822e17541d784b70562332c6fa87a7188d07fe1268500822f37d466584b70562045c148822f045619540ff88ec845708ac33d825b0109045e1178ccb1bea0a441d784b70562253457c8b7913aa092c08b822b071619ec589422f896e139c6658df5053a12dc158865503fe336c042867b1f8608ba14ec3af096e24fc1d78c4705220ebc25b82b1199637d433d84d7010a0efc098825b053a303409f425b8cf6057412d80a708810a7609884b7056237d44a683c507162eac13d4291999637d41bf83af077a12dc158865505220f7c1f18639053a1f946f7429d8d92189414b829d04e518e61a8863902e619863b489591fa5191e0988768877f2f941df87688a03171c28085ca803f007c00344538d220b2c7a741218d96114c39781208c7b205c07546398046005c2b88b3a8c6b09cc699822c8c5303dc0f846239a5e11c2302c0671f99158e67585ab0e4d13c62b18ff709e117f62d580288bf7041419745f58bb62c220bdcd2502f634ba2c9cb7b06b107ae0b381ea83a7074c440458d84fe07cc63341f782c612ec0fb82370ba62be433f85c68af30d641538fa904e915ae28d82708ad302c42b441f183e22652001c6050005038e26080e28ad302cc65f4543887e03b2075c0eb18be2602075c0eb0a8625ec32c86650a8625ec2d4845712fd150e7ea80eb81d624aa295cce90c36108c2bc429f896e0a7a0c0c20d055609b417c81811ce913f62b08f8a893f2f1c33d86da88b311641af8a5088e311c424f80eb133111c623884fd0dbe284227ec49f08e203dc49c89990fb203fa238c471093f317c50c447188e20df4508447188e2285c06285ab01a21e244fd447188e228443358a191c463a245094471890a19ac50c445d91ae1e94472443d8dda2652219c85511790f3e1e788d6884b306c25380b1197e21821fdc5691639075624f85d70d32075431443b58d1a0ed21e7c4fd13d50ed62ec8513076a104433e865708350ed62ec85130cfa144c3228504813302644ac407f84f623ac03f824b0ed107ae3a2833483af07ac0eb880107ca02d2164c1b313b10abe4fb85a513d507c60f88eab055d0916348873483e3004c0f886690cca091464742bd85920af4028868f1b121c141a8834f087a02d21bec2b301d90b260f886a8857b07c415e8c8f0b5e027215ec5af00261d72157c987055e3a244c642af855e16344bf42af83e234d44b441f19bea332c01e415b8a42020415e87a081b72d640f840c5818a1a2c66180c581ee258415788f702b6031439e8a8701b6012c54240db951a039406d40c582b616bc54689c301ee258415789ff059228ac6df83391a3e22241ad8359150a031464085ab04121c3a164c9c3151a03944448a84855f0ed41648a2b06fa2a3407282ae876b0df40adca8d0026056a1bec2c9062e28aa164cc5f01ee25841aa8a8d00ba270c61982af9d562a120d8c2ab047616bc009861d04ce199431085e90bd618d431c8e750b7209a41928035084906b615a82c91809036e06d8a8b035a169c3358a8c835b06c410688f71d122fd42ed82c3151a2a240d68f8081b728ac4e185a50362083c104820d1dce15443f387eb05ae19747428dbb06fa037c3528707076a27fc19c8ddf06b20d6c18482af02f6) (ReplayFast.packedGroup 6 0x6b620d81ac83ff0b5c2aa8dfb021e12ac50741bb80d61a3405a87590c560a5c34141ad8d1a1a143408d850c0206ec5cd8f8b0aca1f4a0c6c1471e8905ee0ff818d035a28d407b896b04ba05ec0038a091a3e1bbc4e641ff910e063451a81ad018a070c79d835b154206c619b8bf2835b362419b818d146a31cc0088aa083530b64427418d82f6302454f869101ee25ac50482d916f6354a0bdc0f712d627346198eab15290456329811480bf017c67d40a180be02820b4c05f0d8d056602f86aa8257017c352412194ea23cc11d89fc810719cc73240338066020c0908c5f1575048622b803301060484095866b156603dc4bb85db120e08342ec8a631572056407b89770bb6241c1068ab90cf63c740d441599d4a2a0a095c03301060484346866b156604ac7de84b314c60564319862b0c02123a0accab901ee25dc34682a70586241c1068c43043e283c1b7888e82572a0c07b897700d602fc4ec880f1866223c48381250586335436141218686115c0ea80f70122388c346866b12ee2aac0148907157228e42aa8c611506043c5078007034a223c0688a62821f0b6442440d180d23baa048c5d701a201ac3468597035a043c7558090821f02940b440d18d1a180415c862a8123175c1e880bf0401020e0688083068600440488ee10079024622b80e50121034604180e5156203b407b89750d2203c42938159111a2aa43af8a8081232a8c00986650cd219642778aad14f6043c1c44083810602441fb80d1156102460d2808381da020c00a805d08ae2ac2041c0ed012201743178457156a349c5584033836200cc2a181b10066020c06fc0df0766124c65440df892200f204dc0a7015225ca041c01501ce2a8c53d84ef0f3100ce0d88bd918be06c40198a390106283c2ea8fe113b1020e6ae8ab30e7a38c424682b703fe089c39e80290b4a1234531824f1dce08541cb8a8302420082019cc5f036204ac76a8c5f157204ac0418ab30aa628e4403820f041200cc11a8a7f0b72026c53183fd01be039c54140df80be17ac2f48813073e184c30a80c7085e0d641af80fd034602ec67d409b9572154c2f0809b031a020446f85210aee037c07c80c71505026e447809b1506203c4ec409b8bc20f5c1db8f5501362aaa06fc3b704361f22019cc5f025628e40198a0f13b20b6417a80f90672356c23081bf02f6051c44781950cf615e2019cc5f157204ac0418ab30412083c2a98a3904ba0c644ec82d71b76037c01985b30e6e17ac11f87071a321bec38f825b0c6e0c1c18583410db1096e1078553100e097465680e7150603f408d839d070500ce02f8029157236ec0418ab30412083c51c880704ba039c541810101fa223c0aa893108e6298c35383fd00ce1a9413986c1054e00cc1af40df8b4a382c2f38e071bf6186c26583a48107017c55c880704ba15cc7da80291ed2381c4ec82d7180236ec6fd803903e6084c06f8381010506c662f82810362098451c825b1d560a4417b89068523241c55580071e76223a12dcc5f120e096c0954261850204ac13082b10522386402e89d10c0636fc2d48aac8523017430182908563386402e82b113a236fc2d48fd515590ac602e8561173e20242a08e7905232224148426184c2121448242618b56199432d88ca8363317c09581b1057a241c12dced7156506c662f812b057a0ac470c8a371006282c130825b19c22ab42ce81b1155d098600985a907b62ab212dc2ab1c32096c13042b1920a23642d582b105b21e4c17a8669099a37d447a42b191d200f41588792857b12144838a0f14720aac7ed89d8850304ac62f8c0905010a4678089d285030a041488485120e283c7558ab905b21122148c2810522283c44782d91856373c5414291890a0a061488ab3050236fc4e84281802616a41408aac8523039479242818d22180c20f8e790d060f741a48c96825703dc62f8977052203dc00985ab0b520a044b78971186204aa148cc5f01ee25dc148865b12510a4607b8c5f0cca25da140c0f7002616a4301897084c32a8c0e38a6084b70244332409b81f2026a122c24504c6099459f4245965a098459742398d0e00742a4422586921a1c00e85ba83eb1d0c561415b872e3b9208fc05f018e0be46e7837b007607d416e871a81ff10246e7406586ae38cc30f406381f2056a030c95d10a601a4460405f80ca017c07f80610cb619942d48fd50e91018607f806300ca018408f87ad00962fe43b8411f80ca017c00a8e890c5e1d2207fc06500be03fc3d8811f0f5a005474485f90e91047e07f87b109fa019207fc06508ae017c07f87491d1201941be882081ff017c03180651c4603dc39e82bd0ef630cc444882080c7017c03080630f3a196c332806501fe0d6419b811f0f7e337c75587491d121eea08fc05f00c61e7432d866500ca16ac2d487bb0e923ed41ed40ff80ca018402f82a70b321efc15585ab0ee635743dd406380c6018464080f71d7a1e02032c05f00c20d5402e406180c23024032406181ee018403180ff0f021e0c16f832481ff03fc02f811f0cb6089475e87be844b019402f8665002616a41228748823f01840318d2d0f3903fe17f80658f3e017c03288890f8d019602f879f0cb601945e287cc80cb017c08f805f01fe3aac03240ff80ba017a032c0150f8d017e62f80ff00ca1dbc030805f030e)) (q (ReplayFast.packedGroup 6 0xb45748d430d621c0c02040b98ca6194415285bc808302cc3388b5316722d2461780410b1a16bc5bb831905462e8c1a9406f816608ca02cc6530ca2195c0de8a4880af00c457a82a50ca2194c0598aeb005a2bcc30c8adb0cae19dc57389091045010601786510cae185c0f882850ca619541e4820d01be2b6a018c155005b02e41f783e3016600b405c803115d601bc11686530ca20a9456d861500822bda018c02d017202cc32986510cae00c45a88b4d1bb2036c20382a5099a00a46dd80cc806302cc11680b907de0f8c02c80b9006200b432986510cae036c20382a500ae18541428adb0792083406e4057805a194432984070cae036c02c80b900ae03764d58b3281a716942fe4057805a194432984070cae036c02c80b907de015c63f80c116c62d04114843a818313346974057817200c406080570d621c0c2c68c7f00822d2a02cc0b90062030401680570d721ce438983ef166e2d842bb805916ce072406980dd0c2a2dcc21d86a10b5e37345a340dd80b631fc5a340d38b0e3e9c2d6861516e5016659b802d01722d842bb80310182015c359871d07de11a4059842706f62c1c1d380cf0842129c069822d05360a8c1508b4716e601645ad40d381ba02d205cc3e91ff101be573857715dd0106151846b005a02cc32986430ca2195433b860f0b5e037c63f822704ea172c00c85bd075e091458081d315f900b63228fa316e22bd457d802d008201ba038c0d30cdd01be0598b5316720fbc5b280c1005e015c35886b30e46341c67f86bf1bda01c45b58b3d0be601bc14c4041805a2bd457d80b307d22d4c59c80310182015c35886b31a0e33fc35f8071167a01bc5a48dcd0b5e10ec0208b770b622daa037c2a1167202cc5a9867703f201bc06980cf165609ec5858c291afe05f4591406f8a4a0a0c58f8dc5164501060598b5318d24054210806f161500b602083e900622bd40598b530182015c35986f10d62341c381858715f619e43388677005a0c3c59c80b316a60cdc119822d18fe086409c8b4903de2c7c12f827f047e3714692821080832bd405986790ce219dc5a98b3907de2d94060802f005a06741878b6b008202e214ccb49045316bc6e641d395ca373457f41c9816608b20dec20d12a100c60188aef00762b9a066c6530ca20aba05cc6530caa0e1421883ca806300c40178b328167074c05c8e23037a156c05c85870c86072405982d3019a0f8c6a0822916ae2bb45818b3116aa00d418640b38c8602ca0e4c55b0c86035400e8ebf05a506f605c867115f607240de83e31cfd07260d38baa816702cc1bc40dd8cf219c42cf85468173074c32882a500520a6432986570172036c2038651054e19c40e485a513ee197416b880f115a037429f8aba839319443298671039102e632882a5054e194c33880b90393164c52440b995ea2ce432882990caa0a940148657055a2a840f88823042a07a453b80b9161627dc04081c8855b0a9c3388eaf0c39074e0e98fed05750a9632a80de85330a643138e7c85330b3c0c886770ce234f4322862c852f154c295429185b20bd477b80f9028e05bc0148e651e5e19ec2ee87a284873ed412185f100510a0606f8c5f1529096e12d80df18be2a7a12dc0f700a2037c62f8b1a83ef111c22583971cb600ca06fc0131faa037c009414585d61b5a004c0770ba605141138ddb001208b208bc5210ba6058c0fb8253065a096c3b44075849e175413c807500f60e2c0b1815f0865037e1be80df00ba005408b80df002a280c02e86670cbe13bc1de405d88ae004e009805c84c3146c39942398aa2155456c410d8d221572076c2c913e9013e0278363165103962c58852813b287c1068942809f08cc16582208027004c0d280ed0027013c072809d0a9a004c11c81db062a04342c082ee847315340728013044b19947e08a0283bf03dc2d1841c8287077c65d80771a523a0a04dc34908a60882027c09d017a027402781d703c6050c348822501361a142b48b1083af0d345df404f8d22013c0dac34d0d09013e04e81e30a3606d40a181d70692021c02780cf1ee1075e0f1851b0d2208e45de41b5813a1a440eb8687069606d20ebc69103c60a040dac49b017902762a6801304c2027425081d706d502760728013013a06d42c0428185320a92130c0e509ed096e1c382fa84370b14588420187ca1fa20a1c691055a302424280e50d2203dc100821b028e1a1419b825b028624b212dc0131b7e34944cd421b8a2a1a44283884b0a1213142378685083232ec52d4201807a12fc2898c0908b507fe13a86cd1aa106b60a38230827704ec62f8a34827707fc5168c5f146a04ec51985ab1b7e268a09dc66b146a06b409d81ff9112268a0d6c66b146a06b42a18015145906b635b81d5027630d451a413b81ee28b47118a2f0b4e04ea08fc45700ba07546308573005206b44fa855500ba26c44f189f501ee235c3d98935139a1a34087899f1cfa001c2f281e710ca16cc068811e835b07fc0d685d7072e16120ffcc6108ae01740bd8900835b175c100806b162e115c26a805d0d1a06b406e81ff1cb6241a0ffc45700ba075410084d5162e175c03581ad000e1a3406e81ff1e8106b663080f708ae0174346840f07c215540878e5b10de06b4447420181ee115c02e868d00a223044a88e5b12ee1a0473885ff1286) (ReplayFast.packedGroup 6 0x25405382af04a1029e07b89891142029c15241239e5a3ba2053c02d0ff2228407b8989149214740738bcf122e03e45da4095806600b407b8989143e029c45087f9012a126407c8e611529029e50f802d01ee262452480a7040a27aa053cac303c6115c50f8ac301ee262456c8ccb00c6245c0c1868d021e388c11c8028805b00b434881431142148414182951812049401686910286228429082830b3602e450f80a701ee262456181831a5a048c0a3844309c1050e6048a1f02ca2b0c716814282cb00b409280a71bea060a016cc09143e049448b80a715b60d5407b898914de153456c802d114201a40b28b251dee0fd442d81471b0905962618ac2824b302409287251585050e07b81431311049607b8989143e0b64053812500ae0934450818702c9049650f8125114203dc4c480e702872e0454a41258066029c56d8a1f0d2205a45378479021a2b64236885b005210ac03380e7034e2a547be81470e5a2c440f28d93046a2f1a086c04f0219029e22b8ad906aa16bc0c881ab014e02940b88c09143e063c0a181250059063e45085af02e200cc0a780f7131211d45f94171835602940c880f700ae12fc6048e2302e236141518d3082cb373c54a405782ca2fbc02b8a4901ee262428a881d0fe6387c50f8147031e04446968337046a1a1434488eb08de2eaa0b2c057149203dc4c48515103a07d450f8111066e2fcc66580630305015e28a81d702ca076c561805703c7332c0c141db8bb21a6c05c41d78a5e07d20b2c0570a2a063c50f8167000e10540a281db02ca067c3b440bd831e287a02bc0bd01ee015a05ec51503f1015e4c48a6f097e015c5c78a1e80af076c05e8ac303ae2b6c28a82bf062a0db41e383371a4a015c0a380670e96142a0ebc69b0421063653784f315b2216c648818d085502f660483550a5e07d405e852f04aa23c42b48e1303ae25ca0c7c18f06320d5401681cf8d220c541b88109069a0d2c42a86ba831f245c52489eb01ee2624043c6ef1a3d00b6524802d03c609542f181cf031e021c50f418f86922e842dd4087949200b412a85e3039e1d0c07b89890d222b6448b8319010e0b443578f4e805b09442cd8ac30d222b6453782590562063c1428a950066216c25581db005a31c44a38c36856300dc2f1412381f2048c6978988830f2b6c537818705620fd41ec42b181ee26243a383970f1a1c5a0c3cadb14de11e4019814f030e309c1314187872e061c034826381ce245a0c3cbb9030d060e48b80f7131214bc0c188a10a42094450f82d905e6098c52486ef13d5098e0ed84c70259060e07b8989152a14bc0bc810103061fe46048691143e134401981b315b2166c3964183952a03dc4c48101122e2b6c0c1814704c6302450f84d10527344c01942639e762922128c163000d08462ed828482c701d448b8c0902c6115c56d416381ee29244c4816313d631cc6dd833701f239d419981bf046a2e5c0c94163949203dc1498989028e058c537847903de287c1288235049e0cac1968917042239d479b8b8b024e06fc2f28067022621da128c075122e31cc79b833716f617941978673065107be23c85af1a3e34b46978d2500720a245bd86730de608d41318f37085617942714163855a051c52480f71312058c50f8d1f00c611841e7416382c60ac448b8e7518e606fc19b8375024e08dc12884c103de12ea158c0f713120abe49889ea855b292414988a11e76245c45080f71312039c152ca9502023c42149c0f713122b0c7168d890d1e2a5419b8c73122e09844508dcf17020b541ca8a1e850329242d78281158636247af83370d3d0a064f5852f0b5e292407b898905ae0a046fa8a951b9e228449880070fad0a0652480f713120bd407c82930502039c25b89170fda3cec450429394de03dc4c482f501f211e429785af0c22373c4508437006611b442d8f7d172600a45928147072e0f8c033829307d6064c30687e3147d018e0318d2e83bf1d0c019402d805a077a08bc02d022d09860168260854700b42d1424d805a0932150c02d0e650a6e016830081c700b40714299805a275a142c02d1c8d0a0e0168dbc84fb00b41dc4277805a0ea212ac02d1fe5091e0168e8a848b00b41734229805a367a108c02d0fc107e6016880483df00b412a4171805a05c20e9c02d058d0726016827c837b00b4807419d805a36720bec02d0a0505a60168fd081d300b40744115805a3bd206ec02d193903360168cda817300b433e40b3805a193a04ac8a10ff2334c50f406f879e27dc76589ea80b3144c0194057832e0c8c13b40478d7e05a2020c333028e0fea01ec095090211cc1234031807a37d406f4001822a0002016c64509ce00b405986770ce200c431584a31b362bea018c02d01662d72017c0df164d00b60e48031005a02cc0178b4f166a010412f8c7f16890106059802d006200bc5b68677121202e2017c0b3005a015c574803100de00bc63f86530ca2195c02080db054a00a40238c010199011e15286570ca6194406d80470166358410686b515b6186459f82a50ca2194c32b80db041a2b6c0148679019a0c541438059158631cc23b83411d8101060598b531672097c5a4402f816600b402b8ae9006219dc020835518fe09d405c8b5316722d24017827f096a368c3884041806231fc05980310cee09d405c80571672)))) (q (q (q (ReplayFast.packedGroup 6 0x2fc01582270d1a18ac63f81fd00d60c4c05c87590bca00b41f3800b00520a6c62083038d1a18ac2f2800b01ee388c01482b90f9d0a6e01680f7025a092c0b181fb9dbe36942548ec5006502e63468fea80d700ac008868d00d607ec29180b883f7388c05f822703fa07ec14d406b9c4602fc11381fd03f61142015ce2318fe01ac73e868d092a0c4401583f08603388c2eb8f1f189d0bfe0968dbb02c508a62f0822885f7091c106824a85df0d6411c42e7818a04ec663803682db36ec0d7407f82da17845d5807e80af3ed401440138026015a169c01309d900b6009802c80df004c03740ed802603b204ec01301390b4600985bc81cb004c072417b802605ea148c0130521090e00982428243004c090406180260182165c0130c790b2600983ce858f004c22e42bd802610f215dc01308b1062e009818a83cf004c0f3411980260462014c01300510ae60098e6e856f004c1e942b18026208a157c01307c10ab600987aa8553004c43c42a580261cc2151c01309b90476009811c852b004c336408f8026023a142c013203d0a0e00987968503004c3b6427780262062131c01313f1096e0098a4284b3004c52842518026297a126c013137d092e00988f2848f004c4ae4239802628a2112c01314ed08460098a6883eb004c3ee41ef802621ea0f2c0131131078e00988ac83c3004c41f41db802625420ebc01312850756009893483a7004c4b541bb802626c20d7c013139906b60098900834f004c48f4195802624420c8c01311c9063e0098ace831b004c4f14187802627f20c1c01311b505f60098a2682e3004c4cf4169802628220b2c0130f81058e00988d682b3004c4fb4153802621d209ac01310dd04b600988c08247004c42940538026219201bc013110d007e0098aa0801b004c3fe400b8026007c52781230026002c01b801f149e03dc02888ab06320b64006805302a600cc0a784c70641028e1518418806f004c07b8051005a028c10680371239028e009801f149e028c091cc091449028e07b8d1f00a100de00580e704b5007e00980f700a2002c45589f5003e203c54f401f802627d47168acd01ce004c07b8051123a00c4009801f123900c600982d712da00b200fc013001622ac0e180f700a2048c79d840f18c22b8a006c01301ee014400588ab17022a7a005c01f0d1a003400580a30062175c03580bf13260c0c05b81bb026a1ab2018c013003e003452780f700a2002c51282d9005a25b4245891c803f004c0068a4f01ee014400580a300610036009800d159a007c53a8691006e2b8c23c809f82ee0a9c7a1884a803f004c348800b144a03dc02880f102d2007a03dc3670495007e48e8fcf00590036009851b01ee01440058a25051e293c6e9811080172074006868f0a36007c123856b0015007e009801f149e003440e891d00f60cdc04f88fd0015027e00981d518e901ee6c4800c803f0a3c006c013001a3024527400d8026007c07b8051103a00cc566800d000e002c37e8a9f0956177c0e98a7515c620bc5bd89f51b760d6c2c980fd020607040e282a7055209ec7da806700522c9469085591b59007e003880d19aa0f32006c013103a2b3400380f700a21a343488ae30016293c07089f514ea0b5c23c82f501f200340df835b066e391400f83b0801b19d400683c100ce01ec21787670a51002e009802d025a056400380e700262b8c0198acd02c6074c53a8479000e2a7c255839f0d4e32f4773806701f200a400589f502aa2eac5bd809f0609058e0098033000e03dc0288691149e27d416b893105ea03e425284a701ce2a7c2558edf02aa00a20acc0130066001c07b805113ea039c54f84ab1dbe0f7c0148efb0c162dba096c01301ee014457189f5005a1a3c28d8255048a29d42f18dbb01f204b41f280d3005208547738edf0b222a7a096c51b0d1e1a141a8834f03c1037e0a38199032a019c0df8b2509ea3e62018c013144a2b8c639835b123a06fc2bc867b0259004e009803080bb33040194015897200ca009c01501ee121406f805d0026147c32f8bcf1f8203e41128a1b01b5004e06f8013021712dc14f80cd0215050e37a8158808f011c03641259802347c461407d8d9e01f2026c0b30bee0134764804d049e05f2068cd85006503062828032817b0aa47ca40a782561c1a00ac1af0029025616f883a80af062c08e8e6f02021154207402d80ae332c01680a70ff2228402b809514de2b0c52480f7131202f4073837f122e216c0918bbb111502f601680a711422b0c52480bd06c22b6a05ec02d0559015e07b8989152a219c0928adb005a015c50f816305022b6202bc02d014e02545378125152a03dc4c48a4900ae00cc56d8ac3095602f423c8d2f01f203440c681ef028e06540cc81bf00ce3054060842e81a319ec33a8b7b0af102f6053809501a2228412880bc824b049445080570d1a025422b8ad910b6388c34085e50a59049654a80d101ee2624080802d1492029c56181c302f202541188d2f028e287c13b852308ae106c6c240d181ee262404a8a6f014e2b0c0168a4901a2245a053c491114238b407b82a513110256214802d1586025402b87f9014e015c450802d1492049456d8f050556098a092c02d14920ed450f8d5b13d5029e54a802d00ae1fe4450851301ee26240d687f2812b00b407b89891492) (ReplayFast.packedGroup 6 0x1362051c38f02cd0146028800f03e205d412380291ed20af411a8da503be03ac23c80c30c3e168406d408b82ea003c0f8803f0d2206d40688015022a0a8402880c10116212c060860b01450346123800f03e2077c07584790d220d5401f81d702460a0c0e9884b0d0a17940ea83370186187c16f8ddf063e09fc0a38149039201440e5860b01a200b43538ea519d20fe438640d18bbe1d6c06841cb801e07c404680da83931a4439a800f03e2212c2f280c31aba036a0dac69102ea091c01f81d70246053c0da81c90a2e074c7be80510e0a075401f81d7009e1a4410d81cb06e507ae6ae802c839300fc0eb814f0d220a8402880e7048e3df40e941b5807e075c091814f0d2205d412380e7030a074c150863082eb00fc0eb812302ea1a440fc8059029e1a140e581d482eb05d40d882928367025401941b183b600fc0eb81230357053c0c44175807e075c0a381750312076a0bac69103f201640da8174831311840ea418589e6148a0bac4f302e900ce283803282e7142401941678a1a00ca0b0c4110065052e2098032827b0584019413982ce00ca099c4c5006504c628a8032822b144401940af8a1e00ca04ac4bf0065023618b824280ff003c5d24079801e0da2023c0af034100fe01f80470a26072421c83450fe61a54206807e808f00fc023800f03e201e4046838d00860eb41dd8487092e273c4ac82fd0bf501e601f822901d600cc07381d30956003c0f8804700160c6412e8283024630240ed81c300f213ec27c853b0296100c239847f03aa02540aa8028812b3da46fd835f05c2351203cc03f045203ac019800f03e2011c07381d300f2302409181db0386002c298808d012a13d40c28067022a0f8c01486e1087e036a08ac4eb09ca04c409989d50c9a130419a866104920eec3fd40958e12381c0a3802918620f8c272802d0c9a3b62046c00b07ea32bc70384e51df600a4326811516dd01e601980e703a612ac01f822901d6011c0468123012a11cc60481db0a72133c1cb8bd508e608a42f081f71b1a019c03c8675163a1a1427a835103da30f204ac123007e08a40758ecd1812076a046c03301ce074c01f822901d6011c04686d50719023601980810a421784210825d195e023429e81bf09d6308c09c8188811b11cc36a844e807f011c007803f005a0234075809501ce091c005803303e211e40178b92812b2df404a40cd83863e6204ac00f03e2091c023800b007e00b401480db01990236123804700161d0c01983ff007e0216046802c807f015c2ef8247001e07c4023800b0bce039c0e9813d01d611e46d280331c0e3da41fa823503d6021413c803f00ce025209ec00f03e2011c00581258bce1d0c6d28032808f123402385e50e7a175402580f3848e00a400781f1005a036c77380c3005e1c6407540478e7a00a42ca8b7f005a1924246800f03e23b9c3408397005e19d426c4035808e00d407981b3006503ce014803501e60acc01640f39bea074c25581d70f2a0752023c03504ba167201ac1d7001603cc2f280350d221a0c0ea83371af500d607981f1001617ac2f4825d0572075c07584210506076c155826704d200d46398f3b1cea0cf40e28046823f32040ea40f384ba0ae40058a7f005a1f3c077cc310051035e23c82468107078479b85e7005207841558053186600b41ac808316f503362f3829681970b2c16980ea8173034c0e380ea80830bc414281c3198e0d7c19b82a7008208d4127800b1ed200a47da8e43005902563538e450059022e1fa8e07005102266dd824c80b7303c0194027848e07a4125401198660632007c00f00221a3404a85f480231a340088e230c9a016c065822c8023115c0138e230022001c07b808b017219ec65882570112106c1d540b9812a1a3406586328117025434680cb1809009e62580270032004404a8457000e1a3406586330cf6176404580b901ae08cc09e83f3179e0f2a065c2cf01731a34340868506a21d6204accd5101a0ad2044c173191203cc2b880b2801f19ac007405b819a0ba2007c00f08ae002a007c05b001e0b34116405b811202e404a802d01960b6402d896d02c5016e05c80cb01ee0224711802900221a3430880ef058e06440ca865d05b20bfc68f8fdb1ab607140e083091902016c36c871081df0b642aa8848819703dc044806a812b02e40448e23005215542d780f70d1a032c0ea812d05720252065cc611c4600a42aa868d01ee0b64077865d024a032c08f41259c4600a42aa868d021d03be0878162819706b417f84c90c8102e604480f71c4600a40eb817103060b5c092802d18c2047c1bb816881130b0c007822c80570b6416b8170801f03dc01585cf0bb6002c05c81d503ae04b403582df001e0cdc6a9400f859a176c07b812d1c4631fc346808906e603bc00780cb035502e60158301005a02e409282d9060225b40164125986605c205fc03102e102e62ed818305b206c4711802902c6197410b402b81ee0c040168e2318fe02fc11381fd07ce002c189802b054e0b3403580b903220b1c1ac40b9841a30cc621817080d707540eb812d1ce2076a015ce2318fe02fc035831300560c0411381fd07ce002c013801900521a3431586330eae179460180b90eb20a6c181802d024a0b2410681fb049504960928bd31f9e061c154839f07b205a214dc3011c46)) (q (ReplayFast.packedGroup 6 0x17e33d80030cea017c01681a117f61a5c2bf405f8ae6146c07b86750d021794007867b0006148402f80f903421f8c0aa81f701e5017e0d08bfb039a04fa022c2a51c15005e6fd80ac8013000c07b801d0922001c2e78045003200240168017053e05ec02f8fd50051017e03b875505f63b2a022c491003a001c022856700be1fd413e405f803a124400380450c060262022c00f0006017c175804480bf00742488007000601f4022856f08a1011600e805f01ee00a42488009002e00b433d807d097a01bc03f80451d9601cc17d4045808a07c203ec0f7003a00b40148551001201f415882a30af901f602f802909220024016801701a607a40ed8247055602e203bc1f105463102039c2ab01a6071a038c0d703e1017e248801d0136001a02ac0a503a2057c7084049848e0bec179403b873e32f46d9842c802f124400b40259dbe00a200dc01d0ba6243200bc01d0006012412580070ba200b4007808f01ee04b433d8673002e06b41cf873b018e03e43828f6d0335005e00e800301ee19ec78d82fe801309143398002800b3aac01640038122007402f805d00060954003801707ea006c326864b05d617142e581bd0bca08d41968c09004a01c40048521140a0014367844c804b006c17680b68037302400e8255000e006c11a801707ea017c02e800300aa0cc419b803b0bca19fc06e8024807700a400780f7173e1714016854f00fe01bc05480971d960b2476f803b025901be0c88259194a076a02ac255003a001c00d8253102230a4344868510aa19d402a807700e6045a02ac01d00be0954001805d003608d4003825318521a242f280259d5601c200dc01707ea007402f805d000600a412a80f7000e003c18e85cb0b9217041978335005a153c2f2867f066e051c03f824501e6006c27d4017802e007402f805d0006095407b80070b5e003c27c8c0909fe051c0a28333066a0cdc10c864b00aa171c2f286070cfe037438080251d5603ca012c0291dfe00b42a8807f00373b7c04b81ba802f007402f805d04aa001c60484ff028e005c03780250ada171405b80098bca006c012801d04aa001c1298fa1046a017c02e80030052003c01680710012215440882d51be619741648ecb02b101be02f801d00ba095427f8147002e3e84003806f0c960c9c4ac85c50d0a181c33a807c80df03dc02f801d00ba095427c84ff028e005c60480030052001c0078331066e01bc06e867f173e1714016854f00fe025c0dd8d2103b5025e016802901523b2c04b82c91a4204b2054c15903e20ac4600409781a60d7429a8c8280ff063c0ca8ca501d501be12a805f003a0174604800704a63e8411a800300de19d434085e50b7e15fc038c029001e03dc01680f31dbe058c164815918fa06ea037c05d09fe051c63f806f00e201f64c9819e80e308743b4406f815201fc11640178006007412a800704a63e8400786a10b861a243408351064e19d414c8017081602d403b8993032d005e380814900de005c36783ec802f328c0748f7e8007095400e80071fc6152c0018ba9064e0a62001c01d00be024402e8255000e152c1fa8fe3012e148400182530c06159c00b89590726049c059810503b2323202ec4ab00b9005e00b800309fe051c5d4819f00e201f204bc5450e01017e12a805e81031b7c016405f803a042c003403b8052197400780f703e20aac141802d01b637cc7738ecb09f20d7c3bb82e305c20dec01d845f038a07042f7805e80bb05ec0d6401d803a0174040832b0f41020602e852101022f040cc8137020e044c7d780e30cc1024609c8075826206ca02ec491003a0d2419b807501ee00fc007809101ce090c09c81310066017409980970cc1090e01681ab049a08e4177835b054e36ec0df80f9060906ae1ff81ab04b2096c09d8233873e1d1a0d5c3ff19d2010c0c782a506b2185470e404387fe33a402181750546007c1ad85331cb5010e2f387471d6e00a200ecc090d12024401680750aa6378400e88eb0d0900767c8800f054e0ccc09c815f012200b403a8bab05821a245f0846f003a00a402181ab0a6e089203ac075001502466048090815b39940144091812202b461280f7001600fc2ef823304ea3ed463b423381c20a9c7da80290356093416b8dfb0956039c128417598ba007a056c131027202b402e80330c920e440ba41ab9b4a17942f38f3504b105d62ef86610d9e160a056c139026205ca037c0b101520f0a01ec0ad005a062407b872503561c9407b802900de04b40c4802d04520a3c0918215007a05d2037c725031236ec0374229849639ac1234227834e39ac0f8421b87fe002a10bcecb005107f6147804683f7014c1ea817080d301a40c141f981ee031c1cb8f2f005a0e7c17d41f780560bd2034c069030d07b66dd8052836b07c40d8cdbb02b106ae1688e6b01b5062607c87d482eb074c652801e82c30a9c16182bf0575052e00a811509b50526233870080a3011c096800f03e231cc6e9805081a31a3c2f28bcb0d0d028e04a80c0811701640b0817280a3011c096812301d6070c0078e7503e1011e01f808b00a206c404a80a3028e00cc0b3867502961a140238def0c49028e04581db007e06240eb40518246022c0ed8051014600fc0d581d6814700fc00781f102ea091c0ef80eb1f6a00b404a80a307ea1d1c1cb802f022a) (ReplayFast.packedGroup 6 0x3600680090031013607b808e80470a34215400181ee15842e8874d00010066006800f01ee05f40c381d7030600640118471009a04d402d80be809b0134348818700320c541b88367069a01dc340405b9d56086c79c404d801a061c007802302fa060c238847904c631cc2318f368047061c006818301ee003c0be868f004604d40268517185600b404e8ecb043e00a4155809304c5013600c800d00ba008c07b81d7012205a409a800f02fa01a40eb818302ca061c6e7816b0ec62e6416e82db07420e6404e81f902563aac01486e50016326c6778e06804700340c1800f02fa008417b826280431a3c18a807a8033061c006818301ee075c00781df02fa11c423c802b05e60274755800b003200a47328f2f0ce60e5c21782651d5e187a00cc5e71ed2097c30f400d804200340c3804d001e002c042847102fa11e400c80291ed2179c37082350c3e034c153802d1c8a18141394019801e002c131808508e205f423c8fb5005a016c5bd867300320e7c06f4019885e019c13d815d054e006401182230456187a02dc00b1f6a00b423c808900b610bc0338ccf0c69016e1cb839f00b605a2044ceb717250216007817d03be0ffc70380291f6a0212026c7250042002c006804d030d020e033819a809b003c0be847108f230ec01486e101a60234016400d9812003201fc00f0361003603f800d007e02ac04a84e4809700a4797802c807f00740ef80c701ee00fc14280950182059c33d86750b261a14153832b04e900fe00e80f7007e05b40258153012a03040b386750d0a19ec0a3832b0ed62e62025cdbb00a61f2c04a8082801b03dc01f801d0016003402683ff0095013600e80f7007e0614026802d04e2012c04485e50cfe16cc64a863b046a3d32044c01d018e0224344833705ce02e42d9854f1f95031e07b80ca817302e41cb858e8173177c00e80f7007e003c70680b90bce00a2044c00f01ee05d40bf80cb0276033401b404d801e15cc67485e5142a090a006c01d01ee00fc005800d0bbe00b4414804b816e0222006c00b033a00341ff8d750bca33a46d280c6801b003c112800d0499008612e800f01ee1754026803f181201fc010852f00de0672010c5d500061cf4025802d01a2034c01040d18baa000c07b803f1812003c0f1825901fe007a026c07f030e03dc0eb80d102d212ac07184710d1e0984048804d197a00b2071c169001e061c0be85d503d603761cf87550e8e155c01440d19aba034206bc171026a203c0b440d1805a03440c380dd01ae00a410a80df80fe05a206ec5d5005a03440c381df08e2003c0be854b07ea01fc119816881af003c0be8fd501a5034601681df0baa000c39e802101a60584718402181ee00fc7188021054e05840688dbb049a071c0c640d185a6071c05b40c780ae00b205cc159023236ea05ac2851b7606ea041c14702cd002604180091219020e007808302b201fc05982ad1b75020e60480b90106058c029818d1e7606ea041c0b300fe02d4059808305ae25b40d2802c810702cc60480b905ae031c0f2815303de11e44b68083015e00b2063c07f1b9e05ea05cc61100fe362419b8287001a058c63981ba801b146400640b784a204040f740b5855e36ea059c0f71812023a057ceab001501fe00780e718be01fc2408c2b016501fe25b8e91185612dc07b80af09b219d462f80e7005a00a405a80f91bea01fc05b80d304523abc06140b7844e00b2057c39718be00a401685510afa039c1cb8c5f005a03dc05740b598be039c5f48be5016700b41cb80f71f8200a42a8857d015f3b9c15840a985e202a2039c6910dd501ae01a82470ae607c40968283055601ac01480db00e608547738ecb0eee188413780eb03a60e5c1cd83a30846081c2f6847d03be30640a887da80d70c641aa83db00d6002a01ac573025a0c6401a80af03b6080401e40af825a0c6401a868f03e203447f7877700161cd415b4055825a0c6401a868f091101461aa805100be02bc0ea403b83aa175412a80eb03a6003c00481d703e20d5402f80af08c212ac06f80f90226041c65e82371f9600b2003c00b07fe074c255835500be108464881471c0e00a400381d719020ae47da803b0059001e00e8003000e01546c486c5069e34e2057c1b3028e04e423081d6801300242e88002814b01cc0164017828e06ca006c0f700be023c057800d002e00b2006c2d700be00340528dcf03dd0296006839f015e14bc600820d00de002c1ff88131726184c674400d85ae02bc29780f700be19ec01b813b001a09440c08c0105ea01bc0c5820f01f6002c7f0855307fe365c08d823507361e2a00bc0970cf63aac005801704a20ffc70380ac802f0b5c2558016812f03dc02f811901ee06d2037c06f1d5600b402f8097055a007c15180c6812f017c04b81ef04a2092c5c080ff030d026602f80c505a60a94063409780be026c04b8099042d026e0f0878f03590266104820f00be16bc33a80970052034c773821504de0e6c1528037001a02bc5ba812b0e0e0904506816906ca1a1204bc6750e6901be11c805f02a603dc755802d0cf6025c0c8820d00de09ac20b8028812f08e402f81531d5600b4073878f0275024609a810102d101362b082f505aa01340dc815b02d1023e02881da80e301c4075407d9fc2093203bc5e517c221540148da50015))) (q (q (ReplayFast.packedGroup 6 0x6ca003c429000300440038691036e003c03f8001003e03dc0f8800d002b2e040f140018022001c348800d000200540278221058a0dcc19b8de9046a371a00ac00d002a00b400386910632002c00c82bf0cf614dc01483e305ca04a200cc0010032001c348800d063204243f281b7109602c4237807701ea05ca00cc00d000e1a4418c82bf0a9a04243f281b71686212c23781ef03fe0cdc1ea867b014500560038019011a001a000c00101ee00340238247000e1a4442581c90d0a17940ea800b066e030c16f832103960c7c0a38073046a127a008c0f70002001c348800f002207c4123812d002a002c42587350bca030c75580da802b003400386911891004600680070d2200540058c49002a00040088179001a01fc00381ad055e134404a8078802b003403f801105b200546e781ac802b003403f817b0202393c10680048023001c348800d0632008400881ef002a092a010c00d0632001c348800f03c6069c00ac1cf0d0a1abc0054011800e00440f08015003315340054015801a06a40034011800e000423c8691013d001e03f8011000214bc07b800d0632003c00382d9003208e40108015004600b40248ee7005201f41f1815505ca19cc0a0842501aa033c1394023801a0c641268c810242177c7f04015872e0084005800d000e006416c82f5016e0044011802d1c8a0052011c01904a200042978007001a0b6417a80210016347c07e8103047207d4007857304120e7409586e5049a11846ad83390486055a010c019000e003416c80f704723aac01680490baa01f200cc027001a0c64000852f000e347c00c801108f2003c0bd81ad0042002c5c983ff072e2c94033847b005a06ac2bb833705390086013817b035a008c00685d50041009e011800d0002001c16c82f50032004423c802700163aac016896d01ba19cc33d85d516f6044415740238002006400884790276008c005802797260ffc1cb839f1c0e012a011c13b001a00040038d1f00223aac01680dd041a17540c84019801a001c16c800100220064011805f05ea03e40d981471a4a0cdc04a84e501821a241ef83f5015618240418b248047001c00680f7050a34ba00cc00d0002006401180370fde06ba011c019001a001c16c80010022008c0138de9046a00bc0e181c503820a0417a8d1f017a0d64639810301fa055c0f982a7055e1b943748d0304e604ac38580a100ce09042008b24805f0d6c013c023028e2dec33a81b28047003400380010032004423c8d2508c2008c118805280470cdc032801080330034003800100be0c64008809503663a4427280c1028e04f405583f51a5a11840d08019164a08d40b186730ed5001e07b81db00a203dc011802f005a0e5c02681db048e00440ea81b9000d008e00680010a5e03dc02681db001e01c412380231726002c01d8026804703dc02881da80433f840d740158522092a008c0f7001a0c6400781f10022008404b80150365008600880f7001e07c400682d9007a0bd200ac147052a3492008c00101ee003c0f8800d05b20c6412c82f3044a01fc0088015005a08240ac829519023f6c6ad8043040500560078011034e00342ef8fe102b1004600680f7001e07c416c82f30dde0562000c00f0002063c03f8011012e0a1a008c00f0002063c6c4833703be03dc0f8800d051e0f540f14001802a000434881b7002a000407b805b001a1c940088d2e80030054000800b0042077c011802d105208e4019805f001a03dc12380330af60932019c0f7048e00cc00640238d1e003407b856b0046091c019cd2f00fe02da011c00b024a015a010c0f7001a005412e8001001603ac10882771a5e347c01c8021004603dc075800d1a3e34bc12d82110002002c2a98577006600f4169809902220ce40c6403d81f2052a019c3ff0f522e4a011c0f701d6003468f8d2f00720054000800b0046387403f82a4804709dc108825d004300b42ef8e6500523da4703823d07fa165c10980d902850056000800b001a03dc00a802101d6084412d819500c20aac11d802d0b9a0a440f24021801a002c0108033049634bc03f80f903be0ffc02e82af192207740a3819300ce008a019c02103be1a3c005800d047634b474b83370ef232542db81f50472100c19d8b8b1cea082c37b402181ee076c00683190572047a00ac03d00020084005800d032a03dc07582d91a5e363c0a3807505a6005408a8032807b000401081950422002c006823b029a3252010c00d01ee002c0ef8069047600f412380210fbe048a010c00d0632008201ec03d001901a60c4800d01ee34bc096406181d63f3c0ca4045801e03dc03581da802301fc16940018002004403080690052357401680d300fe0112034c00d04b617543018fe5046a32040c640618d1e000413080f7008e1a3c000801104ba003c03f806f0541016e0fe80ea80230434000c0110002130c0ca800d063201fc0bd8b81039e079201ec1891a5d000607b800f01d60004317803c8003062407b846500c201fc000401180220034013c0f7001e076c03580048023009c0ca8eab002200b2013c05b00be3aac00680f7005a18bc01480d3194a009c7738d2f0eaa0e5c07c84e10359016e00680f700b63aac016862f005234bc68f80f905f6083404d8ee7072e032202dc19504b60794697818101020b4a00cceab0149) (ReplayFast.packedGroup 5 0x6400380050002174c2108011003607841558c731cea00341068b8d0059003668f8c010019006e0008005091a00640018001000e00142e982f1026a03942bc833903cd00660028007002204040b58d2f072e373c0dc802d0302006407f802a803300240c14011800a0044000848d001100460038003006e00140b480010ba6006415382ab035a000c0088f75141900661ac8f05066e3624062400781ee000c04740058006003c07b8001000e011c00280b303ad001e000800b000e154c01685dd0aaa02b2003c0030016006c00c803702da001c06282e703863cec19b835f035a0a9c71980410b6a05a411a831b07f500660058019095218fc25584ad095e0bd4000805900060404081828105e6004418c8009018209741fa85b90b660a2c01240198006002c00d801901f2040408180fd003a079c14080011802008419b833f0046016404a80c115a21a22011c00904ba0c64011814709fe101434485e50b6a00960f980a7047d008e3be833280430d641ad82a70f69007600181010036000409a80530672021c0f085e10af1006600181ed01ee000c00d84d3072e36ec003801d003200448058170803b002c00080090bc239146ec802d0a6e00a200dc0f70006076c0a9813b102a03dc00181db02a604ec00d863f1b9d006e07b800303b60a1409d84d3072e37640148d210375005e02c8172801b068c17c826704da040c14480bb00da0d1c38a86bc800b03dc02280550059000e001801d0011000e0068003001e0004002825902b2005c01682050151005e0ac82590002038404381a6800b00040068003002e04ec0d78205035a320461980050239005e0018001001a005c00d80630321006e0018017037600c400b800d000602bc0008027032205bc014801b186200b200dc20d09063fba00bc003001a000402f80170042006c2bd81630476008c63e401b80021784070802d0a6e006a011c25d02de03bc16440218956000c000805f0016174c0108023046a34b40a38025004e2e34164402780c60002012ce4f18fa03e461681628047000468f87a11d560b22010c0010016174c19c8c01190236ec05e8c73007208d43798fe30049005e001800d0002005c07683391bbe30046408dbb06b20d6c0ab86e7185d005e0068017003700a43498000802f000402f816f002e178407085370059005e0b182c7002e377a006c00304c605c400082f1001a060c60081a50139003649880008007008400180f703ad000e010800300360032010c0f703b6075419c8ddf028e320411a802100022f0470181bf0f0900860ed81d5001e07c419c8c7302590066169822e8023000402c8095071e)) (q (ReplayFast.packedGroup 3 0x34016800f0022053c0f08d530566002a008cd25028e01640b9812f1011003e21f8000801b000c3488685066e37a411a800d057e362c000400d800e000c3488685066e37a411a8d25028e000418c800d00161cac045802900ba3b7c0fd400d800e000c3488685066e34940a38de910961794000831905e216bc2a9810f19d2004c08e81e107ea134400b4007800a000c000869101e200b40848177109601cc15385e501a61872002c00f00063024314817d003e00540be8001000a018c3144005800a00b40be80f703e20ac468f4005834a0002001c00f000a18a4001800f000a0ab401f4005800e0bc400180b50006) (ReplayFast.packedGroup 2 0x1868b0001000e661800180fe000c00380050c2203dc000800b0012075a005c055006a00b2003c007001600340c1800397b2000a006cc090005001e12e80090016001c06b400b85b2002c17a800700060624169400b80061a44000800705b2212c34283371a4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28931 : (runProg 6 (evenMask 217) (s28931,get4 s28931 0) p28931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h76 h82 h84 h91 h94 h100 h107 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u107 (R u100 (R u76 Z2277 76) 100) 107)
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
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s28931 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4622,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z5545,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1883,Z7112,Z1883,Z1883⟩,(R u127 Z2860 127)⟩,⟨⟨Z293,Z5016,Z293,Z293⟩,⟨(R u7 Z1135 7),Z5765,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2052 u36 36),(R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127)⟩,⟨⟨Z459,Z5275,Z459,Z459⟩,⟨(R (R Z1340 u82 82) u94 94),Z6058,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,Z2330,Z3506⟩,⟨⟨Z663,Z5401,Z663,Z663⟩,⟨(R u1 Z1677 1),(R Z6758 u68 68),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R (R Z2610 u82 82) u116 116),(R Z4255 u91 91)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4683,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,Z5578,Z943,Z943⟩,⟨Z1924,Z7326,Z1924,Z1924⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z317 7),Z5045,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z5786,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u100 Z2074 100),Z3318⟩,⟨⟨Z484,(R Z5313 u91 91),Z484,Z484⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6270,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u126 Z2394 126),Z3641⟩,⟨⟨(R u7 Z710 7),(R Z5432 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1730,(R (R (R Z6879 u68 68) u108 108) u116 116),Z1730,Z1730⟩,(R (R Z2664 u116 116) u123 123),(R Z4325 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4937 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,Z5635,Z1046,Z1046⟩,⟨Z1968,(R Z7495 u82 82),Z1968,Z1968⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u7 Z340 7),Z5206,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1220 84),Z5840,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u121 (R u107 Z2123 107) 121),Z3375⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u108 108),Z5337,(R (R u76 (R Z596 u68 68) 76) u108 108),(R (R u76 (R Z596 u68 68) 76) u108 108)⟩,⟨Z1559,Z6462,Z1559,Z1559⟩,Z2500,Z3757⟩,⟨⟨Z768,(R Z5465 u91 91),Z768,Z768⟩,⟨(R u100 Z1754 100),(R Z6899 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2761,Z4413⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4962 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z5726,Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z7622,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3079⟩,⟨⟨(R u1 Z398 1),Z5241,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1250 57),Z5866,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R Z2188 u108 108),Z3441⟩,⟨⟨Z629,Z5375,Z629,Z629⟩,⟨Z1637,(R Z6614 u108 108),Z1637,Z1637⟩,(R u121 Z2538 121),Z4094⟩,⟨⟨Z799,(R Z5491 u91 91),Z799,Z799⟩,⟨(R u100 Z1797 100),(R Z6988 u108 108),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u126 Z2818 126),Z4557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4642,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z873,Z5549,Z873,Z873⟩,⟨Z1899,(R Z7160 u111 111),Z1899,Z1899⟩,(R u127 Z2866 127)⟩,⟨⟨(R Z297 u69 69),Z5029,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1143 7),Z5770,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2058,(R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127)⟩,⟨⟨(R u76 Z469 76),Z5292,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z6090 u111 111),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R (R Z2345 u111 111) u125 125),Z3522⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5406,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1695 65),(R (R Z6800 u68 68) u82 82),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2617,Z4286⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4699,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1001 84),Z5606,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7371,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R Z2925 u116 116)⟩,⟨⟨(R u71 Z322 71),Z5051,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1191,Z5820,Z1191,Z1191⟩,Z2083,Z3323⟩,⟨⟨Z493,(R Z5319 u91 91),Z493,Z493⟩,⟨Z1485,(R Z6338 u111 111),Z1485,Z1485⟩,(R Z2425 u63 63),Z3647⟩,⟨⟨(R u7 Z719 7),(R Z5437 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1736 u36 36),(R Z6887 u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2671,(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4945,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,Z5641,Z1051,Z1051⟩,⟨Z1973,(R Z7516 u82 82),Z1973,Z1973⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z344 7),(R Z5212 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,Z5845,Z1224,Z1224⟩,Z2140,Z3385⟩,⟨⟨Z602,Z5346,Z602,Z602⟩,⟨(R u127 Z1583 127),(R Z6486 u116 116),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R Z2504 u111 111),Z3821⟩,⟨⟨(R Z780 u12 12),(R Z5469 u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1758,Z6926,Z1758,Z1758⟩,(R Z2769 u125 125),Z4451⟩⟩,⟨⟨⟨Z267,Z4973,Z267,Z267⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5736,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2010 71),Z7654,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z421 65),Z5260,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R Z5978 u68 68),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R u107 Z2239 107) u108 108) u123 123),Z3447⟩,⟨⟨Z637,Z5379,Z637,Z637⟩,⟨Z1649,(R Z6662 u111 111),Z1649,Z1649⟩,(R u121 Z2547 121),Z4106⟩,⟨⟨(R u76 Z803 76),(R Z5496 u91 91),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u100 Z1845 100),Z7003,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2828,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4651,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z885 u20 20),Z5566,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1905,Z7196,Z1905,Z1905⟩,Z2878⟩,⟨⟨(R u7 Z305 7),Z5036,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),Z5775,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2064,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z476,Z5296,Z476,Z476⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6126,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u126 Z2380 126),Z3547⟩,⟨⟨Z696,Z5412,Z696,Z696⟩,⟨(R u65 Z1703 65),(R (R (R Z6844 u28 28) u68 68) u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2632,Z4295⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),Z5613,(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1951,Z7387,Z1951,Z1951⟩,(R Z2929 u116 116)⟩,⟨⟨(R u71 Z331 71),Z5194,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1203 u20 20),Z5825,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u57 Z2100 57),Z3351⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z5323 u91 91),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z6362 u28 28) u82 82),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2459,Z3691⟩,⟨⟨(R u7 Z725 7),(R Z5441 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1741 100),(R Z6891 u28 28),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2735,(R Z4359 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4949,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1064,Z5650,Z1064,Z1064⟩,⟨Z1977,(R Z7533 u82 82),Z1977,Z1977⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z368 71),(R Z5217 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1228,Z5853,Z1228,Z1228⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3412⟩,⟨⟨Z615,Z5350,Z615,Z615⟩,⟨(R u127 Z1595 127),(R Z6518 u108 108),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u57 Z2509 57),Z3854⟩,⟨⟨Z788,(R Z5482 u91 91),Z788,Z788⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z6949 u28 28) u82 82),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R u126 Z2803 126),Z4463⟩⟩,⟨⟨⟨Z284,Z4985,Z284,Z284⟩,⟨Z1118,Z5744,Z1118,Z1118⟩,⟨(R u71 Z2022 71),(R Z7674 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z428 65),Z5265,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R Z6006 u68 68),Z1288,Z1288⟩,(R (R (R Z2266 u12 12) u36 36) u43 43),Z3489⟩,⟨⟨(R Z646 u69 69),Z5392,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1655 u94 94),(R (R Z6694 u108 108) u116 116),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2556,(R Z4195 u91 91)⟩,⟨⟨(R u1 Z814 1),(R Z5501 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R u100 (R Z1869 u68 68) 100) u108 108) u116 116),Z7062,(R (R (R u100 (R Z1869 u68 68) 100) u108 108) u116 116),(R (R (R u100 (R Z1869 u68 68) 100) u108 108) u116 116)⟩,(R Z2847 u63 63),Z4567⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z5570,Z935,Z935⟩,⟨(R Z1920 u69 69),(R Z7251 u28 28),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2897⟩,⟨⟨(R u7 Z312 7),Z5040,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1165 71),Z5780,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2070,(R u126 Z3304 126)⟩,⟨⟨(R u76 Z480 76),Z5304,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1447,(R Z6162 u116 116),Z1447,Z1447⟩,(R u126 Z2388 126),Z3613⟩,⟨⟨(R Z703 u94 94),(R Z5424 u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1717,(R Z6869 u68 68),Z1717,Z1717⟩,Z2658,Z4306⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4926,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1030,Z5630,Z1030,Z1030⟩,⟨Z1959,(R Z7447 u28 28),Z1959,Z1959⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z335 7),Z5201,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1212,Z5833,Z1212,Z1212⟩,(R u121 Z2115 121),Z3357⟩,⟨⟨(R u76 Z575 76),Z5333,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1554,(R (R Z6394 u82 82) u116 116),Z1554,Z1554⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z3729⟩,⟨⟨(R u71 Z742 71),(R Z5459 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1750 100),Z6895,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4383⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4956 u91 91),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1073 u69 69),Z5712,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1987 7),(R Z7591 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z387,Z5227,Z387,Z387⟩,⟨(R u57 Z1242 57),Z5858,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2183 u108 108),Z3425⟩,⟨⟨Z623,Z5369,Z623,Z623⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z6562 u28 28) u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2522 57),Z3955⟩,⟨⟨(R u76 Z795 76),(R Z5486 u91 91),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1791 u43 43),Z6965,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u126 Z2812 126),Z4526⟩⟩,⟨⟨⟨Z289,Z5005,Z289,Z289⟩,⟨(R (R Z1127 u82 82) u94 94),Z5761,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2044,(R Z7735 u28 28),Z2044,Z2044⟩,(R u126 Z3205 126)⟩,⟨⟨Z440,Z5271,Z440,Z440⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6030,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3500⟩,⟨⟨Z652,Z5397,Z652,Z652⟩,⟨(R u1 Z1663 1),(R Z6713 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4215⟩,⟨⟨(R u65 Z849 65),Z5519,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1874,Z7076,Z1874,Z1874⟩,Z2852,Z4577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4625,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z859 u82 82),Z5546,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1885,(R Z7131 u28 28),Z1885,Z1885⟩,(R u127 Z2862 127)⟩,⟨⟨(R Z294 u69 69),Z5017,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1137 7),Z5766,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2053 u36 36),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z460,Z5285,Z460,Z460⟩,⟨Z1358,(R Z6062 u28 28),Z1358,Z1358⟩,Z2339,Z3517⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5403,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1680 u161 161),(R Z6773 u68 68),(R Z1680 u161 161),(R Z1680 u161 161)⟩,(R Z2611 u82 82),Z4259⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4685,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z947 84),Z5579,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1925,Z7337,Z1925,Z1925⟩,Z2907⟩,⟨⟨(R u71 Z319 71),Z5047,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z5817,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u100 Z2075 100),Z3319⟩,⟨⟨Z485,(R Z5314 u91 91),Z485,Z485⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6286 u116 116),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2396,Z3642⟩,⟨⟨(R u7 Z713 7),(R Z5433 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1731,Z6884,Z1731,Z1731⟩,(R Z2665 u123 123),(R Z4327 u91 91)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4938,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1047,Z5636,Z1047,Z1047⟩,⟨Z1969,(R Z7506 u82 82),Z1969,Z1969⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z341 7),(R Z5208 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1221 84),Z5841,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u121 (R u107 Z2125 107) 121),Z3378⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u108 108),Z5338,(R (R u76 (R Z597 u68 68) 76) u108 108),(R (R u76 (R Z597 u68 68) 76) u108 108)⟩,⟨Z1565,Z6470,Z1565,Z1565⟩,(R (R Z2501 u108 108) u111 111),Z3799⟩,⟨⟨Z774,(R Z5466 u91 91),Z774,Z774⟩,⟨Z1755,Z6900,Z1755,Z1755⟩,Z2764,Z4415⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4963 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z5730,Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R Z7639 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u1 Z405 1),Z5244,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1251 57),Z5869,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u107 Z2230 107),Z3443⟩,⟨⟨Z631,Z5376,Z631,Z631⟩,⟨Z1638,Z6626,Z1638,Z1638⟩,(R u121 Z2541 121),Z4098⟩,⟨⟨Z800,(R Z5492 u91 91),Z800,Z800⟩,⟨(R u107 (R u100 Z1799 100) 107),(R Z6990 u116 116),(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,Z2821,Z4558⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4643,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z881,Z5560,Z881,Z881⟩,⟨Z1900,(R Z7161 u116 116),Z1900,Z1900⟩,(R u127 Z2868 127)⟩,⟨⟨(R Z298 u69 69),Z5032,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1145 7),Z5771,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2059,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u76 Z470 76),Z5293,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z6094 u116 116),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,(R Z2346 u125 125),Z3524⟩,⟨⟨Z679,Z5408,Z679,Z679⟩,⟨(R u65 Z1698 65),(R Z6812 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2619,Z4287⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4701,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 (R (R Z1017 u68 68) u82 82) 84),Z5610,(R u84 (R (R Z1017 u68 68) u82 82) 84),(R u84 (R (R Z1017 u68 68) u82 82) 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7383,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R Z2926 u116 116)⟩,⟨⟨(R u71 Z328 71),Z5052,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1197,Z5821,Z1197,Z1197⟩,(R u57 Z2089 57),Z3325⟩,⟨⟨(R Z514 u12 12),(R Z5320 u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1487,(R Z6342 u116 116),Z1487,Z1487⟩,(R (R Z2426 u43 43) u63 63),Z3649⟩,⟨⟨(R u7 Z720 7),(R Z5438 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1738 u36 36),Z6888,(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2677,(R Z4342 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4946,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,Z5644,Z1054,Z1054⟩,⟨Z1974,(R (R Z7518 u82 82) u108 108),Z1974,Z1974⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z362 71),(R Z5214 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1225 84),Z5847,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2145,Z3386⟩,⟨⟨Z603,Z5347,Z603,Z603⟩,⟨(R u127 Z1588 127),Z6490,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R (R Z2505 u108 108) u111 111),Z3823⟩,⟨⟨(R Z783 u12 12),(R Z5470 u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1763,Z6927,Z1763,Z1763⟩,(R Z2770 u125 125),Z4454⟩⟩,⟨⟨⟨Z268,Z4975,Z268,Z268⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5738,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2013 71),Z7661,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3118 u108 108) u116 116) u123 123)⟩,⟨⟨(R u65 Z422 65),Z5261,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5986 u68 68),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R (R (R u107 Z2240 107) u108 108) u111 111) u123 123),Z3470⟩,⟨⟨Z638,Z5380,Z638,Z638⟩,⟨Z1652,(R Z6666 u116 116),Z1652,Z1652⟩,(R u121 Z2548 121),Z4107⟩,⟨⟨Z804,(R Z5497 u91 91),Z804,Z804⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R Z7032 u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,Z2829,Z4563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4655,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z887 u20 20),Z5567,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1911,(R Z7209 u82 82),Z1911,Z1911⟩,Z2884⟩,⟨⟨(R u7 Z306 7),Z5037,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),Z5776,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u100 Z2067 100),(R u126 Z3301 126)⟩,⟨⟨(R u76 Z477 76),Z5298,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 Z1435 84),Z6134,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u126 Z2382 126),Z3550⟩,⟨⟨(R Z699 u94 94),Z5413,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1704 65),(R Z6850 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2639 u179 179),Z4298⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4723,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 (R (R Z1022 u68 68) u82 82) 84) u116 116),Z5614,(R (R u84 (R (R Z1022 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1022 u68 68) u82 82) 84) u116 116)⟩,⟨Z1952,(R Z7405 u82 82),Z1952,Z1952⟩,(R Z2930 u116 116)⟩,⟨⟨(R u71 Z332 71),Z5197,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1205 u20 20),Z5826,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u57 Z2102 57),Z3352⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z5324 u91 91),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6370 u82 82),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2461,Z3696⟩,⟨⟨(R u71 Z733 71),(R Z5454 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,Z6892,Z1743,Z1743⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4361 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4950,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1067,Z5709,Z1067,Z1067⟩,⟨(R u7 Z1981 7),(R Z7540 u82 82),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z369 71),(R Z5218 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1232,Z5854,Z1232,Z1232⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3413⟩,⟨⟨Z618,Z5363,Z618,Z618⟩,⟨(R Z1600 u91 91),(R Z6526 u116 116),(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R u57 Z2512 57),Z3866⟩,⟨⟨(R u76 Z790 76),(R Z5483 u91 91),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1788 u36 36),(R Z6953 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u126 Z2806 126),Z4513⟩⟩,⟨⟨⟨Z286,Z4988,Z286,Z286⟩,⟨(R (R Z1123 u82 82) u94 94),Z5745,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2030,(R Z7675 u111 111),Z2030,Z2030⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z430 65),Z5266,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6010 u68 68),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2295,Z3491⟩,⟨⟨(R Z647 u69 69),Z5393,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1656 u94 94),(R Z6698 u108 108),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2560,Z4199⟩,⟨⟨(R u1 Z817 1),(R Z5503 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R u100 (R Z1870 u68 68) 100) u108 108) u116 116),Z7069,(R (R (R u100 (R Z1870 u68 68) 100) u108 108) u116 116),(R (R (R u100 (R Z1870 u68 68) 100) u108 108) u116 116)⟩,Z2848,Z4571⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4667,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),Z5572,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1921 u69 69),Z7259,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z314 7),Z5042,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z5781,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2071,(R u126 Z3305 126)⟩,⟨⟨(R u76 Z481 76),Z5305,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1461,Z6166,Z1461,Z1461⟩,(R u126 Z2390 126),Z3632⟩,⟨⟨(R Z704 u94 94),(R Z5425 u91 91),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1718,(R (R Z6870 u68 68) u108 108),Z1718,Z1718⟩,(R (R Z2660 u116 116) u123 123),Z4307⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4933,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,Z5632,Z1032,Z1032⟩,⟨Z1963,Z7455,Z1963,Z1963⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z336 7),Z5203,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1213 84),Z5835,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u121 Z2117 121),Z3359⟩,⟨⟨(R u76 Z578 76),Z5334,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1555,Z6426,Z1555,Z1555⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z3750⟩,⟨⟨(R u71 Z745 71),(R Z5460 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1751 100),Z6896,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2748,Z4399⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z4959 u91 91),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z1075 u69 69),Z5713,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1990 7),Z7599,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u1 Z389 1),Z5233,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),Z5860,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2185 u108 108),Z3427⟩,⟨⟨Z624,Z5370,Z624,Z624⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6586 u108 108),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2524 57),Z3959⟩,⟨⟨(R u76 Z796 76),(R Z5488 u91 91),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u107 (R u100 Z1793 100) 107),Z6976,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,(R u126 Z2813 126),Z4535⟩⟩,⟨⟨⟨Z290,Z5010,Z290,Z290⟩,⟨(R (R Z1128 u82 82) u94 94),Z5762,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2045,(R (R Z7837 u108 108) u111 111),Z2045,Z2045⟩,(R u126 Z3207 126)⟩,⟨⟨Z446,Z5272,Z446,Z446⟩,⟨(R (R Z1336 u82 82) u94 94),Z6042,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3501⟩,⟨⟨Z653,Z5398,Z653,Z653⟩,⟨(R u1 Z1666 1),(R Z6725 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4243⟩,⟨⟨(R u65 Z851 65),Z5535,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1876,(R Z7079 u111 111),Z1876,Z1876⟩,(R u127 Z2853 127),Z4579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4631,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z869,Z5547,Z869,Z869⟩,⟨Z1888,Z7139,Z1888,Z1888⟩,Z2863⟩,⟨⟨(R Z295 u69 69),Z5018,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1139 7),Z5768,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2055 u36 36),(R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127)⟩,⟨⟨(R Z462 u12 12),Z5286,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1362 u28 28) u155 155),Z6082,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,(R (R Z2342 u111 111) u125 125),Z3519⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5404,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1692 65),(R (R Z6775 u68 68) u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2612 u82 82) u116 116),Z4263⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4687,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z950 84),Z5582,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1928,(R Z7356 u28 28),Z1928,Z1928⟩,Z2908⟩,⟨⟨(R u71 Z320 71),Z5048,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5818,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2076,Z3321⟩,⟨⟨Z486,(R Z5316 u91 91),Z486,Z486⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6326,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2403,Z3644⟩,⟨⟨(R u7 Z714 7),(R Z5435 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1734 u36 36),Z6885,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2667,(R Z4329 u91 91)⟩⟩,⟨⟨⟨Z88,Z4941,Z88,Z88⟩,⟨Z1048,Z5638,Z1048,Z1048⟩,⟨Z1971,(R (R Z7508 u82 82) u108 108),Z1971,Z1971⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z342 7),(R Z5209 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,Z5843,Z1222,Z1222⟩,(R u121 Z2126 121),Z3382⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u108 108),Z5342,(R (R u76 (R Z598 u68 68) 76) u108 108),(R (R u76 (R Z598 u68 68) 76) u108 108)⟩,⟨Z1574,Z6474,Z1574,Z1574⟩,(R (R Z2502 u108 108) u111 111),Z3800⟩,⟨⟨Z778,(R Z5467 u91 91),Z778,Z778⟩,⟨Z1756,Z6911,Z1756,Z1756⟩,(R Z2766 u125 125),Z4446⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4964 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z5732,Z1088,Z1088⟩,⟨(R u7 Z1997 7),(R Z7641 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z415 65),Z5245,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),(R Z5954 u68 68),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R (R (R u107 Z2236 107) u108 108) u111 111) u123 123),Z3445⟩,⟨⟨Z632,Z5377,Z632,Z632⟩,⟨Z1640,(R Z6646 u116 116),Z1640,Z1640⟩,(R u121 Z2542 121),Z4099⟩,⟨⟨(R u76 Z801 76),(R Z5494 u91 91),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u107 Z1805 107),(R Z6995 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2825,Z4559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4649,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,Z5562,Z882,Z882⟩,⟨Z1902,Z7162,Z1902,Z1902⟩,(R u127 Z2869 127)⟩,⟨⟨(R u7 Z302 7),Z5033,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),Z5772,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u100 Z2061 100),(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨Z472,Z5294,Z472,Z472⟩,⟨(R (R Z1366 u28 28) u155 155),Z6110,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,(R (R Z2347 u111 111) u125 125),Z3545⟩,⟨⟨Z680,Z5409,Z680,Z680⟩,⟨(R u65 Z1700 65),(R Z6823 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2620,Z4290⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4703,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 (R (R Z1019 u68 68) u82 82) 84) u116 116),Z5611,(R (R u84 (R (R Z1019 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1019 u68 68) u82 82) 84) u116 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7385 u111 111),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R Z2927 u116 116)⟩,⟨⟨(R u71 Z329 71),Z5054,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1198,Z5823,Z1198,Z1198⟩,(R u57 Z2091 57),Z3326⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5321 u91 91),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1490,(R Z6354 u82 82),Z1490,Z1490⟩,(R (R Z2427 u43 43) u63 63),Z3651⟩,⟨⟨(R u7 Z722 7),(R Z5439 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1739 100),Z6889,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R (R Z2689 u20 20) u36 36),(R Z4347 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4947,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1056,Z5645,Z1056,Z1056⟩,⟨Z1975,(R (R Z7520 u82 82) u116 116),Z1975,Z1975⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z363 71),(R Z5215 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1226 84),Z5848,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2151,Z3388⟩,⟨⟨Z605,Z5348,Z605,Z605⟩,⟨(R u127 Z1589 127),Z6502,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R Z2506 u108 108),Z3824⟩,⟨⟨(R u76 Z785 76),(R Z5471 u91 91),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1765,(R Z6932 u82 82),Z1765,Z1765⟩,(R Z2771 u125 125),Z4459⟩⟩,⟨⟨⟨Z269,Z4976,Z269,Z269⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5740,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2016 71),Z7667,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3119 u116 116) u123 123)⟩,⟨⟨(R u65 Z424 65),Z5262,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R (R Z5990 u28 28) u68 68),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R u107 Z2241 107) u111 111) u123 123),Z3471⟩,⟨⟨Z641,Z5390,Z641,Z641⟩,⟨(R Z1653 u94 94),(R Z6682 u116 116),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u121 Z2550 121),Z4113⟩,⟨⟨Z808,(R Z5499 u91 91),Z808,Z808⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u108 108),Z7038,(R (R u100 (R Z1866 u68 68) 100) u108 108),(R (R u100 (R Z1866 u68 68) 100) u108 108)⟩,Z2831,Z4565⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4658,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z888 u20 20),Z5568,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1914,Z7221,Z1914,Z1914⟩,Z2885⟩,⟨⟨(R u7 Z309 7),Z5038,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),Z5777,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u100 Z2068 100),(R u126 Z3302 126)⟩,⟨⟨(R u76 Z478 76),Z5300,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6150,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u126 Z2384 126),Z3606⟩,⟨⟨(R Z701 u94 94),Z5415,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1706,(R Z6857 u68 68),Z1706,Z1706⟩,Z2651,Z4299⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4921,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,Z5615,Z1023,Z1023⟩,⟨Z1954,Z7417,Z1954,Z1954⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5198,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1207 u20 20),Z5829,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R Z2105 u43 43),Z3353⟩,⟨⟨(R u107 Z532 107),(R Z5325 u91 91),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6382 u82 82),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2463,Z3703⟩,⟨⟨(R u71 Z736 71),(R Z5457 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1744,Z6893,Z1744,Z1744⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4952 u91 91),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1070 u69 69),Z5710,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1984 7),(R (R Z7554 u82 82) u111 111),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z370 71),(R Z5219 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,Z5855,Z1235,Z1235⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3417⟩,⟨⟨Z620,Z5366,Z620,Z620⟩,⟨Z1606,(R Z6542 u28 28),Z1606,Z1606⟩,(R u57 Z2518 57),Z3868⟩,⟨⟨(R u76 Z791 76),(R Z5484 u91 91),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1789 u36 36) u43 43),(R (R Z6955 u82 82) u108 108),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,(R u126 Z2807 126),Z4514⟩⟩,⟨⟨⟨Z287,Z4989,Z287,Z287⟩,⟨(R (R Z1124 u82 82) u94 94),Z5748,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2032,(R Z7676 u116 116),Z2032,Z2032⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z431 65),Z5269,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z6022 u68 68) u116 116),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2310,Z3495⟩,⟨⟨(R Z649 u69 69),Z5394,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1658 u94 94),(R (R Z6702 u111 111) u116 116),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2564,Z4210⟩,⟨⟨(R u1 Z819 1),(R Z5504 u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1871,Z7073,Z1871,Z1871⟩,(R Z2849 u63 63),Z4574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z5574,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1922 u69 69),Z7301,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z315 7),Z5043,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),Z5783,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2072,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z482 76),Z5308,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1464,Z6210,Z1464,Z1464⟩,(R u126 Z2391 126),Z3633⟩,⟨⟨Z705,(R Z5428 u91 91),Z705,Z705⟩,⟨Z1720,(R (R Z6871 u68 68) u111 111),Z1720,Z1720⟩,(R (R Z2661 u116 116) u123 123),(R Z4315 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4934,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1041,Z5633,Z1041,Z1041⟩,⟨Z1965,(R Z7475 u108 108),Z1965,Z1965⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z337 7),Z5204,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1215 84),Z5838,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u121 Z2119 121),Z3372⟩,⟨⟨(R u76 Z584 76),Z5335,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1556,(R Z6442 u116 116),Z1556,Z1556⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z3754⟩,⟨⟨(R u71 Z748 71),(R Z5461 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1752 100),(R Z6897 u108 108),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2757,Z4403⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z4960 u91 91),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1076,Z5714,Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z7618,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z392 1),Z5237,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),Z5863,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2186 u108 108),Z3428⟩,⟨⟨Z625,Z5371,Z625,Z625⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6594 u116 116),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R u57 Z2525 57),Z4059⟩,⟨⟨(R u76 Z797 76),(R Z5489 u91 91),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u100 Z1794 100),(R Z6978 u108 108),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u126 Z2815 126),Z4545⟩⟩,⟨⟨⟨Z291,Z5013,Z291,Z291⟩,⟨Z1129,Z5763,Z1129,Z1129⟩,Z2046,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z450,Z5273,Z450,Z450⟩,⟨(R Z1337 u94 94),(R Z6046 u82 82),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3503⟩,⟨⟨Z654,Z5399,Z654,Z654⟩,⟨(R u1 Z1668 1),(R Z6733 u68 68),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4246⟩,⟨⟨(R u65 Z853 65),Z5540,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1877,(R Z7089 u82 82),Z1877,Z1877⟩,(R u127 Z2856 127),Z4581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4641,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z871,Z5548,Z871,Z871⟩,⟨Z1893,Z7158,Z1893,Z1893⟩,(R u127 Z2865 127)⟩,⟨⟨(R Z296 u69 69),Z5019,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1141 7),Z5769,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u100 Z2057 100),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨(R u76 Z467 76),Z5290,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z6086 u108 108),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R (R Z2344 u111 111) u125 125),Z3521⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5405,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1694 65),(R Z6787 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2613,Z4273⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4695,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z969 u91 91),Z5584,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1931,Z7364,Z1931,Z1931⟩,Z2914⟩,⟨⟨(R u71 Z321 71),Z5049,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z5819,Z1182,Z1182⟩,Z2080,Z3322⟩,⟨⟨Z491,(R Z5317 u91 91),Z491,Z491⟩,⟨Z1484,(R Z6334 u108 108),Z1484,Z1484⟩,Z2405,Z3645⟩,⟨⟨(R u7 Z716 7),(R Z5436 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1735 u36 36),Z6886,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2668,(R Z4331 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4942,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,Z5640,Z1049,Z1049⟩,⟨Z1972,(R (R Z7510 u82 82) u116 116),Z1972,Z1972⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z343 7),(R Z5211 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1223,Z5844,Z1223,Z1223⟩,(R u121 Z2128 121),Z3384⟩,⟨⟨Z599,Z5345,Z599,Z599⟩,⟨(R Z1579 u63 63),(R Z6478 u108 108),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R Z2503 u108 108) u111 111),Z3818⟩,⟨⟨(R Z779 u12 12),(R Z5468 u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1757,Z6925,Z1757,Z1757⟩,(R Z2767 u125 125),Z4447⟩⟩,⟨⟨⟨Z247,Z4972,Z247,Z247⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5733,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2007 71),(R Z7646 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z418 65),Z5258,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R (R Z5974 u68 68) u82 82),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R (R u107 Z2238 107) u108 108) u111 111) u123 123),Z3446⟩,⟨⟨Z635,Z5378,Z635,Z635⟩,⟨Z1642,(R Z6658 u108 108),Z1642,Z1642⟩,(R u121 Z2544 121),Z4103⟩,⟨⟨(R u76 Z802 76),(R Z5495 u91 91),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u107 Z1808 107),(R (R Z6997 u28 28) u108 108),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2826,Z4561⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4650,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,Z5564,Z884,Z884⟩,⟨Z1903,Z7182,Z1903,Z1903⟩,Z2874⟩,⟨⟨(R u7 Z304 7),Z5034,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),Z5774,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u100 Z2062 100),(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z473,Z5295,Z473,Z473⟩,⟨(R u76 Z1432 76),Z6118,(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R u126 Z2377 126),Z3546⟩,⟨⟨Z689,Z5410,Z689,Z689⟩,⟨(R u65 Z1701 65),(R (R Z6842 u28 28) u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2623,Z4291⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4713,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),Z5612,(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7386 u116 116),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z2928⟩,⟨⟨(R u71 Z330 71),(R Z5193 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1202,Z5824,Z1202,Z1202⟩,(R u57 Z2093 57),Z3327⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5322 u91 91),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6358 u82 82),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2454,Z3665⟩,⟨⟨(R u7 Z723 7),(R Z5440 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1740 100),Z6890,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2719,(R Z4358 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4948,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1058,Z5648,Z1058,Z1058⟩,⟨Z1976,(R (R Z7525 u28 28) u82 82),Z1976,Z1976⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u71 Z364 71),(R Z5216 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1227 84),Z5850,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3390⟩,⟨⟨Z609,Z5349,Z609,Z609⟩,⟨(R u127 Z1594 127),Z6514,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2507,Z3825⟩,⟨⟨Z787,(R Z5481 u91 91),Z787,Z787⟩,⟨Z1777,Z6940,Z1777,Z1777⟩,(R u126 Z2800 126),Z4462⟩⟩,⟨⟨⟨Z270,Z4977,Z270,Z270⟩,⟨Z1105,Z5741,Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z7673,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨(R u65 Z427 65),Z5263,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1282 u91 91),(R Z5998 u68 68),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2254,Z3472⟩,⟨⟨Z644,Z5391,Z644,Z644⟩,⟨(R Z1654 u94 94),(R (R Z6690 u108 108) u111 111),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u121 Z2551 121),Z4115⟩,⟨⟨Z811,(R Z5500 u91 91),Z811,Z811⟩,⟨(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116),Z7047,(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116)⟩,Z2832,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4659,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,Z5569,Z917,Z917⟩,⟨(R Z1919 u69 69),Z7232,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2888⟩,⟨⟨(R u7 Z310 7),Z5039,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1163 71),Z5779,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u100 Z2069 100),(R u126 Z3303 126)⟩,⟨⟨(R u76 Z479 76),Z5301,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 Z1438 84),(R Z6158 u111 111),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u126 Z2386 126),Z3609⟩,⟨⟨(R Z702 u94 94),(R Z5421 u91 91),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1712,(R (R Z6859 u68 68) u108 108),Z1712,Z1712⟩,Z2652,Z4305⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4922 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,Z5626,Z1025,Z1025⟩,⟨Z1957,Z7428,Z1957,Z1957⟩,(R u57 Z2940 57)⟩,⟨⟨Z334,Z5200,Z334,Z334⟩,⟨(R u84 Z1209 84),Z5830,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u121 (R u107 Z2112 107) 121),Z3355⟩,⟨⟨(R u76 Z573 76),Z5330,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1553,(R (R Z6386 u82 82) u108 108),Z1553,Z1553⟩,Z2472,Z3706⟩,⟨⟨(R u71 Z739 71),(R Z5458 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1749 100),Z6894,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4363 u91 91)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4955 u91 91),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1072 u69 69),Z5711,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1986 7),Z7572,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z386 u68 68),(R Z5220 u91 91),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u57 Z1239 57),Z5857,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2180,Z3422⟩,⟨⟨Z621,Z5368,Z621,Z621⟩,⟨Z1614,(R Z6550 u28 28),Z1614,Z1614⟩,(R u57 Z2521 57),Z3951⟩,⟨⟨Z794,(R Z5485 u91 91),Z794,Z794⟩,⟨(R (R Z1790 u36 36) u43 43),(R (R Z6957 u82 82) u116 116),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,(R u126 Z2809 126),Z4515⟩⟩,⟨⟨⟨Z288,Z5002,Z288,Z288⟩,⟨(R Z1126 u94 94),Z5750,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2038,Z7677,Z2038,Z2038⟩,(R u126 Z3204 126)⟩,⟨⟨Z436,Z5270,Z436,Z436⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6026 u68 68),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2313,Z3498⟩,⟨⟨(R Z651 u69 69),Z5395,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1659,(R Z6710 u116 116),Z1659,Z1659⟩,Z2576,Z4213⟩,⟨⟨(R u1 Z823 1),(R Z5506 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1873,Z7075,Z1873,Z1873⟩,(R Z2850 u63 63),Z4575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4681,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z942 u20 20),Z5575,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1923 u69 69),(R Z7314 u82 82),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z316 7),Z5044,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z5784,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u100 Z2073 100),Z3317⟩,⟨⟨Z483,Z5310,Z483,Z483⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6226 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u126 Z2393 126),Z3635⟩,⟨⟨(R u7 Z707 7),(R Z5429 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z6873 u68 68),Z1729,Z1729⟩,(R (R Z2663 u116 116) u123 123),(R Z4319 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4935,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,Z5634,Z1044,Z1044⟩,⟨Z1966,(R Z7476 u111 111),Z1966,Z1966⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z339 7),Z5205,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1219 84),Z5839,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u121 (R u107 Z2121 107) 121),Z3373⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u108 108),Z5336,(R (R u76 (R Z594 u68 68) 76) u108 108),(R (R u76 (R Z594 u68 68) 76) u108 108)⟩,⟨Z1558,Z6450,Z1558,Z1558⟩,Z2495,Z3756⟩,⟨⟨Z758,(R Z5462 u91 91),Z758,Z758⟩,⟨(R u100 Z1753 100),(R Z6898 u111 111),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2758,Z4411⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4961 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z5715,Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R Z7620 u111 111),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3071⟩,⟨⟨(R u1 Z396 1),Z5240,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1248 57),Z5864,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2187,Z3430⟩,⟨⟨Z628,Z5374,Z628,Z628⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6610,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2535 121),Z4067⟩,⟨⟨Z798,(R Z5490 u91 91),Z798,Z798⟩,⟨(R u107 (R u100 Z1796 100) 107),(R Z6980 u116 116),(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,(R u126 Z2816 126),Z4546⟩⟩,⟨⟨⟨Z292,Z5015,Z292,Z292⟩,⟨(R u7 Z1132 7),Z5764,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2050,(R u127 Z3246 127)⟩,⟨⟨Z457,Z5274,Z457,Z457⟩,⟨(R (R Z1339 u82 82) u94 94),Z6054,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3505⟩,⟨⟨Z657,Z5400,Z657,Z657⟩,⟨(R u1 Z1672 1),(R Z6742 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2608 u82 82) u116 116),Z4247⟩,⟨⟨(R u65 Z854 65),Z5544,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,Z7101,Z1879,Z1879⟩,(R u127 Z2859 127),Z4583⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28931 ok28931)
