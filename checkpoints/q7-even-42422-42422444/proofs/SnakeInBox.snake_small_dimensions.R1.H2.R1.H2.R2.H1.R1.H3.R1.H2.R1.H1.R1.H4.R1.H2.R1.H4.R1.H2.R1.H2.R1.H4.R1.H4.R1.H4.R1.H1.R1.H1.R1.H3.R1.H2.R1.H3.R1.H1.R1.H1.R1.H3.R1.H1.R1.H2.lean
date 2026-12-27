import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s32247 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102258473926667) (lf 90117) (lf 90117)) (node (lf 15369281669) (lf 810742498040643628) (lf 15369281669) (lf 15369281669)) (node (lf 14161584323) (lf 1144031966519083094) (lf 14161584323) (lf 14161584323)) (node (lf 16040911055) (lf 7305766425083811184672) (lf 16040911055) (lf 16040911055))) (node (node (lf 614411) (lf 125357748445284) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 9150620983040286703660) (lf 95119232770189) (lf 95119232770189)) (node (lf 113263389532354) (lf 9372062999808240975958) (lf 113263389532354) (lf 113263389532354)) (lf 136905708437688)) (node (node (lf 117108257235091) (lf 7822230218754297856024) (lf 117108257235091) (lf 117108257235091)) (node (lf 1387137825643986964) (lf 109963377459254) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 1130496975293464602) (lf 52232641372183) (lf 52232641372183)) (lf 3195163)) (node (node (lf 14631256219) (lf 9371972893730832941080) (lf 14631256219) (lf 14631256219)) (node (lf 105015911276715) (lf 9371972912422530613306) (lf 105015911276715) (lf 105015911276715)) (node (lf 6376005665) (lf 1130534361642156102) (lf 6376005665) (lf 6376005665)) (lf 3342667))) (node (node (node (lf 1335431) (lf 109962706608172) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 900825490133614636) (lf 15503581351) (lf 15503581351)) (node (lf 125907840344261) (lf 8412670172889455689804) (lf 125907840344261) (lf 125907840344261)) (node (lf 811059) (lf 111063023091786) (lf 811059) (lf 811059))) (node (node (lf 253963) (lf 116557293109332) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 1026930678283665460) (lf 4228243495) (lf 4228243495)) (node (lf 990904631520952460) (lf 1144050653250650218) (lf 990904631520952460) (lf 990904631520952460)) (lf 69826438225983)) (node (node (lf 84023517546404981246148614) (lf 9371765728147973521432) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957927) (lf 963870382929657910) (lf 101717107957927) (lf 101717107957927)) (node (lf 991319) (lf 1130514567882424352) (lf 991319) (lf 991319)) (lf 3260711)) (node (node (lf 4228112407) (lf 1116991671687872540) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244535) (lf 7896125303430559924288) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778560549) (lf 828750301493461000) (lf 6778560549) (lf 6778560549)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 1144013269854748683) (lf 13221568645) (lf 13221568645)) (node (lf 828759099600830600) (lf 109962706370604) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12027736550504384708614) (lf 9150621000632472748108) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1728691)) (node (node (lf 3288473609) (lf 125353386131556) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681342992) (lf 8412697181293080428596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972615) (lf 1130484879725854732) (lf 14966972615) (lf 14966972615)) (lf 2105593)) (node (node (lf 18143619768329) (lf 918844285347528728) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076626847213796245654) (lf 864793390150582330) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350171) (lf 1130500274902138922) (lf 122610379350171) (lf 122610379350171)) (lf 3473717)) (node (node (lf 1335331) (lf 125357748158492) (lf 1335331) (lf 1335331)) (node (lf 140200551866543) (lf 9371909865326282195008) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805726941383) (lf 666609716033650700) (lf 135805726941383) (lf 135805726941383)) (lf 3359091))) (node (node (node (lf 9739988966106397196292) (lf 1144016568389681163) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837765199746654370) (lf 9150539918246993887276) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 13490503876) (lf 1035944469642133588) (lf 13490503876) (lf 13490503876)) (lf 17114800375)) (node (node (lf 10134659219) (lf 981868287690506264) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 8043618185729653817398) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 137998642053140) (lf 14698569875) (lf 14698569875)) (lf 3293449)) (node (node (lf 828750302635278484) (lf 7896161310237346398232) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622837) (lf 8412670162993851039802) (lf 16711622837) (lf 16711622837)) (node (lf 8523604059) (lf 138003608961118) (lf 8523604059) (lf 8523604059)) (lf 3350935)) (node (node (lf 29140078338053) (lf 117654858416156) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115691389089) (lf 1026932878649098316) (lf 106115691389089) (lf 106115691389089)) (node (lf 13355938164155175485482) (lf 8191075026037589147668) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3408255)))) (node (node (node (node (lf 155659) (lf 117653515763723) (lf 155659) (lf 155659)) (node (lf 125906229436549) (lf 900819992575393836) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235342531) (lf 1144034165542338650) (lf 15235342531) (lf 15235342531)) (node (lf 140203773452495) (lf 882793493264105504) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 81000834017446539126980612) (lf 13422641159) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 8043600170231632674868) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1679437) (lf 9371972930014716657754) (lf 1679437) (lf 1679437)) (lf 2056379)) (node (node (lf 117110136316053) (lf 810731502924365848) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 8043699250522946633782) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 1130511268944838682) (lf 135804653068487) (lf 135804653068487)) (lf 3375389)) (node (node (lf 10477894764999764770828) (lf 9372062965723380514840) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9224227824150620029082) (lf 1144016568390074426) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6913040483) (lf 138003608223824) (lf 6913040483) (lf 6913040483)) (lf 3391829))) (node (node (node (lf 1597603) (lf 94565113888779) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 8043645201829859950636) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907571875973) (lf 8412679180088710447180) (lf 125907571875973) (lf 125907571875973)) (node (lf 2056437) (lf 8781650082664010203198) (lf 2056437) (lf 2056437))) (node (node (lf 81605370723245044590002182) (lf 1026938369496236043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 8412634130898297126964) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 1130491476527284232) (lf 5436465223) (lf 5436465223)) (lf 141304358887615)) (node (node (lf 118207768879251) (lf 837753100688637976) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802505339063) (lf 1026920777712959542) (lf 135802505339063) (lf 135802505339063)) (node (lf 696345) (lf 1130507971080994852) (lf 696345) (lf 696345)) (lf 3195179)) (node (node (lf 35736342732825) (lf 109963645501468) (lf 35736342732825) (lf 35736342732825)) (node (lf 69823216705591) (lf 9150503900445091135552) (lf 69823216705591) (lf 69823216705591)) (node (lf 134155788370084) (lf 5534689831825006821388) (lf 134155788370084) (lf 134155788370084)) (lf 3342697))) (node (node (node (lf 11074183301) (lf 1035927978913873974) (lf 11074183301) (lf 11074183301)) (node (lf 101166882275464) (lf 7896125292435443646508) (lf 101166882275464) (lf 101166882275464)) (node (lf 127007083520195) (lf 8412679184486756958292) (lf 127007083520195) (lf 127007083520195)) (lf 2007253)) (node (node (lf 5436219409) (lf 1144039658134208523) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 8486529193584326639668) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 1130507969470382092) (lf 1728595) (lf 1728595)) (lf 3187075)) (node (node (lf 2214797333) (lf 1026930676404617240) (lf 2214797333) (lf 2214797333)) (node (lf 12416639157) (lf 963880283903017018) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066907) (lf 1130514568553513002) (lf 122610245066907) (lf 122610245066907)) (lf 3408183)) (node (node (lf 11208532131) (lf 1026932871938015260) (lf 11208532131) (lf 11208532131)) (node (lf 1144019871287689390) (lf 9150566950839874437184) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1108016365720846534) (lf 828750301761896460) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3252619))) (node (node (node (lf 9731907717) (lf 954868679756480523) (lf 9731907717) (lf 9731907717)) (node (lf 102266259726498) (lf 963864885371519020) (lf 102266259726498) (lf 102266259726498)) (node (lf 13490503816) (lf 8412697199984778100822) (lf 13490503816) (lf 13490503816)) (lf 17114783975)) (node (node (lf 10403111059) (lf 1143997876691763224) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 900825490804703286) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 1130494776001740822) (lf 117112149942421) (lf 117112149942421)) (lf 3326221)) (node (node (lf 1269787) (lf 9150539907251877609496) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 8043744288718243676218) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451415) (lf 1130512370872401982) (lf 69825364451415) (lf 69825364451415)) (lf 3506497)) (node (node (lf 10773348923200854310916) (lf 1144034160575987740) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115288670369) (lf 963886881912307796) (lf 106115288670369) (lf 106115288670369)) (node (lf 827469) (lf 828750302432985110) (lf 827469) (lf 827469)) (lf 3539327)))) (node (node (node (node (lf 548883) (lf 125351036682251) (lf 548883) (lf 548883)) (node (lf 10846928735012479320070) (lf 819749697295401004) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11953940561512599404548) (lf 1144039663100477540) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 17181819056) (lf 8781650066171335786528) (lf 17181819056) (lf 17181819056))) (node (node (lf 112711552835717) (lf 139651399532555) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 8412553066105004310580) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 1144034160576118874) (lf 42336231399437) (lf 42336231399437)) (lf 2105589)) (node (node (lf 954862087250813074) (lf 7084369463003828371480) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9002839869819446395028) (lf 9371864823832450269238) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999917328870719638) (lf 1130525562596212762) (lf 999917328870719638) (lf 999917328870719638)) (lf 3490077)) (node (node (lf 1279039888305586188) (lf 954857684640038940) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953559227) (lf 963880284305670208) (lf 12953559227) (lf 12953559227)) (node (lf 15369789603) (lf 1130534363252768862) (lf 15369789603) (lf 15369789603)) (lf 3440987))) (node (node (node (lf 1409359877) (lf 837768490630152203) (lf 1409359877) (lf 1409359877)) (node (lf 11208532105) (lf 9150449846254446313516) (lf 11208532105) (lf 11208532105)) (node (lf 125908377182341) (lf 8412697194487219961932) (lf 125908377182341) (lf 125908377182341)) (lf 2023651)) (node (node (lf 1433735) (lf 1117010363385823243) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 8412670159695316156468) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 138001058430984) (lf 6375989323) (lf 6375989323)) (lf 9445881521099734106334)) (node (node (lf 963853893275631750) (lf 7527136356769936703512) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015642841255) (lf 1144014369366818870) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909905947) (lf 1130534359360454692) (lf 52232909905947) (lf 52232909905947)) (lf 3178801)) (node (node (lf 4362346513) (lf 963875879145439260) (lf 4362346513) (lf 4362346513)) (node (lf 96114251522628260181950494) (lf 954868681233039424) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 61029942616135) (lf 6124985642184786214924) (lf 61029942616135) (lf 61029942616135)) (lf 3506539))) (node (node (node (lf 188423) (lf 918836583665713163) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 918828889097732140) (lf 58827831877675) (lf 58827831877675)) (node (lf 118211393151171) (lf 9371909876321398472788) (lf 118211393151171) (lf 118211393151171)) (lf 8121147495)) (node (node (lf 10805715081) (lf 136347495776267) (lf 10805715081) (lf 10805715081)) (node (lf 12953460909) (lf 1035926877456089140) (lf 12953460909) (lf 12953460909)) (node (lf 14430150867) (lf 1130525561656688652) (lf 14430150867) (lf 14430150867)) (lf 3260675)) (node (node (lf 84122774184073) (lf 1144024266716463128) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719513) (lf 109963645894714) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956933029675162) (lf 1130507971886301232) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440955)) (node (node (lf 11476983971) (lf 981901273039798300) (lf 11476983971) (lf 11476983971)) (node (lf 35738356162593) (lf 9371972915721065496640) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720617126) (lf 101164465651724) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3449251))) (node (node (node (lf 10268844169) (lf 1026926274868150283) (lf 10268844169) (lf 10268844169)) (node (lf 3288703019) (lf 981879283881033772) (lf 3288703019) (lf 3288703019)) (node (lf 58829979607107) (lf 8486529212276024311894) (lf 58829979607107) (lf 58829979607107)) (lf 16577781943)) (node (node (lf 14161240211) (lf 7527046284777389129752) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 8043645207327418089526) (lf 12550856883) (lf 12550856883)) (node (lf 1098995421161226388) (lf 1130514567211335702) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260687)) (node (node (lf 50031738740763) (lf 8486466127796380549144) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814629418) (lf 9371909862027747311674) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140202699579599) (lf 138001460822078) (lf 140202699579599) (lf 140202699579599)) (lf 3162439)) (node (node (lf 99517413499043) (lf 1144039658134208540) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602263833815416992) (lf 116561655185492) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 69826438324327) (lf 7305766419586253045782) (lf 69826438324327) (lf 69826438324327)) (lf 109961363521543)))) (node (node (node (node (lf 1204357) (lf 139646432673803) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 8043618180232095678508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289283) (lf 136352864600170) (lf 117111747289283) (lf 117111747289283)) (node (lf 2097328) (lf 999903583229689918) (lf 2097328) (lf 2097328))) (node (node (lf 112161729937549) (lf 1117004865827602443) (lf 112161729937549) (lf 112161729937549)) (node (lf 7449485359) (lf 8412580087702768582708) (lf 7449485359) (lf 7449485359)) (node (lf 121509793849485) (lf 1117018059967381604) (lf 121509793849485) (lf 121509793849485)) (lf 2007229)) (node (node (lf 30238650343447) (lf 8043600154838469885976) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307581975) (lf 9371900852629469298742) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 1130496975696117792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195173)) (node (node (lf 6375612447) (lf 954862082686615580) (lf 6375612447) (lf 6375612447)) (node (lf 12953559213) (lf 109964048547904) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 828743704423596040) (lf 1876069) (lf 1876069)) (lf 3277151))) (node (node (node (lf 4630814725) (lf 981883680853491723) (lf 4630814725) (lf 4630814725)) (node (lf 12416589989) (lf 963880282963492908) (lf 12416589989) (lf 12416589989)) (node (lf 8412670172895966150788) (lf 1026932872340865100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2056403)) (node (node (lf 1187857) (lf 1117012562409111563) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 8043744285419708792884) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 137997836746760) (lf 7449862223) (lf 7449862223)) (lf 9408965512754617893054)) (node (node (lf 1253401) (lf 8412580072309605793816) (lf 1253401) (lf 1253401)) (node (lf 135801968320663) (lf 7822284280641524072506) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224209946) (lf 1130514568285077542) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326257)) (node (node (lf 10805772432) (lf 1144019866924613660) (lf 10805772432) (lf 10805772432)) (node (lf 106115691372719) (lf 8412679173491640680512) (lf 106115691372719) (lf 106115691372719)) (node (lf 108203214782563847118798918) (lf 7010429357724455305228) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3285391))) (node (node (node (lf 1237127) (lf 102261695397895) (lf 1237127) (lf 1237127)) (node (lf 90068884532267570048622602) (lf 8043735273822407524396) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8486430125394151096454) (lf 8486529211176512684116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8523800663)) (node (node (lf 1204243) (lf 774702701744455704) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 900822192269770806) (lf 11879686289) (lf 11879686289)) (node (lf 14698602707) (lf 1130496974890811412) (lf 14698602707) (lf 14698602707)) (lf 3383707)) (node (node (lf 101715094462601) (lf 8412634115505134338072) (lf 101715094462601) (lf 101715094462601)) (node (lf 136901614297241) (lf 8412634134196832010298) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832853197) (lf 138001461477438) (lf 14832853197) (lf 14832853197)) (lf 3162431)) (node (node (lf 15235113123) (lf 1144030862041055260) (lf 15235113123) (lf 15235113123)) (node (lf 175926222913568) (lf 9372062987713613070400) (lf 175926222913568) (lf 175926222913568)) (node (lf 7449960523) (lf 828744804740546580) (lf 7449960523) (lf 7449960523)) (lf 3219847))) (node (node (node (lf 7379382255801213173892) (lf 1144019866924613643) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292645) (lf 1026915280154820652) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813212455107) (lf 1035945569153761366) (lf 113813212455107) (lf 113813212455107)) (lf 206716307161192)) (node (node (lf 46731190542357) (lf 9150359763266782461976) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824083) (lf 918844287360794678) (lf 12550824083) (lf 12550824083)) (node (lf 6376054855) (lf 1130534358420930582) (lf 6376054855) (lf 6376054855)) (lf 3227927)) (node (node (lf 85232590957989897410068490) (lf 8412697165899917639704) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105016045559987) (lf 9150566947541339553850) (lf 105016045559987) (lf 105016045559987)) (node (lf 139652943757518) (lf 1130525565414785092) (lf 139652943757518) (lf 139652943757518)) (lf 3293511)) (node (node (lf 11611185285) (lf 900818893063749676) (lf 11611185285) (lf 11611185285)) (node (lf 5033746499) (lf 1026938376207237206) (lf 5033746499) (lf 5033746499)) (node (lf 13503516619794991923246) (lf 828752502127362080) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1116976278524854283))))) (node (node (node (node (node (lf 155653) (lf 105557411463179) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 9150395803058917769260) (lf 99517413499013) (lf 99517413499013)) (node (lf 15235326147) (lf 1026940575230492762) (lf 15235326147) (lf 15235326147)) (node (lf 16040911023) (lf 855771895499833376) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 125357748158475) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 1116987273641803820) (lf 97318390243469) (lf 97318390243469)) (node (lf 119860593524939) (lf 8486529214475047567450) (lf 119860593524939) (lf 119860593524939)) (lf 140754200461496)) (node (node (lf 117110136283283) (lf 7896017195049270280216) (lf 117110136283283) (lf 117110136283283)) (node (lf 169328347742228) (lf 1117002670965456950) (lf 169328347742228) (lf 169328347742228)) (node (lf 122609976631495) (lf 1130500273828397082) (lf 122609976631495) (lf 122609976631495)) (lf 3244315)) (node (node (lf 119859250946194) (lf 9371981900930087698456) (lf 119859250946194) (lf 119859250946194)) (node (lf 105015911211163) (lf 1035930175990972474) (lf 105015911211163) (lf 105015911211163)) (node (lf 663585) (lf 138002265931850) (lf 663585) (lf 663585)) (lf 3178833))) (node (node (node (lf 1597575) (lf 918828891043889196) (lf 1597575) (lf 1597575)) (node (lf 15503646887) (lf 7527136367765052981292) (lf 15503646887) (lf 15503646887)) (node (lf 112713432342661) (lf 954875278302806092) (lf 112713432342661) (lf 112713432342661)) (node (lf 679987) (lf 111063023288394) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 116555346771979) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 1035937877538422836) (lf 7449468967) (lf 7449468967)) (node (lf 120960037978252) (lf 1130480481410842632) (lf 120960037978252) (lf 120960037978252)) (lf 1720444884563640414)) (node (node (lf 84023517546408279848181766) (lf 7084387477402337886232) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107957911) (lf 9371909859828724056118) (lf 101717107957911) (lf 101717107957911)) (node (lf 712729) (lf 137999447359520) (lf 712729) (lf 712729)) (lf 3309863)) (node (node (lf 6375596055) (lf 918834384642424860) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956091) (lf 8043699256020504772672) (lf 69823350956091) (lf 69823350956091)) (node (lf 13134550210374361710628) (lf 7010483398720960593928) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3391845))) (node (node (node (lf 10000375941) (lf 837769590141796363) (lf 10000375941) (lf 10000375941)) (node (lf 101166882275492) (lf 1117002670294368300) (lf 101166882275492) (lf 101166882275492)) (node (lf 12027736550504854511622) (lf 1117004865827848268) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 9224480056518695862450)) (node (node (lf 5435957257) (lf 1117018059967332359) (lf 5435957257) (lf 5435957257)) (node (lf 1369129474381430800) (lf 981883681927544884) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16040714439) (lf 1130485979237498892) (lf 16040714439) (lf 16040714439)) (lf 17249018049)) (node (node (lf 2214797335) (lf 954873082366558232) (lf 2214797335) (lf 2214797335)) (node (lf 9076653869361651826838) (lf 9150449853951027707962) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439179) (lf 138001058709546) (lf 121510733439179) (lf 121510733439179)) (lf 3506485)) (node (node (lf 2617548835) (lf 126457259802652) (lf 2617548835) (lf 2617548835)) (node (lf 140200551833775) (lf 8412697187890150195264) (lf 140200551833775) (lf 140200551833775)) (node (lf 135805726941351) (lf 8191020978444014092300) (lf 135805726941351) (lf 135805726941351)) (lf 3391859))) (node (node (node (lf 9739988966106397196292) (lf 109964048785472) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95669055742114) (lf 9371900847131911159852) (lf 95669055742114) (lf 95669055742114)) (node (lf 110514207752328) (lf 9371981933915436531796) (lf 110514207752328) (lf 110514207752328)) (lf 16712130791)) (node (node (lf 10403094675) (lf 1026904284635299864) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 8412553067204515938358) (lf 3691421747) (lf 3691421747)) (node (lf 8043744303020015894674) (lf 1130534358286712852) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3326217)) (node (node (lf 828746454143238280) (lf 8412670144302153367576) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526425) (lf 8486457139288823463994) (lf 12953526425) (lf 12953526425)) (node (lf 8523604055) (lf 16443179112) (lf 8523604055) (lf 8523604055)) (lf 3375425)) (node (node (lf 55528894341157) (lf 1026940568519524380) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744825) (lf 112163608674380) (lf 141300197744825) (lf 141300197744825)) (node (lf 876645) (lf 720657311219318804) (lf 876645) (lf 876645)) (lf 3441023)))) (node (node (node (node (lf 286731) (lf 119852807454727) (lf 286731) (lf 286731)) (node (lf 8412526040113556504708) (lf 7527091331768779194412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161633475) (lf 1035953272043389028) (lf 14161633475) (lf 14161633475)) (node (lf 1144045712428351662) (lf 8191237162221244547104) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 95117487743109) (lf 13422878826) (lf 95117487743109) (lf 95117487743109)) (node (lf 846773498580123788) (lf 8412535051706494795828) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 44535388921925) (lf 1035947768177016922) (lf 44535388921925) (lf 44535388921925)) (lf 2105595)) (node (node (lf 117110136283269) (lf 9150395792063801491480) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996881045) (lf 8412634131997808754742) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976533143) (lf 1130512368456482842) (lf 122609976533143) (lf 122609976533143)) (lf 3391773)) (node (node (lf 1279039888305635348) (lf 810742494416699420) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9224227824150619963546) (lf 9372062984415078187066) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7181492323) (lf 16845176912) (lf 7181492323) (lf 7181492323)) (lf 3424597))) (node (node (node (lf 873787397950718084) (lf 1116987273641295883) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707295297670) (lf 8412580083304722071596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 8486466156383682871372) (lf 125908377247941) (lf 125908377247941)) (node (lf 2007251) (lf 999906875724660804) (lf 2007251) (lf 2007251))) (node (node (lf 1187975) (lf 1035945568885194763) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 918833287144243252) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 1130493675550572552) (lf 6376005711) (lf 6376005711)) (lf 141304358756543)) (node (node (lf 118209782161559) (lf 9150422813661565763608) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 9150611981338590085174) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120868889) (lf 1130514568150859812) (lf 8120868889) (lf 8120868889)) (lf 3244331)) (node (node (lf 2214830105) (lf 1026922976333217820) (lf 2214830105) (lf 2214830105)) (node (lf 69823216705583) (lf 9371864829330008408128) (lf 69823216705583) (lf 69823216705583)) (node (lf 1099004218327990436) (lf 5682263784414951669772) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391851))) (node (node (node (lf 13221666949) (lf 1116992771199516683) (lf 13221666949) (lf 13221666949)) (node (lf 101166882259080) (lf 8043699245025388494892) (lf 101166882259080) (lf 101166882259080)) (node (lf 118211393167559) (lf 8486466160781729382484) (lf 118211393167559) (lf 118211393167559)) (lf 2007221)) (node (node (lf 9731940489) (lf 126450951569419) (lf 9731940489) (lf 9731940489)) (node (lf 12953460911) (lf 1026919678201331764) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 1130512367516958732) (lf 5839167571) (lf 5839167571)) (lf 3195139)) (node (node (lf 1677893641) (lf 1035937875659374616) (lf 1677893641) (lf 1677893641)) (node (lf 101717107974297) (lf 981894682412531770) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245001371) (lf 138000118448170) (lf 122610245001371) (lf 122610245001371)) (lf 3424567)) (node (node (lf 11476967587) (lf 112157300195356) (lf 11476967587) (lf 11476967587)) (node (lf 1144019871287656622) (lf 9371927879724791709760) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1108016365720846502) (lf 828752500785184780) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375481))) (node (node (node (lf 10268778629) (lf 963875879145439243) (lf 10268778629) (lf 10268778629)) (node (lf 1417261) (lf 9150548925446248644652) (lf 1417261) (lf 1417261)) (node (lf 13490487432) (lf 981902373625217110) (lf 13490487432) (lf 13490487432)) (lf 17114783959)) (node (node (lf 12013723795) (lf 6641602569237720039448) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 7527136373262611120182) (lf 12550840499) (lf 12550840499)) (node (lf 121510330671253) (lf 1130496975025029142) (lf 121510330671253) (lf 121510330671253)) (lf 3162383)) (node (node (lf 50029859676187) (lf 9371900836136794882072) (lf 50029859676187) (lf 50029859676187)) (node (lf 9150449853405433594008) (lf 8412679170193105797178) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 69825364451407) (lf 1130514569895690302) (lf 69825364451407) (lf 69825364451407)) (lf 3522881)) (node (node (lf 11611185315) (lf 1035953265466703900) (lf 11611185315) (lf 11611185315)) (node (lf 9445602264933595545776) (lf 981901280421822548) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 827437) (lf 7010483406417541988374) (lf 827437) (lf 827437)) (lf 83564762955787)))) (node (node (node (node (lf 548899) (lf 9060565020) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 9371765739143089799212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713432342723) (lf 126457259835494) (lf 112713432342723) (lf 112713432342723)) (node (lf 1949872) (lf 909820590197129258) (lf 1949872) (lf 1949872))) (node (node (lf 94567664820356) (lf 954875280248963148) (lf 94567664820356) (lf 94567664820356)) (node (lf 3288719403) (lf 837768493851426868) (lf 3288719403) (lf 3288719403)) (node (lf 44535388872717) (lf 9372063002007264231514) (lf 44535388872717) (lf 44535388872717)) (lf 2105565)) (node (node (lf 954862087049461892) (lf 7527091320773662916632) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857884217955877012) (lf 7896161326730020814902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 137999044902938) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3522845)) (node (node (lf 2214846491) (lf 1026915279751708700) (lf 2214846491) (lf 2214846491)) (node (lf 12685107381) (lf 981894682815184960) (lf 12685107381) (lf 12685107381)) (node (lf 15504007363) (lf 5460866824533992112136) (lf 15504007363) (lf 15504007363)) (lf 3473755))) (node (node (node (lf 2483101701) (lf 864790088797028363) (lf 2483101701) (lf 2483101701)) (node (lf 12416589991) (lf 9371810775139363586092) (lf 12416589991) (lf 12416589991)) (node (lf 7822338331541218279556) (lf 981896876067078220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2023635)) (node (node (lf 1695879) (lf 1144031961552699403) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 954862084163272756) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 1130507969201946632) (lf 7449731147) (lf 7449731147)) (lf 9445881521099734106302)) (node (node (lf 7896026202252887867526) (lf 7822284261949826400280) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 9372062982216054931510) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 1130496976098770982) (lf 52232909840411) (lf 52232909840411)) (lf 3211569)) (node (node (lf 87045020344130017658339344) (lf 1026926274868150300) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691405495) (lf 9150539929242110165056) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029942616103) (lf 6272559594774731063308) (lf 61029942616103) (lf 61029942616103)) (lf 3539307))) (node (node (node (lf 319495) (lf 981886982408585274) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 9150503889449974857772) (lf 58827831894059) (lf 58827831894059)) (node (lf 127008023044291) (lf 8412697198885266473044) (lf 127008023044291) (lf 127008023044291)) (lf 8121147479)) (node (node (lf 11879456905) (lf 139647037456490) (lf 11879456905) (lf 11879456905)) (node (lf 11879686289) (lf 9371981916323250487348) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 1130488178797658132) (lf 14698586323) (lf 14698586323)) (lf 3318163)) (node (node (lf 101715094462613) (lf 7822338305145354944536) (lf 101715094462613) (lf 101715094462613)) (node (lf 136902151184567) (lf 1117002671233892410) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224362949183415074970) (lf 1130514568956166192) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3473723)) (node (node (lf 12013854883) (lf 1026937269984591900) (lf 12013854883) (lf 12013854883)) (node (lf 175926223028272) (lf 1035933474525855808) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870067985174806694) (lf 101164465848332) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506553))) (node (node (node (lf 110511187435657) (lf 105562176831552) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288703013) (lf 9150566939844758159404) (lf 3288703013) (lf 3288703013)) (node (lf 99739700883462732043010058) (lf 1026938369899003990) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16577650871)) (node (node (lf 7748434236364146507923) (lf 7822194189957278826520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 8412580088802280210486) (lf 12282388643) (lf 12282388643)) (node (lf 9003002017000365523092) (lf 137998776270870) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293455)) (node (node (lf 50031738707987) (lf 963853890255241240) (lf 50031738707987) (lf 50031738707987)) (node (lf 1414164371814629402) (lf 8412697184591615311930) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610177982670) (lf 1130534361105285182) (lf 122610177982670) (lf 122610177982670)) (lf 3211591)) (node (node (lf 125905692565667) (lf 126450951569436) (lf 125905692565667) (lf 125905692565667)) (node (lf 1597507) (lf 1117009269243183188) (lf 1597507) (lf 1597507)) (node (lf 69826438324303) (lf 855766399552307222) (lf 69826438324303) (lf 69826438324303)) (lf 109961364430872)))) (node (node (node (node (lf 1335429) (lf 810742494416699403) (lf 1335429) (lf 1335429)) (node (lf 12282290339) (lf 8412553061706957799468) (lf 12282290339) (lf 12282290339)) (node (lf 125907840311491) (lf 139651399532650) (lf 125907840311491) (lf 125907840311491)) (node (lf 974947) (lf 104465953521726) (lf 974947) (lf 974947))) (node (node (lf 112161729912964) (lf 1026937272333533268) (lf 112161729912964) (lf 112161729912964)) (node (lf 3154468903) (lf 864790091615698996) (lf 3154468903) (lf 3154468903)) (node (lf 120960038027460) (lf 1144039658134257764) (lf 120960038027460) (lf 120960038027460)) (lf 1810621)) (node (node (lf 47832447000599) (lf 8412535036313332006936) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503578662) (lf 8043744286519220420662) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 712789) (lf 138001058627616) (lf 712789) (lf 712789)) (lf 3162407)) (node (node (lf 2080595991) (lf 981883680853491740) (lf 2080595991) (lf 2080595991)) (node (lf 12685058221) (lf 1117002671636545600) (lf 12685058221) (lf 12685058221)) (node (lf 6778806309) (lf 5903633718300100444168) (lf 6778806309) (lf 6778806309)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 1026919680147488820) (lf 9463472261) (lf 9463472261)) (node (lf 11879620745) (lf 981894681473007660) (lf 11879620745) (lf 11879620745)) (node (lf 1630279) (lf 9150611993433217990732) (lf 1630279) (lf 1630279)) (lf 2056371)) (node (node (lf 1140957193) (lf 1144034161180262490) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 8412679166894570913844) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 1130525561388253192) (lf 13893198023) (lf 13893198023)) (lf 17249067257)) (node (node (lf 18143619768341) (lf 864774698452910104) (lf 18143619768341) (lf 18143619768341)) (node (lf 7010591510958326464662) (lf 7896071256936496496698) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558295504352788506) (lf 137999850012710) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375413)) (node (node (lf 12886220952) (lf 112163608428572) (lf 12886220952) (lf 12886220952)) (node (lf 140200686117047) (lf 8486466149786613104704) (lf 140200686117047) (lf 140200686117047)) (node (lf 131407143526599) (lf 7231790286609372577804) (lf 131407143526599) (lf 131407143526599)) (lf 3309935))) (node (node (node (lf 1368199) (lf 102263641948218) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 8412670155297269645356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8486466154191170060422) (lf 1026937270387376212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8523800631)) (node (node (lf 1543675923) (lf 109961363554328) (lf 1543675923) (lf 1543675923)) (node (lf 1581233) (lf 7527109351664846848054) (lf 1581233) (lf 1581233)) (node (lf 14430134467) (lf 1130500273425743892) (lf 14430134467) (lf 14430134467)) (lf 3178761)) (node (node (lf 101715631349909) (lf 8486421091800106762264) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526453) (lf 918836585679126586) (lf 12953526453) (lf 12953526453)) (node (lf 14832804045) (lf 138001998348358) (lf 14832804045) (lf 14832804045)) (lf 3244351)) (node (node (lf 8338730055520019054755) (lf 981902372551442460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691421881) (lf 954875284611039308) (lf 106115691421881) (lf 106115691421881)) (node (lf 7449960491) (lf 8191048004439824875540) (lf 7449960491) (lf 7449960491)) (lf 3416479))) (node (node (node (lf 106507) (lf 116561655423060) (lf 106507) (lf 106507)) (node (lf 103915728511147) (lf 9150611975841031946284) (lf 103915728511147) (lf 103915728511147)) (node (lf 120410416455883) (lf 9371981935014948159574) (lf 120410416455883) (lf 120410416455883)) (lf 140754200477940)) (node (node (lf 46732801155093) (lf 7084360455804573614104) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 954873084379824182) (lf 1482805) (lf 1482805)) (node (lf 6376054807) (lf 1130491477735243802) (lf 6376054807) (lf 6376054807)) (lf 3277079)) (node (node (lf 120409073868947) (lf 9371927857734559154200) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559979) (lf 9371927876426256826426) (lf 105016045559979) (lf 105016045559979)) (node (lf 1144036915530088654) (lf 1130514570432561222) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3342663)) (node (node (lf 15369347237) (lf 7527082324569524437036) (lf 15369347237) (lf 15369347237)) (node (lf 5570617411) (lf 1035945575461994582) (lf 5570617411) (lf 5570617411)) (node (lf 13503584176538449985582) (lf 7010510433512864399392) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 1143997876691730443))))) (node (node (node (node (node (lf 286725) (lf 13422878748) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 6863008545114027376684) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 1035947774485250138) (lf 13624729795) (lf 13624729795)) (node (lf 17114718415) (lf 8191210140623480274976) (lf 17114718415) (lf 17114718415))) (node (node (lf 42334217805837) (lf 126457260073062) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 1144008871808679980) (lf 103915460010125) (lf 103915460010125)) (node (lf 119860459299010) (lf 1026940568922259546) (lf 119860459299010) (lf 119860459299010)) (lf 2089211)) (node (node (lf 99516071190661) (lf 8412526029114077249560) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996995733) (lf 1144024268729729078) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609976631447) (lf 138001058578458) (lf 122609976631447) (lf 122609976631447)) (lf 3277083)) (node (node (lf 119859250946194) (lf 1116976278525526040) (lf 119859250946194) (lf 119859250946194)) (node (lf 102816351084699) (lf 9371981919621785370682) (lf 102816351084699) (lf 102816351084699)) (node (lf 193520355377184) (lf 1130525565817438282) (lf 193520355377184) (lf 193520355377184)) (lf 3244369))) (node (node (node (lf 1335443) (lf 1026915282100977708) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 7822284272944942678060) (lf 127005338427555) (lf 127005338427555)) (node (lf 125908377215173) (lf 9150539935839179931724) (lf 125908377215173) (lf 125908377215173)) (node (lf 1666396739890462770) (lf 8191246185913173721150) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647199) (lf 1117009263874179083) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 109963243241524) (lf 7449600047) (lf 7449600047)) (node (lf 1695823) (lf 1130485978969063432) (lf 1695823) (lf 1695823)) (lf 1720444884563640382)) (node (node (lf 84023517546408279781031942) (lf 900822190256504856) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 981884781439172662) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120885273) (lf 1130525562998865952) (lf 8120885273) (lf 8120885273)) (lf 3326247)) (node (node (lf 6375858207) (lf 981884780365135900) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956087) (lf 8412634137495366893632) (lf 69823350956087) (lf 69823350956087)) (node (lf 125909316706469) (lf 855785093397463048) (lf 125909316706469) (lf 125909316706469)) (lf 3424615))) (node (node (node (lf 11074117765) (lf 864791188308672523) (lf 11074117765) (lf 11074117765)) (node (lf 96768164659336) (lf 1144024268058640428) (lf 96768164659336) (lf 96768164659336)) (node (lf 98531217821735768159698950) (lf 1144026463994724428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2040053)) (node (node (lf 3288604689) (lf 1117018060974129252) (lf 3288604689) (lf 3288604689)) (node (lf 1369129474381414416) (lf 9150566944242804670516) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 16040845519) (lf 1130488178260787212) (lf 16040845519) (lf 16040845519)) (lf 2105537)) (node (node (lf 1677910025) (lf 963880281621315608) (lf 1677910025) (lf 1677910025)) (node (lf 9076653868811560468630) (lf 918844287629230138) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 1130507971483648042) (lf 121510733373595) (lf 121510733373595)) (lf 3522869)) (node (node (lf 2885984291) (lf 13422641180) (lf 2885984291) (lf 2885984291)) (node (lf 864796144299327662) (lf 8486484164185122619456) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 131407143297191) (lf 666609717644263436) (lf 131407143297191) (lf 131407143297191)) (lf 3424627))) (node (node (node (lf 1188959098322862084) (lf 918839886160166976) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102266259734699) (lf 8412679162496524402732) (lf 102266259734699) (lf 102266259734699)) (node (lf 110514207752328) (lf 1117009263874359380) (lf 110514207752328) (lf 110514207752328)) (lf 16712130775)) (node (node (lf 12013707411) (lf 83569997479960) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 837769593363054646) (lf 3959857203) (lf 3959857203)) (node (lf 5704818709) (lf 1130488178931875862) (lf 5704818709) (lf 5704818709)) (lf 3178765)) (node (node (lf 828750302635278472) (lf 8486457120597125791768) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711688377) (lf 954865382698156090) (lf 16711688377) (lf 16711688377)) (node (lf 8523604047) (lf 16845832296) (lf 8523604047) (lf 8523604047)) (lf 3408193)) (node (node (lf 55528894275589) (lf 119853881704476) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115691323553) (lf 1117004871196672076) (lf 106115691323553) (lf 106115691323553)) (node (lf 876621) (lf 855785094202769428) (lf 876621) (lf 876621)) (lf 3473791)))) (node (node (node (node (lf 548875) (lf 119852807454731) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 7822239236948668891180) (lf 1368103) (lf 1368103)) (node (lf 15235375299) (lf 125357748207716) (lf 15235375299) (lf 15235375299)) (node (lf 17248936113) (lf 8191246169420499304480) (lf 17248936113) (lf 17248936113))) (node (node (lf 112709673787525) (lf 136352864723064) (lf 112709673787525) (lf 112709673787525)) (node (lf 846771849111306380) (lf 819754095341912116) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436448843) (lf 9371981937213971415130) (lf 5436448843) (lf 5436448843)) (lf 2056413)) (node (node (lf 810731505810817156) (lf 9371756720948718764056) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759972) (lf 918834386655871030) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 1130514567479771162) (lf 135804116066455) (lf 135804116066455)) (lf 3440925)) (node (node (lf 1279039888305635340) (lf 109962705862684) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9224218816401005428890) (lf 918844288031883328) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504023779) (lf 138004682096720) (lf 15504023779) (lf 15504023779)) (lf 3359067))) (node (node (node (lf 1089541) (lf 1144008871808172043) (lf 1089541) (lf 1089541)) (node (lf 11879637157) (lf 8486367059599694495788) (lf 11879637157) (lf 11879637157)) (node (lf 117111747289221) (lf 963882477557563468) (lf 117111747289221) (lf 117111747289221)) (lf 2007219)) (node (node (lf 1433745) (lf 117654858416139) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 9150503893848021368884) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 1130494775062216712) (lf 7449747535) (lf 7449747535)) (lf 140204310388959)) (node (node (lf 118209782145171) (lf 9371783742546483036184) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669479) (lf 9371972910223507357750) (lf 135802102669479) (lf 135802102669479)) (node (lf 991257) (lf 137999715794980) (lf 991257) (lf 991257)) (lf 3309867)) (node (node (lf 4362346525) (lf 102261695397916) (lf 4362346525) (lf 4362346525)) (node (lf 96111964126363120197550110) (lf 7896161332227578953792) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 134155788124324) (lf 5903624713299868942348) (lf 134155788124324) (lf 134155788124324)) (lf 3441003))) (node (node (node (lf 13221798021) (lf 1144014369366392843) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 8412634126500250615852) (lf 1400875) (lf 1400875)) (node (lf 127007486189767) (lf 963886875604074580) (lf 127007486189767) (lf 127007486189767)) (lf 2023543)) (node (node (lf 10805715085) (lf 1117019159478976523) (lf 10805715085) (lf 10805715085)) (node (lf 1450159) (lf 9150611980239078457396) (lf 1450159) (lf 1450159)) (node (lf 6107603027) (lf 1130514566540247052) (lf 6107603027) (lf 6107603027)) (lf 3227907)) (node (node (lf 2214797321) (lf 109961364193304) (lf 2214797321) (lf 2214797321)) (node (lf 136901614297269) (lf 1026930678686318650) (lf 136901614297269) (lf 136901614297269)) (node (lf 120410684874907) (lf 1130525563669954602) (lf 120410684874907) (lf 120410684874907)) (lf 3359035)) (node (node (lf 12013838499) (lf 1117004865827602460) (lf 12013838499) (lf 12013838499)) (node (lf 1144019321196298414) (lf 1026926275271098432) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1071983720075411622) (lf 882806691430170636) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408249))) (node (node (node (lf 110511187370117) (lf 981890277923356683) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055131685) (lf 9371909854331165917228) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 9150566962934502342742) (lf 1663051) (lf 1663051)) (lf 17114783927)) (node (node (lf 14161207443) (lf 6862963498122637312024) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 7822284278442500816950) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269653364932) (lf 1130507970141470742) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3211535)) (node (node (lf 50031738724379) (lf 8043744270026546003992) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 8486466146488078221370) (lf 1531963) (lf 1531963)) (node (lf 105785658223678075989245982) (lf 138001460625470) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3547567)) (node (node (lf 12148056227) (lf 125351439925276) (lf 12148056227) (lf 12148056227)) (node (lf 9445602264933595545760) (lf 1026937276695609428) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 630829) (lf 7010510428015306260502) (lf 630829) (lf 630829)) (lf 774702701744422923)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7113768971) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 7084387488397454164012) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111478853827) (lf 1117019164847833190) (lf 117111478853827) (lf 117111478853827)) (node (lf 17181819056) (lf 891817192172601406) (lf 17181819056) (lf 17181819056))) (node (node (lf 112159850864772) (lf 1026932871938015243) (lf 112159850864772) (lf 112159850864772)) (node (lf 3288719399) (lf 7896071253637961613364) (lf 3288719399) (lf 3288719399)) (node (lf 121509793849541) (lf 9150621013826612281444) (lf 121509793849541) (lf 121509793849541)) (lf 2105533)) (node (node (lf 954862087250813060) (lf 7822239225953552613400) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857885867424645268) (lf 8412670160794827784246) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108003719927611542) (lf 1130534358689366042) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3244321)) (node (node (lf 2214846487) (lf 94565113888796) (lf 2214846487) (lf 2214846487)) (node (lf 12685107373) (lf 1026930679088971840) (lf 12685107373) (lf 12685107373)) (node (lf 15504007331) (lf 5534689829625983565832) (lf 15504007331) (lf 15504007331)) (lf 3490139))) (node (node (node (lf 4630585349) (lf 109963243479092) (lf 4630585349) (lf 4630585349)) (node (lf 11879637129) (lf 918844286689706028) (lf 11879637129) (lf 11879637129)) (node (lf 8412634141899923931268) (lf 9371927886321861476428) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2023603)) (node (node (lf 1695919) (lf 1026940568519524363) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 9150539922645040398388) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 1130512367248523272) (lf 6375989319) (lf 6375989319)) (lf 9445881521099733975230)) (node (node (lf 963870386017198214) (lf 7896071238244798824472) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015642742935) (lf 900825491073138746) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275530) (lf 1130507971215212582) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244337)) (node (node (lf 106113677861009) (lf 105560230330396) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691405487) (lf 9371900858127027437632) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731273252903) (lf 6493920523659648335884) (lf 57731273252903) (lf 57731273252903)) (lf 3162479))) (node (node (node (lf 581639) (lf 981886979388424203) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 9371864818334892130348) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127008023109831) (lf 981901274113589332) (lf 127008023109831) (lf 127008023109831)) (lf 8121147447)) (node (node (lf 11879587985) (lf 139646433312779) (lf 11879587985) (lf 11879587985)) (node (lf 1450157) (lf 1116991671688314932) (lf 1450157) (lf 1450157)) (node (lf 14295916739) (lf 1130493676355878932) (lf 14295916739) (lf 14295916739)) (lf 3350935)) (node (node (lf 88520954929289) (lf 7896125281440327368728) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416639129) (lf 1144024268998164538) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956382669815962) (lf 138000521101360) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3506491)) (node (node (lf 15235080355) (lf 116555346771996) (lf 15235080355) (lf 15235080355)) (node (lf 175926223028256) (lf 1116998268758081600) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500755045) (lf 909804097522712588) (lf 66527500755045) (lf 66527500755045)) (lf 3539321))) (node (node (node (lf 13490069641) (lf 105560230330379) (lf 13490069641) (lf 13490069641)) (node (lf 3288702989) (lf 9371927868729675431980) (lf 3288702989) (lf 3288702989)) (node (lf 99740291179273090748661770) (lf 9150611998930776129622) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 9372063017957162926262)) (node (node (lf 1220629) (lf 7895981166252251250712) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 864791191127326774) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 1130525562327777302) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3326223)) (node (node (lf 85231410240267290920763402) (lf 9150548914451132366872) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814563866) (lf 8486484160886587736122) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 139652943790294) (lf 1130512371275055172) (lf 139652943790294) (lf 139652943790294)) (lf 3227975)) (node (node (lf 125906229436579) (lf 136347495776284) (lf 125906229436579) (lf 125906229436579)) (node (lf 4765294659) (lf 1144030867007455316) (lf 4765294659) (lf 4765294659)) (node (lf 69826438324271) (lf 828750302701420570) (lf 69826438324271) (lf 69826438324271)) (lf 109961363521547)))) (node (node (node (node (lf 1597573) (lf 819749693805658123) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 837764095804915756) (lf 15503515811) (lf 15503515811)) (node (lf 125908377182403) (lf 1144050658216755320) (lf 125908377182403) (lf 125908377182403)) (node (lf 974899) (lf 909834889216999492) (lf 974899) (lf 974899))) (node (node (lf 253969) (lf 1026937269984591883) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 918844287226576948) (lf 4228243499) (lf 4228243499)) (node (lf 112713499443340) (lf 9372063007504822370404) (lf 112713499443340) (lf 112713499443340)) (lf 1153058959936684220)) (node (node (lf 84022336846697872777953286) (lf 819738702179123224) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578646) (lf 8412679167994082541622) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120885333) (lf 1130507970812559392) (lf 8120885333) (lf 8120885333)) (lf 3211559)) (node (node (lf 4228112411) (lf 1026919677798285340) (lf 4228112411) (lf 4228112411)) (node (lf 864795044787683500) (lf 1144024269400817728) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 7047258149) (lf 828744803935240200) (lf 7047258149) (lf 7047258149)) (lf 3342687))) (node (node (node (lf 10000343173) (lf 98965107064884) (lf 10000343173) (lf 10000343173)) (node (lf 12416491657) (lf 1026930677746794540) (lf 12416491657) (lf 12416491657)) (node (lf 12027664488512300269574) (lf 9371972922318135263308) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1859795)) (node (node (lf 5435957261) (lf 1144034160575987723) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681342992) (lf 8486466143189543338036) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972619) (lf 137997836943368) (lf 14966972619) (lf 14966972619)) (lf 2105599)) (node (node (lf 13745439023113) (lf 9150449835259330035736) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 8043645209526441345082) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287405265141786) (lf 1130525563401519142) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3391797)) (node (node (lf 12886220944) (lf 116561655005212) (lf 12886220944) (lf 12886220944)) (node (lf 105015911309487) (lf 963875880487796800) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407143526567) (lf 7305577262904345001996) (lf 131407143526567) (lf 131407143526567)) (lf 3342703))) (node (node (node (lf 1630343) (lf 102261695397899) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 8486457131592242069548) (lf 102816082665643) (lf 102816082665643)) (node (lf 8486466157489704943750) (lf 9150611997831264501844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7986798679)) (node (node (lf 5570207763) (lf 954846689523630104) (lf 5570207763) (lf 5570207763)) (node (lf 1450129) (lf 7822257256844736544822) (lf 1450129) (lf 1450129)) (node (lf 14430134419) (lf 1130512368053829652) (lf 14430134419) (lf 14430134419)) (lf 3227913)) (node (node (lf 101715631349897) (lf 918817893981454360) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115288703129) (lf 9371864826031473524794) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826911) (lf 138002266783818) (lf 1826911) (lf 1826911)) (lf 3277119)) (node (node (lf 1351717) (lf 1026938369496236060) (lf 1351717) (lf 1351717)) (node (lf 106115691421857) (lf 963882483865796684) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181262891) (lf 828750302298767380) (lf 7181262891) (lf 7181262891)) (lf 3359103))) (node (node (node (lf 221195) (lf 117661167050838) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 9371972904725949218860) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410282221763) (lf 1117010363385987158) (lf 120410282221763) (lf 120410282221763)) (lf 1153058410315284664)) (node (node (lf 46732801187861) (lf 900818891721572376) (lf 46732801187861) (lf 46732801187861)) (node (lf 169328347856932) (lf 963880283634581558) (lf 169328347856932) (lf 169328347856932)) (node (lf 5839052823) (lf 1130493676758532122) (lf 5839052823) (lf 5839052823)) (lf 3293463)) (node (node (lf 12483518610) (lf 1026904285038542872) (lf 12483518610) (lf 12483518610)) (node (lf 105016045559963) (lf 1026922976736215098) (lf 105016045559963) (lf 105016045559963)) (node (lf 778321) (lf 138001997496390) (lf 778321) (lf 778321)) (lf 3195211)) (node (node (lf 12148056197) (lf 7822230229749414133804) (lf 12148056197) (lf 12148056197)) (node (lf 13356277955) (lf 117661166813270) (lf 13356277955) (lf 13356277955)) (node (lf 13503584176538181550126) (lf 855785095008075808) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 94560953008139))))) (node (node (node (node (node (lf 548869) (lf 116553869918219) (lf 548869) (lf 548869)) (node (lf 125905692565637) (lf 7084369473998944649260) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161600707) (lf 1117012567778066522) (lf 14161600707) (lf 14161600707)) (node (lf 17114718383) (lf 855771897110446112) (lf 17114718383) (lf 17114718383))) (node (node (lf 80999653353768227677749252) (lf 126457259802635) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846773498580123812) (lf 9372062976718496792620) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 119860593516738) (lf 9150612001129799385178) (lf 119860593516738) (lf 119860593516738)) (lf 2056411)) (node (node (lf 117108257235077) (lf 8486313005409049673752) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 7896125297933001785398) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 1130507970409906202) (lf 118211661586583) (lf 118211661586583)) (lf 3293467)) (node (node (lf 18143888236565) (lf 1143997876692402200) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227824150620029098) (lf 1116994970223198266) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859683) (lf 1130534361910591562) (lf 1859683) (lf 1859683)) (lf 3342673))) (node (node (node (lf 1597587) (lf 94567060553772) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 7896071249239915102252) (lf 127005875298467) (lf 127005875298467)) (node (lf 117111478853765) (lf 8043744298613848326220) (lf 117111478853765) (lf 117111478853765)) (node (lf 2023669) (lf 999903577189777470) (lf 2023669) (lf 2023669))) (node (node (lf 647215) (lf 1144030862041055243) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 1117002670831239220) (lf 11879702699) (lf 11879702699)) (node (lf 5436465227) (lf 1130488177992351752) (lf 5436465227) (lf 5436465227)) (lf 1720444884563509310)) (node (node (lf 100615582834835) (lf 8412553050711841521688) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091735) (lf 9371927874227233570870) (lf 105015777091735) (lf 105015777091735)) (node (lf 991317) (lf 1130534359092019232) (lf 991317) (lf 991317)) (lf 3162411)) (node (node (lf 1318945) (lf 100062672109596) (lf 1318945) (lf 1318945)) (node (lf 69823350956063) (lf 918839884214009920) (lf 69823350956063) (lf 69823350956063)) (node (lf 134155788370116) (lf 101164197412872) (lf 134155788370116) (lf 134155788370116)) (lf 3228009))) (node (node (node (lf 13221601413) (lf 109963377696822) (lf 13221601413) (lf 13221601413)) (node (lf 101166211170440) (lf 7822338316140471222316) (lf 101166211170440) (lf 101166211170440)) (node (lf 118210990497987) (lf 9372062994310682837068) (lf 118210990497987) (lf 118210990497987)) (lf 2007269)) (node (node (lf 5436088337) (lf 1144039658738401380) (lf 5436088337) (lf 5436088337)) (node (lf 11879702701) (lf 9371927873127721943092) (lf 11879702701) (lf 11879702701)) (node (lf 1513254010252525584) (lf 1130494775330652172) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3162371)) (node (node (lf 18143619751945) (lf 981894680130830360) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288719541) (lf 954873084648259642) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245066955) (lf 1130512369530224682) (lf 122610245066955) (lf 122610245066955)) (lf 3359031)) (node (node (lf 2886000675) (lf 136352864600092) (lf 2886000675) (lf 2886000675)) (node (lf 1144019871287689398) (lf 981890278997311552) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 135805189808295) (lf 8781316788803793485836) (lf 135805189808295) (lf 135805189808295)) (lf 3539315))) (node (node (node (lf 1188963496839159814) (lf 918839882200645643) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 102266125508770) (lf 8486466138791496826924) (lf 102266125508770) (lf 102266125508770)) (node (lf 110514207752328) (lf 1144030862041235540) (lf 110514207752328) (lf 110514207752328)) (lf 16712130743)) (node (node (lf 14161191059) (lf 1116976278524887064) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 9150422830154240180278) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 1130491477466808342) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244301)) (node (node (lf 828750302635262088) (lf 954846691000483864) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 136902151184537) (lf 9371900854828492554298) (lf 136902151184537) (lf 136902151184537)) (node (lf 8523603999) (lf 138004682702958) (lf 8523603999) (lf 8523603999)) (lf 3440961)) (node (node (lf 10773132750418740527108) (lf 1117012562409111580) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 141300197744801) (lf 1144026468960944204) (lf 141300197744801) (lf 141300197744801)) (node (lf 876589) (lf 999880487445594132) (lf 876589) (lf 876589)) (lf 3506559)))) (node (node (node (node (lf 286739) (lf 125353386082332) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 8412535047308448284716) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 1117018065336205412) (lf 1613893) (lf 1613893)) (node (lf 2097390) (lf 999887085186564128) (lf 2097390) (lf 2097390))) (node (node (lf 112711552868493) (lf 139651399606398) (lf 112711552868493) (lf 112711552868493)) (node (lf 846773498580074636) (lf 900822192135553076) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535388921869) (lf 1117012562409242714) (lf 44535388921869) (lf 44535388921869)) (lf 2056381)) (node (node (lf 954846693886673028) (lf 6863008534118911098904) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002857885867424759956) (lf 9150503894947532996662) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951430) (lf 137999044706330) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3473693)) (node (node (lf 1279038238836817932) (lf 918828887084204060) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9224227823600260169882) (lf 954873085050912832) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369789635) (lf 138003608305758) (lf 15369789635) (lf 15369789635)) (lf 3391835))) (node (node (node (lf 872488965) (lf 819754091852234763) (lf 872488965) (lf 872488965)) (node (lf 12416508069) (lf 864785693569187884) (lf 12416508069) (lf 12416508069)) (node (lf 125907840311429) (lf 9150548943038434689100) (lf 125907840311429) (lf 125907840311429)) (lf 2056439)) (node (node (lf 1695889) (lf 1117010364392734806) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 7896161325630509187124) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 1130496974085505032) (lf 5302214727) (lf 5302214727)) (lf 140203773386943)) (node (node (lf 819738705199775878) (lf 900825488791437336) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802102669463) (lf 1116992771199942710) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 1130525563267301412) (lf 1794139) (lf 1794139)) (lf 3326251)) (node (node (lf 4362346521) (lf 109964048203804) (lf 4362346521) (lf 4362346521)) (node (lf 96114251527134608856825886) (lf 8412670166292385923136) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1892455) (lf 6051198665889813790732) (lf 1892455) (lf 1892455)) (lf 3457387))) (node (node (node (lf 73735) (lf 864793387331960843) (lf 73735) (lf 73735)) (node (lf 32438747504683) (lf 8486421102795223040044) (lf 32438747504683) (lf 32438747504683)) (node (lf 127008023060679) (lf 9150548947436481200212) (lf 127008023060679) (lf 127008023060679)) (lf 8523817079)) (node (node (lf 11879456909) (lf 136348502524010) (lf 11879456909) (lf 11879456909)) (node (lf 12953460911) (lf 9371972909123995729972) (lf 12953460911) (lf 12953460911)) (node (lf 6107619411) (lf 137998105182220) (lf 6107619411) (lf 6107619411)) (lf 3252619)) (node (node (lf 88520954929301) (lf 1117002668952191000) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953526455) (lf 1035937877941076026) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675210) (lf 1130534359763107882) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3391803)) (node (node (lf 15235063971) (lf 963886874261880860) (lf 15235063971) (lf 15235063971)) (node (lf 1581121) (lf 9150611986836148224064) (lf 1581121) (lf 1581121)) (node (lf 1108012517094375590) (lf 909828289194442764) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424633))) (node (node (node (lf 13490004101) (lf 1026926277217255488) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131661) (lf 8412697176895033917484) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979623499) (lf 9371927891819419615318) (lf 58829979623499) (lf 58829979623499)) (lf 16577781975)) (node (node (lf 12013756563) (lf 900814493674995736) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 7896071254737473241142) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364884) (lf 1130512368188047382) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3244303)) (node (node (lf 50029859659795) (lf 8412679151501408124952) (lf 50029859659795) (lf 50029859659795)) (node (lf 34638576050203) (lf 963872581952913466) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612375) (lf 1130525565012131902) (lf 140202699612375) (lf 140202699612375)) (lf 3227973)) (node (node (lf 15369281699) (lf 1117018059967332380) (lf 15369281699) (lf 15369281699)) (node (lf 9445602264933595480224) (lf 1035944475950366804) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1957999) (lf 855785094336987158) (lf 1957999) (lf 1957999)) (lf 864774695634010123)))) (node (node (node (node (lf 1106053) (lf 136347495137291) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109417990) (lf 900822191598682156) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907571876035) (lf 1144040762612105318) (lf 125907571876035) (lf 125907571876035)) (node (lf 17181819056) (lf 104465953325118) (lf 17181819056) (lf 17181819056))) (node (node (lf 918828891648401540) (lf 1035940071326973963) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228259887) (lf 8043645206227906461748) (lf 4228259887) (lf 4228259887)) (node (lf 112713566560397) (lf 9371981942711529554020) (lf 112713566560397) (lf 112713566560397)) (lf 2007261)) (node (node (lf 1237015) (lf 7896026202248525037592) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 954863183674900534) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 1130494776672829472) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3178789)) (node (node (lf 4228128799) (lf 1116987273641295900) (lf 4228128799) (lf 4228128799)) (node (lf 12953559221) (lf 1035937878343729216) (lf 12953559221) (lf 12953559221)) (node (lf 1035953273856082082) (lf 5903624711100845686792) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3539291))) (node (node (node (lf 2483134469) (lf 963869282075574283) (lf 2483134469) (lf 2483134469)) (node (lf 12416508041) (lf 954873083708735532) (lf 12416508041) (lf 12416508041)) (node (lf 8412670170696942895236) (lf 8486529206778466173004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2056419)) (node (node (lf 113261375783046) (lf 119853881704459) (lf 113261375783046) (lf 113261375783046)) (node (lf 16040452263) (lf 9371900851529957670964) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 1130514566271811592) (lf 7449731143) (lf 7449731143)) (lf 9445881521099197104318)) (node (node (lf 963870385950048390) (lf 8043645190834743672856) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505322663) (lf 7527136375461634375738) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275482) (lf 1130512369261789222) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309873)) (node (node (lf 105563922038928) (lf 1116998268757737500) (lf 105563922038928) (lf 105563922038928)) (node (lf 140200686117051) (lf 8043744292016778559552) (lf 140200686117051) (lf 140200686117051)) (node (lf 61029808136231) (lf 828743704692031500) (lf 61029808136231) (lf 61029808136231)) (lf 3244399))) (node (node (node (lf 1122439) (lf 1026922976333217803) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 7896161321232462676012) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7896134315035445444742) (lf 9371927890719907987540) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8523800679)) (node (node (lf 792721505079361672) (lf 1144050653250650123) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12953460909) (lf 1144013269855191092) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 1130494775867523092) (lf 14295916691) (lf 14295916691)) (lf 3449251)) (node (node (lf 101715631349911) (lf 8043699234030272217112) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711622839) (lf 8043699252721969889338) (lf 16711622839) (lf 16711622839)) (node (lf 14832853205) (lf 1130525564072607792) (lf 14832853205) (lf 14832853205)) (lf 3522875)) (node (node (lf 12013887651) (lf 1117009263874179100) (lf 12013887651) (lf 12013887651)) (node (lf 1441187619047604256) (lf 1144019866924957760) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 197919140266084) (lf 5903633724897170210836) (lf 197919140266084) (lf 197919140266084)) (lf 3187075))) (node (node (node (lf 13490135177) (lf 1116998268757737483) (lf 13490135177) (lf 13490135177)) (node (lf 3020201997) (lf 8486529189186280128556) (lf 3020201997) (lf 3020201997)) (node (lf 99740291233317385788735498) (lf 9371972927815693402198) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2039929)) (node (node (lf 29139004497941) (lf 8412490000317058220056) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824099) (lf 9150449851752004452406) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 137998776467478) (lf 1761367) (lf 1761367)) (lf 3162391)) (node (node (lf 85232590831888008332066826) (lf 9371909843336049639448) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414162721943142426) (lf 981886980462428218) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 139652943790286) (lf 138001863278660) (lf 139652943790286) (lf 139652943790286)) (lf 3260743)) (node (node (lf 12148121765) (lf 139646433312796) (lf 12148121765) (lf 12148121765)) (node (lf 5033730115) (lf 981902379933450326) (lf 5033730115) (lf 5033730115)) (node (lf 69826438291535) (lf 855785094605422618) (lf 69826438291535) (lf 69826438291535)) (lf 83569997447179)))) (node (node (node (node (lf 1204359) (lf 864785690750451723) (lf 1204359) (lf 1204359)) (node (lf 12282355879) (lf 9371783753541599313964) (lf 12282355879) (lf 12282355879)) (node (lf 117111747322053) (lf 7896161338824648720460) (lf 117111747322053) (lf 117111747322053)) (node (lf 811091) (lf 107764488208452) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 1035944469373550603) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 963880283500363828) (lf 7449468971) (lf 7449468971)) (node (lf 120960038027404) (lf 1117019159479009382) (lf 120960038027404) (lf 120960038027404)) (lf 2089087)) (node (node (lf 84023517438318590189256710) (lf 9150404799263056248856) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091763) (lf 8486466144289054965814) (lf 105015777091763) (lf 105015777091763)) (node (lf 5839167513) (lf 1130512368859136032) (lf 5839167513) (lf 5839167513)) (lf 3227943)) (node (node (lf 6375596059) (lf 98963160465436) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 7822338327135587500096) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 7010438362724686807048) (lf 57731139018789) (lf 57731139018789)) (lf 3490145))) (node (node (node (lf 11074084997) (lf 1116991671687872523) (lf 11074084997) (lf 11074084997)) (node (lf 12416589961) (lf 1035937877001551916) (lf 12416589961) (lf 12416589961)) (node (lf 12027736546106338197510) (lf 1035940071595622476) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1859763)) (node (node (lf 2214731785) (lf 1035953265466703883) (lf 2214731785) (lf 2214731785)) (node (lf 1369121227842879504) (lf 963869283418030132) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16040714443) (lf 1103463281961631756) (lf 16040714443) (lf 16040714443)) (lf 17249067201)) (node (node (lf 1677910037) (lf 9371810764144247308312) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 8412580091001303466042) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350219) (lf 1130534359494672422) (lf 122610379350219) (lf 122610379350219)) (lf 3424565)) (node (node (lf 105563922038928) (lf 117661166649372) (lf 105563922038928) (lf 105563922038928)) (node (lf 140200551866551) (lf 9150548936441364922432) (lf 140200551866551) (lf 140200551866551)) (node (lf 127008828350631) (lf 7453151215494289850380) (lf 127008828350631) (lf 127008828350631)) (lf 3482023))) (node (node (node (lf 1122313) (lf 1116994970222805003) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 954857686116761644) (lf 102815948431523) (lf 102815948431523)) (node (lf 110514274869385) (lf 9371972926716181774420) (lf 110514274869385) (lf 110514274869385)) (lf 7986798647)) (node (node (lf 1812127763) (lf 963853888912588824) (lf 1812127763) (lf 1812127763)) (node (lf 12953460881) (lf 7896044233139708969014) (lf 12953460881) (lf 12953460881)) (node (lf 14698569923) (lf 1130514567077117972) (lf 14698569923) (lf 14698569923)) (lf 3260681)) (node (node (lf 720660063086346376) (lf 9150503878454858579992) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12416622745) (lf 8043735281518988918842) (lf 12416622745) (lf 12416622745)) (node (lf 6376087639) (lf 16845832272) (lf 6376087639) (lf 6376087639)) (lf 3309887)) (node (node (lf 55528894275619) (lf 1035945568885194780) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691389105) (lf 981896882375311436) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030076604459) (lf 720657309608706068) (lf 61030076604459) (lf 61030076604459)) (lf 3383707))) (node (node (node (lf 352267) (lf 125357748158471) (lf 352267) (lf 352267)) (node (lf 103915460059301) (lf 1035922479409578028) (lf 103915460059301) (lf 103915460059301)) (node (lf 981897982156300482) (lf 1144031961552863318) (lf 981897982156300482) (lf 981897982156300482)) (lf 1153058410315284664)) (node (node (lf 99516071190675) (lf 7527082313574408159256) (lf 99516071190675) (lf 99516071190675)) (node (lf 169328347856916) (lf 1026930678417883190) (lf 169328347856916) (lf 169328347856916)) (node (lf 47834326425623) (lf 1130494776270176282) (lf 47834326425623) (lf 47834326425623)) (lf 3326231)) (node (node (lf 14631002258) (lf 9150611964845915668504) (lf 14631002258) (lf 14631002258)) (node (lf 103916399583387) (lf 9150611983537613340730) (lf 103916399583387) (lf 103916399583387)) (node (lf 778273) (lf 1130525565549002822) (lf 778273) (lf 778273)) (lf 3244363)) (node (node (lf 15369412773) (lf 8412526040109193527340) (lf 15369412773) (lf 15369412773)) (node (lf 13624713411) (lf 1117010368754810966) (lf 13624713411) (lf 13624713411)) (node (lf 17114718439) (lf 101165808025632) (lf 17114718439) (lf 17114718439)) (lf 98959536390155))))))
set_option maxRecDepth 524288 in
private def p32247 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18dc342868b062e0ea41d088d317ae3ef4682822f04720d6c1b18cff1a060fbc56b8987063209bc6728cc5025e03340228f05004a025c669820b01f6169c2158c669f7b18a431d86370d0a33f473a8fbb95ae078c2d48c9a9f730b6c1f54fb783c616a45944fb58c5218ec31b862f0d0a2cc419f8345045e16a42f58c9a9f670dcc17382e51f593ec611f823d1a0609b467e4fad9f5a3ebe7868d068307038c0c14fad8d0a1a247d48f0d079234147d5c34f06b62a327d4c2b905563cfa7d3c2e707520dca782c0cd1e091f763ef87dd1dc13e9668085df1a193bfe0688efe9c8339046534fa38d1618627d0c6370c5e1a147cfc5cf0c153e7626285769de33cfc7788ef49f370fe400a4f898d0a1a2419383cc9e8b032c7a24f838d0a1a247c44ce79f0633940c98ce69e4f02a479387289f331f5c3934f978d0e352473b8d469e6f0ac4344826504d209ac0e08f369f2b02a47a58f0e9f271f2438f4f918f921b727c7c687096612dc69c8e771a6d3e3602880a91e9a0492364c6c90e620b0a7c5c7df0e993e261e4834f07993e1e344868506c60d541e34f859dba19e27c1c195033633ea7c0c7291ea20afa76fcedf0cf13dfe69c85b71af53df618b8f0e9ef735f47ac8d889ef30a647ab4f7780fe014c0e38f5f1eeb095c38e8f738fb21ca27a5cf4b0e3d3dc60298f5e9eb313047ac4f6f8dd61f5c3724f6d808e025a7a2c03b01251b563bd80a90daa1bd2369c71b0e461b2436986db0ef23d127b5c6ef01511b3e05486eb0dde1b2436786db0eea3d167a280649ed302a421f86ef1ecf1f243ba4f658e461e6c3bc4f6380a6015469b4f61838209a27afc1c704253d761fc850108893d6634386851eb13d6e01282689eb3142c2bd4f5781521bac3648731057d3d5673b8d7e9ea70184001811c9ea31f643994f499e9202a27a7c7c90df13d3637c8f4b8f921bba7a4c6f11cca047239bc6d30e6d3d1e0cd819f19e93d16003843e9e8701f403f8d008def1f5c37b4f4180a200cc05f81411e0f01840548f070db51c163dc87049e7f1a2c3084efd8d1e1a2c3448685019a3bf279ec68903a209a279dc6890d0a0f7c79cc325078d3cce18b83cf1e653cde14a80530d121a140548f090dde0f3c36783c70e3e0c5c1084f199e321c6a79ac2b506813cce15e8e6f04213cc63eb871a9e5f1f643804f2d839609a23b8c7d70ee13cae2548055033e02a437786cf0eea157c21e4f2981521c04793c7d90dd93c96344868505560f941e44eff8d1e1a2c34486851dfd3c0631d862f00b2016c1a08f009e471a2434283e107913c8602280929e3f1bec3dc87209e3b04740308f1b8dee3c663eb86da9e2f0b6c1f84f118d123c4278ac6d30e451eae3ed87aa9e271c8c05486d30de53c2e34486871e153c4615882649e1f071c1084f0d8d121a1c0c04f0b81d20612784c2bd01521cc4783c7d70dd53c1602180929e071a1c25a84b11b0239dc6c34f018d121a1405883cc9dff02b40698efd87e20f2277dc6890d0e061277cc4c10af538ee3278e3a9def1a2c3074ef58d121a14779c2b907913bc63458eef85b61862776c6bd0bfe1aca75bc649083e156c27641d59d6e1d320e9c1d303aa190a775c2db0d8a1862774c07102c93b9e1b986230a6d3b9609583409dc705b40c54ee18c9e1a9a750cea10e993b7e17f8edd8f9a1cf63ed873c9db3192c76c46d78f9e1b5c3b383d29db71b243c184c69db30ba41874ed78d823b563338e9e9da7199c32286c306a619fa33ec6450d8219f2768c6450d8219ea767c62305fd3b360d6818b1d97192407a84ee8db31b643b14ec98ed20f52763c4cd0a6d3b1632d86a69d8706bc1ea4ec18db21d8c1ea4ebf87aa0c7475ec7630e8f1f7c3a34ebb835a0f5239fc73f07aa1b5c3b34eb98fba3ade3ef873a9d6b0b8c17f4eb380ee11a2758c64905d604241874eaf8cca3ab6361864506ca19fa3e2c7c50c493aae386878b8fa21e2a3c6c78d0fbe1c22754c0f101de190a753c7950f421d52752c7df0f193a8e3c68ea18fbe1f2a74fc6450cf53a7636b874b06393a6e344838907160bdc1314e999d26190a74bc70d1d2b1f4439f42cf85be0b3c05b4e93804a009c2cb4e9183b20acc1314e8f85620982746c2af04c53a2e2ad842b09353a2632385a69d0f196c1d2831a9d0b006401384329d070e2473581cb1d030ac41314e7f839609fc1304e7d876e0e2273dc50b0a0603ca73cc30701ca0432721c4051c8539de25d8405090d39d6325835b072e0c32739c0e1021939c615f8e6f8e3639b63eb8730871b1a241ca838c9cd71a241c647598fae1d62734c05d08b219bc22b4e678eee39963dc86fa9cc70e4c175830c9cc302cc0154e5f839a073c32145118cde144402e84bb08b1397602e84bb08ad396e25e84869cb3183c30c82ad1caf131405b4e558c6218f428946838d861a0a340c6630d01394e2b085849ca303840874e4f815606f2726c6450d05392e32286610cfd392634286891711391e3b887d70f05391607f81f10055390e25d847e8a2f145c31985109c8332dc2998cba8413192c0ff85ac83eb08240fa802a8f471f6c3d14e3f8c8218cc1aa8223068138f62e28e309c7719e435287cb1c731f7c3ee4e3781e205fa71ac4d509ae00aa719c2e707420dc2718c1d1055e08aa717c55f099e14d2716c5211721) (ReplayFast.packedGroup 6 0x1a245788bcb07522cf27d0c04f1f413eae7c8873480cf013c0334fa180660182698cd4f04ce34c27c3c5c50c153dde1528d4e9ea70f441614f1d809e3d4c3cd87230422003c0028f1c9ea7013c37086fd1ea53c0e25c8f029e973d2c10b4f758d0e1a143448b2707462b823aec7b90eb91cb63cd872c9edf0ab43054f619ec23452133c1cb04cd3d861b78d4e8edf1f243b74f3d8ec21dea79cc68904fa0992383c79b0e0d3c867b780a89e131bb40544ef1855a183a66dc6850d123ce2133c68904f2099a66ac02f00623354660828319b53b067c886e69ceb037c08e4e6d86de0952724c4cf0abe14da694c2ab079133f603f825499a7180477b4bd78d122bd23a7c7e10e2b1f6c3a741b3809e02fc0ca81b3023a3d3c38a46e98ec21ba2141c0cf05063c825a0c7cf0ecd2bd60e882af04d12b965728909156603e44cf4ae595ca03dc07d89d495cb259c07e88e491a733d43508cf890b7193c33c478f8fb61e3a3a6cec10e991f3e3e887ce8f131bcc05447279e16341236cc7db0f1118a609d82fe8ad70b9417f41839e1a334c3448d0715ca060c1e786d91f5639220c1c18319a6341c572885b0c52340c14b868f0d16234c1f5856b1a023d0c57a828719fe08f40e38ca704ae03043938e6d057915ae3148f870ad5234e34488d295cb15ac3148d0319a6341c14b8183062e087c67f8f8700a634047a181c71eea3c3a2b5ccd30c52060c572856b19fd2b96683868f0d0a1a2c3448f3d15ea2b9450e8a85074628bc1a783ea95cb1a3c5724af59a0e1a3c42d8ae5850e08bc68248d38db22d0242dc6850d122bd450e456b8c52334c347868b041a15ac1e783eb069e0d941b186291a06334c68382970306216c2fb871b0fae1cc415e80c91a1d216e42d86291a06334c683829703061a3c342868907520c6454288d319423394097802504d234041438f7703f6344c2ea8c9a90b718a46818cd31a0e0a5c0c1868f0d12287442d8ae5170e0c64672812f004a09a468082871eee07ec68985d516f915ae67f86291a06334c683829703061a3c344856b19f62f5c7248a1d10ba2d041d28ae50bee341438f83550f921cac12c8d0104d2072c14780cd036d2f5e2b58cfb19a633fc3148d031a0e060c31d862f0db20cf41aa8bd7017206da5ebc6d9062e0a5c73885f780a61a2478782111ec234022b5ccd319fa33fc02986291a06341c14b81830d0e1a14344819707a203145a08875178e2f5c15e8f0907521cd4252856b0f92344438f8f59042e3e842fb8d1499fb33fc683863b0c5e1a24672834506321b645724cd38c523bc2598c3df1a0918a616d81830c5221667d486850d120f22314c2d50c52341c42c8685150a0e8c16d8a2e8c53216431d862f0d0a3c2c6698233068a18a436c82d115eb2a141d48a108db31a1436c83a107522f5a36cc68516620e8c57a46298c6e18a466982390b523c2c31d862f04660d146948d7119fa1b642ce8b288db3216415d82e70db20dca67ec2db05aa28ba36cc3d30db21d32669cf0b10b218ec3178685067e334c1688a8519fa2842669c63b0c5e0cfc42c868519a62bd45eb8cfd87523562669c63b0c5e0cfc42c86851ab20e8c1d08b3090b31a2416a8a1c83071a14344885903063ea4669418390b2060c72486290c7618dc3448f0d1a0e341411c8cfd0b522df40f18a931cea0d245a08fab874a2b9242ccf0d10b13e0e76e82fc90b3341468181831f06341c7d6885919fa09b46808f8785663cfa42cc1831f06340c344826b045e08f465380c11f5633fc6838d03052e1a2442e88591c923e1c6804fad852e1a240c1885d10b2392413582651a0209b47d88cfd194e08bc0608cff1f0f071c12d872b0e521f243ec871f0e663c3c1d282c29f0709ac3448f111f523c346808d051f0e3c8c7c48fb1125233ec6728141194d060e78681829aa31a14669c2db0791060e0c18d04859719642b186a68307060c7d48f828307334c0c18fb30e9a1f7c3b182cb1aa23eb411c8d2907a63eea7d6c1831ab10b2e66981831a0e09ac1658d451f661d343ef873b04da3eb47dac2e505f9334e7868cd285971a241654fab8396099a127c6850d12093a669c31703061a143448d07049f3ea41e6418384d61a3c342868b0d120e7c1278183062e0ea41d088d317ae3c34680826704ca00940e882a719fe0fac18c8363025e3392165c267004a3bea0c1c24f073e3ecc3a687df0e7609ac347863b0c5e1a2c34481831f560e8c6698fbd1e160cfc57a83eb059609946a14fab849e0e7c7da8f0b1f79334e31486371f560d3c1a48a9b05fa07742d48cd29f5718a431b8af51f560bf40ee8fb68307093c1cf863b0c5e060a7d9c63b0c5e3ecc1cf824f06ee0b9c0c1c2e51f7a3c2c7da83a31f7e060c1178fab068a2bd20c1cf0b0d1e18a4343863b0c5e1a2419f8a8d03060c3a7dfc63b0c5e3efc7d58e75067e2a327dfc68f0c5218ec54d8af506920c327dec26b0d161a246808265130f0a9c137c2b30c29093e1278f0d04de261c1d18fbd1a0a3ec41178239194e33fc681804f01821b2678786c90e353ef667e8d051f7718a431b85a919a62bd459481e31f55334e1a783491536078c5e649878c5218dc3428b31130e33f466983491f75334e34786290c7618dc342830d1f75261e682868b0b4f08e430c426f9e1a0e7c135868f0c52)) (q (ReplayFast.packedGroup 6 0x391c0d94171818212bc367416f82e6361403e804f1b12030c253816f05220ab415c82b31aae35bc6a6819d04e23d5a0b7c1731b12030c02786850d1205bc0b88d4d0d8e028c0ce8f47032635bc69283cd07923c9418b8335079e355c3648d3c8d8f1a1430585af02e6361425380c300fa013c34482591ade0f343638d531afe3e1c69e829b1f61354e253804f07f210fa12cc6850c1616bc25380c300fa013c14e80a90dda1bbc3ec87c90e021ca43ba871f08e206cc6bf8f871ebe34f20d9c04f087d05c6345868904ca09a401080b705b218620b7c1731b0a362405784c31afe0fe412c8d6f02de35340b88f891e8d05c63448685079205cc6c280c302e201f402781b30526355c1ef8d608367129c0d946c7862e361425380c300fa013c3ba87770f921ee437786fb01520a4c14d8d571a7a3c9419a8d251cea3f620b7c6850d120f3418b83c91b12030c03e804f17ae09a469e81c1039634bc01980650db61f5c363801502de3bf212cc173015e129c061817100fa013c0ce81751a9a0a740d9c0a90dd61bb43eb87d90f061ca4263848908de122c24782591af233441358f6c82eb013c3448bd704d234f40e582a11fa234ba0b9c17305720a4405a85330d0e05d47eb8d6b1ada121c1f98fe082eb05cc15b82ad052202d4299819f02e201f4027868702ea06cc73b8483090e12241ff8d531aaa35f46bb80c1096a3f0a6a9c19f00fa013c06184ab05bf02a476d86ea8367013c6c18d531a72030c25581c701521bac37687d70fb21cc439482bf0bce096a0bac173056602c4299819f036505ce346868705be05d434282df02e614cc3448d6b07923e8c6a0c2cf07be3c0216fc17102e614cc26184bf1af63f7c2b08fc682e71a343438173097e05d67e0848282e705cc14e8f2b0a66067c0b8807d009e1a147ec8d8301be030c25580a90dd61bb437787d70fb21f2436d87010e521dd438f817505be182c2d78f611af63e1c69c8319038e086216fcd83018602bc7918d4104a905ce299819f00fa1a1c0b982df097e008c2434f2b80b205c4346868705be0a7479584bf0906121c05b83ff1f36128a795c533033e01f402786851b06030c25580a90dde1f243ba871f1e56182c2d78f611af63e1c7af8d389ec312ac027855f08853cae03e85331b06030c0cf804f095602a437787c90eea1bb43ec87290e021bac3eb86db00b202bc2618d7b1e4609546a0817501b20044001843d00c613dc09c81309e47013c7db4d418d1a09ac6a080930132011c24d4d418d1a1a14344849f199a02142b08b5c85bf14cc0cf807d02e63fa40d9cd411f2d05ce6c184ab1a5505c60b8816d02e60b7c79581b305721b2c6b741b399ea1a1434486cb1ade0f341e48317079e06cc6928f231ac13cae7b0807d0d0e3e5425f848707e63fac14882b91ada3cac7eb4feb9f2a1a1c25f84830d1a3f0624383ff0946008c7f54f9b819e3e8a7cacf610a660b7c0b9816d0d0a1a247ec8d6b05720f341e48317079e06cc6908f231ab93d8629986870d120dbc7b08021004602c405982691f810b7e0b9817105be1b2c6b782b91f133e246b04efd9b1201f42538efd1a9a0a6c7ca4efd9b12129c03e868904ca3cdc1688d568d9701f4344836f1a9a2f5c1598fe904d234f46c281c103960a8469780331b12013c34280c3094e3c4c05485af0dda182c3ec84c30d963e6c6bf42df8d1201647b08fed1fae0ae434283c91f1214cc34686871fbe12fc2418487016e0ffc16f8efd09453fbe19a85ce9fdb14cc02c8f610d0e3f7c25f848707e63fb414882b91fc235b27f6c5331fbe1a1c25f84830d1a121c1ff84a300b23fae34580b71fcf033c30c4fdf9ad60ae47c48d5c9ec314cc0b8807d0d120dbc7ef8f6117ae0acc13481c11fce3fa634482b304d200a434384bf090d3f9e02786851af6360c69c84c3018612ac1508fe58c1616bc7894fdf86de05c46a0cfdf096a14cc03e868d0d0e34ac25f8483090e00a41f983ff094635040668fe1016e0acc6a54d2b809e1a246a48d8317ae0acc0618d2a9fbf12d4299807d0d1a1a1c3448fdf097e120c243802907e60ffc2518d411fc2352c7f1c2b304d13f8603e8f2b81863caa6a0c68905220a5c05b8269019e35027efc04f0d1234846a480bf17ae0acc695c2691a72072c1508d2b1fa302a40198fd09fbb3e1c6be4fdb9b22140467c46f58dea02a27ecccf50a6633c27bbccf9096633c2366c7c90d9935ce7bb8d729faf1a1c6b48d6f1cee14cc6b54f619f2e14cc6a64d739a8a0a7c6b948d39e861a1c34286891ec22dec0bc80df11a53d867b0836f19d6353435085010ad93f5635083b09fa702a47e8c6eb0fae1b6c0324fcf9a32061c66c4fcd827a047a7e5c04f0282047a7e4c04f005a01927e3c6390aba18bc21d85190d0e1a143448b7b16e214cc2808cf09f4b060c7d28d149f8b177c23b4f77853a3dda7e1c0a90dd61f5c36d804f006a01927e0c4871a913e1e3428f8688e30a741b78011002605e4238825a8d9f013c3674fbf9cee36127dec5011f1906ce0a081b29ceb050473a4fbb8dd602a27dbc00500c93ece7a18d011f63071c7894fad9f5a0a8c1528d349f5b34fc1508d729eab3d546c24f758bbe2dda789cf1304251f0e3ed87c30c492f2e0e3836f04d6095259ec6870d0a1a247ba83a1074a2dea578c6870d0a) (ReplayFast.packedGroup 6 0x12dc2598fbf1175054e25286871eda39dc6c484b11b05021e0ce801100fa013c04381e71f363eb405486ef0f921dd437c81531e023cac043801103ce067403e804f1f363eb405486ef0f921dd437c81531e021a1c342857b09ee15746bb8f7a82a71a1c342857b09ee013c0a98cf883cf05bc34386370c5e1a1434480b50982131425e8f471f8234ec6c185d30b6e322c5ba8c8d0bbe0e8c69f8bc505ae0992043c19d00fa013c008808703ce3eb405486f10f721e646c68d89033a05bc350877b02de1a1c31786850d163a7c2908c9283cf3db4156805d198e34ec6a582a1038e3e7a043c19d002205bc03e804f0d0e1a1434480b50dd23eb405486eb0fae1b9436d87171b1236343508b7b06de352c667826704d209940178d2d003600940e0826b1f42079c043813905f603dc0868ce091a70dbc2ee8b768dd30674008807d009e12fc2618d831a7635f41fc82a101521bbc3e48775087e11c62da8d8a8023004434386851f8615da0bbc2a7016d004603e801108e21b2c0bb8d6f1a6a35a40cf805d1dee1a14156860b198e16bc6a2829b19951b2e34384ab094e3d520bbc471002205bc66a8fad117601f40ce804f01521a1c73b86ed0fb21df438086eb0fae1b6c0ce816f00fa013c34286890dd2234c1b78b7b02f2000c031813902ee3f145c9417782ee1b2c6b348d38d0e39dc37687d90efa05bc03e857d11a51b2e06a86ca91771a1c34286891afe36043508b7b11760dbc6a382a7198d33560b786870d0a1a247b682ad0c1601742d78cc719aa34f4699836f16f62d2c2278cd78ac62da266ac19d00fa0a84665c04f01521bac3eb86db00ca00147894cc78d1209945e5c2d9016d11c600884711ad2130c77b4b938d423612469cd851a9a11cc379848f19a111c6008804f02de11c477b477b8d4215b2374c6eb0fae1b6c7ca46cb87d206da238c19d094a02d403e8689097e130c6bd8d37054202a437586ed0fae1f6437287010e521df43658473000e11c46a386f304ca332c13580888d970a84057807d0912122c2478d7519961bcc0238d471796025a008c43b00223f420bbcd910b02349a0a9c43b087a110c1f983f91fae3dfc6c34011802235bc69a819f1dee12a40b7807d009e12fc6b583f902a6354c0bac5b51ae1054e3b987750fb21f243be86ef08e602a4247829b029f33243798d44802312a415d807d009e06743658fad01521bac37686ef0fae1f643e486db0e021dd400884f702ea054c3bd8139029e018c00380310366338c2db8cd682a702cc0b7804f0c7618bc7e7813702620cf409c815300c600cc66a417580fa067402780a90de21ee43cc86ed0fb21c0405a816f02d21a244698fdb02ea09a428081c11a9e33a2008c6ef0f921dd437687d90e021bac3eb86db033a02bc254816f00fa013c21e8443000e0044031817902ee04e41b78d31035616dc0dc8d168d970674254807d009e1ba436580a9054213e469e46cb8dd213dc5c984bf033a12a421d816f009e017c34386850d121bac37686ef0fae1f643e486db0e021dd47f281b319ee1dec09c806308d2000c5a58c090ac61b2a3bdc0af016618ec3178135037e0fa419e46e9897e067405a84a900fa013c3448d8f01520a741508d2b1a660fe43798265087a331c135877b091e1ba41384d8f809e1bb437787d90f921c043ba8fe508792e4e0ce84a900fa013c5c980a9054234f42c08d16972712fc05984a9087605bc027805f0d0e18ec31786850d121bb437787d90f921c043ba8fe5087a06cc27b8cf71f9e04dc0988469067a0d445a58c0907462e4a67bccf70b6a34f42808ce899ef363c2808cf69f9f067405a807d0d12009406c80e104d205e40bb836f1f9d3f960ce816f00fa00441fc817906de34aa7a6c0a91e9a047a7f0c3f307f23f5c6c14f8981521bac37787d70f921b6c3ba8f890879339e0b486850d12064c6738d1d1f8f0cd41e6416f8d0e05bc3428fc70aed3f7e7928d6c9e0312dc21d86870d0a15ec27b804f1e020fcc1fc8fd71efe110a7ebc687090d3c0625b8f009fa33db477b4fc782de3f0e2628ef69f8313046be4fb780b60aa405b4ccf999e1bcc6a54f6d8c6e18bc3428f6c9f63179c12a4f87856e3e1a7cdc6370c5e1a14156860b1dfa173a791c6870d0a15da67cc6870d0a3e6c2bd84f7009e33e406f8f229ef73dec6794cf99b023d6467c4d77833a01f46bb4f9f809e1a147f24f9b898213146c04f95809e3e2600380649edb0ab47cf4f47898a363279cc4bd0aed3c0602786870d0a3c02795c04f0d0e1a1469b8f59098233a42bd80df09ee3c8e0a2811e9e0315ec27b843c9dfb1a1c3428d57898215da6a7c04f1aad34fe152807d033a013c05486ef0f921dd434386851a9234cc6a78d471eb2130469f8cea9a9f16dc6a98d4a9a7f15ec06f831909ee3e32698c6ef0f921c7c37587d70db6353c5eb8d3f073e3eb402786891a620a9c0e18fa104d2084409c8021004a0c5c18c812f19f13b6e18c8f1c9c8f391c6bd84a71af9391e25784a91b0535e606a80b69aef037c18c8f8c9aaf16dc78946f3854e3ce2363cf3b1abd05be0b78ef684e300bc044417381521bcc3cd87bb0bf905be343817302de39dc25f8483090e35fc24483f307fe35e401a8d8900fa013c06184a904e20a4415c8d6f033a3f4a138c4a901861a1430585af098e))) (q (q (ReplayFast.packedGroup 6 0x31bc5b483ab02dd018600884c503ce130c2528cdf055a013c38b807f053a02a437587d70db6018205fc011098a079c26184bf094a11c466f82ad0d0e18bc34286890c7202fc5ba8d0d1b0a01fc14e8f0b030a33c428c80d90a0231bc5b4816f87523e3205fc6f917ae004426281e7094a02cc66f82ad009e1a1c344816f1e16061401280d901c61dd42d78d53017e1ddc14e87b91a9a33ac66c86fb0a023f323bac63b0c5e08ac119833e82df1be45eb8011098a079c25280af19be340414e816f0912122c2478d09198a011c16a80968df3004426281e7097e129466f82ad0d0e1a2437c8d3916ea34346c282a100fe335237cc011098a079c25282ad0d0e1a2437c8f0b030a00941348775053a33861508d328eeb0fe40408cdf009e02fc05486ef0f921dd467b843c8df3004426281e7094a337c67f82a1017e1b562da8d1288e300447d7801119ba337c37c80110daa11c47c38f0d1a1511c63438cdf0df23db473b86d50d0a0ab430585af08e20a7403f8011009e3e6c0f386cb01521bac3eb878319c2332c69c4ce199be00440c1846f098d1b5634282ad19be1be430585af08e20a7403f8011009e1a1c2548f2303ce02a436a86eb0dde1f5c3e487830eea3d842638d850912120a66fc011018633767868d0e8df3004426281e7098612fc2528471053a01fc02786870d1202a437586ef0fae1f2436d86f900c2337c68786e91e16061467980d901c614047e68ce080c3004402786870d12342c785818519de038c66e8031027a018266fc011009e1a1c34486d51a1a3614785818519e2036407185011f9a337a66acf0b030a33c406c83191f7911c6008847117ae3c346804ccf8ee21b6a238cccf055a004434284711eda182c02e843b0b5e331c7cb8d4b1a66020425382a11dfa079c6654471999e0ab400884bf098a130c66a871716ea079c1508470999f02ec0618cce88e302042528011009e02a437787c90eea1b5468786e908e23c2c7ae8cf28e2f004434386891a161c5c6a34cd580221a1c3448cff0e2e34ca5bac0110d0e1a246868d490e2f3d6c0c246d58022060c237816e83cf06840d28cf51e1634420b7c081009e0b7a05fc04f01021b546a94011802203040618d5502de004405f81e68d8f1db43b583d882df05bc00880c10176030c363871691a70b3405b47178d0e1a246aa8d6d1b1a333c1b788d316ee36242ef8d83097a1c5a59ecf2f0ee5214e0ab81b68d8f004406180bb018202e40b786870d1235546b68ccf055a0dbc42980b70d8e08cc6af46c789861b1c34386370c5e1a2469d84710b9e2dd2578cb3d15e11b261aa833c84b30ae41e6831707920f3c02786c884a70dbc18c8ae080233e8c00882a904a6129412c8ce304b2129425a87178d0e1a142bb8d8884b312943438685095215dc365425380220aa41298259033a3f7c673425984a600441548bd70d0a1a2412c8cd51e4a0f3418b83350e2e338e7ee8ef68e2f01f40278d4b0e2e0a7c05486ef0f921be40278d231cea33ca66ac25904a600441548bd702de33547ee8d6d19c6352c4698d8c99ab3f043638d4b0e2e35b466a88d38d0e1a14344836f0d422dea38bcd8d0d8f130c6be425984a60044363825300220aa45eb807d04b23bdc02786850c16352c2d78d6d1fc20a747b446e9898a362212cc25300222f5c0b782591ae635b403e804f01521bb43ec87290e0205bc34386890dd20dbc5bb8179001e3ec2374c25300222f5c6a542598d0e1a2425f8d831ada234c6a5425380220aa402d825304b206746bc8ce684b30964008868505521a241e482531a810966129801104b21ba438b8ef699c72f5c0b786870d0a15dc66ac6870d1235fc6a68d911cee0dbc7ba8d848e2f3e1c7918d7e8dd3096477b825300220aa402d8f870b0235e468f425984a61ba477b843b00220aa45eb8f231ade05bc02f86870d12353412c836f19aa3612374cef704a60044154805b0dd216046bc8d1c8dd3004415482530d0a182c2d78bd700b635e421d816f00fa013c02f86870d12160438b8d1901520dbc3748cd59696120c24388bb88261192129c01111763cec1298ef70986356a129c2531ded31ae1fc8fc484a722ec0088f3b098a358431c88bb00221a141548689079a0cd4317843b098a1464792839f19ce2f5c0b7807d009e1a1c5e28cd50152335c1298c910ac631aa66bc6870d0a1a2466b8b7a99ab12fc45d80110d0a0aa434483cd066a0e7c7928ce7009e1bbc3e486f919aa3484678814101be140408f4cd58dde1f243ba86ed0fb21df437587d70db622ec008868505521a241e68335079202bc0b7807d009e0fe421e84730a0212242478fc919860b5c04b4bc58b02346245dcef700222f5c0b786870d12131425f84c3172622ec6b48d4711a635ea5c9c19d033e35ba45dc07d009e2e4c05488bb178a0a746ac4bc580222f5c45d8d42972722ec262801117ae358425f8d431ab205bc34386850d12363c1b7856316f522ee11980108e2f347414e8d188dd31bbc3e487750dda1f643808d5303663f946b5401180221b9634482ab1aa1079e34282ab0d120f241ef8f251a35054e7a580a8810f0a6c7874011802235b4008816f0d0e18ec3178685010e12940a98f9b03ce35f473b8f59068a3ddc6c68f8f06322c9c2f98b2483cf12dc6c64153894a1a1c0a98f031b22) (ReplayFast.packedGroup 6 0x4d209bc059026d01e602b807882670164099413180b204c22d6c6470b5916ae32385aa89eb192427a44f18c9213c2276c64909d913ce32484f2861f192c18743158c960c52186c64b061919fe322867e871f1a241c7438b8d120e2a1c3c689070d1556343855488b7017422d445780ba115a12cc46d04b11c1e3318ed08e03192c73146fb880a397237cc05b1c6100460088cba8de7004465b46f1802232d2377c01119511bb60088ca48dd7004465e412f80b2055c09746e981c21b9e02c812e8dbb1b743e4873505851b9602c8155025d1b561cd82868cf7199433d42c1852e031416046cd9ea21ca2160c3d10581117602e845c8bef15dc2bc84d90aa511ce3cd875e88e31c1c39143b18d261a6c1f543ab854206741b78f0f07621c7c3e4875a84cf1d843c042598dca00da12ac027087100de786803684a700446584037806e3e8a109c05b065604ba01bc037046a00441198cb083cf049c079414f889e145205ecf2704b502a61368f56812f0acc305408980a6084a030c6f1015100de7d18ef70d12018415382690de60044346863b0c5e18e424f8089098a130c01b8d111a16341c6868ca719fe343c6628253091e0d14672851906321404583403780c2022426184c50d1a1bcc24f8689054e09a412680110d0e18bc31c8037196635ac6b6814f1ade35a4129848f0a6633b428c8501184d022634482a704d20084663403780fa025c03082a70d12099413582690de6099c7b186fb1c8e079c12980371a7233c46bd8d83199a3614150831901be140405e8f8c806f1bec317863b068a3d8c03e86f30d120a9c13481c104ca09ac133825501be00dc29982d115e100de6c48d7f1a5e33441fc8037091e02f404480150d9a1b9a12ac68d093e1a1c34286891fb233cc661848f16ae30d41d48b0883cf00440f38cb684a70094010863b0c5e18e411f833d0a1e04da0f3c011195a32e46558ca3054200dc24780bd1e420222030c0611dee025e1298d070342079c04b8ce484a706740cd8b9319da025e7ac86fa80c33bdc03084711a190186030809704aa01742618efd055a1b2c12942558c7618bc1a286fb04a6095411f8d5884ab18e431786fb0a321a241b782551fb2096469c8d7b1b0a0c642808ade84b318e431785190d123f642998d3d1afe0c6427e8ade84ab1a1c3448ae119ae34f418c8cf484a718ec317834500221a1c3448cad194a32cc7208252812f0ab431d862f068a00446578d451a9234cc675805701a60c6404b8175898602da04bcceb0d0e18bc31c86fb1a8e14646a685010a662c6a030cef700b20ab403080d5016e0184008862f0c721314261809702ea329a04bc4c3098a0184008862f0c72095404b817519750956008862f0c7232dc0bac50f0755025e03080d504b205d47a180970fb21dcc12a815505b606fa1d5c15500b218ec3178135047e0cf212ac53309863d8c25280110d0e1a143448cb3196a0dbc1fc8b7b0ac610f204bc5330986129406a877d0756055412a8d6d1ad20fe42398489091e332401d809705a206fa12ac4c50e521c0429986870d120dbc12a85e716ed0eae3948011195a32cc0e3836f0bba096a030c2ad00b205d400883ab194e343c67d80d3018e018405b43ab855a09640ba8f430d0a0eac7b6860b1eb216bc2fb8d3d1b0a34946c48053038e129c0638f128d97034c05b45f7855a016400880b701a615f465c43ab84b205d426284c300c20eac36585f71a4a031c37446cb9b06031c69045f786de18bc31c85330a1e335a1d5cd6d018e347212cc011195e08fc6a1417582ea0a7414d8d3482eb33846a24061898a3d0c008806105b609640ba8ca7047e34120bac4a509863d8c05486ef0f921c7c26283ab1a6a35a40ba8f5e87570c5c0088af11c8208fc6ae85331ac1096625284c31ec602a437787c90e3e0ab412c85f719fd096625284c31ec602a437787c90e3e131431d862f04b20cf47878d351a7234f42998af084ab0eac12a4259894a130c7b180a90dde1f2438f86ed0fb21c04262801104b20dbc1d5823f042232b21d5c00f038e05e469c85331a790966008823f196501866a58bc51a99004678680610df23c343658f0d0daa1bac04e80a300c2004402786850d1233fc68182591e220ac4134826b07920f340e08f3284b30044375809d0146018434286890756096468046fb898a3db2375cf0d00c21be478686eb0d971b540088cff1a060a543658f3e8dd73c3403086eb0df31a1434482b5079a0c940088d048dd7337c3758f0d0d12018434282910792004467f82951662340a375cf0d0daa00446818d0d19fe1bac2538d0e8dd70044686808100c2013c342868901523cdc37783ab1a021f2415c871f1efa0f3236ac061002218ec31786850d120aac1e483cd07be1c9c1a046cb8d0e39dc008804f097e3fa47eb802707fe3bec6848d031a1633fc68080350182019436d87d70e361b547af406180c23e8a238cd010bba060a1d5c0111f4905be03f8f8c80c33bdc0088faf00223374030816f017e3db41d58efd0d950eae34282ad00c2182c2d7847119be0044027863b0c5e3db402e8efd198e0b3c0f38af1068a3c2c67f82a11f6505be21d8f6d017f0b747db406188e2337c00886870c5e1a143448639094a12fc26284c303ce018405f8d0f0dd2360c7858185010233cc28c80d90a02)) (q (ReplayFast.packedGroup 6 0x1f3439e8fb49e6f1afc35a4f338efa1d4a795c2d50515341e2578d069d8316343214e9d9d3a1f8a6b0c64b1ac109c62b08536805f00bc0318ec104e13afe32a82e707423afa793c6650cfd1b0e33286c30cfd3c9678d811c84ef1cf413b83029e43075c0ec86429e2f190c0ec8e6a9e2716dc2214f1181be398a787c481090e156408a4f0b810212c43ca4f03854206947b54f01820a0c52705c57d0b06382a77ec38302f93bee32b86a484c30a9c13c81cb04c13bde01f80788fbb1f743e54eed89b6142420486429cfb016473e4eb1891e122c6dd4e83828a36a273ec05d0a2d39e60668dc0999f12a466784428f8b177c3e2472f8ec21cba73ac5c50455185e30b8e7187c206ea2fdc5df0bf539b615880b68d57036c06f8daa8c2f185c1f081bc8c2f190431a81570a260f8418b80ad01aa0f2c35586af0c2d398e0288f4c9cbb01340154e578b26392e33886428d9b0a4c15e86cd19f9391e25b85b1087d391607481369b1312ec6c44e4187060ac41e24e3d87063a3a3b3ce950ecd38c61d98d4f85e20e1a341c3650d0523360fb830c917f04241ae830e913f1b0c34e48978cce19f208ac4d90aa1044608a80190221221e443889f1a9e233436088969157108474448979a9e233433d851b1155221e44b88bf110e10946c8c4ed1b1f18f47444d8d89a63ada6c5c2b10795361e3228d869b13101422c4d878d821a726c2c3ff0865360e74f8d818c6216a26bfc63f0b55225e2ad88968ad3155c26984ee8a7b15a429e4d7d89a613ca6bdc3a306e935de10283129aeb0d7418a4d73825635c633985189adf19cc19f4d6d884a35ae26884f09ad30b8c1d2831c880318f42d48e89009a10042194d6789a213ba6b0c3970d39357e17483109abb10ac2d54d5b8ea23a542b54d598ce604ac19f4d55873e0e226a8c6730256144a6a7c527113e1484455888709a23adc44b4d4d884a3a226a5c5910055352634a860e9a8f1b143074d458ac214e26a1c07708d5188e31183769a831b1478b4d3f8d8a1a7269ec5910b1e00aa69dc4d30a9d2f2e323869c91970b245e548979196225a69cc3950d3934de30380b69a6b2d041ea48cb8bca232a699c0fd031d34c61be869c9a57109427648bf9a5622fa697c3771a5b3e2c3844d2b8bc6232a693c2d70c29349617283769a47072c1314d2185a20faa68fc07d00f634760d6818c9a37133429d4d1985620e0c1e646b98cd61ae268bc0530ef23d9c78a8f6b00160222689c08109661e52688c69b0935343e2ac85529a13011c04a4d0787f2341621f8ccf999e0192681c0510a021ea47338124875b0a5c1e883ac99f700d467cc0c100c933de667806299eb00ec04a46e581d21b92679c0e902f915262a48e3699e316c42fc4cef8c86397c015858f041533b6071817c995b0ff42858cac99d70c5c3734ce98b7617043214ce78b2e190a672c0d5036d338e33686b099c31024203864299bf3cf421e40bd80fe0a741b780bc99bb3c640444cd989a213b266bc6050d613356266853499a318c433f4ccd85d20c32664c4c108b9331e306869c998b016405b4cc38a5e05e265ec55b0d3932ee1e582f11cd532e6087811501ca0c3265bc4d11d6d0fd61fa843c996b038409b4cb38fa210da658c2950b6617e2657c2b91cad32b6260845699570b941b84ca98ab613ba00ac11f1cca0052142c2850d390f8e1f1869c994f0ff42194ca5805210d2651c6950c3131ae14a85b31ce20222613c501024918963ab862496132c241e24bc587fa11725c9c4f70b5e11725bdc6af0af52dd672f820a96d33e440324b318da21cea584c2b90d612c1e15c81748d530ae435483c895e33e4c3c24ae18d5e0ae41e547df804a03ac187820a8fb70db41e783c48fb30ff421b47d78ed60f523e8c4030802190a3e4c2b90d520f2a3e3c6bb1c951f16149826d038a3e0412b43438d82393219dc33b0c6a0d0a3e0cf65087d1efe0298f1282a7014c0a94171810205c2369c0550da51ef60ca8f408a23144428947bb820a39121d5c05307551ee603f8e6c8f6b0a5c7a947af810231aa3bdc4b90ef51ea62588f5c8f4f1a2474147a5832a3f2a0d9c4a9036509c603d82708f431a2473e4065809e0192031c04f00c50846029821084af01fc12b417980fa05e2220c055088110fe02a843e88eb020423a443d80aa10f2222c0550889110e02a8442842b014c10a421980a6086210bc053042d04960288124823f014408f412180a20482091c05102450476028811c84b701fc12d4477810211da33dc6450cf51e7e0ab82128f3b1f443e2479b8fa21e923a5c7d10e951c2e3ed870a8f331f243d347958fae3eea3b6c7d70f691dae3b6876a8eaf1db43ab47458eda1d12389c76d0e251e1e3d0879e8f031e843ca47118f421c423bec7bf0f5d1b463ef86d08ec31d843de47778ec21ea23bac7610f391d7e3b087868eb71e6c3dd47298f721e6238cc7d90e3118963e386248da31f0431240158da20052043c053010d1c9e3318e9e8e471a14776471f87263ac2340c6450d011c6e0248e788d07191434145a98c8e16a2188c64b06210c4e32583128e2f016c71e422b80b608aa35cc6850d711ade34286b68d671a1435943898d120e22358c6850d611ad634286b489df192427745518d0e15422a9c6870aa5153e343854e88b3017422c413580b2) (ReplayFast.packedGroup 6 0x11ec23e8559072a3ccc83e80b6a10f146c63e507d80ae0174409887b20fa11923f2c7e50d4942162179083840e16aa840c42108c941fe3e7885a9e6702ac0478f32a0f71e743d64d2f85ae40b2402cd2f100a414283cc1fb0b553fd638a8e329bc307ec2d64ddf8a4e303a457c5271831204e293851b115d201640288128c1b183430982610b51183634a860d05663cb4147487383f616a241ac3031f6a03f44d648138d2a0b5414781cb1bcd20162ac84a308f611f40bd825f100a41f483f907a900b097c0bd8559094611f44098421085e419401580ab0d8a06f441a88051fea377c43148138ab2128c34a847b08fa41e412f817b0ab2128c23e842320ca00ac05586c5037a21cc41d881301fa377e0d68de10afa377a83fc42f10f600aa83ec421084600ac44d88a0a0f71a5483cc437002e01341698e08a0ef06b40c5487390de178c4395075975e41ce2f18bb0a0e306b4708506f97f241b62f18bfca0d7146c54f506980ee057a13dc69d04f61862833c6610d6941960718112a0c7149c28d8bfe92c314844b0505185aa1862799c02b09460134169c2d3051d226e2f1889a9a5f11f424b8091011e34ba715cf330bc1382612e80b69a5f09f414080831c1238ac2d68d2ea09706b46fe474f8e9e1a92697c169049a3fa430c86c52096178c4e98b611a5e2eba825cb6513aa2ec4697c2e51a5e34727f4cab10bc62aca715c17b04be00ac45085e30b5a226a705ca9315ae3e9c5464e0984fa382408986190d8a13960de84e49103222c2f188809c1300940bd8de784d20acc30944e59bce15f42c18e0b09ca37826f3cde71c1238aa7d2ca931af62b5a7b2ca9b0bc62a62553c527154d379e2728de70afe377a704c57f1c1120ee41d85e3107902f60ce80bc8fbf03843ef4f0f897e3c3a789c4d91aa13c0e0298f02999f030c6674d038346340a678c4b719e139d60cf8fa49a2b19247b24d0d896e3c4a685c2ab1af114f6267853c8f730a743dc47b5818a1ed23d7c4af0f5d1dee0d2877a8f5301543d448bf872e22fa680c2b71ce933fe1d28ec48f430e443d04bd780fa1a1c0408d0d1cee342c03f8d0117ae33fc7f48d150c6e18bc82850478d7e412a7b6c2eb208d0dee158837a8d871af47b6436786ce1b0a6bec095008e35f2830c0450415417e241848109a60ffc279505d847e184a82dc5b70da541662a886411cd5415e03e807f1a4935f600e80431afa121282ac4c520a70acc05b50518b6e174c443504f8c6a0e1a826c2f106793ab63318eaca0970eec7d75049873e3eba823c393070d34166828214a08b18fc2e7504381821b4a820c641068140fe175839307110b0613682c08da734143694f95838e3e5281ec66b09b215bc287503b8ade045281cc049022540de73582790f4d3be65508bed01fa270267ac5031df1032e0658cf4a06b00f40708151021d40ce2698550a063190c3e8902f8b2a00aa816c6c50c293a360e88e8ca0573c841344fad87060ac419380e9026e0f1468c818509b23eb4814c66b0a1d338e1e48ce30789409e25e854b0aed40960e4822aa04717b42635021808e024a806d00d0cf12da62db8b68a03f156c2794e7f8a9605fa1bdc37b1cfd40760ca80c51cc5406e18b8e409fdb016402e8517016615a47f68576a033156424f4e7d8ce60d12457ce7d115d405e74490158c7a13ca809c5b5052a031468b8445001a004c7e550118c7a16aa7b8c1c70f7d1f7614d8f708e671f7442d47198e321cca807cf930111096612c86f2a01b1b443e5500b8b1a16a2804c63d0c621452803c2a11db53dd63628f748ba31cf418145cd8ba218c42e650058ab6359a801c00d0889204e40785e31025400635e869c9fff193c3514ffd83863f2a7fdc3a31dc13c460cd8f109fdb19ac7f64ff98e7a0bf27fbc73f0ad5341600980051a093fd643d80fd100935862ac8d60841f3e8436d820f0f293fce1b483429fe32cc417e4fed80ba01647f5c4d10a293f963308dd98d763a7a6cec1431b39051e09d8d9c827b04f40a081471bb104f66ee813d1bd13f8610c8f1f02493f7e1d28ec51fbb0f4c7edc76b0fd13f661c9869c9fab0da43e34fd18b1a173a7e7c43d000e018a1d6c19707593f363398ce09f970a543df46d38da602227e4c63d0c82076a7e3c26904c63f161788fc3872a0e224eec52113b93f060e18b69854602223c2cb690f0900ee01d80cb00f11dfe00e8023005238d4278476f8ede1dfa7dfce6108b13ef6261845899af1af466b4fbb856a3f1a7d9c0af015a1abc3054fb187fe11fa7d7c66d0d653eb61db856f03093e9629981789f3f06941528fd49f37136c7cbc40d0c85390e2a58e429f2b0a6c10c4f8f81da141c09b4f87897e10342404f7d9efa1d52718c3911c613dfe7bf8f8111c603ec4e94f8181ee03f44b14f7f920a267407c8ab09efb1e0429b4f7b8a6e3dde3c6818c9eeb1a241c8869c9edb17fc7b4c6690d613d962688f638ce6190a7b0c6730a253cde33683bb1e6d3d7e2c68e889b0b16a4744804d1b093d76339850e9eb70bbc08183128a6b158429a4417882e10a40154f5986be01dc0b14eab83223aac2734255803209527aac3a507a93d4e0fb82889ea307dc18a4cdd99ba0192391c6690e453d3633585729e97113c2334f4783fe16a27a1c2e301ee0bfa7a0c66f029d05ce25981729e77)))) (q (q (q (ReplayFast.packedGroup 6 0x204c13d847b0ab20e5482c817b08fa2a2a769c2b90c293a9e0418d1c9a73232c0158d2d81220a2a545c8cb050e0a2c04881eb005527de6968d1e8f1b1e3468d49ab8d1234e23c5c9f719c62a2c2ad878b094609f4309478b93ee338c3c58d2707de38d40e58a8b092e3a9a3c5c9f719c626ac5458d270ab613b41ff84970f16072c753c60f0d2a1d02705c16d1381338e4fb8ce304be0fbc6938e3513e7156c4f94ce384be27dc1f78d271c6a156c4fb825f0d120e546938d871c16338a750c10103cd382e1f7855b1d6e13b427783ff005604042f18e09981e376e296894899c727dc344855b072a361c12f8ce29a7f04040154d278ab610b404884a299c70fbc2ad8eb709da13bc21683ff0056040467148e5835a2392671cc19195714b44a64b7396e613b2648c17f015e009c2434c8b8a4231da5b9c3ff16e600aa641c52118e52e261ff84ec9707038c08649f789a6156c2a889f716e7038c27749f78ab6134c2a889f702f92b0635d906693ef11ec23e89eb09a63adc2ad888113e710ac27649f181ea41da4f5c17b04be156c704802b011e10b425149e582da34921b3c66506ce39dc769850f0a2e137437349ab804a009c13480b5090d0fbe01183ee930f136c01548058bc6321a3a0c2d5051d189632d83a50d490fbe059848686031afc358427b84f6201418083ee86a7162c328900c83ab07546554301849a11b41808ac106a6178c3a0862516c2317c4f989d28c4b0c04560835308da09342f1874115162bd473b84cd130e27c44d582e50c4a17344f546258b16195c312498788da09342f189e5130e20d62938b7e8e832a2c57a8e77049a11b462989e316e6322407e856b0e821df42e6860d19050d4e5608301049a11b41a9883516ca319c4ea89f382da34943aa87811a8920d61808ac106a62a2c57a8e77049a261c41a89ed13ea27dc4d68b830baa17344f94b839a5e26d4592c3a310b63a84655483588da03f44f284cd1cee2e245c38b7d106a1f3442d85d50b9a2e0a41ac73d0db2424c41a49e582da346c7538d2486a72a2c57a8e77049a2ddc4f28c55190a324407e8353191e2b242ea85cd19152b262b58edd10b50d4e17286c105fe1cec7c58cab073e0e8c1d48bc7164a0e6416b835307d52b0654586bd04fe0ac46938ce2951712fc15990bc87df201413d83ef06030c0413480b5090e1e7620683ff1d110c060ec830087df2bd4126846d1fd2261c3ce83ef0bc62a44560899d159e05b468d87930f2e1df43ab860d06ea0ddc7d38ac9073e0e8c31082e1151619c454c85e1067a0d14350835119e604447bf8dda87df2a4c561899f1a7e05b43cb87130eae3e9470583751eca0e7c1cc86c505ae0fbc1f581a706a2062c07c89089a7f2a4c56190c3133d1e7635e86c31a7e178c5488acd15822674564816d099a162c3288d1b0f221e4c3cb879d0efa1d5c17385e106ea2a2c2f790489a7f2a4c5658ad51586267c568816d0baa194469f50c382da346a4c3c6c1130e1b0413480292183121c85fc4bf0c1d42f61348029090d41fe83f87e2a15b13740154b318256145a3f2c2e316623ad23d8c6570be218343d8877d073e1f923d8c4cd0b16195c30687ad0f621e743c082e1215a346a85dc4211ebd42e6074817ea16f0e9454650b58e7e3ad2859c7cd0cf142c67cd8486a15f149c84350ad82d23f0a855c1ad032142a6332850e98ff319c28d8c7ea14f198c2e44805a1322012852c2d50c29428e2908be8a12b03f484a50718ac217c483850a180560be484ec4dd0c85426e3308cd6a13312fc84bc2d50c2535c626e812d1ae1201616a8804a12b06b4751ceb50ece0f62402c27b100a0a0424383ff1d4542462b08c8e900b0e5413d848700460974402828ea0f7032416f502d87b22d0433c4f338d821862751c4a31c571a4c30c4d3f9a363a8c33c478d8f1a34ca62cc6bd0d6a189c34e4b6f8d8a227e16b8618900b023c05b4751897e40b235bc645113d197669281d51f6909fe35e86b684f715644028551022a132431586330c7a1384799827b04fd189683d860c84ff156423e868708da09fc312865d212e1b043a890851c561e2a3a8c5e30ea2148462e47518bc6312232ec6870ab234fc1268b6518ce313484e8bb08c4b3fa4842878b0603072c2d4427f849a1af4361869d0d6a1ac413f839f0bde0c0432e85e30b522d845b7862518b119762d48fe886032acc5b28c4d18c20b94655865d0ea21e742c485a918b509ee4028f330ab21544270863d0c56045413d83008c1b162c2f885e084f7156423e8687212242143c581cb0b56125c306827aa123425c2f186c10a36149c63a508f839616aa715c1cb0b56125c3064b6f96d631c4655858b1c5518961728cab0b1619743124301900a3ccc2ac8551022a0934848830121321b14360908b211e426c4f08b6f212a0e8c38a909f8eca3aea84dd09b213b0e8c65587570fd20b2a84dc51d170d426631590978ab21a1c13d509596de31fc1d18caa8f1709a4058802a8603424431e86330c56132435e85590d0e093434e86b504fe0e7c2d4851b18e627845b780fd05ca0dc43a88e950f160c04849c5a109cd424628d8abe9a7f0e6469f4f338ab21544270862b0d0e0e54799869ca11f31fc28e8ca09e67097c12e8f32a11b108c251508b8a362ef2844cc6520fb14846264f338d82) (ReplayFast.packedGroup 6 0x2ec4512c5e714491ade80e86b7004643742ac8c5920d72a9c51b85e717e1352e2d685a9085e352a531c5e714c5407601186b71edf3dbc86785eb18b53dbe52d8ef18bc6297a760cef10c311ade86e847b0d6e1b0438390e118ff3dbc30c46b780461adc29389f5132f179c4cb4aa78ab21a242fa4a6d8bce2a1a501c5e71405289e17889958ce20d0235bd0dd0ab21adc3238f750a4e26545138a6d0ab21b043238f750cf6179c8454a6d8bce2f52513c02321ba15643238f7514621b0433d851b144d265655380230a4e1adc53680fd0d12008c86e855918b217d40d690b518fe26543608e9f0cce179c58049958d12418c58182f1132931fe28d8529141228e478988ee94db31fc5364cef8cca3b4263fc5e719421b0433d8c7e94db2a1c360851b0cf629b2553c689004643742ac8c590d6e17d48358aa70e0e13643328d890a1d265632389948beb10842518e891e8a18fc840805d0be9265626c8f5d0ce63b046c445f58c8e10842518e890b5a18f4318804519dd17ce2f985e3132917ce4c989ec81b717d42f980db20391ade35b802321f643f64f689958bd6265287dc6b7004643de2f189938bce264a76ac0cf0c251ade86e802321e23b542ac852721ee1adc07e90fb0bd62a1487a8a10a1f7326c87cd0f516511ade87c85eb0d122a0c35b8a2ea1f31a2464c86b7179943de86d85eb1dae2a0a86dced719313b5601190dd21e2149c2f18ed501fa15642f38a7d141e436c87ac1ad21693b562f190f50bce3b5453d50f58d8243ce2f38a7aa1e327fc877ca010bd62b2a469c2dd11a543b6337844f0a1d27fe2f185e713fd43ae75a8a0e8f430e443d048938f3a224a86ed0dd004643ac52f85ed184543ae86e80230bce1794523409b808a026a874c2e305f9437601190dd21d21e7424084bf21c2149c81e50e9804643745284f9788163e5a873c6930c1d437601190dd0f3a120425f90e10a4e438e2f290e2a1cb0b6c85e50e38bce294a870c6c10c1d437e80585cd045a184a86ec0231559436e3448a2b14f61ade1c886b6a1b3179c2f289faa19f178c2f38a5a939b17944e650cd897e02da865caad14a130e61c882f107660e22528cc390bd617a45284c3994f217b461c503d950617b46214c258d8242fa556c5e50bc6179c526489f940217b455542d7808a0252011c3950d12073416b889f0d82361c2a2838b1cd60bc4556909b0902008c4658618955b433c5b783ca913f432c0e68f7f184a2ab444f85e50a4240f460f4c25a1960e540e682d7219e43347bf8b6f184a3194290904f189930960e690cb05ae30925cfc5e5173d30961ca827b21a90f5e3a2876b072a06b41eb83d905c20aec61282fca1ab179486a50d789723d5a86ac5e31841434e16a8286a1a30aec143504f9eba413a865c39505ae432a827c50f0796413a865c27b2195433e05680b505921204145801d01294336320854d071909ee16a827aa16b0e9485a43d78e261dac0d68395071a0e1c0b4839f1a3a0f5c04182bb0515432e0e690590a4e424e8248c98a113424c5e65059839a149c751c5e50bc630ea6c2c5e50bc62e92612c1dd050d073e20688cf0902006c0e780af012a0a32467c40d0b2d0b5e0e69059119e0b5a556d03d2111233e16a86bd04be42f424080231143009c20690c91b090b5e16b9050912742fc24042d7839a097c82c854305ae1a4c62c8893114243245f8489f8bca3092449c5e5112643245ed45438d82414216bd0590c8e097c0e682d7155a149c46789ab0a863a8c44f8bd49d4727d407e8f7f035a421c30c82bb1d463d7459748cf919e1a4c62c88af2193105c74485ad081a081c01550c5890230be25f8612955b149c56a47b384961b1e065828e85af41640e68aad185e179416b846d218a0aec13c900b0d8e149c4e646c7849a149c5d48c47188206b430686c70f6530be2f2825f0d26316486386c5049a11b42938ba9139a311c62080fd0c1a1ecc389851b20ee30bc0b48114a18f16342d48e89040e0ffc730848085af0b5c862d0bd0f3a1202556c1cd155942f625f8614955b17942938aac98b313840bd85508f431b1434483b718b21ad42a286350f4142de1df866d0d6941660e690bd216e13640e68f7f218a178c287866520b1139e76784e6a18b42dc26c81cd1efe143c33290c50bca149c64c50c58a4e30ea85bc1cd216e42f685e85e3218717a461150bd9842179462d50b7839a42dc2f185e90a3630b285bd0b70bca146c63950b78a3630a2849c5e9174d416629390498bd2310a806c5e518753fa634482f11cad3e9e85b8ad69f4b17a45554f7f880a12ec2404f658bc617944e44edd8bca178c5544cbb88c2010423447d7816a0f2a24cc7d70fd109ee0fd8286839b09ec1ca81cd09323caa142c17f197507361ca827b039a0a1476e838b1cd618b417889ab0f921af41e582c90c250d4e26683529dbb07340bf80272132121a142c3950d121b1416b828705161d4424c8285090e18b4013881382fe0e320e6c39504f611f423d855920b205ec0e6889b00ae0174840887b0ab20e5423e847b20b205ec44d86891b0e204a44dc8cb1a7207cc14341cd84f60e542ac905902f605a423d847d16de3b741ca8f6511360e544658d39050e0a2c0e68083070e0e7c2f189d3175e3aec68e870b0ec93d964508a8a9dbb15641ca86891b0e)) (q (ReplayFast.packedGroup 6 0x353c5874a9d804626ec0e74a8b8b2207bc2d4489b872a27ac44d43d7839e008c1eb89bb8856265e269855709d9203e34486bd1a621ad21ebc1cf07ae008c26985570bca13b421289ba87af073c1eb880e90cb07cc12f828c87af008c26985570aa217942f3899710ca288c1ca84ed08620ffc5b9848103e6097c05783d6932f179c2f2802309a6155c4cb8d2b1469265e2f280230aae316426985570aa205a4462870d1d2a148427685690862109407a810d17ba3ad46a88af8901f008c2698557101e073a463d00b03e6431a462d07701ea13cc82f843107fe3984437c59103e616a2407c5e509da109454e478b8cde190a0e7c1cf00461e2c2698eb70fcb178c3d5c5e714791e2e55681cf8f56073c23d847d0046155c269855102d231643c587e50bc62f3a3f2c9970bc606b41ca88c5119634e414582f701060e1c68e839f0e223b223d5c1cf08f611f4011855718b21e2c3d587e5072a178c407483b85e20ef41c3480f90de2a2a3f2c55708f611f462c87e50bc60e544078a8a8fcb155c32489ab0d7a0e542698c59035a178c41d87e50a5a148475b894917f2354457f483b918e2a2a3d5c47b0aae0e54269883b11960a2c24b84ec839f3a8c76e8023039e1eac6c24b0b87aa3f6c76247ab80461eac2f18b0b1ec9318607a8568961706b43f28a778bca2c2a3f2c55709a63b2c85a47ab8046155c32489ab0d7a1f920e7cd850aae19244d586bd039e1f921ebcd7d0519073e2f1855709a615440b48c591eca0bc42ab8649072a134c34481ad039e19c47f486430902165405980af005635f413c828f05760f643b2870b1d99073e17883950d121eac1c383d7039e0e7c3f48d150596298e2f28c288f570bc4344825f119e34543a8c5e50a6b148461444cb835a3d5213cc55709a60736026804909e5008e01182790996073429a8e1118c914d601181cd0f3a121c3a882790996008c29a81cd0f5631843ce8487097e02d462a8e7717621e8435e8c670ac2298c58b83cb074a1ccc71285b11c51298e296852112ce2cc462647918ac21e443f18d4514bb3b840b48d54839b09e42658c5b039a17ac52f41cd839a14d601182790996308c24283ff081a17a47448c5a8997008c29a84cb0f3a121c3a8c2db0ea1264e82c82628a6b14d435e80230f4214d413c8023132607348674a578d7a42fc64849938d7a42fc24146d78dae19e229ac0230996264c29a87ab9cee163486f8e89097e106c243453594c609e40118e7708da07343ce87a1090e1a5405a85e714ba29642b088a10fc21e3c3d58e2f0a6a183452b84c9049a413a531c279039a298a4c9c79d090917d61e583868997178c26544e585e20e3a265c27921aa179c0e68a5a84f309e435e802307de132c833909b0782264c05b44cb804609e42658e7709ca121c2059029215d139666b866b215d132e265802304f21af43d044cb84f21af485b86c3004639dc2fa81cd09ca198484d84871c1a132c4ff499385ba3cca265c5e31326179c07e8a65099629da706c40b0a1d324624383ff00521af41f7827f0d620f0431a8263016e324430a8e6b019e1a6c25145f5804609e435e8483217a0b5455642799c1e008c70885f504f243f40118e0d1c1f17d413c8e0ea0b316448474e0f8a4e27d22fac5f504f2008c70790f71c231e7461284869c1f17d40118e0d839a35c66128482932f178c4f745f584f217d429389969a9f0e7c6a748a18be2195c35145f589ca008c1f781cd090a00a445044e5a0b2422a1b3c5e714e509e6011868904f213941b3879d090e12fc6a3879d090a121c25f90e11cee437c05790bf0d2606f48388e0d01fa149c5ea81ad0a3642d463e8c19165e35c42fa4e0d95862a6c56881ad0ac2383470785b11c2141c62938ca086cf139413c8023213e41c485385eb0a360d9c53450a78a360d9c639509f84f2008c27290ef17ca41c46128487081619dc07e8e77213e17ac51780fd035a146c85a8a691eba284284fcbcd21b643e2838c52720d72a0c61bc5eb19312f9664d85eb1509139601181cd090a009c24184bf1a5e007408983ff015e1392518c5e9159509e60118279039a28c436285270f42179c36285e3186e43ca536c263070d28c613c81cd004639dc2938be50f3a121c05784bf184a437c0de8a6d0bce2a04539907114612f962938279039a2f942f190f30bce30de28d867b14c92f963608aa78bc643ca3d8c2f102fe39aa13cc023090a09e43ce8aac84f3008c24283ff081a009c0148483097e02d41f78e7708da0e546978285049a178c2938aa7217a09e42d58ea3214e1f942f28c310f6230da553c6c11d4643242f28be48fcb178c2f28c3c8f431e7486046b78d8a4394241428582fe0a141c54023804643742ac8c590d6e41ac35b80231edd1ade35b90dd0ab2316401187a1154e1f947f288ae8fcb156435e86890c8e1a743f28fe50bce28e428e8a428fcb19ac81d837d0d691e8601185f30d6e437401190f10f4243ac2ac86bd216e1a2484f90fb20ce361c1be8551099203f436185eb14fe28442c4865f8cbe1f9287dc5eb0a4e2a0a84fc0fd0d7a42dc2938bcd1652326475a90670e7a0e7c84f50eb8ab21af4344908b20ce361c1be855109921af485b86c301fa178c2f38a77a1d629dc507873b0b161b46171865f0da1422e2f1852721e5420616e8618a03b) (ReplayFast.packedGroup 6 0x2eca87cd0f90a3a43e42958934a1f7130423450f9975a149449950f397e6253c28f8bfea1df2efc28f893ca1d728dc29588eea1cb19bc2e550e3888e11a286ec6e70a29436e05683caa1b3086c1a0445b87fa116a6a0c35b1a81433e84f830ca1930e941e950c79fb61a9224cc3a509321892860c0af0af50f061e086070d6542f6290852d12dd42de2938521189142d636282cf07e142be3378643205f164c81750a9883e126a765c5951d95429e463802a94bb10642794537899a1f343e5878f1c72297429b50a3869e3ee63628fb8a13f07b40fe802aa13719c411185930892173a84cc3cb05720ad42e6508f889e1182764c6731d91422e26d8e56a0ef179c5e6507194f6179c64c506b8d7a17fc3074ec79d4a3b1a833c5eb0bc62a0a7bcc0c91ef1418e2f585e314e1413616e86129de317ac7784ba985e22ea48264ff185c63fc282fc2f9118941661b0867ca09f0da433e503d99fe3ae4874496d8ac2158c4b64f178d123c5c4624ec386b219fa3b3cec305ff1d9c17f417580ba05d2818c3610f8d40b630c823b08c940a6670845c9aaf144c6ab851494af1a2452b4ccf8a02333a7f4c0af0af13f7626d86429f7f105c7444d8b9cd6362c1c44f7f8cae2fea795c4bd09013b7626c88129d9f18143074e7d8cde39f2766c44f08d13b2e10e85ce9d930d547724e9186a23562740c6711cfb113c2e74e4b835e0f62714c5e71415389e71385ed0bca297a713cc230bce291a44fd0d9113d38960958e7c9c23006c01484329c1f01041224e0d8c8e16347254271899a09c2701c2010b59361620d85aa9afb14a44a74d718a5a25aa6aac367191d2b4e3288ad29a9f12f42bc4d39a0c6428c5f94d3197ca0e1a695c521153d349e47e8523153d338e29685211205311e5f2838894d723e42918a6a986714b42908944984b309471385831c0930962bf857d1c052f9617b82f900552c3e1db83ec94d30a9c1314a57870e3a443214a518d7e0edc35a4a0388560ffc2404a01940217942f38a5494032a142f68c4493c33b3c29b49bba1c640f24c9c671044616342e5489b94e217b461948939fba1a92432c5910b1a3efa409c5cf0b96130c22b480f884a3d7a3f2c2f1077e0e223d0c76507b119367a2846489071a2401582f7206111b607b8302839f0ffc24240b389a242a2011c023039e02cc84c848287df2ca42f48b0c839f02cc0118485039e1e745284379985a17a463940238166073c011855b08da0de456585eb1402349c67183ef161d0de623681cf004602cc4dd855b0c921a243d086bd13561a741bc864d20d50de635e86890cd6335c1bc47a1804602cc4c9846d039e008c05989bb17ca41ac556855b0f42148429684ef1d6e25344e28bfd01ea2e646a881ad216a2c023d0c4d10c9b148463985eb14d111b605987a10d7a02cc011855b085611b469384ed07df0fbc409825f1c6911b6556846c86fb06ac0c540b3804619242ab80b30d8226ac1be81cf112629421bec0b30046155c26985510d12361c1be8ac108f61b043838a028167008c2ab86491eea008c0e7880f0aae192405986bd112626ac52840b3839e008c407855718b21f944329093072a3dfc2ab84d318b2192434485210ad213b402583ff090202cc05a80af1cc235f412f828d0516413c52b8e5f057627845de8c7318f219342ea89cc90cb008c0e7855718b2203c52887e58aae1f941ff842508621204445802b015e35f444d839510c9226e3f2842517c617b452047e58f3a120405987e504f216b2407c0230aae134c2a881cf0c92226c35e880f135619ac61284d31d6e32448354c258c6227ae2158e889137073c01184d30aae154475b888b08f611f462c889b184a125c4f58c46992314845fe4c47981a17ac52049eb872a232c4f5828a984b265c011489b89a6155c75b888b0856226c7af84f30946010c04980ad019e182c3094b898bd628ba532c68914c91f9601585911d11073e3f28023039e35c44ddc55b184a121c2058b888fcb008c2ab81cf09a62e243f28c2509011f960118557039e134c36086491d6e26ac4dd87e4954f0e941654a0398fe35223d8c0f7035242d235bc2350b99073e0e787b10d6e12143ce8ea28f63073c01187b11327338c2ad8813161d1ec635b8a03039e1adc01187b10c921af42ad89ab0f422a9a463c6710b2a190a3d8c5e3039e1adc0118c4719c6204c4c98395155a156c27980f50f62231c64e8bcf13de43d45954c4780462ab435b81cf08da43ca5d4ce8d070d2c3e4c984ec8f630bc43d880e31cd523167358e8107111ade0e78023118a1adc556c6490ab63dd254ec07708c9204e32084d7102529961788d1494af1a2401282f720620e1c33883ca918b178c0e78023118a120c24283ff081612fc87384ec939b06b481648c59cee008c4628ce3118e264c2ad852109da11842688bf893270e5424b8f2a918f0e5413d48c58046156c3248689118a1af43d0869d0bce148452b8a65097e19ac1bcc4870d6a0de47cd48c5804611b42f3852114ca32dc51e446d8ab61e84215879d0d2a128c24380b5015e264c04980190509073e01186490aae3dd40e743d781ea3ad20e7c02309a6155c2a8816918b2073c1eb8a9d21c6273423685e5175111b632489ab0d7a231c1ca846d118a1c3c384877d1c7217946238c410be218343128efb049a))) (q (q (ReplayFast.packedGroup 6 0x3fd67fa8764a1a30e8471983d3049a4342205c40b0a8e121a8f4c0e50055479e12f838c994b006c65251e5856a413405b51e3840a402a8f0c6bb0e4d477e07a8d66a2bb4574015516b898a45aa8e0c243048a01dc1b551838182470215ec2bd1f413a8626982f102f63a823b7c4d1228511d63248687230510462b08ffe87ef0fdc23a876f082147767eb83ff006d476e2688d50a3b3012c27651d787520b9c1b84ccd869233328eac2a1042d474e3378ecb236200aa82dc4b720b547461a782230485473e2ad84f4a39b3f6c7aa47c1838e12dc3e04d9d829a36728e5c0df023d3eae25e8fb0857b3eac15e51c981da04da8e3c019238d0dce17383728d9b071413686cca38f009c21a51c581a618628e1c13b1b6d470614982c2a36f240c2b1890ca36b03a40984e73807a39ca86bc4bb080a11723bbc5b31f821c943bb85d69a7f345c21f8a55801a293e00987be93730a4c86b48df937206bc0d688de937324d40d589b091d323a449f81ab137123a60d781ad11d129262f385f8948f0e64168828694470d8c7dc498f82560592411c10906290d964118a4906ca1484529482386ca294c41186310cde293c2ea8a4d146a3a242128a22904728d41b28a53131e293c2ea8a4d104635b4511c527148d208e52a8a23088e0d94529898f149e17545268a8b104646d4523914d1a7d46d61b2852714a5295652a88f0a367129c2634a5586ca14b45294a2386ca294c4c78a4f0baa293454591b31046288c4788a55148e1344212914d0a2a39cc2784a5586ca14ac5294a2380ee119c20b84dd2369263e4c790ca941701d423449fb809a082a4c7c36514a63d7c21291b7148d0d961a191b313f60da41ab836511e2282c51182e31fca29541d2876701ee263a8dfc6010b9546ce8d98a530d8246cc52983611c9933461b081ff237a0c3434a8cd10b5146f631f85a8a367208c8d98a4f0baa293451a81ff041216a4212863f148e14ac47891af86be46ba8ddd111005603fc18751b987260c4a8dbc51d0a5629244788ecd80ee3b328dac1290a290d36333834ca3673d1c865434d869a19f28d8c59308a6173a8d7c1ff151608242d483110806012c07f802aa35b19442f886a2881b18f42a88553081a3caa8d5c52d0a4e23ca530ca610a5223e20a3c64b028d46a634d84eea34b0e5c8d251a789ba14521a3c3471db146961a38ccca3470b9c68e83a10e123e2c1b94d618d0e35828d0c04d2255467e02c8c4701d200aa821c29520853a7632d8e9d1d89424e7519092a33b03242634fd3809e3f4a1fac4a909fa0fd28cdc2af016d466625783f908790f9e0748e7e87bb0f9c1ee869c984f068c6135191a3221d92819c5572065465e32c8e9d059546568c3888ca327122424051918e2a462a8c7c16d1c91463607e8eb4a3170b941b951898ab613b28c3c05d00ae11a28c2c63f0c620d028c1c5570d393ebe35e8fae9eeb2b847ba83cca3030acc7908fc6a2ff0e6c174834b061d2c3e35f8b0e87831af41e04d41872e3502854c55b215144be1c9912ea2fb39dc01b420f80a6083a0b9c08102e53d260288f488f8316dc3e08b688f4309d413b87a0a2f70b540fb824aa2f300f403c48cd873623328bbce891516105a8bac0fd0ad545ce1cd869ca2e3012c219516f9dc645b674b856a9a6b34d433c4d378c0a34da769c2ab1da545ae1568d78961f0e4458742ff85fe448a63fcc7f0c1d3d1e2c68f46a2d301dc0958162a2cf149c5f851658ac23b128b1c12d201145860968515222a144a8afc12d068145768869112a29708e48a5515b824e0d028acc2310681455e16686030c2545562178e02a2a719c41118812a2a3163c20e8e88a29f16b42d4858f086545362188e029117179c445514b867608b42d491498c7e18c419f514786820cfc10f83c8a28b170c321490f8746243a8a1c67302561452653d00b0b1a088c8a08201194d450633885cea27f2bd42e591258c0609a2636c56118d92f668928bd89fbb09846f34d998ce63f72164c28d051e0b24134414785d2395a09ec13d1b42051c6cc513d883a1354279461d8c3a1a9a89dc5ed0bce2e9a84ec66f213944e68878612a26b1a1c89a4a05874a0e8c502513787460dca89ad10d1ec53b763198edca267173487286fa9ec713647b15131809a3a22897c2eb061d44b607486e6a2570ffc0154b478a4e2d1a7ebcfd7006d44a609883408e7f1cfc17e4d4f9a9e154a893c2b90c1544562608458950f44545434d698cb635a2788c5011e2144965c583a11665145e28b8d38a2470e8c1ea512188fa126a88fcfbd0c2544767958552a2372bec2938b0295ef19c4886864295cf2b9c57b4ad987462b6288cc0ad0791445e886833ca22b32841288b8aa22719cc84e4a378a4e28da888c2ed05de00aa886c2f32219443e05680af0c15443617a802a9687149c296894295ef2d0c1d48af69bfb385c2c18dfc98db158c6364d7d9afa2fca87ccf5b06260bb401550efa1f243ba885c67309ba0bd43215109983a149c5fa4ee58ce63b92883c12b06752b7e1d183a515bd2b762938adca20b2e6c881c527171d44061d18370a1ff0e844964b3992f6157c4bb4aed96720ea45764ae7874a0e8c57350fd8e961f8a072c0e501ce190a0eacfb50746075279dcf3b10b52b4e33c885b15a541fe83f8ffe876b0ed405b50efa1de) (ReplayFast.packedGroup 6 0x12a422184f709fa13e46d48dc302aa46d4662916b195e36ac15b8db51b7206746d880c91f953f3e7e78f8f9b8e0fcc7c74fcf81a212a47bc843f087a16d427e84f91b6236a46e182b7098a33127bcc0d100ae1de478a8f79098a3eb62be8dc29f1f36d411f8db69ef302dc14882b3056e36cc6d881c70b6a02227b8c3f31b891cbe13682be853f0cac6db4257853e095c39785f89eaf40a46de4edb897a102a747c3251b6d39c61c0837b206d391603f8f709c7b36cc6f4ce411b551e666be87989baf16dc25b8f671f2610fc6d0c01316d135f606482a320b534362a58e76996316cc3ee87250ec232c42ef85471b7d33d62d9829500a607040058013000a071c6d982b104c609a41358383057e36ac39a8f671f22391c0328dbd1b2633d46e184b9033e292267ac05d098239b46e080d1095a3de40c98dac996332c466ec4ad1b8132b60a6806684cb16cc524807f00fa002c6d98dab18d60e0c158826b04c9292614a80530f7e3ff47ab81c1038e36bc1358db306f638f47478381118924462d983dd12211e666c98617847a36da2a3c5b3014a37041f98dbd00ba12ec2028e770c2e36e42a38e6d1b661f74392875f2326467230bc1a5033a370c2a58daa8a8f37041f98dbd080a017415d85b3014a0a541068cc1197e185c6d581930336067c6d68da91b86142c2a3853f21ae1e64098813500320c5c57b82170e4a10343af848923391e6606881570491185e2d980a50a96370c0d18da901d23bf46d987dd0e4a1d842b385fc87bb00040058cdc81bf16bc260805d0b8a36c414a8603016e37040688d93092a36fc06f83dc892b02042538cca81bf03446c985c51b6216bc6608cbf092a36e430b8da901be0c646dd91d51e3233ea30bc449089e16ec2d7805d0f320c5c8ea8f310db6019c0328139005a04c40768af6892b113c26086af0af10f76260805d0c0602dc0688d930b8a36c414a8cc1197e1bec28585031b521ce47418ce91e3a36e430b8db681bf36a424a85c51b6201748b58db5052a16ec2e085af198232fc6e080c907ba36e40d080de87bb0ae435783dd07960f2417886430a8e33d206fc3ff097a037c6d584e38a96121a06fcdb90b8a36c41ff84bd198232fc06f84e31e55037e6d4873901be0c646c991d50082034422f872108ae01e473284f70272047a271ccad0b7601741ff8423083e113c3cc8af701da151c2714799826e3e3c0758ce88e7336a47418eda87cf1ce46dc819d034236ac1f38da88e7312f435791268baf1a7c2bc43f3853203241f982bf0b6212a42eb87b71491175e14c80c907e60afc2d887990bd6175a1f9c5b1053212a439a87310e723d9c3b6875f1c8e110c2fe919d07e60fe42b184891b7e3cac6e147c19b6a0a64064905b1b621f04678c22f1b6d1f066da8dc5053212a40648daf0066019436d86e30eda1d7c67885e523391cae2548dc0825f1cac6d6812f02ae03a46d5819d1ce236e2395c1930332065c6d58dc31b7244b4722813902b213dc2858d931b7a1cac7b38f911f9d1cae722850b1f5a36cc896872b0e6a1f046d882b5045e08cc1b18daf1b6a0f140e2826d06da33f23e0ce450a163eb46d98dbd225a05646c984f702721f046e38ae1079e0f7c67bc2c31b691f063e08d0d000e33da5eccb691b792f4635e8d370c292ea633683bf07262ea25e0cb431af92ed646e852711cd2e06211806f08d52cfe1868ed9165b01240874af385aa47ea571c527175d284e5028a130bd6287e5968bd107422e02509c5eb140f281c57983a9167d281e1d283a315c528165028a07142a0ea45194a05940a284c1d08a1e927f140c28481d29243243c87f893e921f243c4904aed9b4205146f44ae795ce2f6256ecaed07460e9456e4aed8a4e2bb20a5c145029605346eb4a538bd2294a530d1ab14c126468868d6e93172ed45e0899101f6262a5e0c0f701f227f25dac8f311b203f447547858a52319205dc0c30f0a2dc2017c0bb005d044e025811296e3122c8d949118546332a2fdc29f0bf5243e487891096cf03bc0be4ad9874a2b6258ccb1916ce0e845da4b2396e22c8c1d08bc09eff17b452246598cb23dfa7d5c5eb0bd228d2761c6671d85125624a853f1f553b8e0d68ee2a43713443c54ff18caa3fc290cc2db0495485e1118248a42b0d2c6af51cd884a336267fd1cd19fd484e35e860e8d030d8434042ff85ca0bfa908c6bd0c31483e122900b0455411631a90448b3f36bc2cf8dbaa41b1a4c33d520b8732348259ec2230b9e18fc19e47a98f522cf473a52098d2a4142903cca3051d4816080812902c540562ad842b202a3572901c02709be05f46875201872a47fc12f8d30a3ff00ac0bd8c46a10710c4841428d851a033c04a51fd8b2207cc6ae51fb873607dc14350c78746431c89151918746464489151f981a23bda7fcc6910c311e8e78d81208b471e8c7fc86210b4547de2258514a3eb0f845704215838608528f9c6551f0a43a28f6c08f051d3b062f189c49ac70d546b14cd78caa34d22b8c57119ad377e6ef8c5c9cb3377c5f649d78bc6459a313c6910c1e3b048f686270c56396405b84c30a1d1f6632386490fb1259629689649343275c07d89a0a3e3181c308516986aa45a28f7c691210147b6313862b00b2017428a51eb8d223f9a59cc2cd043e09224b6c96d1671295e1c2854914ad)) (q (ReplayFast.packedGroup 6 0x1f414d84a5067236c402980610e0a2dec6e38f6b1ece03640128dbf04d20db473a8dc3098236f42db83f9087d2dee06c8025098a12fc6e18b7b1b7d02f60748dab01d60364012839f1f76451438280bd098a12fc9158dc2817b45143828fbb1cce03a46d5839f067236c407680eb004a330465f80bd0b5e33a46de8fcf244f067414d80d9004e0dbc7228f7982f212bc3dcc52f0e5b121c6df40bd804e3eec73380e91b5601f414d819d067236c402980eb244e1e24396839f004a3de46d981c70f72179c05e522b9b7e39d41b78fcea453121c24085590aa1489e9138dc3096a12c46de8dbf1e1f3c3c2cf5227a30246763958dbca303142c2cf51459f76399c0748dab033a0ce46d8805300fa03b4075829b198232fc03090531b86370425484a71b7a36fc2858ce921ad414e2558dc09f77399c7dd4fcf9ef236ca7ddcfbb1b8d293e52784449f770ce46d891b51f753f1e07580e9097212dc2598dc31b7a36fc73d90d69f7703a46d5819d073e0ce46d880eb053600947bc8db319ba39127bcc2691f86098a19cc29f06711dce25b815d0d6f364c36785b11b890ce607680eb004a330465f822b067236f421dc5bf0b8e190a19cccbf198203b4075802504561ea46e380e91b560a6c21d86b702aa364c7338773033e370c25e8dbf1b820ce43e04e67818637025bdce7506da09a23b9ccbf19821ea40aa8d931b8e12dc2d7807d0d9d1ade65f8cc101da03ac012822b0f52371c35b8d9302ba370235bc01f016e02e465f8cc101da03ac012822b0f52371c25b85af01d236ac03e829b0d9e007c05b81931b5a39e46bc87c0867336f4115822d0b5e1adc6d78fcf1b250a6e14d83391b8e0a6435546099b8639d46df44e58ee6049219cc29b0522036401284e50986131425f8dbd1b8636fc304822b062e0ce46d48501184e1dce73391988673009414d82910c1208ac6608cbf01d203b419c83351b724604829460989ca130c6de84bf1b7e0fe42628dc30536029c06c80270032007c6608cbf0b5e10fc3b98f2f0c120db45f28e750f5203c46d5460989ca18242d784bf1b7e13146e184c31b7a0a6c14880d9004a09a46d9829d1b720f347dd83171a0636a2272c291003e009405b84e504d236cc14982dd1b691396148801f016e0a6c0138019004a330465f8be509ca1ea4115860b05ba0efc7bc8db48f5316f48a244e5804e007c00c8be506da0a6c14880d9004a03b427080f109ba36a42438dab1b7e13942d785c51b7a3f1c3d48b7b1b853f1e7e18e8d071d1396115860b077e3f1c272429b8522007c0128db1052a0a6c6da8db3233a232c131519d9b620a6c6d98291004a09a41518dc7097e36fc2618dbd07f213146e1829b1b660a846dc80a701b20db41c18dab1cea1c0c7b3919ca44b028c0d2812f064e36e22b3c5b30546022439287610acd414e14e8db2836716bc2e281b31b790a9625682a51ed53f862c08dc2815301fc05445838072160c6d64d05807236b42c18dc0818f00e40a18dac8187030c0638d049f973c6c033491185462442661c269090e0db46614e6f9d06364a060c0c5018234166d680391b2532c614c82c2960f12ac7e9472f8a02110a38cc1551b251aae6da8617846636da2fcc05d016e39b415a82ab1b6636c46da807f038e17e40608cb11f95159e15184a5098212ec2fe8dc31b8236fc06185670929167e261845c84db16d468241e981aa33120aec2351ee236d201cc03902ab08dc6db40399b8205745838dc501a2015c0aa8dbd09861aac6d980b7160e36c46e282ad1b6a032430b81c7053636ec6d7859f007209b4397871903d12c1e583815d82ba01046e280d100f2117c6e081551b792c1e6e28db11b8e185c6d7859f0eed1aae26180d100ae414a2fcc5b50b6636f45838dc684330abc6d9807f055236d415b8dc700a20a4405a80c9095a1bd478487611e5e17e42fe85df0d3e1a846df8dc30af614bc2a58dab0d560dbc0bc400f8342014418c8e6f1ed63e347c9800f043139be004800b1fc11e660648291056a0ac46d88db30f3236bc3ee8e6f0e5d488e6d483351b714886149872e9e333c64032493f998232fc25384a9095636fc6de8dc3127e435a67ec3df15c11f6e09c81410dcb1b9c6d442bd852609b415e87db19f913e60d1819f033236a46d58dad0dca13e46c95113856a330465f802501de488432191130cde08aa910c025056a16f4747822aa43f1dc474787170df236f42d78442a43b142c6e151fb87062bd28eacdb7045e36ba8dac5b31b89445e30b8dae8d97015c365415780fe0a747b5406d80da46d406fc1571b6d01ce04f80a50952129c25584ad1b7a36fc6e18dc721ae45ac06f8db480db37040ac812b00b212a425384ad1b7a36fc6e3840521ae1bec03986710b8a01b488b51b582ce0cac6d88d93025604e418b809f094a330465f8167065e0c8c1938db91b8212a46de806720521b6c2d78f3123a901ce25284a9095612b46de8dc31b8e101422b8073195d46ce6db832b1b6139763e88e5ca35736dc1958da8a33b10fc8c9c5b51b8913e66da80c90066019436d87710f82371c26284bf1b8636fc27c9198a1ff034473c8d9300663e3a7e7c0331a0d3e3e06180649ef30a5c6dc415d82ba36da0aac0d100ae3f3c006801307f236fc7c78f79097e05542da8db1056e02da0aac0d100ae) (q (ReplayFast.packedGroup 6 0x48422e80530b06364c74180c309ee36a406c8fcb023d0a9e1c18db2824b0a6c37c8db300fe3f4a090c0531b520a6c06c84a5098212ec6e18dbf1b82068c04080c30242398c063c0c71b5104860298da9098213ec6e140bf80a636a414d80d9017e129426084bb1b8636fc6e081a30102030c27d8f8c817f014c0908e650dbe34146c981251b6202fc6da8e8304b70304033419380a6009425684ab1b8e370c68082f51a1a102c07941259a0a364c0908e650dbe1bf478a829b036e064c6da809f0249064e14d819300c906de67c8193800a0842090c0531b5206dc05281a3032a066c6e18dad1b5600e407780f11b26064c6d8812104b502f605e8dc68243014c6d480d909ee3a0c090425b8536009c6608cbf08ba16bc67482171b8e1c943b085d70bf9064e04e8192836f014c6d480d9023a031e0638e6e833b0f740a9412580a636a4028829b01b2009c0ce82a905560a9c6d88db91b66068403f81251cce3daa0cec0531b520a6c06c801f016e1b2c05c80d51b2636b40a08195023a3d2473280010dbe018a0c9c0531b5203640138cc1197e068c0ca819b1b8636b46d580390a9203bc6c9843b08ba13dc74187a300cd05ce30b8db0824b3d3c7c9812517263e52097c4c10976370c2998dbe81db1c0c7c981c700c30c6410840538536036401380e91b5601f4030812f02e6371c15682b905660adc6da8db91b6636c4060836f00a603b40c98dbd2302370c7878dbf1cea12c4794419380c205cc6e382b71b620acc6d981c70536064c8c98088832701840b98dc7056e36c402980e91b560ae46dc82b31b660dbc1568db5018204bc05a807d05360364013871d1f263cbc7bc8f6a81db01840b98dc7056e36c41598db3038e0ab46da80c1057236e405a80e91b5603b4075829b198232fc2d78ce91b7a489c238808882e701840b98db5054e0aa46d98db103261c740ce85af0fb906760c9871d00c205cc6da82a91b620a9c6d981c717b201840b98db5055236c40748dab055636e41538db306de03ac1c785ef016a009c22e8e7b0d72370c6e286a10b662e120c9c0e91b5601840b98db5055636e41538db306de0aa46d881c7025e02d414d80d9004e3dcc797825b02f2177c3dc4173867236f40b98db10326364c02780e91b560184060812f016a02b403e829b004e08847e3845d0f123dac09487371f22019c0ce814d079e06dc6d6433982e636c40c98d93009e03a46d58061056a36e4060812f015a01f414d84b70f121cdc0ce83cf07a236b44298db6833b0304658419381d236ac03081731b620ad46dc82af1b660dbc6dc80391b5a0f4406086cd046236ba0b9c0c1025e03a46d5807d02e6370c25c81931b2646d4060819c83d303042db819d9ffa445a0c9c12f122237120b9ccdd00a6030409780e91b5601f414d87890e6e05cc6dc81931b2600e43da8dac832704bc02980e91b5601f414d8f6b00c202d401381931bae36f20c9c50b08ba16bc6654173818209946e2412f80c202d405680e91b560a6c00f809d014a067c0c9819d1b8636b46dc8caf00720ad46e38d931b6202f482d8dbc817b17e46e24061867236c409784771b8e05cc6df80611b5a07a46da80bd0a8e371205ec01f025e02dc0308dad1cf211dc6e381e91b6a12b405c80bd1b720ce46d880e91b5601f42ee8a4880c311dc6e38cdd01d236ac0c985dd02e636fc00f812f016e02e419c8db100a601f414d80d9004e009403087051c8a330c6d945dd88ee371c19c91b51b6105ce23b8dc7003e04bc05b80b9067236c40748dab053612cc0b98dbd0b6e17746d681931a7d177605c853f8072416c6c941738a7e1a7c23b8dc70966007c09780b7017202f46dc83391b62014c0748dab0536009c2ee845d0b5e37140b985fd03261edc6d68f9303d2022467a8db48bbb14fc34f84771b8e12cc00f812f016e02e419c8db100a603a46d5807d01d60a6c27b8e7b1b86067c29980610e5215b229fc4771b8e12cc00f812f016e02e405e8db9067236c402980e91b5601f4075829b01b214fc6de85dd025a39ec1e68dc306da067c7948e748bbb14fc6de84771b8e12cc00f812f016e02e405e8db9067236c40748dab05360364013845d0b5e17742bc8dc28a7f11dc6e383391b6216dc398447788ee007c09780b7017202f46dc83391b6203b407580e90536009c6608cbf224e16bc6748dbd0e6236fc9148487090214fc2448f751b820c5c25484c715e2085a398c01f025e02dc05c83391b6203a46d5829b095e34fc0c98dad00721b4c6c945dd80a601f40cf815300c20c5c38283cd06da39d223bc01f025e02dc05c80bd1b720ce46d8805301d236ac03e80ed0536036401380250d5e370c0cf92291b7e12c478580610f121cc43828f151cea0db41348db3010e0c5c1e283cf059e33da21fc3271b6d04be19c8db11cce04bc6d981c7094a03a46d5807d053610fc6de84c10986370c6e3819f236a1efa21fc3391b62399c0978db3094a014c0748dab00fa0a6c21f8dc7098a12fc6e18dbf033e14cc1fc86f504ce177423b443f838e12940748dab05362da42db87251c8a3cf40cf843f1b860fe425e8dbe825f129405e8db905362dec6db8327025d2dee25283391b62014c0748dab00fa0a6c03087891ed61c1478a8f6716f6371c7dd84bb1b7a16dc6d0843f894a10fa7ddc0e91b56) (ReplayFast.packedGroup 6 0x14c6d4805f1b7a13f401c8d9301de0aa46da80c100a636a415a8db903420abc6d9807f053602fa077c0ed1b8602746d580f101de014c6d4829b01b200946608cbf1cce04940908dc70f52047c262822b062e3e340d08db90d5e444c2bc41219b8204846c9805f1b7a185c3e0412580be36f402984fd1b51048602f815d1b7903b60768db1024203043554121813a36ac2ae8121024a0c5c01280ed1b620ad41158cbf198203c407787a9025e36cc03f8dc700a636a40d1805f1b7a0a6c3b98dc0825f390468c86bf1ed104960768db10242014c6d481a300be36f4280809d1b560a6c06c8e671f1a01fc8fd8db28243399c6dc812500be36f406c80531b52048461386ff1e7a3d3c0768db10346140404e8dab01de014414d80251f1a055c0068db3088a0abc2d7811f0456371c19f8d6f0cda1a8445941258242017c6de80d900a636a461386ff1e7a03b46d881a30a020a6c1198db5087a03040068f8c824303b46d880531b52068c02f8dbd0a020a6c18b86171b6a36dc0608237045e364c6d7803300ca1b8c0928fd31e7a16bc80140ed9cce017c6de80ed1b8e16dc0298da90346140414d809e81db03b46da80531b52068c02f8dbd0a020a6c06c82ad1cce047c7318f8d024204e418c8dad1b720f94672411f813a36ac013802500fe02046d9811f1b7d04860768db51cce014c6d481a300be36f4280829b01b2398c0a091c3047e364a076c0531b52068c02f8dbd0a0203b46c980391b5a404c6e240ed8182014c6d481a300be36f4280809d1b560a6c0138025013e16dc6e380ed00fe02046d98dbf0566047e25f826902f6121a076c0531b520a6c0d1805f1b7a140405fc0d91d06398a04fcd1714aa111204ec05f1b7a014c6d48051053601f40cd809d1b6204bc6da80bf018216bc04f8dc30a0212d437a8f3d149d027e02f8dbd0e56027c6e3811f1b721abc0978db501da007c0608121016e014c6d4819b00fa05a4028829b01b2009c00c8f091e5e054c18b83cd06da2f940bc80f30a5e1374860415380fa02746d880531b52066c0978db5018202fc2d7829b02a5047e0978db5013a36c40298da90632047a097c09f1b8e02746d880531b52066c03e805f1b7a0a6c06c801f055a399c09080b70d9603546c98dad1b8205042548db71e223d246e18317063233f46dc4121813e371c0298da9033601f402f8dbd00a20a6c25284bf098a1bd46df8dc31e7a04ba05fc09f1b8e014c6d4819b00fa017c6de8051053636d406081210dea3cf405f84bf098a36fc6e1812f87f2140421e40bf80be36f40298da9013e371c6da80ed017e02746d883191b7204bc6e18501003e02dc060819b053601f402881210dea1dd4013910f0d3e15b429785330e5904be00f8fb3016d04860298da9013a36c405f83191b7236d4076809f1b8e017c6de801f094a12d405b8fb31b8502fe02f8dbd0e5636d406080be823f030408f80be81db030404f8dc7013a36c40298da90336017c6de829b01b2009c05a82b9056636e46d9831906de03b47bc80be813f399c02f8dbd096e02746d885b700a636a40cd807d00a20a6c3c486f51e2a3cf404f81211b6a07a45b48d9300260014222811b1e0d04860298da9013a36c46db805f1b7a12dc0cd829b00fa01443c48f150b6e08e47e08dae813f017c6de84b700a636a40cd829b00fa02746d885b702a50276733811f00a636a40cd807d00be36f414d809d1b8e36dc11b86b6813b01f40298da903360a6c04e811f00be36f406c8025056e08ac18b809e823f017c8ce40bf80be36f40298da900fa066c06c829b013f13f47c6409d80be36f43958e670b5e014c6d4819b00fa017c6de829b1b6e08dc3678d9280bf014c6d480510536330465f80bf024216bc02f809d1b6217146e3809f1b5601f40cd8e670f121cdc3ad811f1b72185c6da8cb1074a17f208fc0531b52014402f8cbf1982048404e8db1013e36ac0cd829b00fa399c3c4875b1e123cbc2e28dc70442171c2df85af017e0c5c06c80270032007c012811f06da2f94850843b09c205e42fe812f1cee1a7c2bd8608823f0f141e6869f060217f42608761016e02e437a409f81de03c421d409d813e364c09085af017e0c5c0298da90632047c6dc8db7013a06540cd81191b5a36ac1f08e411b661f7479881558db6019a08fc0531b5202fc18c8db9053604842d7805f023e0c5c6db81551b6a0f7c1e28dc1018639146d98e411b5601f43df81c31ce236ba0aac29b0182017c09085af1c8a36cc0298da9017e0c646dc83171492055403e83cf1bd105560608a490586002c8078734823f0aac1588db51b660304722409f817e014c6d4811f013e048402f80531b5200e46d681951b82030c2d78cc1197e36dc11f823d1b6a36bc6e28ffd04ca01f46e38dab0b8216ec754411f9b720c6404fc1551b61017e02f8d051b2501ce6e084ab1b85017e0298e8300be027c033405f80be029425280bf062e014c6d480d9003e1b6c37b8f31023e13dc6e084a7095a12ac0398dbf1b8e370c0c98db106320afc6dc8db719fa035a15fc1210b5e02fc0298da9003e0c643ee8db91cda36ca090cdc10242014c6d4829b003e160c6c98e83067202940ca81a11b5a36e468582bf1b690e3e01a80c30176131c6df84891c850afe6c980c300ce1b8437187370ebe408c15f4339804e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc02e80bc800b05bc6e0812f1b7a017c0298db1052a34146c9800f026e04c418b813902f21b6c7988211042e00142d790d7178a36fc05d8dba82f334146c9825b00bd05be0b78db901da01cc0978dbd00ba34146c981791b5202f60d18dc3195e02f20bccdc1025e05d66de850b1f5905be076812f1b7a06840d2816e81db05d46d98073025e36f402e805f00a636c414a8d051b26030402780ed1ed602046df84bb016e0acc6e381790b5e0f720bcc0531b6246d4443417580e6017c0298db1052a34146c980c1009e01fc7b580ed9a0a364c02f805301da36c20aec0351f1d055e0ca8dac82a7003c09c86e7064636da039cdc120a6370c02f80531b620a540608d051b2601cc05f8db9025e36f402e84ad195e371a039c12f1b7a003c0a980730261054e0978dbd001e01b409b80738a1601ca08cc317001e04e408c86e4825f370402f80531b620a546828d93018212a48c986d280ab15040bf405380be0aec6828d9300aa0adc6e38dc100a61f046de405382a6015402f82af1b6603046828d931b8a04bc1108daf1b12014a0a9c055056e371c02f8dc1095a0abc6d9807f056a36e4148805b018234146c9800f025e36bc0e48f711b7a054c6e1809f0b5e113c11481371b52068410c41539a0a364c027800f034a2c1c3ca802d0f060572097c03300ca1b8439b922080a7072402f8d051b2601541578db3056e371c14880b500b6003c6df85df00a633ec6dd804d00560ff46de85b10442304a02ac0551b8103be0ba8db680ab016c02f82bb1a0a364c6e280b701de055c6de83f31b8e015426284bf0456370c6df831702a646ac28084e52332000c79e86e31f1d03be6828d931b8a017c060800f02f236f42e284c1097611546e38dc31b7e088c10e813701de04ba0bcc5af1a0a364c02f80c107e6371c26284bf1b8636fc6a987791e7a1cdc371858100ce36b409c81bf079e460c1628db304d63a320bad22501df068c6d4405f9b6a017c6e240c38fb636b202fc17300be16cc2da8dc71b7a0ab40ba405f9a0a364c02f805900b601746d48e671b6236f4061817910920c646dc8db7047236bc0e1803300ca1b6c3b88f3101de02246e380a719fa1cbc6e1417980be34146c9805b1b62399c18b81791b5e08e46db40c39a0a364c02f805d00b636c402c8e67208a030c18b8671068208e46d78179842a00cc78c40c39b6e017c061805d00b617340588cfd07be1b0c1e540c39a0a364c02d8db100b2399c6dc82a1017d017e0b980c31b8e34146c982a302f205dc05b8db31cce0aac3ee8db90e423cc43ae87290db6017c6de84b70da5017e6828d9300ce04e402f8e8282f30a8c6828d93094a399c3698dbd098212ec6e08dc31b7e12542b3819f034a071c6d58db91b660e0c13081c31b5d030e6828d93055a370405b80c3094a130c25f84c51b7a36fc6e18d5301021de47b38f151a0e00cc6d7822d1b623c0c3ee8db91b6609841bd8383070240da0b7d21d1b51057601583fd080a36ec5b88dbe824b04940be40a98566173202ac2bb1b8e13146e18055018612940e481d11b5e36cc14980a902a613e20abcdb50182130c25d8dc71b7e055c0e481d11b5e1f146d94157897636fc2608dc30986371c060800f0456054c097871882a7068c0d29222825f013c0408299094a41ec7e98eb1005a0ff4730409f8c2e130402d804f1b6a04bc22e850b1b523a0c12d8f9102a6027c05b415381860ad415782b71b7236cc6e381a100fe0a92097c3fd1b7600d420280bb1b7d04961b683ac813f04940078db51b6e027c09c82131d05027e1178daf0dc21cdc36d8f99001e04bc6dc81531b520cac3cf809f032e36b20a9c6db1f3204bc6dc822f1b5e1b8439b86f7015e330465f81a1013e0c5c1968321024613dc27e8f56813f02e4056809f04561be449f8db31cf20b046d6412f815a08bc6d780b9064a08ac37c81c1057a36ca092d1d5024300cc08fc0b900c903c600784f709fa36a419a813681df3cc43b88b690026391a076c2950182003c7c88f9300ce06dc09c8ceb1d0502fe6d481a10e71017e00781310dce13dc28583171b861a847cf877b07560db4297805e813f013c37c90251b6636bc03f829d00663c1a04ecefd1b55017e0c28daa80a7016c8cd8db30dc21cdc36d876d009e02dc7db82b7056a36d46e38db9018212cc6898cb1074e17ea028d0071b61003e013805f1b7a02746d5800f094a12d42578dc309c636fa007ce67024a02fc6d8805f1b7a014c6d4829b001e36b40ca8039a326027a007c00f01de371c08f80ed1b86399c09280bf1b62017c6de80531b52014414d801f007245ac6c98db51f1203c43bc8f3d1e2a1b8c0db811900cd03c602f8dbd017e36c400f80ef1b8e03b46e1916b1b6a00e46c990430b5e014c6d4829b00a204940078e67023e3e248cc83e71b7d03be02f8dbd017e36c42db8e67024a014c6d4829b013e065429f8dac801f049405f8db100be36f40298da90536399c0778dc70b6e003c6dc82ab1b6a1e646e040ef824a02fc6d880531b520a6c06c82b9056636e46d981a1063205ba05fc0ed1b8603bc1578db3056e371c03f829b055236d406080531b52014415a8db903421bd413380f11ed63d3c05a80d9017e36b40908e630f4a470c11b8d92824313dc2b940f1813a36ac02f8dbd0a5e152c3d78dbe817f) (ReplayFast.packedGroup 6 0x487a005c00501aa36d400082951b6243fc8ea400980020a5c6dc82931b660a646e382951b623a3c38b4001800e001405c8d051b260004005800d1cf212ac25680091b86371c6d880bf1b6e47d46dc400d9a0a0034007c0d7000900360058001014a001c6d48005017234146c980d519ba37046d68dc7095600240a08dc31b6236dc67e90071b71002e0008317001636c405280071b52001405c8d051b263a0c78e400b9b8200263958dbd1a0a364c25584ad1b86371c2e2809e80070bac8dc40018026001c6d4800302ae000c03186e10e6e1b6c3b880071b52066c6d58001001636c400680091b6a003c0168331066e00cc6de80351b5e00e477e8db28073001405c9220806b001473c80071b5202ac0078cc1197e014c1fa8dba8067001473c80071b52068c6e1819b1b5634146c98cc1197e027c2a4843a805b001400180630db63e640038da9033636ac000800b1b6200340048db5017202b46828d93001e3bf46d991d5038a0af2001c001001636c400680091b6a001c6d48005017234146c9804f1e0e00b4001803500663d246dd8daf062e0182006c00f00fe01f404e8db2801700040038da9000a02e40568d051b26003c0288daf0386019436d8f991e62084418b8db7001600346da82bd1b6600e41f08dad0f7a01f404e40399a0a364c0288daf0386001405c80ad0002019436d8f3104220c5c0058f99001a36d415e8db30112001c6d480391c82083c0cd8daa8017001c6d480511b5e070c03286db1e6208446db8001000a02e46828d93009e050408c8dad0f2a0f84005406580a236bc6828d93006602f2028c0071a0a364c7418050801701fc03e800b1b6636ac80d821080a3001405c800d1b6a01441e786dd00c501460068db50002001c6d48005015a34146c9803900a2066c0d181951b56370c6d68e7900c61b6c3718f310ebe01946de8d7d1b8e2b8435783170792021c1534065800a001c6d481951b5a39e40d18dc3033636ac05780ab1a0a364c0078cc1197e1524032838f1b75019602683fd0056070472f80890a1216bc5e24063800a02e468280671b25014600280b91a0a364c027879502a900e60038da9000a02e46828d9300fe01f40508db31b56406c78e400d8002001c6d48005017234146c980d51b5a065478e8db7062e0f7c004807f00fa38f2004c0071b52001406a8dad032a02e46828d93009e1e5436d8cac8003001c6d48005017234146c98db9034200046da80d51b5a050402886ab0003001405c8d051b26013c0038da91b7206840008f6b1f261e5436d80091b620c640db40098072001c6d48db9034234146c9804f000a02e400087950db600246dd800d005a00cc6d780618392001405680ab1a0a364c007822b0b5e00ac89583fd1b7e05c46de400d800e36a46dc81a11a0a364c0278005017200043ca86db018100266828d93006a0032000c0391b72001c6d480050156003c03f80810002002c6d98dbf001236bc0e591a11b76003436d8f3100c233c46d8400d800a02e46828d93001e05740318e79018500260038db9000a02e46828d93001202fc6d84009800a36e401c80091b5a39e46828d9300fe36cc0068001057602e437c80650db61dc40d98612801334146c9807d1b5602046df8009000e36a40d080050172003c0a083d11f421b6c0be8e7f0eb21bdc1b68dc30f4a158c1d740399b7200e46d8806d00e636ec007807f1b6607440408dbf000a02ac8d08daf00120c5c0038da9034202e46828d931d0602ea060cd051b2602f608f80048177047478d8fa080e701b40048001062e001c6d481a1000a02e46828d9300e636d406a8dad02823c94031407380da01f46d58009062e001c6d481a1000a34146c9800f00e639e46d68141023a1bf4239812480e70aec18b80071b52001405c8d0501ae01cc37b811d027202ec370873705860f3c0dd40bb9a0a05746c940739a0a364c36d815c80db001c6d481a1000a02e46828d93009e1e5436d8dc100da05746dd406d800e36a40d08d051b26001405c80ab001e330465f8db706420cb40298daf00663f4a029c1c91cb900e60038da91b72068400280b91a0a364c8038013818e001e00381731b82014c0ba80130ee2370402984f70952464c22140138db6001400380d51b5a02e46828cad1b25001e02980071b7a142c6e1857d1b81001e6da806d1b620a5402984f7000e1b6c3b88f31232602240098440800f34146c980050172003c00386e70272019a003cd051b2636d40368db100a613dc00280b90156003c6608cbf062e19cc0038dc30a0a048403280671b5e00d40a98e5f1cba36ea003c2951a0a364c00284b5007206646d68e791f1e06dc0038cdf0e4900e600280b9007101b60028d05001e36dc3cf80d680a7003c09b91b300a636f48c980731b6a0a546828d9300a636f40078137026201b400280b90da501ce007813700e610fc6dc407380a636f40078137026201b418b80731b62464c00280b91a0a364c15080d51b5a065c0ce4073801e0a7c09b4053801e04dc098806d062e001405c80af1a0a364c6608cbf00a636d406a8dad02ce08cc193832f064636c46dc90290542065c2d7819c80bf14842938bac80a734140078131000a0aec06f80d6800b017c060812f1b7a01cc0768005098203bc6e14005825e36f46828d9301da00146d481a11b72)) (q (ReplayFast.packedGroup 6 0x2ad2258c96911ce03f448544af81e640ba144c2bb051112ae30e913689530e841b944a5835a448a08ac4d9022912566ef84778bc63062239c5e317e111c61ab8f26888b26740d68a9888871a6c1f54441a2da096a21fc5ef036d10f621e814e822b04542a7443d935a03f45b243eb89b215bc1f5903a8817178c5ad43f98bc6053a08ac4d9022a33cc2884187830e448a1fac52718bd0fce5038a1e87db149c62d43eb8cd633cc28943e98746462a1f3c83516c10f8631a862d0c761904815419b86e60dc40cd8f1f0fb90f7e31f86350c761904790913e87bb0bdc320805d071e2f94278856905f20bc4320804b084e0134020804709de115c34d80b5015e04dc0bf816302be06f41f483e1051e3a6a1d7c805191d0eb6329864f18dd0eae6368c92871f0404083802a81d30bd4074415d86c605721c2c64924350e0e23e9202865b18f419641418d8a05021bdc359112d029e33780a6801f0e6c007436f8ab629721a3c1511ce50ce633791b0866f155c69d43318cd615c2197c1cb1fb90cb626f8edc865300643ef431f8ab2448218cc6871ec5085e10b90f28597163c43242c58d7a3b3a161c2f3118d0b06046908c857f2fdc2b18c08857b0334684419b8336472a02ac0e300a90ade2a58e5a856718cc82042a18c02113486f429d853a06ac0d789b4853b239449d42678212359a0c1c5d51825053e15b8ad5057a060c484814f04ce0adc56a883d20d62b4455285d515960a7401c4183856e0a820a7cad70306158c55f85611586136415b8ad5029e099c2938aa5156643b42ab8ad1239a17545654183856e2b540a78ad703062a6c29085270a5a2afc559890923b60aca133c2b715aa099c2908abe857b149c5594267857a2b5c33585710d7a0adc56a8aa50a4e2acc65b8266857b1a7c15b8ad5029e0af40c18a9b0a4e14b4559890923b62a347d38cd6857b060c54d81ad133d0ade36082b685733adc3198ed0856f267c33d8abf1da2060c54d86610cce2b5c54682b58ac60a9a159ca8d054e267a157c363161d069635f81a4853f0e146968be48307060c55282af159620f414f85270a5a2afc55989091a9a13441528d6d020234f2157c29f157e2a946778ad50a4e2acc65b8fa4829f15740a742ad8d0a4002155c46b178a11a214fc52103071a0c56a414f829e060c29189088307053c55284f70af21304759414f957e0a7c484821115aa149c5528ab3196e2aac0a7802d1461053e14f8909157e084456a8aa50a4e2acc26882a515ae053c1558a8d0306267c2688649107a0a9c54d807705b648141258e5f0056111c20a8a9c85572a344cf8ad7054e0d8c54d42a7835a33fa0a7c29f12122afc1088ad5154a149c55984d1054a20f43b784c1088e44341aa812b029e3564772912723c90a96083842709e10a8e2108d42853f2afc14f8eaf054314b456a429f953606bc2968ad515ae3b5c5468fa716150a762128101020e34f4744429b84be39aa14ac41509d90a4e2108de08523329c7af4183933e1a243438183152605b4561426d82da0e8c0d14267907a1864465889e84cb10ac7af426187321b14690420f841e1be41c3425b81fa062a128c66f0a2908ce2f18b8884330a3c14483951fc5085e10b85250a562fa210bc9430a3a251210ac35506920442109c51501c24372108c665209d083e15a822a8407178c52041a5834a1ad20facebd063507a62b78f1283a30d6479341c787460b2a0e2c5211801070631f82f505e63efa0dfc0890b2e3a4c00d810c836f1b0485241b3884216b20d2c6bf07da0fac8b586b283473b840d0c7e10e2a1e3c773409d897a02720cfc01b004a043a0cec025005238446a58436832f012c6594193a38a01e20c2c0cd013105e62518559090e12720bacb090d6905ce1d083a9173905c610d8ee482df039c4c3415d836a3ba20abc355043e0ee48834155812e449c1c3414785d2051c85341538bd2179464d4141873211d2097cd3d040a16aa092c0430129048e3498eee80c3081434d80611afe0c4a090c4e109be07d208fc64b22223f5c321411d8cd61af4359411995be2bba078c55b1b0d03be0fc874081d30ecc61c80e9069e0cfa076c6bd059a47c206fd177151634f420b8e02818f43a475c862481870e6c8888312818310b480f40bf872e35d205ec2e90696041418840bb85d20d2c6ac40b986aa441a055c44f04461732053c59308a61722052c2e906963b92051c44f1fa102861cd8d76813f0e6c0fb8ccc813b0ffc2434089804e0074086406d8a5a01b2043c05b056e4332039c52712c901b62918529189d019e03389690a3625d2033c52712c101966ce8aec80c713444f94061883a10c427590f880a71a1c2ac80518c9645ca027c41f239d00e621280359b1e13c2019c35f22f500b63188d4c802709448eb400f8406042c189400d8d26126a005c1fb20150026071817e800f243c49083a50752248a002c397068d00060008db10c2e3414004800e800336dc00082a11b720a8c6e38dc1052a36d40048dad000a33f47f04005800237140038da91a0a364c0048dad0282001405c800b1b5e3e8436d8f310dee0a846dc80a7014602bc6608cbf062e0ca418f8123042a09b427b85af1ead002e0008295047236d2004c001000a03546da82971b720a4c6d982991b8e0a546d880a7001236f400586db01e2) (ReplayFast.packedGroup 6 0x1c142f588ee8e0b1af4342839b0d6e1c123f9c5e90d6e2e323f3c5e30bd21adc5f147df8d7a11cc34287dd8d6e02c23edc52d0f8b11dc60747c19eee14ea35ac66b0ade1ad23dfcec1138102fe08480be8f7b13443d144938e2e13ba248c079048900c66f78da51c32385c6f28e150062333a247c0ad0379122e2488493091e122c6e644939c3a124c6e744919ba238842488e1e8f771cf42ce82fc8f73179c47747b7843a3f223dac52117f51b860cf8312802f005c37047af802e415231cc0170c711b9600b86e48dbb005c36e46d3802e1b4a257c017095d01b600b806c8dbf005c36f46db802e1b6a2b1c0170ac512de00b84b6871f005c1c744e3802e138a258c0170961187600b861c834b005c0d2429f802e0a7a3d5c01711a5018600b80608383005c0e040c3802e030a090c017024104be00b812e82df005c0b747a5802e40ba3d1c017215d047e00b811e828f005c0a3479f802e39723ccc01723411e5600b89908f13005c5e84783802e48023c0c01715ed1dee00b91fe8ef3005c69e4775802e42823b9c01723a51dc600b8d308edb005c8d74761802e46ea3afc0171a6d037e00b80de8ebb005c895475b802e44d21dac01707691d6600b91108e73005c8864737802e42d239ac017213d1cc600b8be48e5f005c6234483802e120a396c01716e5105e00b841682ef005c0bb472b802e35e2394c0171cd91c9600b8d0a8e43005c465471d802e32ba167c017059d1c6600b87ba816f005c05b402b802e00aa38bc0171c691c162f489408e070bac1af88cc8dff0bc41df856c8dfb3b5c57e46b38bda28f224cc5e9093102c60588be08c5306a407b8ff68c2f0e6c51044739fca11ca2feced715fd14ae5a38b528a4b179c60c44738a4a11cc5f642b184d23f8c15886b28a4b149c24a44b98b7e080e2f58202863b0c745f084998bc62f8a18ec5e901631794606406586be1c0202ec0ff00b7005c86740578c2e17f2010c1090ad1007e20c9188802f0084341802105b6005c010805b00ae0d8c1244017a30e02c402d8057003e005c124888d00ba01940868fec8163008402d805706b60922032c7f30a4a21f202ec02110f60d8c29587f280b30b8c32d83a50c4a1f843f184990e7a1d2c314831c804300840328707230e2212010c0651fca00848c3888e804302c40328fe50d823a7c33383cb0cca008425c805d00b601648c387f3108e21f41d2811b1bda37c42da8df280cb46548c380210a5a1fca010c06506aa461c05880570042220437e81fb05aa483a37ed18711162082032c05700ca017423446f587420f52374c641061d019602c80571c9e059403287f28dcf3acc1b544b980ae12e2350c4d31c6d02fe1b188bf017e1b3417786a1213e1b9c41285e711811b9e2f185eb104d1a861b186cd117e19041b790ca8b8f042445f8641024613ba2dfc7ab1819143615883e0897710ac2ad901688b7109474f86931b210fc63608d8287bb0bd42b641c98b2207242d4430195ea0a1a127c6910d320fc20cec561190d04de042800081d708dc127819d044608c4020845f07fa093c0ce86f70fb20c0409a8151026e03ac8e483b189de1a3421d430188be08d4127819d07fa0104118805708aa1a8437486f4833b117c02087d907fa08c402b845b08b2143428380b5015e01e40a8812b045606740e9868d1acd093e22f83fd046a447c2df845f0dce08d402087d907fa08c402b85c50b8e1bdc35080b5015e12ec2608455043a38d4180843b049e00da180ce35071e0f740b084ef06020ec40de46a187fa1bdc2e385c50fb2115c26886f502023cfc0e9802a8b7f117c11a80410fb20ff41188079015e39a422c84570b8a16fc10e8f3f0d421bd637b90050de91bde805843686030f1418083cc8deb402c21a46e788be0ff41118235223d1b9636e80088dc70e541c346398ce6145480486390c8201b2370ce3509e501b66cc915c80cf01b403346df871e13c236ec6870c861b4e27086d28db73d0426d90ac8da7137c01544af8c7a12ba367c21b04811b361cd8f508d9712fc24046bf9caa439235cc5610abe300235bc64919791aae011833689cb139472a46a180ae00f48f444ad895a41ea30ec3c717ca362a18fc413063d185e27b8c330a46253a304c619093e033c2fc44e389c621bc20b45fd98662ffa2fdc6350c7e172a2fcc49f2042126a2efc5df187617b453d45df8bd6294a2eed06720e1175e2158de08b8327cc31e8d5c8b6f0bd40f345b38cae158435341f583ea0f522d8cbcf0bc62f522c1c16d088245d42bf8ec70e7516060d6816d0af512a60b684a88afb45b4771457b87421d34254456789a213b43b7856723b515ce03b898e8ae315fc29c456d82560d546b7456787fa44522b1c4d11ace1dbc1c783fd09d9152656c8b548a8f17945544541874614120d1c561034514fe38a874b03360c6a299c16d232112ae3cb87810eae1f9c255451d8742335a288c1431b29142e76983c88a0b0f545a0885a89c7138c7444289849a0a22280cb7f0bc62e1a079c12d01e513f6070914689f32e542f18b9889cb4454804444182da03f422044e39a7a081c2d644c782da13347be8372897301742348862834705b40d144b1a21a12c225bc1eb03f200aa25ace85022512c63398f351321062e0c5870d0e123a5475289e081f312c44d080f901ee))) (q (q (ReplayFast.packedGroup 6 0xd5403b8b3902261754034877f0baa01a4290852716da312c1d184f9157a0b944ef81ad0b3a1cfa3bfc521177513e608484f9082a1dfa089c7dd22d20f2405d83dd0226350a429c0690baa305c429852d1295214e03485d510a61a2417885210a4e2fec5f786730c92476c3b78ce12229214e03485d5169e17540348eeb172e14845fd852717de159c8ed85570aba270c1368c0487671c8430c439187220ecc85148498a4e296a423c4d10a31172630084550b9120f60578576906b1924321868d09dd209e324868709a6190a410c427104211aa412c6490e2e1e02410c03d09e1201619386128fcf108c048849c8e5b054c61e471984be0a1a1dec3bd016d0c9e7d18ff90f5104c617483270262038418745fb849e1cb229fc10b0e31141e2ad850309de13b420c838e8a07156c26a8717071e10b427a43d78b2a18f42c9838f09dd0f4e31e85030b9109462e285bd04a20ccc18c8f9c849f476427740698ce2088c1e9833909f601a41a782db07ae2dbc1219217007e1ce4105833d0682165476583b90a0e126422a80b723f23bfc1278b7484f31eac30c406987a6088c03485cd08aa02ae3d5861280d30f4c05584fb168617fc0348f9d0c021344324822306721a1c13c856905861ce41b187a319d2458a034c60109a2192411183390ce2144c28787bf0b7633a4034878086471a4c3084069864601a2283c63d0a0e450213cc279132e1eac707444d809a383a034c6030c0202dc3d58069242d02ae1e98223089e02ac2268603141602da27dc22302560d5476491070fce289c2fd85ff0c060f221e9c4fb0a7e0f4a226c601089a173229fc2230ce20d3c16d8b6f23a2485c01f853f0fce20148fc8d4104151f9e1a782db242e474401f82230ce21afc3f380710f4a0ee48df80b68a7f00fc1a782230ce2426c03b83d7100a082a27dc2230bfe1b0c39183c30b9a130482680b687a714fc619853f07a613ec695453f87a6208467182230ce20ba41a4853f0fe60cf2410d09b07a619c411183550d7e01dc90b824705aa1cd487847df9772178c5de43d387a6148429689730bc625ba2a4c2e503ba3e0a1e9c3d31c5a0d5403b921705aa08ce11985488af7134c2bd43d387a616042f18c9087a71f9c1cf8355044601dc90b824705760b740ee83d30eca1cf418180f50fbd201601282f322511fce8ab83c88fcf0d5411186710d922cf42fd84c30c0602dc3d58071242d13ee1aa82230ce21afc27d47df837a059a3eec4d106aa01dc3b79205054a263c22584470056123c395821b04911f6e20a802a89f7192c17480bd0d921e9427d47bf90b23f5a3c5c12d0c7113e61aa807708e602f427c878b00551eee03b83550d7e091c3cf802b19c2119a3c5c0ff1eb11c66081802a8e0b19c411183550d7e192c05e81468d7f0bd48ad4617844e45022bdc6490d0e09e45ba4549a0ee28aa29fc70103fa027c1c9864b05e21a24338822306820ca402d87a519c2450227cc077017a13e21ebc2e9000a0f5c070834089f721648a08ce122a513e62398127005512661118e8082bb057405b4473843607b412340bd83fa02f21ebc73523490d2e1cd82e922fe0d2c38c830c86e706b44e0436382de1e2a1adc7a7225e038c087426185d60d6c46641a1875245942b0816d0341045608a8c18833702fc3e241158bce290a05fc1150d8a16fc38281730336126405f84f906e61b14028852d128e17ac1b18a3b04c20f342f48fa908e50dce1d481a2817f0ea470481a3017e300c55083730ad21cec1eb4499969a14b449280bf151e17ac50b814107322d2c24c856105c6459439987bb0fc113e60a083730ad21cec07a85eb1f563ad46b089f8833704544e085eb16de26320b9c9d71cb1045e2f58a44822b01440b987bf0b7e1c1408a84f90a92045c0d682e70caa0f542828cff1d7e07d43b285d509f614b40cd411785ce195408b852d0a4215fc39986a71d3a17543f0853f0fc515264e081ad0a9104565a68b3513520a9c29085610bd215745a48b4b168a155c08a8419132d045e17386550a0a33fc8638ebf03ea17542ae85ef022e13ec10689c30d7e26fa2a4c57b0c2e15223dfc05102e6446c3828b47178234e48828e59027213dc3df81ad0a4e26f23dfc2e70caa0f542828ebf03ea1d942ea819b8e2a066a382c0510e0a30422dfc5bf15fd1c162f18c1a8b7f178c5804373875238e47c583731d89046e08d919686e715742df83728c2f33fc2bd855d0b7f05a4819457d81fa3b7a2a4ce0b180505ce2a48ae90a9205cc59a45498a920e8456c8b0480a33f9402843b7876e0e443368f37208e295c718447382820e6435b8bde80a315f410180510afa1a1423986bd07321f9a2bec5bf0d0a11cc35e805107321f7224cc39f144501463e2805109320e54101805109320e542df44998d7a11cc34286b709321f7a028c4f900a21af423986850afa1c1430b8faa8e0b1a1435e849924121ada2bec0510d0a11cc35e8aa10afa28f42f68be10c2f0e7435b457d969a1af423989c10b02482430b847501ea15f4601461788e6401405845818a422fe2028c6bd08e61a140288b950bd6185c3f940518e0a1efc3ed84730406042435e868500a245fc2ab855b0bd22f7c5a2858115f11f6e38287bf169a06b42df847302121af41cd8475180605b48bf857b15fd1c1623987db1292) (ReplayFast.packedGroup 6 0x145e2f385eb16510c861e582eb07261c04691838684f70bb43704243848602fc85d880f0fb9090e86580bf030608962938f6e814719bc0514183883e42a46c68320817f02fc1218225030607fc2d4863f0eda32ac2f3852d11dd090e11280bf0972060e008815987362bcc0fb82d50df20a3c122824306be00ea05fc159044a02fc55185d51542145c39b40bf82b2089439b851702b2089400885bf03060c740088677017e156c556827a830708940c18c0c84f7014413d85d518222e542908bf91382477c87a4737924612e419a81588a2f175c241c2d5241237840fd9051051e1af4429427b8bc6302a0acc8cb044a004433b852717de26f457d82d50baa2fb48288873241207ec35e86c50b1e09ec1478bf5171e242488f86f9054e090c122855d02b2145a22bcb010bce28221ebcbd30bce28b2112c93f00160892142c0cd0515089618e80110e6e24fc4a28677017e0e54028855b0906015c1eb84570c66135426b84d30a06204c12f82250509115e2ad839509da13bc1278419071e1cc412f83870796426405a845689071cdc2ad8011127e251433b80bf072a0144324866f09a213b4277824f0832120c398890e928b004433b8737017e2ab418e493f89721cdc1328923924628d42f28a409247179c2f68be292431074176853e8f7b19243de491180760912487c0e31b1524261b5803b04952396268855b003e0e3c6b3482789a2155c2a98b67104d000607e80008e6f1cdc00588ca91a742647b648cba2ce21ee2f38a368dbf1b7c14343df8736192c0fb870306be2bcc1ef830c8e6f275c43d43cd878e0f343018d46876b0d7c325868905d61c0489781ed03fa03fc1b1c7a506c50d761cb835d076a06d439b48c78c0211542e646c78d8e0912460d20904f51ac62cf8cc90d61004600888bfa426181424c86bd0f75225e072810e911f16347e883fd10250d9689d83650bca28ba446c24b064a0912412c6bd066212643ddd081016d181e26e80d889330f0c3038fae87c707fc66643dba0160cce545820100550c8673b84608543163c2c8853e83cf0f6c1f141c186420ccc0b140699826179c51f40118542004403480df00322a2c38b84250382049c10481e709e10706150801100d2070421284988de701dc1aa824a85430a8403480110de61eec6f082d5241207ec429828e8f77004403486f30fb913f66c084fc893316b4235823d1d1216b4235863122b10a86008806901be006454586770de607043238f5f0ce2402c2c682a10446126436e88251f6209643dd806689f7109427d48539a12033c89c42598d16096430c42298ce2180c11485ca904b117c1188fd08fbb149c71346f3884242ec45581b30b1e378424ed15500e205e624e8179094612fc873407181260a0c89c4011802201c40348a8b0cee2f046199151229a1c5c01580d98ce64582038c06915160d5477580d922a245341c7802b024e01c2200cf7f17cd03660348677002203642008d39025635448a181cf222a0ff474441e781c2043402481e68de33cac01146eda21e06f236fc2d70515172633984d1106913ee8a88e890c7a164436f41e78b5a16a4218877881b3079c06c8c3288ff262c2f38ae4866b10ac6c789f281b300440348a8b22aa0364096829180561de4128c41b1d1101c60b1816100e206f20f3c06903ce19dc69c9151085612ec7448591071d079e03480110256036632381cf1d12106c2178a8b01b218e20e7c58f09c903666c4911f1f7a183c16e82d50d2617e2008c67700d23d7c8058011186601342c686711a7245444098739044e20940158717071e3c340f340a7815e06f2008c67700d200447af900b009a163433886470b92036427d80a722a21344532875b08fe1e0434591dd2232186403c825881b33d7c21584fb178100467af900b009a163433885af062e09443ee829122a2204c39c82270462209c412802b0aea073c66991dd0de603640088457066a1bc468186ec85230a443eecf5f0b1a106c8a942518d8a163433885c9059e1862053c6710c8e10cc2008339014e114c128850e8d673a4c072464d8d662f82089d0d70c9a128a034c85300d2044c028852d0a421f74639896f10ca298a445c5e512b1214e03490b70fbb09b408940698226175435e806920a209e227cc5e90bc630fa172ce93221509e62f585e314fd09b635e833104f1068e3d5824482270b940d181130a5a2602089c2e503463bac60881130fba322a0d1c1a305ca42f40d1811305ca14b46ed84d11d6e25642f2897c834701a477581a30d12044c178885305ca14845fc88651852179463941a3911609b408982e50a4227745b58bf9035a0e8c27c81a3157631a463082fe84db044c1728eeb00d21f748ed8b4d0ace27042ae855704da300a445c11305ca3bac5ca8865174a22162f28bcc910340fc897816913e1044e1728113216d21f67f485f882270b9408988638a5a21f2089c11305ca01a4431887a82270b9477586770a5a3964089887d8a4e258a43dc52717d9044e1aa80771672044a429c6490fba476c3b78eed22290b9617288530baa01a4039852d0a4225c465b85e912b50b96034885305ca218c2ea85210a4e312c43285e91855219620f8d4290c70bc41aa8d591d66112c1de877fa21e4132172c35510a601dc59c8eeb02260b9403485d50a4231ea172ceeb10a6)) (q (ReplayFast.packedGroup 6 0x4d61ca85f48263149c29089ce81cf012c65c40a981520f7c05480e703ee04c4001826105d6027c1cd813505aa41ac147809103a90b4e04782d28603024402584a283ab243c08741358152039c0fb813100060bac1cd8f5b0216005c3d28135003e14fa073c1d5015207dc098800305d61a241cd800b0c960c2416a828f0086032c087824501ce0954180430981520b540ea80a903ee04c400182eb07360a3c01d8043048a043c30980e7064d075605482d5015207dc09886890c960bac001810b07363d6c3d280170c8619a418481d504be14fc20a8449051e032c232430981520b5409880a903ee000c085801705d60e6c147803b100a09120eac26105d6027c1cd83871ea6436c04a413181520754098866f089e3b2c579915704d10c0621d8464826304c414ac67700cd0756054839b03ee0752098c0a9073607dc09881d585aa0fd401d828e8263060c05481f707362bcc16a8af50d8d02a67a38eeb015204c4835829482630ba4338834904460cf41a0885903aa04c43f941d58ce2088c1a085ff0d8612642e684c1209a3312054c30106be02a41cb82db1f7207541ae86010c25075616d835f072e3ee418483cc81530c041af836507260bac1da805d0e0200a4013801d0b261e9c05481d5064202d430182cd044205fc19191330da615e42a741d58b260074013802903a90d96180835f20d60d9221cc64109ae135439a831086cb0f1c0038a131c350c262ff861286030c0433b88630bd62982180d0cb030612e216bc1ed03fa0c24249429585d219c41a48223067a0d0414a8701242a34a40a88240852b02f41a4867104461afc174833d0f4a2164325873505ae33841c9829485af0d2476c81ed05d219c4111833d10b21afc05e864b0e0a1cd43d286e5080e231414acef30ba5084e34384d90f4504c61c9870102620ba4338834904460d04325812d21161cd201bc037013b39dc04e851883b714fc39a831481530bac1af805d0052009c00e8593089202a40eac39305d61c043d3864b0cd21b740bf416786be1d640b340a98642234c11080a8826b087409a41678ec2009402d41658d2a0a1a091c1ff02460d7c18880ff01bd01761af839300ba44ba09ac25f03b5005e00b871681cb149c2968914817f149c58a4097884a3782038c16701c2059200bc25f0f6d001e03880170736001c0ea8011012e1a1435e86b70715025e00880bf00e20754003801705aa2bcc1c590a90c2630bc04b4031884a16b200bc0bf00e2001c33b801103aa0b545b792090c32184c21c86bd05b207e40f58717221e1a4c34584971d26005c36f8fe30f9200c200bc649196e107c33a80e5002d00c6013864905f21cbc32180e31ace19d2003c1d5017e060c03882d52412184c2438365000e07dc06583f4800f01c405f920905aa184c24383650c321a4c3458b6f03aa41ac0088677060207e40f58717052a0dac38b829504260f1c2d7864905ae032c24b81bb1fd2092409a85c50b7a170c072813d000e00c2243c0bf00e2482416a81d5090e07dc57982eb001e3d6c147825f0056032c224841508c9121e03882d50c26180430c869322ae02fc9048b6f03aa004433b848703f207ac38b829506d6125c17c8805049201d405b44978e2e0a54086802b082a005a14ac29509dd121e8e087b30b8a1b9a14ac295071d11ae15b8d8a88730b5400581fb16de0b668e086f9050d0b06293907c83ab01c405f801103aa02b405782d907662dbc65186130d261af41e584390582023c147828b0946127c0e58fe308261e0c243443983aa02bc0568071017e0ecc35e82d90c26182c651842300ea125c234846b089210e224bc08b01dd07560ea8071017e0b5421186130c02130c759807283ab01c405f84230a6207521c5c2d507360e2c579442380160a4c24141d583aa108c0394301860247021c5c6f903ee1b1a14fc7af0c25075603882d503aa0e5414f85bf0dbd0a7e03881d5072a0b5405f86130846449c04b875f07161b8c0bf831f053d07560ea80bf00ee0aac211d157016d0fd6180824486cb0b54147828b03d644920eac071017e01dc019867716de0b5400892091d9a108c36f824d15ea47040ee83f506ca125c57181d50a4e2ac224bc5d509f1108e03880bf00ee00cc9048ecd00220f1c16a90510d161a4c30990e31a861bb404b842305160a1c24b84b7025241a483285f707ea2b74612475f872a009c00c87710b7f097405b449d89c60e6c24e45318d7a1c843af8610893b081409180ff062501c60388417858a1af407687ba823b1d7c08e43658cee0f9c2ea852716c5090e16287aa824718fc17682ef082e3a22039c0730baa218a038c243017e048c03881131401048e05f824300e2044c0088677127e353406f8a8b084a364401c84fb0b0e18fc10485ad132e1a6c07a80e303ba2314091836b078e12741b2889f074a14b47f890f5207a37dc29888e0893b00441e381bb06ca12742df904a927f02fc12180712196044e65b855b083e044c854407180e21f721fac9090baa0fd2484c52718c501c6121807084f309e464b48cb82f6417a038c0bf00e2089224ec9a30bca269a038c0df03661084013849c808b01140384853884e10543ac42138cde113c26882131acd204e5d583a116b91cde32082ef21b91b86209844908c916fe29680068a2f145c50785e31421) (q (ReplayFast.packedGroup 6 0x4824003814f23e6077432a86790faa1dac33b89cb035a3aec4e68f55073e0aec622872305b22f8a045c655000e19e43e6873d1d6a03d46b58715241247cc0ee87d50ed643442f489ed16fa06b475d89cd1eaa0e7c15d8153023a0a3c14380cb057a022c12f815f233e105418e40c3801e030c06d412f93da463462d40db8a4230b2061c00f0bd2320a050c483001e422202fc1691f860f5c397400f81ca017c00780c300c607c4072800f0142001c061812f00be149c03080630caa19e43ea876b09ee04e408f80db035a0f547aa8b18825f030c007805f01ca04bc03181f1854621ea097c00701ca017c00780a10186149c0974167a41219ac19883c10e4247b405b412f8e06018c32a86790faa1dac27b8139023e036c0d68f55156e47cc0ee81b317e9036e32a86790faa1dac3e587471c721f3439e88071332276475a83a52192141431280db1ad1030e007805f01ca030c09782670bc6179c424412f8caa001c33c87cd0e7a04bc8788f6f231a43da097c6550cf21f3439e84d10ab613bc07a8eb513fd030e061800701ca017c00780a10caa04bc13381670a4e001c33c87d50ed6178c4e98b61094a317a0b3c6bd00a6149c32a86790f9a1c542f189d316c212a4629412fa412195433c87d50ed61f3438a8677025e178c1f383a121a2335c0ee91f3088904be32a86790faa1dac3e6873d09a2156c27780f51d6a178c54884450de9030e0728703000e017c00780a10186149c9048655000e19e43ea876b0bc62ac44e991f3035a3aec4e681dd1eaa0e7c15d8c5f23da0472061c6550cf21f543b587cd0e7a1924268855b09de12b407a8eb50bc611147aa8ace8143001c32a80e500be003c0508267018604bc51286790f9a179c38a8a1505ce059c835835d03e1059e2f38a15140a28cc71d85db06e104be1a980e500ca0282061c0e5001e028490483530186041407f812f0836059a061c2050626030c1ebc63f1b09030e1028313018618fc842435d8ab20faa1a9c0e500be003c05086b304cf156c13342a589a24622050c00f00be039405080630546440a0f8c0070bce0f5c1a98a28823f1af482840a189ea001c02f800f0ab6134405084ee801f017c072800f0fba047c08490cb1ada248a08fc0072196227c49191f303ba00c2007c05f01ca0d74271800f0bca149c5ed849d21a9003e32a80070cf21f543b584d10212003c6b585e50bc63d940d68f5519ae2f8461e839f054a1054335833120d6047c0f8859686bb0d7424186d086bb138c02f80e50906001c32a86790f9a1cf426885e50bc619243ea876b24123d942a3831d139a06b48f98eb51d760a9415d8f5503ba03d41cf83a1050e30f46b5872316b219ac20a825f0b2e0d72271c6c301ca178c2f28ba5171a138c08080388da3149c86a46c38a4e2e7a098c4cd0da1017e072805f02621b0c00386770dce1c1408484ba8dcf1bb432a86790f9638e4084804f0dcd1b0e072813100c21b0a382c1231a71003e084800e80cb07fc03246c78e060392098c1310d8e039438284fb1a5504c63638007026247cc0ee87188263001c09886c68ea3120c49141318caa19e43e6873d1d6a03d48f981dd0ea204c42f2918d0edb148460f47518bca1d443afc425202213c23a8c52117b91c662e08677036634e2241c00b09051b1e36386ec8e0b149c2908aae8ddb178c85b45bf872a16fc1c746c780be001c36386550cf21f2c71c86e78bc61b965fc8aa707011b1e0c186c38bc61d42281d1fd0a0627ca0f8c1f1018513d600386550cf21f3439e85e3153226cc8c68bae8143195433c87cd0e7a13d2030c76d03fe46f2007c061040a003c050913d08621d622fbc10906be1b32019c0770065017e71680e50bee13ec02f46b38bc62b8a2fbc5e30a422ee22dfc2f704be0024735446580520b5425b83950e310ed6269911d2065039607283b50a5a24721dac0e50a5a0ed42938966876b0ed4072852d1276195400386790faa1dac14e83d90576253465b846512fa38ac8e643b581ca0dae296852112e503961b580e506d614b41da85bf00c6179448945bf86d614b42908916876b0dac29683b48b5f178c53b436b86d616fc29685af0bce195400386790f9a1cf487588d911e617948c688f1092e23aa2dfc36b0a5a16fc2fb80630c17179c2f288f08bef179c2e9c52111e916fe1b5852d0b5f179c2f188f689eb03d42f18eb515310dae1b584f5040a402c26b44f58b5e0dac27a852d0ba616fc2f18dda8b7f32dc2df45d38bc642f227ac0a909ad0dae296867706d6195400381bb0cf21f3439e84f5176a174c00381ad1bfd174e47d918d126513d627a85c58d2641422dfc5e3111516be2f1886289eb13d467184d111fa13b421285e3120913d632a86790f9a1cf475a80f509ea359c61985e3084a42f22c9d0c318b514c672d80228a1b1c8414344f98d66043a26bc42302b1130e31a8737088e1d62256c6bd1355125e0ff81b289270aa411544878bce23aa239c5e314c511962f4895c87bf132427743d38bca38a21e6c5ed14210a866ae82a120290ed62f1891a801f0e6c7ad812f0b5618fc007405d85d601720e7c58d039d0e5e1a48472870f19bc1e9438180a23042128c58f04a10dbe1c0850c86cb13541b7435d8d121dd20a3c64b028d0c9e1748b3e85330a642564309946e290a130c0430945) (ReplayFast.packedGroup 6 0xcc1cd813284cf00cc18585ad07363bac1a18132825f00cc34a812f1dd60e6c7a38132832701040c941db887213ba0d0c6951c99046608c83a9074a2cda08ccadb07462baa032c371150101562f18c9e807b2c8c08c83a915be2cea019c03305d61a24325803d00ba0154670840704ce076c01387031dd60ed403285590a12153a02ac26703b600cc01e805d0e063bac02a8065804e0bac1da855909be153c0d0857880ab076c019803d00ba015403b88ba80ab00cc01e82a300ba076c032871f1dd60154332828d801e1252133c1db006600f402e802705d63bac23e83b480ab44bc014816f05d61a243258f970fa2143c0068d8b00aa1a7212cc22d0c21076e01e8ff3007a00cc02e82eb0c96076c03b8267088e101c12c426783b63acc01e41db807a00cc032870301cd068605a832081cf3eac326403381ce233431a867d0065054e14682868067039c366803d03ee208c46682ed0c6a1904151815303b60b540198af315ea34e412081511aad054e07381f707bd039e77580e702a63344133867d0c5e361c2ac82a907e617cc28b8f6f0342179c5378a7d1436158426341a196fa326c0d08c84855317cc28b85e30bd6287453881a115090a8e0fe8f0084cf054c66890ca8457092c249824682a73bac0a981ff0265076e1c1876082a700f418a830d020a0bb40a980770496091c166822b03b61b843b041db9dd60c34007863f0b52177a0a9c30d0c7e16a40cd4133801e1772073c03d0212208c18781ed03fe190431a82ef00e6039c0ed83650bbd039e27786930cfd01ce775800e80df155485f9228807b0d0c03781fd03ee0a8c01e82eb06b500f601e806f03ee3bac1e381ff0546284c70d8a6100e6179c61b403d80de07dc0fe81ff054600f4073815300cd039e0b38329098604ca037c2a3007a0c3413d80e704ce01bc31a824b048e0aa41158f4b20b2019a151c3cd03fa07b401e8eeb06860a8c11d8307061e040c1a9853f082a265c1da4353807a0f3477581ed03ee07f41a182a304760c1c18783a10e2e0d4a1d0c3cd007a07b40fe8343054608ec183830f0206076c20a844708c10c1e32083071c5613ba151c2a3061e192c29f8717082a0e8412c846686a70f1c0dd853f082a265c27685750d26393400783d315ce0d4c702852311bd0a8e183885305450f3601e830d0c823adc1e683df85aa1eca1ebc1ad12790f3601e830d0c8218fc6a68eb7219500f601e83cd06862f021e6c343079a0c5418782a303fa190431a82ef0eb20ff486e8056879b042c08183cd03da07fc39a871707ad0f36085830d0c821d641e683d7803e432a1e9c00f04090f3631f89210b550f060d6892e807b07dc8bd803d0076034e069828e876b05fc6c54205840a26121d5c9850bca257a1d0c415088e119a1b8c5e7193d0d766a7855084b3112486b84090cea0964321435398da0eac2af8c8085cf178c4bf403d9dee01e401e831485b3338428a42bf804e10da15ec71723110a8e37484f084cf32e418a41b9815a06e2119c095015a40aa102c5e711f107c635c82be830f178c5954167861a0c3c0248e5082a7113c33787370a2a0c3418784dd1659039e0738314825f198c1b0867e823b1de439c8d1481cb134c1da83ff0aa502fe72b87a50f01028632886531775022e16a822312220a3a02fc3e9030e15aa007c08b001e017c2938b170a422c8465b8b008117017c0078b0d079a120c02f800f07dd017e045805f001e179c2938a0c80bf022c050805f001e19dc149911a8143022c00785e3017d022e02f833500be003c29085e3163a32dc57f405f801e0f4c24185af001f022c007806101c9003e007805f0116053c32a80070cf20b8c76f80f50f9a1cf487481dd014204742f6827302a6273480a812e82a7001c4e689ca823b149c52f90150ebe248a050ca2f0a4e2ec480a913a8117028432a808b000e19e43ea876b0f9a1c2c02f800f01ca04744f681ad07aa0e7c1d08b7d06be220208ec11d000e17ac2f98a1d035a147208ec3930d12195400386790faa1dac2f590cb0be606b47aa8a850d7a1adc061c5271de10286007805f0116053c17180070caa3b7c07a91f30142030c4f68a7904e62732061c5eb0a4e297c0278a408143017c865408b8466017e02f800f01ca022c05085f7025e001c0d68cd70742149c5b2408b801e017c04580e50186149c5d840c384ce14845de40a18d8e017e32a800f000e030c33c87d50ed61f34385814f23e607741718edf01ca022c0508503023a03f475d89cd073e0e8415d8b65072a0a3c041809100be347208ec00f01ca022c0508503025d030e072800f0116053c050850305c6195400380c313690286007808b014204740a782e30caa001c05086790faa1dac8f98edf03ba04bc07e81ad1d763d541d08c6716ca14840b38c4c825f149c4ea411d8caa001c0a782e31dbe03d42ad804f1ace195400386790f9638e40a786e5000e47cc2ad82e30caa3b7c07a86790f9a166c1ef87c28143053c1718655000e26d405080c38afa2ec2050c55b05c619540038edf01ea013c6b38e2c8117039400786550142001c33c87cd0116030c38a839b0faa1dac10290d1023a12745a8411d81ca1c0c04540c3801e022c07285f70a4e164a045c483001e053c32a80a1000e19e43e6873d01ca030c08e85e9011604ba08ec00f0142))))) (q (q (q (ReplayFast.packedGroup 6 0x2a634782e502dd012e00b8673069204243258d5f199a0534347869b043e02a402584f8816b005c174834902123bac0ff85a922aa099c2c780b502b2043a05dc061002e029408483490179029603080170212029404f80ec8097012c13040a98176005a052c1ff0541018605286bd00c22334579863505da0ac2030c0750bba05cc03080a9021105ce03a817300c217720b9c0a50d7a01d42ee810903fe125c8aa82a882df1a6c036802b119e100c24d40a5823e029411c9210814b0294076c0750bb902960528109092e0d7c1a486bd0b52082419880ed0b22064c3d5920e814b04241af80a481ff08c407f8078828b43ec155412f84620cea019c03305d205341a0830b02cd0426084814500663b5c097415198ea146c62e4145a06204be0848075137607dc1cd83de8247067c0d0410982120d241c541138bca2612084c36100ea26ea046c02b02de0384289407580ea3bac04f800e80eb0234104808d00c201d205ac349025612c405d4075811a01d40ff80730692357c02580b50542125c1f186950e023bac08780e10b52064c8a48b39079102d6039808d00ea19dc03080a986920ba40ba83e30d2a02a419887ba815307fc052c2a1092e085a03ac08d041202340ff80730692357c03a81090246012c8a74075811a07fc03983491abe012c03a82e90e023bac05284fd021d029604681ff00e60d246af804b02061de42d44075811a0824039866d011a07fc1a48d5f07c61a3c174864b00961f4403a8109024610ca03ac07305d202341f1868f0c9619b43e881ff0692357c02580a50866043c0708341015208d403a87888153090c12540a58c96012c08184e90ef2190a046c0a9025e192c03982e9011a1a241c98701225e1e9c0f681fd01c600ac08986731f361e7c0d090cb0ab2126a049c87d0a9d0236039812f2196044c04980a50206042c046855b0ce60ba405a8029083205142518045199903fe88c833c816b19cc1748eeb0056016c10d86950a160cf2052c365041d02362ad867305d2192c34284990d7a0cc405a82e50d6e42c405b87ab093e34447a2808d083200ac39a86ce812704bc03990cb022619dc0b986731702024c0528d4301fe086c209802a8127061c339877f1702024c32581da812717e433982e90c96024c2518413041e067c0b7810f02a2038404e420f8c963b646af868f05ca1cd20c3c67305d2192c34286bd06620b94193869b088642c43044113a19601cc097820f022630cc0848439030d0516325810b02060512107d0cb00e604bc33b80bd9dd6019c69c80bd00ee350c1cb82ab0826029c0388e6083b71a3434d84f91db10756052821f01773bac1e480ba830f46a476c414d85d20cf47758d5f0e0234a40a641518706165c18c40ff85d203fc0a8831082eb19b41e1821f0679056600c812d1ade12c41e44151824e1afc1188162829b0d0481a8240828b1a3c01584191f2e344209ac56f0cd60fac3498174825f3bac1a4800e816b155c1f54017825e02d40ff85a90c6e3d1c00b822102b104be01983611dd6003c4dd803306c202d40ff835f092e0a845e040b59dd600cc1b08017001e2b9c1af8145016a04d41268af3150d02d60a28eeb00660d8400b800f15ce0d7c0a6818715e6093400780b5035e0f543b2871523ae04ba0a6ceeb00660d8400b800f0a010516775803306c2076a09acb8b13122ccc0d7874d1c6502d6473891f1fea1292055c1af0155005e00b80b509ae3bac007803306c204d40a28ea3209105160078ea3193104d605a813503ee000c0a6853f002e0bac344803306c2192c0a88cb7028a42a20a8c0b5002e05620a6c0b503ee000c1c982d5051e010c175803306be3bac0ea41458cea3e5a05ac01700660d7c775820f05d60e4c0aa80b502a212fc262814d004a051413d420f802e0bac1c980331dd641740c381ff1516083c0a881a28343002446240ab927a06ac4db40179dd600cc17583930d120d7c32580ab034207dc16a8003051e010c30981d5002e1ea41228183019506867a381879dd6003c01983610bb902ae175868900660d7c32580ab030e07dc16a81350432000c01d8043048a170c3d485bd002e225a0c3ceeb07260bac05586030bea003c01983611a46402c2ee40aba12e3bac1758393030e00cc11580ab04720c8c16b40ab8342173477582eb07263d6c1da8337098202aa115c03306be0d845e041a18b9a3bac019835f07260bac0d09133080a1bec2358e54844307fc0d9864b07363784439886f085218f431882c90466054a09ac25f03ee0bac7758135058e1b520edc00f0b6106868968d8a829b348c2fa4145866e0ed20a1c145029a050c6cf41459b4605146f5418784423a342fa4151816a1f5c536412f830e2cba082c3d711cd00ce097803300ee06840ff900b045500ce1a1803307363bac0828267026504160ed812f00660c2c07f8105048e054415185a90596402469c424780660c2c12382a304572a2c11542478066076c185812f020a03fc182868f0c96091c10e83631a71076e097810900661a6c0ed412f825e0684133c1ff0b5218fc18841a186860a8a097c12f00660c2c133804b059a068417780310b522a2c087822b01c2117c804806685df00cc1cd8eeb07260f1c50981bb1bf90b361a180330d2a04bc185826700960a8c154ca8b210201e411542a39dd6) (ReplayFast.packedGroup 6 0x2ffc008907f021e26fc3e6870b027a0e541398a38827b157417d838902d207c412d86ab17d103961d28afd0002196476b8bff002227344df409b800219641d180e501361a92072c00117f603162f88bfc81371fa402f89be810b0e8c2ea8541164a17ac71d87330dae03140cc89b88027000c54f4001a0de08ac2c6887315fa04f42ff8c010cb62ff42f78a3900022d2400983a90e9d000680581dd15fa0004132813d0bfe30042f78003153e031c5c88ead1a71000651c89bf20163d7c5ee809b010a03945f48003153e12d400040e5a0163d7c02691510e6204f43008a0317ba1a245fe858d0c8e2a2c1ed871701ca190c5fb866308de2ffc0038dd4827b000c54f813d17fe001c0b0906d17f2264c8f98afc82c32ff40ee900b02c104f65fe813d02c3178c5fc413da3c230047568b910cc6000c54f858d0016264c2e58a3915fa08341718e870e921cf487481dd03c6402c5fc405f8ed61d143ab805e821f19e442d8651182d02663ce84850f3a431416d80988153081c0f9802a81330b540be810f01521514343827f052233cc676864700060e746c38cc7209a08ec11c81bd02c204f40078098852333cc8a5427f821e02a42a2827f204e1e7462c833282fb043c0f780a90a8a15342fd410f8f3a16a42d6810f0b223e1c24090e11a9202bc0be8431052105f62d48f870f3a12046a490e10b2218fc2d680a904fe409c14c8e8522e205f418980228533043c05785ad08520a463bd8d09059226ea054c0a9052216a2054c79d0c7a3cac054806e85230a443ce86ca85231e7430784810d2612f42a884e1066509fe3ce84811e5612fc13f4285982a30742f88c1880970134025426f844645041fe87ab0f7e11343c0414b94d209ba0a4c1cb0006082a09fc14b050a04fc0a48d9a850b052c2888d9683fb009c0fe427b80320afa13bc2f51d3109d60d9810e84e317040874269a02a043a133cf85060509860128019041509660088e3a848f1ce4015806d1e1a03ca121c39907ca08d2120c63d21061c5a11ac2850dbd08663b78447071d04de1b7828a81f319cc10c40f385ea03ca04cc8f912be044407c8099026e239a119ca8b22aa0a42115c6711ebe088c44742279d1216a4026806c84430e042b08c028207106c217873880b7040c02d412387461584091816d0955064674b8190843b27d407e8c6481db0e64076421b89a20b0c2b1421985ea457a044c08906c9085e7cb848483fb32a421a84f081c30bd407081fc841f3c840a9420988ca00aa0ffc55b093507f6111899483ef149c3b641ed82563d0436d8227056505c6179817083b7131430940f389ba03ca0cfc4db00550186030849a83270cc435e83b2830b32dc2ad8566805f369c0178dd2829b087483041478a4e35c2091c16d04e1036e1ec82991ca5027e001810f01b6051c29a8147021e036c5548123187a067c2938c2109a219b432490cb2412027a091c19f0022053408780db028e2e944e481ad0c9e216c2a089cd0f9a2d641788123149a064c139827512b20d546e581851bf1051e08780db028e179464141d58f9a1f5439e87150ed6017a0a3c1d5029a003c339814709a2192406d810f0bca432c4f6920903da1cb404fc3310d7a1c8423a8287013e076c3f241ed835a001c2a08b7d05e2048a0a3c0db021e051a0eac14d021e036c442411da4120e7205dc0bb0591036e0cf811d05e2075432485e90022053408785e321962e9c4e583950246311425687e50aae036c0edc3bf0e461a24172817e824706b41ca864f10b614144e687cd073e0aec3858fc3051e05a4753411d83aa19242f4819f021e178c09190cb188a1af43368521185a134490483310239048e2f185e9033e00440a6885b0faa1dac09141d58bd2178c2938c22834b272c0d0c0fd06061684273419f829a003a0c9c70b035603dc0c3c277032105365b7814c82eb0d542b9417388560af20b7c0270c0d007e26a801e805b00b422d4167800647020acc649076105561db8c38829b043c86541478da20fb2092c673025a13746ab40bb808602ea087c10f00621d42091cba7139612945ad40e58aae05ec072411d813e1432087c4830fb9028e11180a2821710c420e811c82131344339812b1aad03662688d67049e022406c810c81db0eec33681a481c7000c44f40bd82aa1c8430940bb82a604940568268816b1f4405240a98d261032019c03314d5029672f8ce6813f1a1479082b0812718fc257407581ea12ea030d0d708c1017663e851b18c900ce29685d2802f27bc0d68bce8007000c019868907260bac00b809f0692088c4ca8ed9199a03840f681fd028e1b4c0d04017802e41ac001405b82161ef2019c0030d0201d401980031e8e027c2ee40339dd6000c01980168097011c16440338e46455c1e2400380063b5c0019031002d000e0198393000633340fe81ed0c960bac344804b00da0d2476c867307c6027c08482e50342233c3cf8559001a1a72025c003069200cc04f8ba902120e4c66681fd03da3b6417581a10f4e156436980e300b611f40494003802e1af4828810900660e4c32580170d7a1a2434e85590d6e0bac00181a1024600a402e40038d7a44bc2d38002806704243258061002e0ba405280bb016a012c0f681fd0152075400b82e906920c3c0fe86731dd6192c27c816700661a2c6b78ef504b1)) (q (ReplayFast.packedGroup 6 0x1bc0cb8c030392303c008819b20fe1f3429b85e70e7a1b643c7839319aa2a8477c84b30606139c0f083f68393039c2fe419b8022216a0cbc05f169a01bc11040e7829a017c5a68197044201bc07341978702053451e8fdf04e6000c81e8aa082cb270402f8b4d016201bc0cd8aff032e2e540b283808337066c76b8c0e8337017c5a68197172a0e0443f88830c9e004442d87cb0fa61f5471c87870ed602c4244806f1806104411086a7074e0dcc06d4197829a017c5a68aad01cd05360a681779dd62e520a6c14d079e150c0078c0e82cb0884153414d9dae0e0402f8b4d181e193c0088679029a1f343e5839f0f1e38e47e28169181a0e0418e806f1806088429c815b8bb2104202fc15b02ca0e044e08177172a0e8c02f86290fd225240cd8aff032e12e20cdc6c1070207440e38000832f0e040bb8b951382017c3f4816502fb10fc31241778d06059617d836d0702303c0cd80111e762b240ee80f5013e3be42ad8d670b01056e0018aa0829b00441c08e3b0bde34bc5ca83810c9e27040d68d34829707ec1f841498ca2099a099ceeb179d035e2f18928819f01bc29840298416033c01480d6819f05240998029019e338c48540cf91fe00b406741498292242c1fc890508563d7c003890715a61f2c71c8029121a46dc8d6814e82930ae4099cd27005333bc01440d79202146c48140cf8bd22412014c029121502b61c88072815344c42d4406f815201bc34a8003019e035c00d82f1118a02b42a58022815b1564056849a81af01bc054869502ca08cc36086c50265033e00180ad00de052c00640ad815201bc34a85590d7a02b420c8165085a1cc434380030d56052c06787bd10f9033e05684d3085a000c0a5815a815b156406b80ad008e127a056c1490ab201bc34a80d7000602a40b286bd04661b143608691203217e406780ad0c26443c0a6817705ee17d4109835500cd05de05480d700de15642fc9019019e1af434a81650466184c88787a5015e1b0436286910da609bc099414980de1a5406b80a902ca08cc74681770292156480c85f91e8a033c12241779d1a006c026804114d2091206bc003015201bc34a816504661b04362847d0296008c00d82b701ae23120adc0a900de156435e85f90a9e443c0ad4165804a232a0a5c06f0d7a1b1434a86910152008c23d814b0af1056e76a817c8297136423e82b70e623c5c3398d8a81af0bc4099406f832e035c03780a90d0e15640b28177003a0adc23d814b02b6072434e414b8396052a0cbc0a90d0e15640b280230c1105de03781ef04021b4c2ac8687179608cc0bd81771a1d01be06b855900de1a1c0b280230a96056c34e817788f607220adc6990c5a39aa037c55901ae056c03741658c963f620adc68706fe152c34e864b004501be05480d7029607640eb847d0ab201bc76d815b0d0e183c35786ad07121a64321415b8152035c2ac847d00de3b6c0a581d91d1a11ec30c8c7f02b639f41ae415b83b2075c00d85590d0e05dc2bc80cf070a1bdc251406f8d0e01bc011862b1fb1052e0a5826281af406405485591fce17e2054c395049202a416a80d7051e0a1c04787af0c29035e06b8559072a1a1c054869d0492056c140901882b70b54316839505161b8c047871d0c2102a61ca80d7203202440ad817b02ca065c390828703da094405441ed80060e540b280d70ab21af480c8249032e1c84143809102b615e40bd86871b0e12dc18f83950e420a1c0f581ed0d8a023c05b883b051907b64728088832f0b540ed824882cb035c80c8249011e09f414f415b872a343c320829b0da5035e12483950ab21a1c2a5847b01ae05940ad869c82cb0e5431682d51f8639ac394808f058d056e16a80d708fa12dc1ca828f02ca024412f802a81af092476d847d08f6152c3438559072a009400c82f90ef639ac3948721011e0a3c25186190d221b1435e861d02b615e43ad8673025a035c2d280a5047a08c4513415b8d7a0064012877b0d8a18740dd85b705f20064012877b0d0e1a4436286bd0c3a06ec2bc8ea10eb619cc0ad85a5014a07b40cb42498492156462c854f09be40640488208858f0e54145828f0946097c3cc42498006008a0a6cf450492053412542c38ade2b0215fc0431705082e0a786bd20a2121a014c14f090e053c2f1890503f609d447e401d80520074105405d8582017212cc3a304b10af61d28892856700943c542b18b1a4272155c4c5016d0026297800885530f0446d42a380060432150cce90c250a660018ab083931eac65140658cce19143438f5f2176163421781030c861b740e4832c80ab327c2f28c4100ca01540fd81b31829058638687111d2a1da40b0830285230bc42b642578aca095a02ac0551929064607b8f430356064213fc003029d096e00183f8840f14bc2ba419980561ce486c417da03220f20b0c27307b104f64c9800e81cb196c18d90fd1d89026e17183a50ecd004e36c873d034100060098001013628e2062c0f7035645ba000c00116de2e42000c09b1472000408f8c008137179c5fe400180022fec062809b018e2bf4000865920da2fe40728bff002226fc33c87cd0e7a0c0c07a80fd17d204f425d8bdc827b17945fe40e58136031c37e409b8002196404d86a50fd21dac1ea81ad137d026e04d8b49073e0e9457e80e507a23b5c178869f0002) (ReplayFast.packedGroup 6 0xa2a025c2f305e2482402540dba412134404880c100920b22069c0db0c76482406986b705e2123c05383e10e5608d206dc63b2412034c35b82f1069e03b423a810903720f84121920a81a71b1434982f30ac606ea03cc23d025d010e021920901dd00ee01d80d300f1036620a8d6a81ab04b417a84d10ce6469c276868d1a2a03540b785bb0645035626884ed0d1a04b43248f4105c901c666c80198d2611c2002c673025a001426e851300da03cc01380190c921a5c12a82b7093e01c48f585f880e30b547fc4019825a13747a0800500da03cc78682e4800b04b400c80250c8e001422f8638800b01b40389169025a108404f80051dae06ec09f83aa80e301b40138019004a191c06a400580e201b400280f30ce6137409685131e1a006401291a701b6117c07481810a96037c1dc80b701b203ac2d28647221503ae012825513f6023c80c40df825a0bd41a78d6e81ab1694123407180da03cc26e812d1e1a0bd46b68d151e823a4a036c0d500e201b40018111084a00944fd8b6f00da19cc17a812d09ba01c47a080d5000604443248019004a036c01387bf0149035600180d500e204b433991a708be006401280db00da044420f809f01be3b5c05540df869e04b417a8d6f01b30b3c44640d580e204b433991a708be01b40018111084a03541a7921881ab19240dd86ef0ce604b426e8f4104ed02ae055810480e3035409680190ce6469c0b787d901b208ec11c807081b305bc06c834f01c10366339802700320094046812d234e13040b782f500321f6426e80270f7e0a8206ac06d09ba04b417a80270032009433980030222192427591a7011a036426080e1069e1efc674905d0006044406c812d0ce6469c0138019004a02342608223034501c626e82f501f2094c21d406d804a009c1c780711d0a09ec036900b02dd01b617a8019004a01b41aa8ec90462094a038c2f51d921374096867323ee0bd40388e9107720572038c071025a19cc8d3845f01aa191c2d2910b02ca094a06ac12d004a006436d80710ce6469c22f84dd23ee08bc10f8253016e47bc13b407186aa04b407c8027003212c40128673234e023426080eb00e202dc06a824a80db191c08185a500d9036e22591a7033e145201cc5e318f100ce0018abc800300041608033007242da030c1dd04e900e633b8d390bca07dc21090bb115611842c780610b3e439a019c0010bc60b02000c0010072036c29080330202052406f8c72829300cc2f488651859036e2f180db0072179429081831851036e01c84fb006500e600080f50006001c6488d2b0bc6017c13881dd06061d143ea885b038a0144138906b03ba05243da40018a42000401c85210002013c290847306f100ce1b580db052a42f461984250cee179c6f0803281b7178c1b540d78ad21a840fe817e8197141c06540898112035c49389290296179c476408981b624b44958089125105c6008867881b7047c47685e71251022604485e302e2179c38a873d000e000c01480db10b61f543b58177124e238c7da8ac9094a07747c08939148e050412689e512f105de2f18003000e05c439e85e70112039c06dc02911ee23b47da8ac903ba03d4134898a8113000c0bb85e30bce19dc06d88f714c2022421580cf03fd036e0bb806f0bc6001c1ca80db12f2149c2b0885b12c641fc3e78aad0bb2003c178879081b7108c06d41778d1217942f181710e7a001c305809f12b207740f980030052216c29391f305fa1f2c4a9891305c238e41208e0d12b617c445084110aba1aac4ab41718c9e001c85940db81b625320b2c68719b645f206dc0db02b6052c3dc415b8bc6017a06dc0030052253c0b2895101b624bc362815a82cb1af482887b882b717944a085270bce250c477839900d21ada06dc8db000e216c2f289410faa1dac3e987870f9638e43fa87f1079e0754492806f128e0aa475d8411074e036a067c0cf0de1053600c82b2824f165430b40ff86aa05c201fc03f01fd043e26d82d8816303dc1be4087a41a359a034c68b20a10036058805f010e3b5c006840f0ea210ac03481fb072a0e4408789c717e62e6c07e806f05aa301c14781ad099a020c755410f8ea201a400581fb072a0b4c215841b0022043c3e58e3910e601bc46082d5221218f488f86130bde1ebc7ff8f5d03e101a62078751085610bc20d811505f60bc4344864700de033c1199109029a01a4158822a80d301a40938bc0829b066c3e58e390f9a1b6439e801101ea08542738e2317e2056c5f540698c8e004408787cb1c7201a43289109029a17c48b3414d804a1a8c2ae81f11caa091a006c05f0ea2017c058808705e20bec0a6858f00de16b40678de1001a08e41168283230a128485c869b0f4d00360068618829b3a2402f40879dae039c0438f5f0b5a07740b2814d14850596003810f0f9a1cf47da8b510bce285a043c0e71246021c2d281dd1dae039c4f59109061205340038f3b0bce2d420a6ced70a49021e76b80e720163bac491842b2212053415d91550b5218c431f8eeb2016039c30c86130d26443c2fc86a9010e1b24248414d829a270c4d789c71352195c1d180070dad0536882852b00d2195c1d181d51126066c14240e79516230416a8de68163017c22b814b16de003c581405f82ee05945f6814d147a017c5a6838101ce2bfc17880b10912))) (q (q (ReplayFast.packedGroup 6 0x21a443a805100da016c2f280f110cd014e02886c100a6022c0328861072a014423a88a70a3619ec459408b9fca0142032c05300b60db4032881900061ffc0458093100e03ec3f580950a3604d4404409586f60142049c06500061ffc630808a80cb019403e807b00fe347c8d187091f16415c1ba839f00a6014404980031081024e00186bb058620bc41b8ec300d3148c014406580b601f403d8803000620cc82b87550e2234cc4348c61031d014e02d807d00fe01a404a805310ba21d44fb8d7a80a701a4028805b00fa01fc04e80650d82014c427883306ea475c1a6809280a701f403f8d7b10621794029885080cb0274034905700ca178c42b406580a201a404e905700b6213c04a808100fe347c38787110bca1df43b488510c1a132c443806510850276028808100fe1d4c3be80978c1a1c1c443409580fa020403f8801102a02543a9877d0bc6183440888872016478c0ee865d0ffd025602d807d00fe20046bd880280d301a41ca805100da025c3608d870aae228c28d8094812f01442f285e302962252047c8750bca219a034c39500a201b42ac8d8680a3016c43b88171a3e1c2475280511172025c0344051902e016c43b8d1f0e123e2c0478050812f01f40408e491a8a22c40c988d6812b19ec4564093908a0e8c421408d80fa01fc7c5808d10da22f46bd8854811b3e2c752807d010201fc6a2853b0c462182036cf0d17ad016e341806d010201f402d8683117202344528d1b0f2e1c4c03d8d33102d023e82b806c811b016c341808d0ff222e403e808100f6171c41f808f11ae205c049818d0f821c242678ea51f1622c429c90570cd61574528885e8127016c34188b900fa02040d385710d06023c46b808d0ff2171c41f87970eae415c157885e811f016c341808d0ff2171c41f88b900fa02046a287970eae415c42f88d10bca2ab444c408d8d0614a4452808d0a4622c2046c00300b61a0c45c883f00f6192404688d70326205c0c880c51096055442f408d80fa02046a287970e2602c440b408b9ab6415a02dc68300b501c62f3881480b7205c02d806d800620fa02dc05b00d320ac2f388d080b7016c0a088a480b701f403d8d330e123e2c82b805190be01bc44c85e511a101362f48ba080970ee405b40499a3e1ffa021c0290ad6022201fc1fb240d00de5b78cef000a00fc2128cb7006d00fe2e28cd88077001401bc00f21250066015873123cd00162688673009601a401d8005003200dc026803f0c6e029441a403f807619240258069000a006401b867309a2397c05a8f41025a1e7a01bccd91ad61a340248d1500a213440388f40803300dc002803b00d20064025867309a21924775803f1a2a02d400181bf0b8a13ca01fc673037600fc11e86ef00820044055403f8d0a1a2401f82528083359411e86ea806f00ec0fc804b006e0104021806d0549010e02580371a2a192433984d1008248240218223025a0d142ad80f903ce13cc049805b02f60ab43f9405b825a19cc04e8181093e023c46383bc808700dc02587bc808313440258649006e395c0348435000a00ec02082a301c208e406a404189a2012c32480371cae01a421a8d6a806f00ec00284d10d1a07340208037004e010c129822f007600140208339006d010e1188772806f134431b8673008600dc7eb8fef1fd500de34386370ce602bc77b82530b9e0c94195803680871a3431b867309a213cc02180af22f2094c11785ce80871a1c31b86850ce63f5c2bb8fef108d010622984550d0e1a142bb84d100761a340e68637009619cc41a81eb01190016025876f23b6130400280411e461dbc268864908763b22020d1db0ede1304324856708b21a347e6403b8076010c0208005800a03fc10c4043808600ec095804b0ce6482426886491ad613b4083868d02a6043c790838e8083010c01d91db0ede13040958069009648242688ca5238e0ff41c7802b222a056402380411c4a0a3c392815e808700ec09584d1196e0a94654842d012d00ee01d800509a2010c276824f0149010e01d800500d2012c34684eb1a2a010c028c003037d010e2688f41089e016c1a38462800b32dc034804b0ce6482426886491ace03646b585c90d1a109c00287bd00a100ee01d9209011500ee04a920909a21924339803b00860d94034804b1a2a165c79090d28077010c26880950182482401d409580d20064069805e8087010c05f804b017634549048069012a032a069c09f08ed025604a804b0176345405f859509c9032e0458596817f012c05d80950ce6192408740bb812a025c268868d09d9025e025867309a214547b083fd09824454791806d89a2192403680be80771a2401d409580d2006403880950ab60c02038c12d054501a603481fb00e204b408585ac80e3012c0348d15012e073a00cc04b0ce61344324801900e204ac0e8835906821a2c0e9856280e300646b384d1049e01c4052c00300da0432028c597014a006c107404b8c7e012c83c8051009601c2028c04b01a60bcc178920900a2036c09582a506aa263c06580bb00f208ec09b403b85aa00ec1fa40db80a20ba417a82f305e2043438d80db012b027c84940519ad6012e17a804b05e61d74178863f0ce6209c02582f305ea037c015841507fa106431d810b09a20254339850f00a220f206fc2f305e2482416482d5065e) (ReplayFast.packedGroup 6 0x1e6c3b585b91d6a03746b483d507f604ec27f819500290256023800c811f3f94006c097012a023c18b8003117e02642f3800d13f10266006814e811f01cc0474097812a00e402f4095811e01cc00180490f9a080c2f1814f138a004c5f88093800a0002042c64f00921f2c71c87cd0e7a00447da8ffb164a096404281df04ad023e3e28039022901ee0388fe518b9017602e807118ca1aec03d89670a4619ec626407b80e23f54632405d811e376402e8003029e16640388bd513ea2cbc0d686bd231a421c009873b0eca0f541cf87230d6a0154647809302610176001814f00e21a7c76b89f520ce14a402d805d03d201fc03d8583170d024e2c4858b1931023e33580010cc219ac04781510bc60172047c66b0cc234e403386690cd60b143188e89178a3aca023cf330d82360c11c8e4c8073039c005c047023e00e400582d503b60e5405e40478c7e21ca01cc039011e191c43782f10d12089c2c7863d072a378416a81fb051e011c104812d1ec1023e01c811f10de2dbc005814b1bc2230416a887303f61be431e86310b1e059c1ca8287051e447c12e80470a320f2c8cf4039884621bc0a5848322aa05cc69c402380de033c0118f9708f23d3479c40338066024c61540338066277c01c8c4b01fa02545dd85290a4e25c402a8fe506f631ec87a8b1e807300e463885d7011d0256341800100a9023e0478a668127179463c408f8bce31e2031d01d00c62ecc882806520e9018e8398baf1762052c512403184da018c35e9151011e203c21280310d6240b2047c3351245018e3308eeb0cda003c31889eb13750126000826d011e01240b886510022216c031852d0125018e008826d0092023c031800510b6028c2004093930613ec60b408f8092001400881710ca2216c049808f04f1024e08b805e811f19242278127029a134441087db211d012600881710ca2216c33b9109028e2424095844f1e822cc426c8f9d070d00560248014810b0124042408d80920b7a045c1ab035a24da040c69f1fca018203fc06100e201fc7f283ae80ff01fc7f28c0680ff047c03f86310cc222ac4dd407f823e3b446aa407da0c629bc2f38c8480f70efc35e8faf0c0a0eca03ac52718a901b633c87cd0e7a01ec181807500d901ee33c87cd0e7a3ed42938b5e80db001c33c87cd0e7a3ed45bb85e516ad01960fd827480c301846498c0900ca00b464482b900f501960308c9318ae01944bd82110a3631ba032c0611926315c28f8cef18dd0186036806514ea01842f58c8880c327a4604852718ae018407b84fb12f50186030800723e62c9c60483030e8a1f5433c8651075a028c646406180c23022032cc090cee019462b80370a4231ba03dc5e9186901b60018ac680cb149c649405b930a0b9c102811312be175c1498bc080a33f6c2d9404980b6178c02d85eb1052012402883cf001e000429380051145016e0248051079e003c02d806511aa066c3e6870b1a3e205202dc065009201441e7800f00b61eb43e7819b02e22324328888700f642ec448405b809201441e7800f00ca022c443806d00b601ee0248051079e003c3388007010201ec03f86470b1a402c114808d0d120bc403e82171c2637541408d22811b01240038051079e020403f8f2d1c260f2404c407d8d0e16340548f5f2016191c0248051079e003c3388007010201fc1788e0d0fa21b7409086f10396384a036c04900a20f3c00780650116221c03e808100fe02342c3861b0c3e18840b887cd0e7a1c543c7808f0c8e402c03681dd0152094429d878106ee0bf4049806f024220c2049c0031071023e028807d010201fc464910110ae01bc45a8d1b0a7a227453288a8811b012402883cf001e01940458887010201fc2f085ef011a232404787cd0335023e028807d010201fc38a878f1af6215c0378d45116902360248051079e04f2045c04900a2020403f86510c1a05c43e6870b1a3e2062038c26d000101960248051079e003c412800080a33bac028405b8bca2252029c79d019d0146401887500a2179c40f4051811e000c419807f00fa014c32e884f00de21b4032886900a20124002852110d5014e0ee805310e2178c43a4053811e012429385c110d1014600780498092016c04687ef000620cc038805100a61c3474a8f431dae2112029c04900b602343f78003106601ec03880f700fa063a024c0530092022c001881a81170124038805300a2016c03d82fb035a022c3f681bb01ee064440e835700fa01ec6e48df5057e3772045c07100a6012468f87110ed206b40288369011620747aa87c7105902367f98050809301447f980490bce1fda024c00300e201440d4808d00923b5c388882f0ed23d547f28840811b01c40d4807d00f603dc0c4870d0e223a543b4830304e6392a045ced700a101c602980710ff9014e045805280cb01f4040807b0f19014e0328819102a014c406807d010235143c9877d00a201fc04b406580b6014c028807d010201ec0018065117a21e44208d1f035a1c3438487110f823a54752808d0ed2132426684cf0a720e5445388b30aba199400280b30a26213485c81911d6a43a41ec87fb01ea077415d8d6b02520a3c1fe804700310196001805300a201f404080651a3e1c247528d45116e178c0a588b480cb4824029805b00fa020403d883310da35143cb87131a66)) (q (ReplayFast.packedGroup 6 0x1401c8016800b0094293800d002e2dbc00b806500322ebc00a8005216d005600c801700ca2c5400f80710032005c0328c5f011e08341d2864f0cee006c0ee802719ae1ddc00a4027803e01c400c801700ca317c047801b0386077410683a50c9e09ac33b857f03621ccc7ef8c6b0029006e00d857f2079005e00f807300921f3439e802703ba00ac18180f5002e0002015c0490f9a1cf401381dd003e000c23f8302804f089413a800c804b0064431401f8032007c2938298803f00e4001814f0bce149c4fe40198bd2006400f85e3174e02b401280190815009612d801900e6027c2a48048803f006401285990cee007c1e7803b000100960398003003201243e680250bd2178c36c873d034a053a012c5e321860066006802500e6007c00c81dd05aa1bca00cc01f004e0244012818300e2096c17d807300921f3439e85e31f6a174421e868905e201bc0008673025601f4092817f0031009e01385c5003d009e00f920900e6004402487cd04b6128c20785a303ba1d0400f40259dd6060c12d82fb022201cc00881bb0bc62b9414e8de28043153c003401f8b32432c04280c2803b0c5c08c8812802b0f3c18b8c5f057a0aec0b3400582ea01cc09580051c7e3d04006400580e6005400e80a70042001434482f1003e03340688061241209ac339801102720d5401284b7009e01d4245802e804b0b4c04f4005803a123c012807107920054904807300060014013809f05a606f2013c3dd0ce604ac1aa833f207201e40e0402580e2007424783c9017201ca010c0ff00e5007603980ff002a00740fc82d1013e0244903401d836a01cc1a8812b0ce6007401384dd0f2a012c8fb816e803b01cc00a802b09b606d40ab80b708a235cc1558d2e802b000c00a8489034e01cc002800d00921f3409c835522d201dc07a8f05003a2124293870b13a6061c558401d802217ac0174015800a01cc0958673013e0d54130801d207206640358162800b01c4039812b0ce600142688d57004200542bd8185013d005e8b4800c802b1a1c2ab807e801704cc02685dd001631d464c85e51876146c043400b9932019c012800b000e27bc34482fb079e32740ce801719fe2cac33982f1000a317407e85290bca062c4bf8c3b02d23964095838d002a01f412f81250fce00aa033cb7f004a002c00383cf193a27bc00b8532804b019c63a802500b6000c56689ef01ee3bac5e781a90102064c53d4067804a148c02d40259932403403385591dd6000c012806f0239019e036806700062b347758bcf000e27bc00b806d18ba03f40408a7b0116133435e83310e42326430a85ff00aa1bfc2c5865f165501b6045855b00da1772045c0071dd6000c5668b7f13de005c220808798ba02160c1800c8017002c0379092801741c464e8b7f009a0f3c005801705fd002e4f780fd18ba03d41e788c3035a002c39d87430e7a3a943c3876507aa0f6414b8569000e021463a855f1c5e39242c284a702d60324246808c810b401401d400b93de03f462e80f50ad227bc0d6800700162dfc0b68fb52322077464e819318ea463c2af84cf0f2e3dec3b5875701060f641448d248017424c4f780fd18ba03dc005897e81031e840b090aa809b000c56640238bd225ba007c7df008e00345df800f1772000c54a89b100e601243e6873d0db2008c0c181a100c5008e007804d1771003e5df800f126a13ec2938062801f04e433b90ef001a26c40c1809f001e077402487cd0e7a000c2368a94802b0054011407f802a086a03ec015021d01d600a8f9680db00542564061802a0b92029c0150c71013e00a879e804b0054156401f877a0a4200dc2e3074a1cfa005c507004a006c00f85bf0032013c06b40078006001c029806d13360204030800b15120ad46778ab880db001c76b8007010201b4029800700c201d44d288e105c60e9404d811b01ea025c04389da80eb01b400380751232148c6778b1a80eb01b4775808b00c2014c00387b119fe33bc4b6406d9fe6001a029c0071dd6014c7f9893680a73bac003852319de2eda005ced7000f3bac0058bc91dd6000c54b852700c6003c5e380070bca179c2f18ba314522f0c002809904ca09c405081dd00d9002e03a805300fe2de4647800b06cd01d61d7805380fe000c03e80850016014c04e8099012a01d204ec095113502660298e8a812b166429385e714b23a2c04a408596ee179c0738a1880fb01f4775800f010a178c0498074810b3bac00785270126314a03fc003010a266c56281ad000e150403f4085810a07747da873d0eca02644f384a500fd02667da87450faa3bac024800e810b02141d78c8f0bce00e45394031807200c2042c09f010a06cc006408580e6026440589e30bd601c403085e30109026602481d500fd025e07b80fb13a101160d990bb084209440228178812b17945258b57001630c2047c2e3074a19540fa857f01c9005600a8ff880cf42dc0a84015811e0054322864900cd023e16d808f001e001c6b1408f8c8a191c16a85dc802b0b74313400d802a1c1c0064015812a017c00a85e31825005604b8b6f001a011c02f825b0132023c04b800d008e06dc02f85ef0bc62c0444480151731023e0478c1b012a056a04cced70019025e0068047097100561d282e30cae162477d80c70fc21f8c3f481e503be167439e87c30e96) (q (ReplayFast.packedGroup 5 0x462000c02d0001014633d8000809f3bac1f9404d9dd623a2025ceeb1b1501268708000808f1c9c00040459da20002020ce9f000100fe3338000801f3bac007403b9dd6018a01cceeb078d00de7758930806b3bac49c4017802e2372018ceeb037500be360800080570d0c00040279fe6000200bc017002a009c0008eeb00c60ad47f985231229009e20b80011fe6005c012c52312d5005e0008025002e001476b8b14804b005c775800100c6009401387b1008e0062013c001008e31241088962804b00040238298803f0d5c0004017802e006c20b8c50802f3bc4000801700363b5c589401b99de000200bceeb0002018c0d68f550ec638e40be40159dae0002008c00b0ab60044000400b8a860002002c0470003002c00080170009001e00d8006800b001400a800500720122002c0010072007c0028308804300346778183006e0052003c0070041008e00d84ef000f155c003401f882e011200cc07b18bd00162f380048027008c4aa4011808e432a000c0010009002e00280390003178c0004005801600e40028011010a00ea008c5e90001002e01a8eeb0062009400281ad002a000c0a7808101ea12ec00840058016001c009801500de007c0178eeb0062001400c8035094a1d9439e917504fd004e00580070026039c037848280273bac0188035004e002c003802f000a0064000804900de007c1c184a50eca004c0a7834b0082013a013c02b0006053c7758031000a006401a804b21e9002e00280190a5e00fc0178eeb006200d40d685290246013c00f80530056002c28d804d004e0a441cf805107a9014e7758031000a33fc00c400b805e14a4027851b004e22bc095844f1976049c02940018002002a027c00100b5013600080548097000410e40498002424a020c0010f0900fe0009090807700046214035800227d2018c00117a900be0008c64805700045974027800231f2012c0011505007e0008b86803300046504017866a005600089ba800b00040028eeb17a9001645f800113ea000c0a78005043a06b400a8081150500560008003029e27d400283cf00ba002c10e8b2f18ca46343a187112156020c84a82bb007d004600085dc800b00c4000800b079e0174000800d0306424a000c001004a027a000c001002e00140c180010032017a000c005004e00d403980490f9a1cf400881dd000a19dc21285a5002a0bf417080010082345402b4001800a01cc2d281dd00921f3439e801505fa0b8400883551aca34540004015803e0052013c01f00e601243e6873d03ba03d41818015802a038a012c0850009007e19a80048037134c0034017a19600560398093000b) (ReplayFast.packedGroup 4 0xc00080050016105c017800d00a2001c0078009002214a462840078a3600040058417004e00340128001007600440034009805e014420b802712ee003c02480c703c600b2002c00b005e0014013800d00a2000420b800912c6146c4b740098002002400880190a3e31da005c00b000200540028b15004e246c01780510a3e2c72008c04900b1003600d8001004e00a40068529155d003601380688013000401d851f001d001e00b8001805e011c009800d000e0114000802f00420044020841709da13bc01f8635082a11a42cf80091a92012a003c021003a001c86b84690019007600680210289004e017801e8003105c00a80270062003400e8013001a060c00080270046148c01a85e9006d008e0098523009e008410380230026009c07a80890006010c39d873d1c721d940e3804d07a9004e0068021009e081c0118cb5005e011c0298183000200e4007803d006600ac01380128057050c0d7802b1c0e38042da8dfa809f00e4612800d003b060c00e401f803e186200ec001003a17a402740498bde0122022c633008900ae11b802a803f08fc015400b8056007c00585990a2d00b6017905111e9007600e802d1621014e2608011004211745e284d509d90076775801c807b3bac01e402d9dd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32247 : (runProg 6 (evenMask 217) (s32247,get4 s32247 0) p32247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h48 h54 h64 h69 h78 h79 h84 h104 h108 h116 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u112 := (R u48 Z2454 48)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s32247 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4067 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z906 84),(R Z5204 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1694 65),(R Z5679 u36 36),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2857 120),Z7454,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4490 u36 36),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,Z5305,Z1108,Z1108⟩,⟨(R (R Z1920 u69 69) u117 117),Z5816,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨Z470,Z4789,Z470,Z470⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5450 u36 36) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2207,Z6248,Z2207,Z2207⟩,Z3443⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),Z4893,(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨Z1484,Z5576,Z1484,Z1484⟩,⟨(R u48 Z2463 48),Z6652,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4206 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z950 84),(R Z5235 u36 36),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1750,Z5711,Z1750,Z1750⟩,⟨(R u57 Z2946 57),(R (R Z7754 u28 28) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4574 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),(R Z5357 u36 36),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1975 u118 118),(R Z5871 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3231⟩,⟨⟨Z517,Z4812,Z517,Z517⟩,⟨Z1369,(R Z5477 u117 117),Z1369,Z1369⟩,⟨(R u48 (R u44 Z2248 44) 48),Z6328,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,Z3503⟩,⟨⟨(R u7 Z722 7),(R Z4950 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1554,Z5599,Z1554,Z1554⟩,⟨(R u54 Z2579 54),(R Z6783 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4311,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1017 84),(R (R Z5254 u36 36) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1789 u36 36),Z5745,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z340 7),(R Z4678 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1206 u56 56),Z5391,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2021 71),Z6032,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨Z551,(R Z4838 u36 36),Z551,Z551⟩,⟨Z1391,(R Z5517 u117 117),Z1391,Z1391⟩,⟨Z2325,Z6452,Z2325,Z2325⟩,Z3568⟩,⟨⟨Z811,(R (R Z4996 u36 36) u78 78),Z811,Z811⟩,⟨Z1594,Z5624,Z1594,Z1594⟩,⟨Z2656,(R Z6896 u104 104),Z2656,Z2656⟩,Z3833⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4419,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1070 u69 69),Z5275,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5779 u117 117),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u65 Z415 65),(R Z4743 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,Z5423,Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z6152 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3357⟩,⟨⟨(R Z595 u108 108),Z4859,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1435 84),Z5545,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u48 Z2404 48),(R Z6560 u28 28),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3613⟩,⟨⟨Z881,(R (R Z5025 u78 78) u117 117),Z881,Z881⟩,⟨Z1638,(R Z5657 u36 36),Z1638,Z1638⟩,⟨(R Z2745 u61 61),Z7079,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4087 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z910,(R Z5210 u36 36),Z910,Z910⟩,⟨(R u65 Z1701 65),(R Z5686 u36 36),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2868,(R Z7463 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z270,(R (R Z4497 u36 36) u117 117),Z270,Z270⟩,⟨(R Z1125 u118 118),Z5319,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1924,Z5827,Z1924,Z1924⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z482,(R Z4795 u117 117),Z482,Z482⟩,⟨Z1328,Z5456,Z1328,Z1328⟩,⟨Z2232,Z6264,Z2232,Z2232⟩,Z3451⟩,⟨⟨(R Z673 u30 30),Z4903,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1496,(R Z5583 u117 117),Z1496,Z1496⟩,⟨(R u57 Z2509 57),(R Z6680 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4239 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z961,Z5239,Z961,Z961⟩,⟨Z1754,Z5719,Z1754,Z1754⟩,⟨(R u121 Z2950 121),Z7795,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4599,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z5367,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1984 7),Z5972,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3246⟩,⟨⟨Z523,(R Z4822 u117 117),Z523,Z523⟩,⟨Z1374,(R Z5495 u117 117),Z1374,Z1374⟩,⟨(R u48 (R u44 Z2255 44) 48),Z6368,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,Z3519⟩,⟨⟨Z770,(R (R Z4967 u36 36) u78 78),Z770,Z770⟩,⟨Z1566,Z5606,Z1566,Z1566⟩,⟨(R (R Z2608 u116 116) u118 118),Z6884,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4350,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5259,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1794,Z5755,Z1794,Z1794⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z344 7),Z4691,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1212 120),Z5403,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,Z3318⟩,⟨⟨(R u44 Z559 44),(R Z4843 u36 36),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u84 Z1422 84),(R Z5523 u36 36),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2334,Z6472,Z2334,Z2334⟩,Z3574⟩,⟨⟨(R u65 Z840 65),(R Z5006 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1603 u79 79),Z5630,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R Z2660 u116 116),(R Z6936 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4431,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5281 u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5790,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u65 Z424 65),(R Z4750 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),(R Z5431 u36 36),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2171,Z6184,Z2171,Z2171⟩,Z3380⟩,⟨⟨Z599,Z4866,Z599,Z599⟩,⟨(R u84 Z1440 84),Z5551,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2413,Z6576,Z2413,Z2413⟩,Z3618⟩,⟨⟨(R Z887 u20 20),(R Z5035 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1649,(R Z5663 u36 36),Z1649,Z1649⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7192 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4099 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u20 20),(R Z5218 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1735 u36 36),(R Z5697 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z7487,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z292,(R Z4511 u36 36),Z292,Z292⟩,⟨Z1129,Z5334,Z1129,Z1129⟩,⟨Z1931,(R Z5834 u117 117),Z1931,Z1931⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z489 u78 78),Z4800,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1338,Z5463,Z1338,Z1338⟩,⟨(R Z2237 u108 108),Z6284,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3456⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4927 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1530 126),(R Z5589 u36 36),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2542 121),Z6708,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4259,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z999 84),Z5245,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1758,Z5726,Z1758,Z1758⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z328 71),Z4615,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),Z5376,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),(R Z5992 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3258⟩,⟨⟨(R Z541 u79 79),Z4827,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1378,(R Z5505 u117 117),Z1378,Z1378⟩,⟨Z2308,Z6400,Z2308,Z2308⟩,Z3545⟩,⟨⟨(R u48 Z778 48),(R Z4982 u78 78),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1579,(R Z5613 u117 117),Z1579,Z1579⟩,⟨Z2619,Z6888,Z2619,Z2619⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4379,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z5264 u117 117),Z1032,Z1032⟩,⟨Z1802,Z5760,Z1802,Z1802⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z365 71),(R Z4715 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1219 84),(R Z5408 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2112 121),Z6092,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3323⟩,⟨⟨Z574,(R Z4848 u36 36),Z574,Z574⟩,⟨Z1426,(R (R Z5528 u36 36) u117 117),Z1426,Z1426⟩,⟨Z2344,Z6500,Z2344,Z2344⟩,Z3593⟩,⟨⟨(R u65 Z849 65),(R Z5013 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1614,Z5642,Z1614,Z1614⟩,⟨(R Z2664 u116 116),(R (R Z6996 u28 28) u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4447,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u54 Z1080 54),(R Z5288 u117 117),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1888,Z5802,Z1888,Z1888⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z431 65),Z4773,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),Z5435,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2186 u108 108),Z6212,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3386⟩,⟨⟨Z615,Z4871,Z615,Z615⟩,⟨(R (R Z1469 u30 30) u61 61),Z5558,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2444,(R Z6596 u116 116),Z2444,Z2444⟩,Z3642⟩,⟨⟨Z895,(R Z5046 u78 78),Z895,Z895⟩,⟨Z1658,(R (R Z5668 u36 36) u117 117),Z1658,Z1658⟩,⟨Z2836,Z7258,Z2836,Z2836⟩,(R Z4001 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4119 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,Z5227,Z943,Z943⟩,⟨Z1743,(R (R Z5703 u36 36) u117 117),Z1743,Z1743⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R Z7738 u28 28),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4547,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R u7 Z1139 7),Z5346,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1959,(R Z5858 u117 117),Z1959,Z1959⟩,(R u126 Z3206 126)⟩,⟨⟨Z499,Z4805,Z499,Z499⟩,⟨Z1358,Z5472,Z1358,Z1358⟩,⟨Z2241,Z6304,Z2241,Z2241⟩,Z3489⟩,⟨⟨(R u7 Z714 7),(R Z4942 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1541 126),(R (R Z5594 u36 36) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2560,(R Z6738 u28 28),Z2560,Z2560⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4283,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1007 84),(R Z5249 u36 36),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1763,(R Z5739 u117 117),Z1763,Z1763⟩,(R u121 Z2959 121)⟩,⟨⟨Z334,Z4643,Z334,Z334⟩,⟨(R u71 Z1175 71),Z5382,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),(R Z6012 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3263⟩,⟨⟨Z546,Z4832,Z546,Z546⟩,⟨Z1387,Z5511,Z1387,Z1387⟩,⟨(R (R Z2319 u46 46) u61 61),Z6428,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3551⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z4990 u78 78),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1584,Z5619,Z1584,Z1584⟩,⟨Z2634,Z6892,Z2634,Z2634⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4405 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1047,Z5269,Z1047,Z1047⟩,⟨Z1814,Z5774,Z1814,Z1814⟩,(R u57 Z3030 57)⟩,⟨⟨Z387,(R Z4734 u78 78),Z387,Z387⟩,⟨(R u120 Z1224 120),(R Z5419 u36 36),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2121 121),Z6124,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3341⟩,⟨⟨Z580,Z4853,Z580,Z580⟩,⟨Z1430,Z5536,Z1430,Z1430⟩,⟨(R u126 Z2382 126),(R Z6536 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3606⟩,⟨⟨(R u65 Z856 65),(R Z5020 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5652,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2722 54),(R Z7043 u28 28),(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3868⟩⟩,⟨⟨⟨Z189,Z4467,Z189,Z189⟩,⟨Z1103,(R Z5299 u117 117),Z1103,Z1103⟩,⟨Z1898,(R Z5807 u117 117),Z1898,Z1898⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z453,Z4782,Z453,Z453⟩,⟨(R u121 Z1280 121),(R Z5443 u36 36),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2194 44),Z6232,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3425⟩,⟨⟨Z625,Z4877,Z625,Z625⟩,⟨Z1474,Z5564,Z1474,Z1474⟩,⟨(R (R Z2452 u79 79) u112 112),Z6620,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3649⟩,⟨⟨(R u84 Z902 84),(R Z5196 u36 36),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1672 1),(R Z5674 u36 36),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2848 u56 56),(R Z7401 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4071 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z907,Z5206,Z907,Z907⟩,⟨(R u65 Z1695 65),(R Z5681 u36 36),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 Z2858 120),(R Z7456 u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z247,(R Z4491 u36 36),Z247,Z247⟩,⟨Z1114,(R Z5308 u117 117),Z1114,Z1114⟩,⟨(R (R Z1921 u69 69) u117 117),Z5823,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨Z476,Z4790,Z476,Z476⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5452 u36 36),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2226,Z6252,Z2226,Z2226⟩,Z3445⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z4897,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1487,(R Z5577 u117 117),Z1487,Z1487⟩,⟨(R u48 (R u44 Z2472 44) 48),(R Z6656 u104 104),(R u48 (R u44 Z2472 44) 48),(R u48 (R u44 Z2472 44) 48)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4210,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z952 84),Z5236,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1751,(R Z5713 u117 117),Z1751,Z1751⟩,⟨(R u57 Z2947 57),(R (R Z7757 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4575 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R Z5358 u36 36),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5956,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z518,Z4813,Z518,Z518⟩,⟨Z1370,Z5480,Z1370,Z1370⟩,⟨(R u48 (R u44 Z2249 44) 48),(R Z6332 u104 104),(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,Z3505⟩,⟨⟨(R u7 Z723 7),(R Z4955 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1557,Z5600,Z1557,Z1557⟩,⟨(R Z2584 u58 58),Z6784,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4315,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5256 u36 36),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1790 u36 36),(R Z5748 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u7 Z341 7),Z4685,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5393 u117 117),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u71 Z2022 71),Z6036,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u44 Z553 44),(R Z4839 u36 36),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1392,Z5519,Z1392,Z1392⟩,⟨Z2326,(R Z6456 u28 28),Z2326,Z2326⟩,Z3569⟩,⟨⟨(R u1 Z814 1),(R (R Z4997 u36 36) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1597,Z5626,Z1597,Z1597⟩,⟨Z2657,Z6898,Z2657,Z2657⟩,Z3835⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4422 u36 36),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5276,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5782,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z418 65),(R Z4745 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z5425,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2131,Z6168,Z2131,Z2131⟩,Z3359⟩,⟨⟨(R Z596 u108 108),Z4862,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1437 84),Z5546,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u48 Z2407 48),(R (R Z6562 u28 28) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3614⟩,⟨⟨Z882,(R Z5030 u78 78),Z882,Z882⟩,⟨Z1639,(R (R Z5659 u36 36) u117 117),Z1639,Z1639⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7080 u116 116),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4089 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z915,Z5211,Z915,Z915⟩,⟨(R u65 Z1703 65),(R Z5693 u36 36),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2877 u117 117),Z7465,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z285,(R (R Z4498 u36 36) u117 117),Z285,Z285⟩,⟨(R Z1126 u118 118),Z5321,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1925,(R Z5828 u117 117),Z1925,Z1925⟩,(R u126 Z3195 126)⟩,⟨⟨Z486,Z4797,Z486,Z486⟩,⟨Z1331,Z5458,Z1331,Z1331⟩,⟨Z2233,Z6268,Z2233,Z2233⟩,Z3452⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4921 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1497,Z5586,Z1497,Z1497⟩,⟨(R u57 Z2518 57),(R (R Z6684 u104 104) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3710⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4247,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z969,Z5241,Z969,Z969⟩,⟨Z1755,Z5720,Z1755,Z1755⟩,⟨(R u121 Z2952 121),(R Z7809 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4603,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z5369 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1986 7),Z5976,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3247⟩,⟨⟨Z529,Z4824,Z529,Z529⟩,⟨Z1375,Z5497,Z1375,Z1375⟩,⟨(R u44 Z2258 44),Z6380,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3521⟩,⟨⟨(R u48 Z771 48),(R Z4973 u78 78),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1568,Z5607,Z1568,Z1568⟩,⟨(R Z2611 u118 118),Z6885,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4363,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5260,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1796,Z5756,Z1796,Z1796⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z361 71),(R Z4695 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1213 84),(R Z5404 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2086 57),Z6076,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3319⟩,⟨⟨(R u44 Z561 44),(R Z4844 u36 36),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1423,(R Z5524 u36 36),Z1423,Z1423⟩,⟨Z2336,(R Z6476 u104 104),Z2336,Z2336⟩,Z3575⟩,⟨⟨(R u65 Z843 65),(R (R Z5008 u78 78) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1604 u79 79),Z5631,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R Z2661 u116 116),(R Z6949 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4435,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1076,Z5283,Z1076,Z1076⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z5792 u117 117),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u65 Z427 65),Z4768,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),Z5432,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2180,Z6188,Z2180,Z2180⟩,Z3382⟩,⟨⟨Z603,Z4867,Z603,Z603⟩,⟨Z1443,Z5553,Z1443,Z1443⟩,⟨Z2415,Z6580,Z2415,Z2415⟩,Z3619⟩,⟨⟨(R u84 Z891 84),(R Z5042 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1654,(R Z5664 u36 36),Z1654,Z1654⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7193,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z3975 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4106 u78 78) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),Z5221,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1739,(R (R Z5698 u36 36) u117 117),Z1739,Z1739⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R Z7676 u116 116),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4514,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u7 Z1132 7),(R Z5336 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1937,Z5837,Z1937,Z1937⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z491 u78 78),Z4802,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1339,Z5464,Z1339,Z1339⟩,⟨(R Z2238 u108 108),(R Z6288 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3458⟩,⟨⟨(R u7 Z707 7),(R Z4931 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1533 126),(R Z5590 u36 36),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2547 121),Z6713,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4263,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1001 84),Z5246,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1760,(R Z5728 u117 117),Z1760,Z1760⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z329 71),Z4619,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R Z5378 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),Z5996,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3259⟩,⟨⟨Z543,Z4828,Z543,Z543⟩,⟨Z1381,Z5508,Z1381,Z1381⟩,⟨Z2310,Z6404,Z2310,Z2310⟩,Z3546⟩,⟨⟨Z779,(R Z4985 u78 78),Z779,Z779⟩,⟨Z1580,Z5615,Z1580,Z1580⟩,⟨Z2620,Z6889,Z2620,Z2620⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4390,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,Z5266,Z1038,Z1038⟩,⟨Z1805,Z5762,Z1805,Z1805⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z366 71),(R Z4718 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1220 84),Z5411,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2115 121),Z6108,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3326⟩,⟨⟨Z575,Z4849,Z575,Z575⟩,⟨Z1427,(R Z5530 u36 36),Z1427,Z1427⟩,⟨Z2346,Z6512,Z2346,Z2346⟩,Z3594⟩,⟨⟨(R u65 Z851 65),(R Z5015 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5643 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2665,(R (R Z6999 u28 28) u116 116),Z2665,Z2665⟩,Z3863⟩⟩,⟨⟨⟨Z185,(R Z4454 u117 117),Z185,Z185⟩,⟨(R u54 Z1089 54),Z5290,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1893,(R Z5803 u117 117),Z1893,Z1893⟩,(R u121 Z3060 121)⟩,⟨⟨Z436,Z4774,Z436,Z436⟩,⟨(R u121 Z1276 121),Z5437,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2187,(R Z6216 u104 104),Z2187,Z2187⟩,Z3388⟩,⟨⟨Z618,(R Z4872 u117 117),Z618,Z618⟩,⟨(R (R Z1470 u30 30) u61 61),Z5560,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6600,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3644⟩,⟨⟨Z897,(R (R Z5047 u78 78) u117 117),Z897,Z897⟩,⟨Z1659,(R Z5670 u36 36),Z1659,Z1659⟩,⟨Z2839,(R Z7263 u116 116),Z2839,Z2839⟩,(R Z4002 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4191,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z945 84),Z5229,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1744,(R (R Z5704 u36 36) u117 117),Z1744,Z1744⟩,⟨(R u57 Z2939 57),(R (R Z7739 u28 28) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4566,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u7 Z1141 7),(R Z5348 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5859 u117 117),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u126 Z3209 126)⟩,⟨⟨Z503,Z4807,Z503,Z503⟩,⟨(R Z1363 u28 28),Z5473,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u48 (R u44 Z2243 44) 48),(R Z6312 u28 28),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,Z3498⟩,⟨⟨(R u7 Z716 7),(R Z4944 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1544 126),(R Z5596 u36 36),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u54 Z2567 54),Z6749,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4290,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1008 84),(R Z5250 u36 36),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1765,Z5741,Z1765,Z1765⟩,(R u121 Z2960 121)⟩,⟨⟨(R u7 Z335 7),Z4646,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,Z5384,Z1182,Z1182⟩,⟨(R u71 Z2016 71),Z6020,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3291 126)⟩,⟨⟨Z547,(R Z4834 u117 117),Z547,Z547⟩,⟨Z1388,Z5512,Z1388,Z1388⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6432 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3563⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u112 112),(R (R Z4991 u36 36) u78 78),(R (R (R Z807 u78 78) u79 79) u112 112),(R (R (R Z807 u78 78) u79 79) u112 112)⟩,⟨Z1586,Z5620,Z1586,Z1586⟩,⟨Z2651,Z6893,Z2651,Z2651⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4406 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,Z5271,Z1049,Z1049⟩,⟨Z1815,(R Z5775 u117 117),Z1815,Z1815⟩,(R u57 Z3031 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4739 u36 36) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5420,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2123 121),Z6128,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3351⟩,⟨⟨Z584,Z4854,Z584,Z584⟩,⟨(R u84 Z1431 84),(R Z5538 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2391 126),(R Z6544 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3609⟩,⟨⟨Z859,(R Z5021 u78 78),Z859,Z859⟩,⟨Z1633,(R Z5653 u36 36),Z1633,Z1633⟩,⟨(R u54 Z2723 54),Z7065,(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4474 u36 36),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1104,Z5301,Z1104,Z1104⟩,⟨Z1899,Z5810,Z1899,Z1899⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨Z456,Z4786,Z456,Z456⟩,⟨Z1288,(R Z5444 u36 36),Z1288,Z1288⟩,⟨(R u44 Z2196 44),Z6236,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3427⟩,⟨⟨Z644,Z4882,Z644,Z644⟩,⟨Z1475,Z5565,Z1475,Z1475⟩,⟨(R Z2453 u79 79),Z6632,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3651⟩,⟨⟨(R u84 Z903 84),Z5197,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1674 1),(R Z5675 u36 36),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2849 u56 56),Z7414,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4074 u36 36) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z908,Z5208,Z908,Z908⟩,⟨(R u65 Z1698 65),(R Z5682 u36 36),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2859 120),Z7458,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z267,(R Z4494 u36 36),Z267,Z267⟩,⟨Z1119,(R Z5309 u117 117),Z1119,Z1119⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5824 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨Z480,Z4793,Z480,Z480⟩,⟨Z1320,(R Z5453 u36 36),Z1320,Z1320⟩,⟨Z2228,(R Z6256 u28 28),Z2228,Z2228⟩,Z3446⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4899 u117 117),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1490,Z5580,Z1490,Z1490⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6664,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4230,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z956,Z5237,Z956,Z956⟩,⟨Z1752,Z5715,Z1752,Z1752⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7779,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4583,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R (R Z5359 u36 36) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1977,Z5964,Z1977,Z1977⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z519,(R Z4814 u36 36),Z519,Z519⟩,⟨Z1372,(R Z5484 u117 117),Z1372,Z1372⟩,⟨(R u44 Z2252 44),Z6340,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3506⟩,⟨⟨(R u7 Z725 7),(R Z4958 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1560,Z5602,Z1560,Z1560⟩,⟨Z2596,(R Z6839 u28 28),Z2596,Z2596⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4319,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5257 u36 36),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1791,(R Z5749 u117 117),Z1791,Z1791⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z342 7),Z4686,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5395,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u71 Z2023 71),Z6040,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u44 Z555 44),(R Z4840 u36 36),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1393,(R Z5521 u36 36),Z1393,Z1393⟩,⟨Z2330,Z6460,Z2330,Z2330⟩,Z3570⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4998 u36 36) u78 78) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1600 u79 79),Z5627,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2658,(R Z6899 u116 116),Z2658,Z2658⟩,Z3837⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4426,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5279,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5784 u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4747 u78 78) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z5427 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2151 44),Z6172,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3372⟩,⟨⟨(R Z597 u108 108),Z4863,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1438 84),(R Z5547 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u48 Z2409 48),(R (R Z6564 u28 28) u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3615⟩,⟨⟨Z884,(R (R Z5032 u78 78) u117 117),Z884,Z884⟩,⟨Z1640,(R Z5661 u36 36),Z1640,Z1640⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7128 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4091 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,Z5212,Z917,Z917⟩,⟨(R u65 Z1704 65),(R (R Z5694 u36 36) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2913 120),Z7471,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z286,(R Z4506 u36 36),Z286,Z286⟩,⟨(R Z1127 u118 118),(R Z5323 u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u54 Z1927 54),Z5831,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u126 Z3198 126)⟩,⟨⟨(R Z487 u78 78),Z4798,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1336,(R Z5460 u117 117),Z1336,Z1336⟩,⟨Z2235,Z6272,Z2235,Z2235⟩,Z3454⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4925 u36 36) u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1498,(R Z5587 u36 36),Z1498,Z1498⟩,⟨(R u121 Z2535 121),(R Z6688 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3733⟩⟩,⟨⟨⟨Z35,Z4251,Z35,Z35⟩,⟨(R u84 Z997 84),Z5242,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1756,(R Z5721 u117 117),Z1756,Z1756⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z321 71),(R Z4607 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),Z5371,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1987 7),Z5980,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3254⟩,⟨⟨Z535,Z4825,Z535,Z535⟩,⟨Z1376,Z5498,Z1376,Z1376⟩,⟨(R u48 (R u44 Z2261 44) 48),(R Z6384 u104 104),(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,Z3524⟩,⟨⟨(R u48 Z774 48),(R (R Z4975 u78 78) u117 117),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1574,Z5608,Z1574,Z1574⟩,⟨(R (R Z2612 u116 116) u118 118),Z6886,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4367,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5262,Z1023,Z1023⟩,⟨Z1797,(R Z5757 u117 117),Z1797,Z1797⟩,Z3018⟩,⟨⟨(R u71 Z362 71),Z4703,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5406,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u57 Z2089 57),Z6080,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3321⟩,⟨⟨(R u44 Z564 44),(R (R Z4845 u36 36) u117 117),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1424,(R Z5526 u36 36),Z1424,Z1424⟩,⟨Z2339,Z6484,Z2339,Z2339⟩,Z3589⟩,⟨⟨(R u65 Z845 65),(R Z5010 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1605 u79 79),(R Z5639 u117 117),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R Z2662 u116 116),(R Z6993 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3859⟩⟩,⟨⟨⟨Z182,Z4439,Z182,Z182⟩,⟨Z1077,Z5284,Z1077,Z1077⟩,⟨Z1871,Z5794,Z1871,Z1871⟩,(R u121 Z3057 121)⟩,⟨⟨(R u65 Z428 65),Z4770,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z5433,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2183 u108 108),Z6200,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3384⟩,⟨⟨Z609,Z4868,Z609,Z609⟩,⟨Z1447,Z5554,Z1447,Z1447⟩,⟨Z2427,(R Z6584 u104 104),Z2427,Z2427⟩,Z3620⟩,⟨⟨(R u84 Z892 84),(R (R Z5043 u78 78) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1655,(R Z5666 u36 36),Z1655,Z1655⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7218,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4107 u78 78) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),Z5222,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1740,(R Z5700 u36 36),Z1740,Z1740⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z7734 u28 28),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4531,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u7 Z1135 7),Z5343,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1955,Z5855,Z1955,Z1955⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z492 u78 78),Z4803,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1340,Z5467,Z1340,Z1340⟩,⟨(R Z2239 u108 108),Z6292,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3471⟩,⟨⟨(R u7 Z710 7),(R (R Z4933 u78 78) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1535 126),(R Z5592 u36 36),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2548 121),Z6731,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4266 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1002 84),(R Z5247 u36 36),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1761,Z5731,Z1761,Z1761⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z332 71),Z4627,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z5380,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),Z6004,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3260⟩,⟨⟨(R Z544 u79 79),Z4829,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1384,(R Z5509 u36 36),Z1384,Z1384⟩,⟨(R (R Z2316 u46 46) u61 61),Z6416,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3547⟩,⟨⟨Z801,(R (R Z4987 u78 78) u117 117),Z801,Z801⟩,⟨Z1581,Z5616,Z1581,Z1581⟩,⟨Z2623,Z6890,Z2623,Z2623⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4391,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,Z5267,Z1044,Z1044⟩,⟨Z1808,(R Z5764 u117 117),Z1808,Z1808⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z368 71),(R Z4719 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5413 u117 117),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u121 Z2117 121),Z6116,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3328⟩,⟨⟨Z577,Z4850,Z577,Z577⟩,⟨(R u84 Z1428 84),(R Z5531 u36 36),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2347,(R Z6516 u104 104),Z2347,Z2347⟩,Z3595⟩,⟨⟨(R u65 Z853 65),(R (R Z5017 u78 78) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5648 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2668,(R Z7025 u116 116),Z2668,Z2668⟩,Z3864⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4455 u117 117),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u54 Z1092 54),Z5291,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1894,Z5805,Z1894,Z1894⟩,Z3069⟩,⟨⟨Z440,Z4775,Z440,Z440⟩,⟨(R u121 Z1277 121),(R Z5439 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2188 u108 108),Z6224,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3390⟩,⟨⟨Z620,Z4874,Z620,Z620⟩,⟨(R (R Z1471 u30 30) u61 61),Z5561,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6604,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3645⟩,⟨⟨Z899,(R (R Z5052 u78 78) u117 117),Z899,Z899⟩,⟨(R u1 Z1663 1),(R Z5671 u36 36),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2840,(R Z7297 u28 28),Z2840,Z2840⟩,(R Z4003 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4195,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),(R Z5231 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1746,(R Z5707 u36 36),Z1746,Z1746⟩,⟨(R u57 Z2941 57),(R Z7742 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4567,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R Z5352 u36 36),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5862,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u126 (R Z3210 u118 118) 126)⟩,⟨⟨Z514,(R Z4809 u117 117),Z514,Z514⟩,⟨(R Z1364 u28 28),Z5475,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2245 44),Z6316,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3500⟩,⟨⟨(R u7 Z719 7),(R Z4946 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1547 u78 78),(R Z5597 u36 36),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u54 Z2573 54),(R Z6754 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4298 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1010 84),(R Z5252 u36 36),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1787 u36 36),Z5742,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z338 7),Z4647,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1203 u20 20),Z5385,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2018 71),(R Z6024 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨Z548,Z4836,Z548,Z548⟩,⟨Z1389,Z5513,Z1389,Z1389⟩,⟨(R Z2321 u61 61),Z6440,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3564⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u112 112),(R (R Z4992 u36 36) u78 78),(R (R (R Z808 u78 78) u79 79) u112 112),(R (R (R Z808 u78 78) u79 79) u112 112)⟩,⟨Z1590,(R Z5621 u117 117),Z1590,Z1590⟩,⟨Z2652,Z6894,Z2652,Z2652⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4407 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,Z5272,Z1051,Z1051⟩,⟨Z1817,Z5777,Z1817,Z1817⟩,(R u57 Z3032 57)⟩,⟨⟨(R u1 Z396 1),(R Z4741 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5421,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u121 Z2125 121),Z6144,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3353⟩,⟨⟨Z589,(R Z4855 u117 117),Z589,Z589⟩,⟨Z1432,Z5541,Z1432,Z1432⟩,⟨Z2401,(R Z6548 u28 28),Z2401,Z2401⟩,Z3610⟩,⟨⟨Z864,(R Z5023 u78 78),Z864,Z864⟩,⟨Z1635,(R Z5654 u36 36),Z1635,Z1635⟩,⟨(R u54 Z2729 54),(R Z7072 u28 28),(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4478 u36 36),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,Z5302,Z1105,Z1105⟩,⟨Z1902,(R Z5812 u117 117),Z1902,Z1902⟩,(R Z3119 u116 116)⟩,⟨⟨Z459,(R Z4787 u36 36),Z459,Z459⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5445 u36 36),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2198 44),Z6240,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3428⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),(R Z4890 u117 117),(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨Z1476,(R Z5573 u117 117),Z1476,Z1476⟩,⟨(R u48 (R u44 Z2459 44) 48),(R Z6636 u104 104),(R u48 (R u44 Z2459 44) 48),(R u48 (R u44 Z2459 44) 48)⟩,Z3663⟩,⟨⟨(R u84 Z904 84),Z5198,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1689 65),(R (R Z5676 u36 36) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2850 u56 56),(R Z7444 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4055 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4083 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,Z5209,Z909,Z909⟩,⟨(R u65 Z1700 65),(R Z5685 u36 36),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2860 120),(R Z7459 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z268,(R Z4495 u36 36),Z268,Z268⟩,⟨(R Z1124 u118 118),Z5312,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5826,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z481,Z4794,Z481,Z481⟩,⟨Z1322,Z5455,Z1322,Z1322⟩,⟨Z2230,Z6260,Z2230,Z2230⟩,Z3447⟩,⟨⟨Z653,(R Z4900 u117 117),Z653,Z653⟩,⟨Z1495,(R Z5582 u117 117),Z1495,Z1495⟩,⟨Z2507,Z6672,Z2507,Z2507⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4238 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,Z5238,Z958,Z958⟩,⟨Z1753,Z5717,Z1753,Z1753⟩,⟨(R u121 Z2949 121),(R Z7788 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4587,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R Z5361 u36 36),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1981 7),Z5968,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z522,Z4820,Z522,Z522⟩,⟨Z1373,Z5487,Z1373,Z1373⟩,⟨(R u48 (R u44 Z2254 44) 48),Z6348,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,Z3517⟩,⟨⟨Z758,(R (R Z4962 u78 78) u117 117),Z758,Z758⟩,⟨Z1563,(R Z5604 u117 117),Z1563,Z1563⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z6846 u28 28) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4322 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5258,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1793,Z5752,Z1793,Z1793⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z343 7),Z4690,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1209 84),Z5396,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6052,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,Z3317⟩,⟨⟨Z557,(R Z4841 u36 36),Z557,Z557⟩,⟨Z1421,(R Z5522 u36 36),Z1421,Z1421⟩,⟨Z2332,Z6468,Z2332,Z2332⟩,Z3572⟩,⟨⟨(R u1 Z823 1),(R (R Z5000 u36 36) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1602 u79 79),(R Z5628 u117 117),(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2659,Z6900,Z2659,Z2659⟩,Z3841⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4427,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5280,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5785 u117 117),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z422 65),(R Z4749 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z5429,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6176,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3375⟩,⟨⟨(R Z598 u108 108),(R Z4864 u117 117),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1439,Z5550,Z1439,Z1439⟩,⟨(R u48 Z2411 48),(R Z6568 u28 28),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3616⟩,⟨⟨(R Z885 u20 20),(R Z5034 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1642,(R Z5662 u36 36),Z1642,Z1642⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7164 u104 104),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4098 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,Z5216,Z935,Z935⟩,⟨Z1712,(R Z5696 u36 36),Z1712,Z1712⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R Z7486 u116 116),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z289,(R Z4510 u36 36),Z289,Z289⟩,⟨(R Z1128 u118 118),(R Z5328 u36 36),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1928,(R Z5833 u117 117),Z1928,Z1928⟩,(R u126 Z3199 126)⟩,⟨⟨(R Z488 u78 78),Z4799,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1337,Z5462,Z1337,Z1337⟩,⟨(R Z2236 u108 108),(R Z6276 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3455⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4926 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1499,(R Z5588 u36 36),Z1499,Z1499⟩,⟨(R u121 Z2541 121),(R Z6704 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4255,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z998 84),(R Z5243 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1757,Z5723,Z1757,Z1757⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z322 71),Z4614,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),Z5373,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),Z5984,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3257⟩,⟨⟨(R Z540 u79 79),(R Z4826 u36 36),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1377,(R Z5504 u117 117),Z1377,Z1377⟩,⟨Z2295,Z6392,Z2295,Z2295⟩,Z3525⟩,⟨⟨(R u48 Z777 48),(R (R Z4979 u36 36) u78 78),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1577,Z5611,Z1577,Z1577⟩,⟨Z2613,Z6887,Z2613,Z2613⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4371,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1025,Z5263,Z1025,Z1025⟩,⟨Z1799,Z5759,Z1799,Z1799⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z363 71),(R Z4714 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1217 120),Z5407,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2095 57),(R Z6084 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3322⟩,⟨⟨Z573,(R Z4847 u36 36),Z573,Z573⟩,⟨(R u84 Z1425 84),(R Z5527 u36 36),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2342,Z6492,Z2342,Z2342⟩,Z3591⟩,⟨⟨(R u65 Z847 65),(R Z5012 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1606,Z5641,Z1606,Z1606⟩,⟨(R Z2663 u116 116),(R Z6995 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4446,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1079,Z5286,Z1079,Z1079⟩,⟨Z1879,Z5795,Z1879,Z1879⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z430 65),(R Z4772 u36 36),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z5434,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2185 u108 108),Z6208,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3385⟩,⟨⟨Z612,Z4870,Z612,Z612⟩,⟨Z1461,(R Z5555 u117 117),Z1461,Z1461⟩,⟨Z2439,Z6592,Z2439,Z2439⟩,Z3635⟩,⟨⟨(R u84 Z894 84),(R Z5045 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1656,(R Z5667 u36 36),Z1656,Z1656⟩,⟨Z2825,(R Z7248 u28 28),Z2825,Z2825⟩,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4115 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z942 u20 20),(R Z5223 u36 36),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1741,(R Z5701 u36 36),Z1741,Z1741⟩,⟨(R u120 (R (R Z2929 u104 104) u116 116) 120),(R (R Z7736 u28 28) u104 104),(R u120 (R (R Z2929 u104 104) u116 116) 120),(R u120 (R (R Z2929 u104 104) u116 116) 120)⟩⟩,⟨⟨(R Z296 u69 69),Z4535,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1137 7),Z5344,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1957,Z5856,Z1957,Z1957⟩,(R u126 Z3205 126)⟩,⟨⟨Z493,Z4804,Z493,Z493⟩,⟨Z1341,(R Z5469 u117 117),Z1341,Z1341⟩,⟨(R Z2240 u108 108),Z6300,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3488⟩,⟨⟨(R u7 Z713 7),(R Z4935 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1539 126),(R Z5593 u36 36),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2556 u117 117),Z6733,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4279,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1004 84),(R Z5248 u36 36),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1762,Z5738,Z1762,Z1762⟩,(R u121 Z2958 121)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R Z4635 u117 117),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u71 Z1174 71),Z5381,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),Z6008,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3261⟩,⟨⟨(R Z545 u79 79),Z4830,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1385,Z5510,Z1385,Z1385⟩,⟨(R (R Z2318 u46 46) u61 61),Z6424,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3550⟩,⟨⟨(R (R Z805 u78 78) u79 79),(R Z4989 u78 78),(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨Z1583,Z5617,Z1583,Z1583⟩,⟨Z2632,(R Z6891 u28 28),Z2632,Z2632⟩,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4399,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,Z5268,Z1046,Z1046⟩,⟨Z1813,Z5767,Z1813,Z1813⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z386 u104 104),Z4731,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u120 Z1223 120),(R Z5414 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2119 121),Z6120,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3333⟩,⟨⟨Z578,Z4851,Z578,Z578⟩,⟨(R u84 Z1429 84),Z5534,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2380 126),Z6524,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3596⟩,⟨⟨(R u65 Z854 65),(R Z5019 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5649 u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),Z7038,(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4463,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u54 Z1095 54),Z5298,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1897,Z5806,Z1897,Z1897⟩,Z3071⟩,⟨⟨Z452,Z4778,Z452,Z452⟩,⟨(R u121 Z1279 121),Z5441,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,(R Z6228 u116 116),Z2189,Z2189⟩,Z3422⟩,⟨⟨Z621,Z4875,Z621,Z621⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5562 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z6612 u104 104),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3647⟩,⟨⟨(R u84 Z901 84),(R (R Z5053 u78 78) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1666 1),(R Z5672 u36 36),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2842,(R Z7353 u28 28),Z2842,Z2842⟩,(R Z4035 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4203,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z948 84),Z5234,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1749,Z5708,Z1749,Z1749⟩,⟨(R u57 Z2945 57),(R (R Z7743 u28 28) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4571,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R Z5354 u36 36),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5864 u117 117),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3211⟩,⟨⟨Z515,Z4811,Z515,Z515⟩,⟨Z1368,Z5476,Z1368,Z1368⟩,⟨(R u44 Z2246 44),Z6324,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3501⟩,⟨⟨(R u7 Z720 7),(R (R Z4948 u78 78) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,Z5598,Z1553,Z1553⟩,⟨Z2576,Z6755,Z2576,Z2576⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4307,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1013 84),(R Z5253 u36 36),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1788 u36 36),(R Z5743 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z339 7),Z4675,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5386 u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2019 71),Z6030,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u44 Z550 44),Z4837,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1390,Z5515,Z1390,Z1390⟩,⟨Z2323,Z6448,Z2323,Z2323⟩,Z3566⟩,⟨⟨(R (R Z809 u79 79) u112 112),(R (R Z4993 u36 36) u78 78),(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨Z1592,Z5623,Z1592,Z1592⟩,⟨Z2655,Z6895,Z2655,Z2655⟩,Z3830⟩⟩,⟨⟨⟨Z141,Z4415,Z141,Z141⟩,⟨Z1054,(R Z5273 u117 117),Z1054,Z1054⟩,⟨Z1848,Z5778,Z1848,Z1848⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z398 1),(R Z4742 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1228 120),Z5422,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2126 121),Z6148,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3355⟩,⟨⟨(R Z594 u108 108),Z4857,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1434 84),Z5543,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u48 Z2402 48),(R (R Z6552 u28 28) u104 104),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3611⟩,⟨⟨Z873,(R Z5024 u78 78),Z873,Z873⟩,⟨Z1637,(R Z5655 u36 36),Z1637,Z1637⟩,⟨Z2735,(R Z7077 u104 104),Z2735,Z2735⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4489 u36 36),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,(R Z5303 u117 117),Z1107,Z1107⟩,⟨(R Z1919 u69 69),(R Z5813 u117 117),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z3120 u108 108)⟩,⟨⟨Z469,Z4788,Z469,Z469⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5448 u36 36),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2204,Z6244,Z2204,Z2204⟩,Z3430⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),Z4892,(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨Z1481,Z5575,Z1481,Z1481⟩,⟨(R u48 (R u44 Z2461 44) 48),Z6644,(R u48 (R u44 Z2461 44) 48),(R u48 (R u44 Z2461 44) 48)⟩,Z3665⟩,⟨⟨(R u84 Z905 84),Z5202,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1692 65),(R Z5678 u36 36),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2856 120),(R (R Z7451 u28 28) u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4059 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32247 ok32247)
