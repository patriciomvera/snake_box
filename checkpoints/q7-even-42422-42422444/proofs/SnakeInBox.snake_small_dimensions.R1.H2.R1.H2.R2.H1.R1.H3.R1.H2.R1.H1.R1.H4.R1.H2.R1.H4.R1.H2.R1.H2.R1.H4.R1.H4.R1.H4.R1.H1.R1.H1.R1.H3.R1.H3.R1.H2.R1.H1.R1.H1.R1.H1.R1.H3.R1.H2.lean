import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s37855 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900803497686532120) (lf 693629116385280008) (lf 90117)) (node (lf 53328528777233) (lf 9150359763266782461976) (lf 855777394668585002) (lf 53328528777233)) (node (lf 15235375299) (lf 98964502691892) (lf 15235375299) (lf 15235375299)) (node (lf 69826438324271) (lf 126458199359574) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 13490135177) (lf 94566456066059) (lf 6124985642184786214924) (lf 13490135177)) (node (lf 15503515811) (lf 1035951069798858776) (lf 15503515811) (lf 15503515811)) (node (lf 113263322349706) (lf 963880277192015930) (lf 113263322349706) (lf 113263322349706)) (node (lf 206716307046488) (lf 1130493675550572552) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 11879587985) (lf 105562445267008) (lf 6272586620770541846548) (lf 11879587985)) (node (lf 11879702695) (lf 900805693421453340) (lf 11879702695) (lf 11879702695)) (node (lf 52232775720983) (lf 963875879414054976) (lf 52232775720983) (lf 52232775720983)) (node (lf 3490073) (lf 137999044771866) (lf 3490073) (lf 3490073))) (node (node (lf 10330573015638421454856) (lf 15436177498) (lf 7010483408616565243930) (lf 10330573015638421454856)) (node (lf 1581237) (lf 7379562415175108132908) (lf 1581237) (lf 1581237)) (node (lf 6510288929) (lf 8855464086054305038408) (lf 6510288929) (lf 6510288929)) (node (lf 3211601) (lf 138001863344196) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1138823) (lf 1116976279800709144) (lf 6494001586253917896712) (lf 1138823)) (node (lf 123708011454609) (lf 126454038216728) (lf 104460584534078) (lf 123708011454609)) (node (lf 47834058006599) (lf 9150485879449511854132) (lf 47834058006599) (lf 47834058006599)) (node (lf 1657386792662138960) (lf 1117018059967332442) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 80999653353768227677749252) (lf 1008905279020367883) (lf 675616914617319436) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 9150666008041444212760) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 117653784674362) (lf 7449731143) (lf 7449731143)) (node (lf 17249018049) (lf 1130493675819008012) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013756563) (lf 109960491647048) (lf 855765297758978068) (lf 12013756563)) (node (lf 62126769446929) (lf 85770363306012) (lf 62126769446929) (lf 62126769446929)) (node (lf 48934106505241) (lf 8855446067257749012544) (lf 48934106505241) (lf 48934106505241)) (node (lf 3309863) (lf 1130534359092019232) (lf 3309863) (lf 3309863))) (node (node (lf 50031738707987) (lf 126459139121252) (lf 747685504979615776) (lf 50031738707987)) (node (lf 12953559213) (lf 94564040409132) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 1080981565829988428) (lf 15369789635) (lf 15369789635)) (node (lf 3391845) (lf 1130534362313244752) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409392645) (lf 1008892087498440732) (lf 792708307113869320) (lf 1409392645)) (node (lf 12013854883) (lf 900803494398197784) (lf 936856481612562500) (lf 12013854883)) (node (lf 57729259986953) (lf 1008905279020679220) (lf 57729259986953) (lf 57729259986953)) (node (lf 974899) (lf 1080990369439416416) (lf 974899) (lf 974899))) (node (node (lf 385055) (lf 109955995090955) (lf 738667310608580620) (lf 385055)) (node (lf 1351106279510458380) (lf 7896017197248293535772) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553901350691461298454544) (lf 126459138834490) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3482023) (lf 1130496974890811412) (lf 3482023) (lf 3482023))) (node (node (lf 10537345173) (lf 15435661323) (lf 8191075027137100775446) (lf 10537345173)) (node (lf 12953460881) (lf 1008892085552283676) (lf 12953460881) (lf 12953460881)) (node (lf 794715) (lf 963880277192048712) (lf 794715) (lf 794715)) (node (lf 3391797) (lf 1130517866820010022) (lf 3391797) (lf 3391797))) (node (node (lf 18143888187405) (lf 15436070923) (lf 7010528450110397169700) (lf 18143888187405)) (node (lf 8523341871) (lf 126455380656172) (lf 8523341871) (lf 8523341871)) (node (lf 1062975421309026468) (lf 126459138834508) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359091) (lf 630578720528236552) (lf 3359091) (lf 3359091)))) (node (node (node (lf 73735) (lf 864785695783780396) (lf 999873890375745544) (lf 73735)) (node (lf 99517413499043) (lf 963853889181499416) (lf 99517413499043) (lf 99517413499043)) (node (lf 114362699776136) (lf 98964503085108) (lf 114362699776136) (lf 114362699776136)) (node (lf 2023543) (lf 1117018060370149476) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 136348770959418) (lf 855760901994168332) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 85769020981276) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839151171) (lf 8265042170506912530496) (lf 5839151171) (lf 5839151171)) (node (lf 3211535) (lf 1130514567211335702) (lf 3211535) (lf 3211535))) (node (node (lf 963853893275631750) (lf 126458199195655) (lf 792716004769005590) (lf 963853893275631750)) (node (lf 169328347856932) (lf 1116978477951549468) (lf 169328347856932) (lf 169328347856932)) (node (lf 105784551419033653416149022) (lf 963880279876485192) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440961) (lf 138000521019440) (lf 3440961) (lf 3440961))) (node (node (lf 2214846491) (lf 7895909108658213191704) (lf 7453250308979743342630) (lf 2214846491)) (node (lf 106115691323553) (lf 1117019162968784940) (lf 106115691323553) (lf 106115691323553)) (node (lf 61030076604459) (lf 1026938369496268886) (lf 61030076604459) (lf 61030076604459)) (node (lf 3383707) (lf 6493929528659879837704) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155659) (lf 963853892469833752) (lf 8191075019440519381000) (lf 155659)) (node (lf 87045020344130017658339344) (lf 810731500911099928) (lf 855780692129726512) (lf 87045020344130017658339344)) (node (lf 55530505183301) (lf 864790090541957172) (lf 55530505183301) (lf 55530505183301)) (node (lf 132507192058031) (lf 117656200757334) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 221195) (lf 864790093830291508) (lf 7231790286609372577804) (lf 221195)) (node (lf 1368229) (lf 1008889887871205400) (lf 1368229) (lf 1368229)) (node (lf 5167996997) (lf 109958276907066) (lf 5167996997) (lf 5167996997)) (node (lf 2056429) (lf 1130507969201946632) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 1116998270033264704) (lf 7453178241490100633620) (lf 1204243)) (node (lf 12819226795) (lf 900805694495195164) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151126) (lf 9150548936441364922432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277083) (lf 1130493677161185312) (lf 3277083) (lf 3277083))) (node (node (lf 88520954929289) (lf 136348770959450) (lf 6272631660065350516762) (lf 88520954929289)) (node (lf 16711590041) (lf 8412580083304722071596) (lf 16711590041) (lf 16711590041)) (node (lf 141302345490593) (lf 1080990367828803656) (lf 141302345490593) (lf 141302345490593)) (node (lf 3359063) (lf 16845045830) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1204363) (lf 810733703893778460) (lf 747672310840082440) (lf 1204363)) (node (lf 1008911880453062800) (lf 7379562404179991855128) (lf 936853182003937342) (lf 1008911880453062800)) (node (lf 12027664488512367419398) (lf 1008905279020564532) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 132507192107217) (lf 136354877866074) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 95118293082253) (lf 126455917895732) (lf 6125012663782550487052) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 7379472334386467536924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 125351037190202) (lf 16040730831) (lf 16040730831)) (node (lf 3162371) (lf 1130507969470382092) (lf 3162371) (lf 3162371))) (node (node (lf 15944596496403) (lf 1117002667811340360) (lf 81369766608916) (lf 15944596496403)) (node (lf 11216124835161333678096) (lf 1035945572509073436) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526963769369) (lf 1026926275271098432) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244331) (lf 1130507971080994852) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897410068490) (lf 1080989262411497483) (lf 792721502327144480) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 1080958476085723180) (lf 12684992669) (lf 12684992669)) (node (lf 1035953273856082082) (lf 125351037190220) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309929) (lf 1130534363252768862) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630814725) (lf 1080949681536499740) (lf 7453340364479616499720) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 8855337958876459368472) (lf 114355115524166) (lf 8338730055520019054755)) (node (lf 57730333745221) (lf 1080962874132348980) (lf 57730333745221) (lf 57730333745221)) (node (lf 1666396739890462770) (lf 123153758896224) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187979) (lf 9328869434) (lf 6494019602851450667020) (lf 1187979)) (node (lf 97318390292621) (lf 1035926880811122716) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353737) (lf 15435907130) (lf 132506252353737) (lf 132506252353737)) (node (lf 3178761) (lf 1130514567077117972) (lf 3178761) (lf 3178761))) (node (node (lf 10537312389) (lf 131950724382796) (lf 738672806958759958) (lf 10537312389)) (node (lf 8855301943827497320592) (lf 1035953269090582556) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 794653) (lf 126457259589704) (lf 794653) (lf 794653)) (node (lf 3359031) (lf 1130534359494672422) (lf 3359031) (lf 3359031))) (node (node (lf 88521223397517) (lf 9060728938) (lf 765702103586127908) (lf 88521223397517)) (node (lf 12886466734) (lf 94566456442924) (lf 12886466734) (lf 12886466734)) (node (lf 135255904018658) (lf 125352782102604) (lf 135255904018658) (lf 135255904018658)) (node (lf 3252619) (lf 5682263782215928414216) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122439) (lf 963864887317676076) (lf 909801898499457032) (lf 1122439)) (node (lf 11611185285) (lf 963853890255241240) (lf 11611185285) (lf 11611185285)) (node (lf 58829040083011) (lf 900825483422728250) (lf 58829040083011) (lf 58829040083011)) (node (lf 8523800663) (lf 1117024664419238000) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473609) (lf 900825487919087680) (lf 76972793839628) (lf 3288473609)) (node (lf 1433647) (lf 7379562406379015110684) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 8855337980866691924032) (lf 1728707) (lf 1728707)) (node (lf 3326223) (lf 137998776467478) (lf 3326223) (lf 3326223))) (node (node (lf 18143619768341) (lf 1080981567373705302) (lf 855766399552307222) (lf 18143619768341)) (node (lf 12148170901) (lf 1035926881884864556) (lf 12148170901) (lf 12148170901)) (node (lf 123160269340878) (lf 109958277054536) (lf 123160269340878) (lf 123160269340878)) (node (lf 3342661) (lf 1130525564072607792) (lf 3342661) (lf 3342661))) (node (node (lf 2080595991) (lf 1035913686402957336) (lf 999890383050162214) (lf 2080595991)) (node (lf 17248559281) (lf 94566456573996) (lf 17248559281) (lf 17248559281)) (node (lf 1630361895557480490) (lf 1117010363385856086) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539327) (lf 675614716802023432) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548883) (lf 1026904287253135384) (lf 7010501413119470108680) (lf 548883)) (node (lf 87046201075363972785569808) (lf 8855247886883911794712) (lf 96764003139632) (lf 87046201075363972785569808)) (node (lf 125907571876035) (lf 8855301945472603127860) (lf 125907571876035) (lf 125907571876035)) (node (lf 131957436039342) (lf 126458870366298) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1269899) (lf 98965106819124) (lf 666609716570521612) (lf 1269899)) (node (lf 1368201) (lf 9150611964845915668504) (lf 1368201) (lf 1368201)) (node (lf 5436465227) (lf 6040420410) (lf 5436465227) (lf 5436465227)) (node (lf 1941693) (lf 137997836812296) (lf 1941693) (lf 1941693))) (node (node (lf 1812127763) (lf 109956263641095) (lf 720657310145576980) (lf 1812127763)) (node (lf 16040583343) (lf 963856087936237596) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553951382) (lf 126456722833472) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3277089) (lf 1130507970812559392) (lf 3277089) (lf 3277089))) (node (node (lf 10805780629) (lf 126458870718560) (lf 7010528444612839030810) (lf 10805780629)) (node (lf 2039961) (lf 900814488574951468) (lf 2039961) (lf 2039961)) (node (lf 140752589668512) (lf 109959619362888) (lf 140752589668512) (lf 140752589668512)) (node (lf 3342681) (lf 1130517869235929162) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597587) (lf 864776899422322716) (lf 7010528434717234380808) (lf 1597587)) (node (lf 2885984291) (lf 8412580072309605793816) (lf 104460584681534) (lf 2885984291)) (node (lf 48933166964805) (lf 1080962874132234292) (lf 48933166964805) (lf 48933166964805)) (node (lf 141303419117745) (lf 1117024657037197402) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 774698310208405636) (lf 1116991672695062580) (lf 693631313126834188) (lf 774698310208405636)) (node (lf 95669055742090) (lf 1035922482764546076) (lf 95669055742090) (lf 95669055742090)) (node (lf 1071978771065200842) (lf 136347495645242) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 3252619) (lf 137998105247756) (lf 3252619) (lf 3252619))) (node (node (lf 83417800140907063963435012) (lf 6040420363) (lf 6272586621870053474326) (lf 83417800140907063963435012)) (node (lf 12953460911) (lf 1026906483659063324) (lf 12953460911) (lf 12953460911)) (node (lf 12691900407449987498008) (lf 126456722964544) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3457325) (lf 1130525563267301412) (lf 3457325) (lf 3457325))) (node (node (lf 10403070090) (lf 125352782102539) (lf 855771897110446112) (lf 10403070090)) (node (lf 69823350956091) (lf 8265105209906579554348) (lf 69823350956091) (lf 69823350956091)) (node (lf 1603338648727339076) (lf 136347495645260) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3457387) (lf 5682227753418909384712) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221568645) (lf 1116978478555529244) (lf 8781505937789120135176) (lf 13221568645)) (node (lf 29140078338053) (lf 83568924131352) (lf 130849266401350) (lf 29140078338053)) (node (lf 48933703852041) (lf 1035951071677906996) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023603) (lf 126459138883684) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 15436177466) (lf 765688908372852748) (lf 1433739)) (node (lf 130303739125925) (lf 864776894657544220) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080987069898670280) (lf 131948912394298) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3293449) (lf 1130488178931875862) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 9060728908) (lf 8191102048734865047574) (lf 1237015)) (node (lf 3557187603) (lf 126454307045404) (lf 3557187603) (lf 3557187603)) (node (lf 53332690034775) (lf 109959619117128) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359035) (lf 138000118366250) (lf 3359035) (lf 3359035))) (node (node (lf 88521223348365) (lf 131950724497520) (lf 792723701350400036) (lf 88521223348365)) (node (lf 175926223028272) (lf 9150593961442522431532) (lf 175926223028272) (lf 175926223028272)) (node (lf 135255904018598) (lf 15436070988) (lf 135255904018598) (lf 135255904018598)) (node (lf 3449251) (lf 7674512142180183867400) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9739988966106397196292) (lf 1008900883859898412) (lf 74773770731528) (lf 9739988966106397196292)) (node (lf 15369281669) (lf 1008889885857890328) (lf 15369281669) (lf 15369281669)) (node (lf 58829979607107) (lf 1008911876090232890) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130775) (lf 131949851967594) (lf 16712130775) (lf 16712130775))) (node (node (lf 5436219409) (lf 963875882702389312) (lf 5903633724897170210836) (lf 5436219409)) (node (lf 7449485359) (lf 8265006121918684200988) (lf 7449485359) (lf 7449485359)) (node (lf 14161584277) (lf 105559156686912) (lf 14161584277) (lf 14161584277)) (node (lf 3277077) (lf 1130494776270176282) (lf 3277077) (lf 3277077))) (node (node (lf 48930482233367) (lf 117657073336406) (lf 936831191771381782) (lf 48930482233367)) (node (lf 846776247694688404) (lf 94563100737580) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14967029966) (lf 8412724213885960978504) (lf 14967029966) (lf 14967029966)) (node (lf 3260743) (lf 138001460543550) (lf 3260743) (lf 3260743))) (node (node (lf 6375596055) (lf 702645113209454616) (lf 7010555475006696325162) (lf 6375596055)) (node (lf 5570601027) (lf 98961147248692) (lf 5570601027) (lf 5570601027)) (node (lf 131957302001836) (lf 1008923971389489238) (lf 131957302001836) (lf 131957302001836)) (node (lf 702645113813434392) (lf 5903651732698609958920) (lf 702645113813434392) (lf 702645113813434392))))) (node (node (node (node (lf 1138821) (lf 1080947482781679640) (lf 8191093033839028895752) (lf 1138821)) (node (lf 106113677893777) (lf 963853888912834584) (lf 882809985267433534) (lf 106113677893777)) (node (lf 125907571875973) (lf 8265042163909842763828) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129856913489) (lf 123153758814298) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 24740957921293) (lf 963869285632622644) (lf 5682272791614206427148) (lf 24740957921293)) (node (lf 1450121) (lf 1117019161626607640) (lf 1450121) (lf 1450121)) (node (lf 5302214727) (lf 7114162234) (lf 5302214727) (lf 5302214727)) (node (lf 1720444884563640382) (lf 1130484879725854732) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14161191059) (lf 963880280480464968) (lf 6494019607249497178132) (lf 14161191059)) (node (lf 62126769446959) (lf 126454306799644) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287348809) (lf 105561572720704) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162407) (lf 1130517866417356832) (lf 3162407) (lf 3162407))) (node (node (lf 1269787) (lf 1117015860944044043) (lf 84668301492250) (lf 1269787)) (node (lf 1414164371814629418) (lf 8412616112101741101100) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181475939) (lf 117653784674380) (lf 7181475939) (lf 7181475939)) (node (lf 3277151) (lf 1130534361910591562) (lf 3277151) (lf 3277151)))) (node (node (node (lf 872488965) (lf 85771235721244) (lf 765686710423339016) (lf 872488965)) (node (lf 11476967587) (lf 9150449835259330035736) (lf 936856480001867844) (lf 11476967587)) (node (lf 57729796874311) (lf 8265105214304626065460) (lf 57729796874311) (lf 57729796874311)) (node (lf 9445818464107209818288) (lf 8855464099248444571744) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 253969) (lf 98965375664180) (lf 720652910891106316) (lf 253969)) (node (lf 26941055131685) (lf 810733698726395932) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 123152416636986) (lf 62128917192777) (lf 62128917192777)) (node (lf 3318163) (lf 1130485979774369812) (lf 3318163) (lf 3318163))) (node (node (lf 10537312403) (lf 123154631229516) (lf 6272613643467817746454) (lf 10537312403)) (node (lf 11879686289) (lf 1116978477548650524) (lf 11879686289) (lf 11879686289)) (node (lf 6376087627) (lf 1116998268758081600) (lf 6376087627) (lf 6376087627)) (node (lf 3260721) (lf 1130500274633703462) (lf 3260721) (lf 3260721))) (node (node (lf 2214830107) (lf 131956831510640) (lf 999887084515426336) (lf 2214830107)) (node (lf 4228341807) (lf 9150548925446248644652) (lf 4228341807) (lf 4228341807)) (node (lf 130307497435301) (lf 123152416637004) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309935) (lf 6493884492663606050824) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074183301) (lf 810742500255236140) (lf 882780300735184904) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 83569997873176) (lf 114356189331536) (lf 10773348923200854310916)) (node (lf 13960290500) (lf 8855464075059188760628) (lf 13960290500) (lf 13960290500)) (node (lf 1859795) (lf 1080989262411546724) (lf 1859795) (lf 1859795))) (node (node (lf 1695919) (lf 9329000506) (lf 792710506137124876) (lf 1695919)) (node (lf 103915460010125) (lf 85767947239452) (lf 103915460010125) (lf 103915460010125)) (node (lf 8855446076609906933904) (lf 136347898544186) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3244301) (lf 1130496975025029142) (lf 3244301) (lf 3244301))) (node (node (lf 5838725143) (lf 1008923973335646294) (lf 765694405930991638) (lf 5838725143)) (node (lf 12148170915) (lf 1116978477548781596) (lf 12148170915) (lf 12148170915)) (node (lf 69825364451415) (lf 1035945575461863496) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522875) (lf 1130525563669954602) (lf 3522875) (lf 3522875))) (node (node (lf 846764701413228692) (lf 6641530511643681980440) (lf 90165859631140) (lf 846764701413228692)) (node (lf 12953575613) (lf 8855464070661142249516) (lf 12953575613) (lf 12953575613)) (node (lf 66527500738633) (lf 1117024657037197388) (lf 66527500738633) (lf 66527500738633)) (node (lf 3187075) (lf 5682272789415183171592) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205143287027277830) (lf 94567328989228) (lf 5534689831825006821388) (lf 9740205143287027277830)) (node (lf 8412526040113556504708) (lf 1080947480969560088) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385788735498) (lf 1080969471201902650) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528440295513) (lf 1130484879457419272) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14026940557) (lf 1026926277485690944) (lf 7453160227091591118868) (lf 14026940557)) (node (lf 4228243495) (lf 8855301932278463594524) (lf 4228243495) (lf 4228243495)) (node (lf 1605780) (lf 105560230428736) (lf 1605780) (lf 1605780)) (node (lf 3277079) (lf 1130511268944838682) (lf 3277079) (lf 3277079))) (node (node (lf 48929945329673) (lf 125351037190155) (lf 999881587628425238) (lf 48929945329673)) (node (lf 7986274327) (lf 94565114003500) (lf 7986274327) (lf 7986274327)) (node (lf 6510338081) (lf 9150593976835685220424) (lf 6510338081) (lf 6510338081)) (node (lf 3260747) (lf 1130525565012131902) (lf 3260747) (lf 3260747))) (node (node (lf 18143888220177) (lf 7895981166252251250712) (lf 792726999885283370) (lf 18143888220177)) (node (lf 13624713411) (lf 126455917264948) (lf 13624713411) (lf 13624713411)) (node (lf 62129856929839) (lf 1035953272982896726) (lf 62129856929839) (lf 62129856929839)) (node (lf 83572212318232) (lf 693629114103578632) (lf 83572212318232) (lf 83572212318232)))))) (node (node (node (node (node (lf 155653) (lf 83571944030232) (lf 7010483398720960593928) (lf 155653)) (node (lf 53330676293661) (lf 774702707247513624) (lf 8781505956480817807402) (lf 53330676293661)) (node (lf 1017928978064244931) (lf 7379562419573154644020) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 13503521126143666798638) (lf 1080990368768327766) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7379382255801213173892) (lf 94567329153068) (lf 6272559594774731063308) (lf 7379382255801213173892)) (node (lf 15503581351) (lf 1008889886529028120) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921925) (lf 1008916274136809530) (lf 44535388921925) (lf 44535388921925)) (node (lf 17249018103) (lf 1130494775062216712) (lf 17249018103) (lf 17249018103))) (node (node (lf 14027071633) (lf 1080969472745799744) (lf 6493947549655459119124) (lf 14027071633)) (node (lf 12819243183) (lf 8265042150715703230492) (lf 12819243183) (lf 12819243183)) (node (lf 48934106488855) (lf 8412679173491640680512) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162395) (lf 1130525562596212762) (lf 3162395) (lf 3162395))) (node (node (lf 88520954929301) (lf 9329000538) (lf 720660607472500762) (lf 88520954929301)) (node (lf 12953493657) (lf 864785691555921964) (lf 12953493657) (lf 12953493657)) (node (lf 53332287299617) (lf 9150611991234194735176) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244369) (lf 1130525565414785092) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204359) (lf 83571944439832) (lf 7010510420318724866056) (lf 1204359)) (node (lf 864779649611399312) (lf 83569997725720) (lf 1071961172301365310) (lf 864779649611399312)) (node (lf 98530627489893313900199942) (lf 900818889976905780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1657386792662138928) (lf 125352782102618) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 81000833945388945089052676) (lf 1026919680147488820) (lf 675616915825278988) (lf 81000833945388945089052676)) (node (lf 58827831894059) (lf 1116976278928293912) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 1008923970718318650) (lf 7449862223) (lf 7449862223)) (node (lf 17248952545) (lf 1130494775330652172) (lf 17248952545) (lf 17248952545))) (node (node (lf 14161240211) (lf 1008916274136809479) (lf 855765298966937620) (lf 14161240211)) (node (lf 11215908654132681342992) (lf 963856088204754972) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882073) (lf 9150593972437638709312) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326247) (lf 1130494776941264932) (lf 3326247) (lf 3326247))) (node (node (lf 85231410240267290920763402) (lf 126459139154020) (lf 747685506053357600) (lf 85231410240267290920763402)) (node (lf 12953559197) (lf 1008900880974053420) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 1117010363385823308) (lf 15369789603) (lf 15369789603)) (node (lf 3457381) (lf 138003608223832) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483134469) (lf 126454307282972) (lf 792708308187611144) (lf 2483134469)) (node (lf 15235080355) (lf 8265042148516679974936) (lf 107759119564868) (lf 15235080355)) (node (lf 48933703852101) (lf 1026919677798596660) (lf 48933703852101) (lf 48933703852101)) (node (lf 811091) (lf 126458870612064) (lf 811091) (lf 811091))) (node (node (lf 647199) (lf 9328754746) (lf 738667311682322444) (lf 647199)) (node (lf 1351104630041640972) (lf 810733700873879580) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123709085573321) (lf 125351439925306) (lf 123709085573321) (lf 123709085573321)) (node (lf 3514795) (lf 1130500273425743892) (lf 3514795) (lf 3514795))) (node (node (lf 10268876933) (lf 15436177484) (lf 720658410730946582) (lf 10268876933)) (node (lf 16174817457) (lf 8855446047466539712540) (lf 16174817457) (lf 16174817457)) (node (lf 745549) (lf 109957203198024) (lf 745549) (lf 745549)) (node (lf 3424565) (lf 137999850078246) (lf 3424565) (lf 3424565))) (node (node (lf 2214830101) (lf 15436177534) (lf 765702101304426532) (lf 2214830101)) (node (lf 12886466734) (lf 94565114265644) (lf 12886466734) (lf 12886466734)) (node (lf 129757741613220) (lf 125351439925324) (lf 129757741613220) (lf 129757741613220)) (node (lf 3391859) (lf 8190984947447971807240) (lf 3391859) (lf 3391859)))) (node (node (node (lf 188423) (lf 900814492802809900) (lf 74773770584072) (lf 188423)) (node (lf 125905692565667) (lf 8265105198911463276568) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 9150666023434607001652) (lf 1663051) (lf 1663051)) (node (lf 8523817079) (lf 131956831289450) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473613) (lf 8456192011) (lf 882782497476739084) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 1080949679992553500) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839151123) (lf 8412616123096857378880) (lf 5839151123) (lf 5839151123)) (node (lf 3244303) (lf 1130517865746268182) (lf 3244303) (lf 3244303))) (node (node (lf 117657945956486) (lf 126458199597142) (lf 855766397270605846) (lf 117657945956486)) (node (lf 169328347856916) (lf 7379508371979579588652) (lf 169328347856916) (lf 169328347856916)) (node (lf 105785658228184424395685918) (lf 1008916274136957000) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522881) (lf 1130514568956166192) (lf 3522881) (lf 3522881))) (node (node (lf 2214846487) (lf 702645110793535512) (lf 855775194571587622) (lf 2214846487)) (node (lf 12953559217) (lf 126455380951084) (lf 12953559217) (lf 12953559217)) (node (lf 1630363545429098570) (lf 126458199228502) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408255) (lf 7010438362724686807048) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 286731) (lf 83572212580376) (lf 720650714149552136) (lf 286731)) (node (lf 87046200935750735069642768) (lf 7896017195049270280216) (lf 8191210149419573297200) (lf 87046200935750735069642768)) (node (lf 55530236715013) (lf 8265006135112823734324) (lf 55530236715013) (lf 55530236715013)) (node (lf 131957436235982) (lf 9150666042126304673878) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 352267) (lf 900818886352863239) (lf 666609715362562060) (lf 352267)) (node (lf 11208532105) (lf 1035953268822147096) (lf 11208532105) (lf 11208532105)) (node (lf 5167996941) (lf 1080973869248479290) (lf 5167996941) (lf 5167996941)) (node (lf 2056381) (lf 137997836664840) (lf 2056381) (lf 2056381))) (node (node (lf 1543675923) (lf 105561572507655) (lf 693635712381304852) (lf 1543675923)) (node (lf 16040452267) (lf 8855337961075482624028) (lf 16040452267) (lf 16040452267)) (node (lf 103367511405016791359471638) (lf 963875881829974080) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178785) (lf 1130494776672829472) (lf 3178785) (lf 3178785))) (node (node (lf 10805780631) (lf 9060728922) (lf 6493992588950267789338) (lf 10805780631)) (node (lf 1581209) (lf 864785693569187884) (lf 1581209) (lf 1581209)) (node (lf 141302345375905) (lf 1117019164847833160) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178841) (lf 138003608223814) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335435) (lf 810733704162213916) (lf 8191102041038283653128) (lf 1335435)) (node (lf 1008911880453030032) (lf 864774696439644184) (lf 8191291221909447508030) (lf 1008911880453030032)) (node (lf 12027664488512300269574) (lf 1026919677798481972) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 141303419363537) (lf 15436071002) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 95118293049477) (lf 126455917928500) (lf 6272586616372495335436) (lf 95118293049477)) (node (lf 90068884532267569981440010) (lf 774704902915325980) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 15435776058) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 137998105100300) (lf 3187075) (lf 3187075))) (node (node (lf 29138736029715) (lf 109960223506504) (lf 81370840350740) (lf 29138736029715)) (node (lf 11216124835161333661712) (lf 963856089278496796) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 66526426767385) (lf 8855464081656258527296) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260715) (lf 137999715713060) (lf 3260715) (lf 3260715))) (node (node (lf 85772310036618) (lf 1080989264223535204) (lf 7674701306558673305632) (lf 85772310036618)) (node (lf 864795044384964764) (lf 1116987273641558060) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1876069) (lf 15435776076) (lf 1876069) (lf 1876069)) (node (lf 3342697) (lf 138004682096744) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9463472261) (lf 1080949679992307723) (lf 855758701897170952) (lf 9463472261)) (node (lf 1351717) (lf 9150485864056349065240) (lf 114356189265990) (lf 1351717)) (node (lf 48933166948361) (lf 1116991671688183860) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056439) (lf 9150666047623862812768) (lf 2056439) (lf 2056439))) (node (node (lf 1187975) (lf 123154631229498) (lf 7010528436916257636364) (lf 1187975)) (node (lf 130304007577771) (lf 8855247889082935050268) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085524113) (lf 131956831289402) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211529) (lf 1130517865612050452) (lf 3211529) (lf 3211529))) (node (node (lf 12147990677) (lf 136348502523980) (lf 738672808166719510) (lf 12147990677)) (node (lf 1466419) (lf 8855464061865049227292) (lf 1466419) (lf 1466419)) (node (lf 630813) (lf 109958276939848) (lf 630813) (lf 630813)) (node (lf 3408183) (lf 1130500274902138922) (lf 3408183) (lf 3408183))) (node (node (lf 103914654638235) (lf 9329164394) (lf 7010555471708161441828) (lf 103914654638235)) (node (lf 1564846) (lf 8412724198492798189612) (lf 1564846) (lf 1564846)) (node (lf 1108016365720846502) (lf 15435907148) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375481) (lf 5903624711100845686792) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1237127) (lf 963864887586111532) (lf 936823495189987336) (lf 1237127)) (node (lf 15369347237) (lf 8855401009271242670104) (lf 15369347237) (lf 15369347237)) (node (lf 58829979623499) (lf 105558217064506) (lf 58829979623499) (lf 58829979623499)) (node (lf 1040503) (lf 131956831404144) (lf 1040503) (lf 1040503))) (node (node (lf 5435957257) (lf 105562176585792) (lf 909804096448970764) (lf 5435957257)) (node (lf 3288719403) (lf 864776895462899740) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 9150485886046581620800) (lf 1728659) (lf 1728659)) (node (lf 3178773) (lf 1130534358420930582) (lf 3178773) (lf 3178773))) (node (node (lf 13745439023113) (lf 1117010364392734806) (lf 82469278236694) (lf 13745439023113)) (node (lf 12685058213) (lf 8855247897879028072492) (lf 12685058213) (lf 12685058213)) (node (lf 15034212566) (lf 1080973869248626760) (lf 15034212566) (lf 15034212566)) (node (lf 3162439) (lf 138000521297968) (lf 3162439) (lf 3162439))) (node (node (lf 4228112411) (lf 702645111867277336) (lf 91266445000742) (lf 4228112411)) (node (lf 9445602264933595480224) (lf 9150666019036560490540) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16175177957) (lf 117656200626262) (lf 16175177957) (lf 16175177957)) (node (lf 117656804573195) (lf 8191029983444245594120) (lf 117656804573195) (lf 117656804573195))))) (node (node (node (node (lf 548899) (lf 126454038847512) (lf 738665110377365512) (lf 548899)) (node (lf 88521223381137) (lf 864774695634288664) (lf 909823887658270768) (lf 88521223381137)) (node (lf 15369543875) (lf 900818886621462580) (lf 15369543875) (lf 15369543875)) (node (lf 1080995317645164718) (lf 123152416637018) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1400971) (lf 98961147199499) (lf 8191020978444014092300) (lf 1400971)) (node (lf 1450149) (lf 1026904286380720152) (lf 1450149) (lf 1450149)) (node (lf 5436465223) (lf 123151745384506) (lf 5436465223) (lf 5436465223)) (node (lf 140754267504828) (lf 1130525561388253192) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 10134659219) (lf 109960223096904) (lf 6272631656766815633428) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 85767947386908) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135254360342678) (lf 105560230543424) (lf 135254360342678) (lf 135254360342678)) (node (lf 3293473) (lf 1130511269347491872) (lf 3293473) (lf 3293473))) (node (node (lf 10268876937) (lf 123154631311456) (lf 792718203792261146) (lf 10268876937)) (node (lf 136352328220824) (lf 7896107278036934131756) (lf 136352328220824) (lf 136352328220824)) (node (lf 1153045214564843680) (lf 9150666034429723279432) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178845) (lf 138002265997386) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1597603) (lf 864776899690758172) (lf 765686708141637640) (lf 1597603)) (node (lf 3422855203) (lf 1035933477612552216) (lf 1071961172301512766) (lf 3422855203)) (node (lf 57729259987013) (lf 1116991671688069172) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153054011731837136) (lf 131949851967578) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 774704907479523466) (lf 1116991672963498036) (lf 693631314334793740) (lf 774704907479523466)) (node (lf 94569476931722) (lf 8855211860285916020764) (lf 94569476931722) (lf 94569476931722)) (node (lf 1712209) (lf 8456454202) (lf 1712209) (lf 1712209)) (node (lf 3260675) (lf 1130525561656688652) (lf 3260675) (lf 3260675))) (node (node (lf 10182728842672787832836) (lf 9328869452) (lf 7010456384819777716246) (lf 10182728842672787832836)) (node (lf 16174686383) (lf 126454306914332) (lf 16174686383) (lf 16174686383)) (node (lf 12691900403601495359512) (lf 1080990367291932736) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3178801) (lf 137999715991588) (lf 3178801) (lf 3178801))) (node (node (lf 1286173) (lf 15436177514) (lf 87966836375584) (lf 1286173)) (node (lf 4362592303) (lf 8412679162496524402732) (lf 4362592303) (lf 4362592303)) (node (lf 1603338648727339044) (lf 8456454220) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3162479) (lf 5903588682303826657288) (lf 3162479) (lf 3162479)))) (node (node (node (lf 10000375941) (lf 1116978477548142603) (lf 882780298453483528) (lf 10000375941)) (node (lf 55528894341157) (lf 1008889885857775640) (lf 122052770775110) (lf 55528894341157)) (node (lf 57729796874249) (lf 8855446060660679245876) (lf 57729796874249) (lf 57729796874249)) (node (lf 2056419) (lf 1080990369707851876) (lf 2056419) (lf 2056419))) (node (node (lf 1695883) (lf 7114014727) (lf 765688909446594572) (lf 1695883)) (node (lf 97318390243469) (lf 900805692213379100) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322158224) (lf 136347495776314) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3326217) (lf 1130491477466808342) (lf 3326217) (lf 3326217))) (node (node (lf 1677910035) (lf 8456339467) (lf 747680008495218710) (lf 1677910035)) (node (lf 483379) (lf 1080990364876013596) (lf 483379) (lf 483379)) (node (lf 69825498701915) (lf 963880277460566088) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391803) (lf 1130514568553513002) (lf 3391803) (lf 3391803))) (node (node (lf 103914654638229) (lf 136348502573176) (lf 855774093852000292) (lf 103914654638229)) (node (lf 175926223028256) (lf 1008900882987483180) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108016365720846502) (lf 131948912394316) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473785) (lf 666607517547266056) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79791760533807327459983364) (lf 1026915282369413164) (lf 1071931485487562760) (lf 79791760533807327459983364)) (node (lf 99517413499013) (lf 1026904284635807768) (lf 99517413499013) (lf 99517413499013)) (node (lf 99739700883462732043010058) (lf 1026926274868150330) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781975) (lf 136347898544234) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940489) (lf 105562445135936) (lf 6272568606372032331796) (lf 9731940489)) (node (lf 3154468903) (lf 8412580074508629049372) (lf 3154468903) (lf 3154468903)) (node (lf 1720516) (lf 1008911876090331200) (lf 1720516) (lf 1720516)) (node (lf 3162391) (lf 1130496975293464602) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346057) (lf 123151745499143) (lf 8191291199919214952470) (lf 48929945346057)) (node (lf 4228276263) (lf 94564040261676) (lf 4228276263) (lf 4228276263)) (node (lf 1843297) (lf 1035951073020084296) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 1130514569895690302) (lf 3293511) (lf 3293511))) (node (node (lf 6375858207) (lf 6641602569237720039448) (lf 792726997603581994) (lf 6375858207)) (node (lf 5033746499) (lf 98962086772788) (lf 5033746499) (lf 5033746499)) (node (lf 1957999) (lf 8855446079352376918102) (lf 1957999) (lf 1957999)) (node (lf 702645114081869848) (lf 6125012661583527231496) (lf 702645114081869848) (lf 702645114081869848))))) (node (node (node (node (lf 1204357) (lf 1116976278524854279) (lf 738665112659066888) (lf 1204357)) (node (lf 123705863938193) (lf 83568923983896) (lf 882809986475393086) (lf 123705863938193)) (node (lf 15369543813) (lf 8412616116499787612212) (lf 15369543813) (lf 15369543813)) (node (lf 62129856913457) (lf 126459138834522) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 42333143965709) (lf 98965375369268) (lf 6051207673089068548108) (lf 42333143965709)) (node (lf 96768164659336) (lf 126454038773784) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989323) (lf 131948912148538) (lf 6375989323) (lf 6375989323)) (node (lf 1720444884563509310) (lf 1130485979237498892) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10403111059) (lf 963880277192015883) (lf 7010528441314304147476) (lf 10403111059)) (node (lf 35737416605713) (lf 85769021128732) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769431) (lf 8412724209487914467392) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211559) (lf 137999447425056) (lf 3211559) (lf 3211559))) (node (node (lf 50029859676187) (lf 1117015862219309152) (lf 84669375234074) (lf 50029859676187)) (node (lf 1414164371814629402) (lf 1035937877001306156) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6778806339) (lf 1008923970718318668) (lf 6778806339) (lf 6778806339)) (node (lf 3318163) (lf 138002668650576) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 963856091224653852) (lf 7010555456314998652936) (lf 1409359877)) (node (lf 12013838499) (lf 864774699795087384) (lf 107758045675588) (lf 12013838499)) (node (lf 44535120453641) (lf 8412679166894570913844) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153054011731607728) (lf 9150612004428334268512) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 385041) (lf 105557411708939) (lf 720652912099065868) (lf 385041)) (node (lf 26941055131661) (lf 7084360458003596869660) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750363153) (lf 1080987063388209210) (lf 53331750363153) (lf 53331750363153)) (node (lf 3326211) (lf 1130491477332590612) (lf 3326211) (lf 3326211))) (node (node (lf 12147925139) (lf 125351037075467) (lf 7010483406417541988374) (lf 12147925139)) (node (lf 16174686381) (lf 85770363420700) (lf 16174686381) (lf 16174686381)) (node (lf 6376087579) (lf 105561572851776) (lf 6376087579) (lf 6376087579)) (node (lf 3309873) (lf 1130507971215212582) (lf 3309873) (lf 3309873))) (node (node (lf 15944730714125) (lf 136354877988984) (lf 87967910264864) (lf 15944730714125)) (node (lf 4228341791) (lf 963864886713696300) (lf 4228341791) (lf 4228341791)) (node (lf 129757741859012) (lf 1080987063388209228) (lf 129757741859012) (lf 129757741859012)) (node (lf 3375473) (lf 7010393326728413020168) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221666949) (lf 94561892663303) (lf 909801896486158344) (lf 13221666949)) (node (lf 11611185315) (lf 1080947480969445400) (lf 122052770775128) (lf 11611185315)) (node (lf 114362699776136) (lf 1026919679543509044) (lf 114362699776136) (lf 114362699776136)) (node (lf 1859763) (lf 1117018059967381604) (lf 1859763) (lf 1859763))) (node (node (lf 927837190414745734) (lf 131948912001035) (lf 792710507210866700) (lf 927837190414745734)) (node (lf 130303739076749) (lf 1008892084880883740) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898621072) (lf 900825483691229248) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3260685) (lf 1130500273559961622) (lf 3260685) (lf 3260685))) (node (node (lf 84023517438318590189256710) (lf 1008923970718318603) (lf 765694407004733462) (lf 84023517438318590189256710)) (node (lf 12148170899) (lf 85770363551772) (lf 12148170899) (lf 12148170899)) (node (lf 69825364451407) (lf 963880278534307912) (lf 69825364451407) (lf 69825364451407)) (node (lf 3350935) (lf 138000118644778) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413228684) (lf 702645108646051864) (lf 90166933372964) (lf 846764701413228684)) (node (lf 12953575601) (lf 1026915281496997932) (lf 12953575601) (lf 12953575601)) (node (lf 66528037642313) (lf 131949851967564) (lf 66528037642313) (lf 66528037642313)) (node (lf 3219847) (lf 5903633718300100444168) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110511187370117) (lf 1080958477897957420) (lf 5682263784414951669772) (lf 110511187370117)) (node (lf 1368103) (lf 1116976278525394968) (lf 1368103) (lf 1368103)) (node (lf 113263322349706) (lf 1116998268757737530) (lf 113263322349706) (lf 113263322349706)) (node (lf 1693419988264484952) (lf 1130485978969063432) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10805715081) (lf 126456722620423) (lf 675621313871790100) (lf 10805715081)) (node (lf 7449468967) (lf 864776898818342940) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 1080969471202000960) (lf 1761367) (lf 1761367)) (node (lf 3293463) (lf 137999044624410) (lf 3293463) (lf 3293463))) (node (node (lf 48930482233353) (lf 125353654517850) (lf 6051252716781923729434) (lf 48930482233353)) (node (lf 1396180759832051750) (lf 1080958476085575724) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 53332690018385) (lf 1008916276150272072) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293515) (lf 138001460822078) (lf 3293515) (lf 3293515))) (node (node (lf 35736342732825) (lf 774702704831594520) (lf 855777392386883626) (lf 35736342732825)) (node (lf 14161584323) (lf 98963160514612) (lf 14161584323) (lf 14161584323)) (node (lf 69826572574799) (lf 1026938369899003990) (lf 69826572574799) (lf 69826572574799)) (node (lf 864774700399067160) (lf 7674539163777948139528) (lf 864774700399067160) (lf 864774700399067160)))))) (node (node (node (node (node (lf 286725) (lf 83572212465688) (lf 720650711867850760) (lf 286725)) (node (lf 35736342700049) (lf 7084360455804573614104) (lf 93464394514474) (lf 35736342700049)) (node (lf 1613893) (lf 864790089602433076) (lf 1613893) (lf 1613893)) (node (lf 13503584177088541343790) (lf 126458199523414) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1138699) (lf 98965375107124) (lf 6493920523659648335884) (lf 1138699)) (node (lf 1035923583015338118) (lf 8855446045267516456984) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436448843) (lf 1026930672914726970) (lf 5436448843) (lf 5436448843)) (node (lf 17181909238) (lf 1130496974085505032) (lf 17181909238) (lf 17181909238))) (node (node (lf 14027202705) (lf 1080969473014235200) (lf 7010456383720266088468) (lf 14027202705)) (node (lf 16040468655) (lf 8412616103305648078876) (lf 16040468655) (lf 16040468655)) (node (lf 47834326425623) (lf 1035945574924992576) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195163) (lf 137999044902938) (lf 3195163) (lf 3195163))) (node (node (lf 84122774184073) (lf 131950724382810) (lf 720660608680460314) (lf 84122774184073)) (node (lf 1482905) (lf 7896071249239915102252) (lf 1482905) (lf 1482905)) (node (lf 141302345490641) (lf 1026930674659786824) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342673) (lf 138002265882694) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335431) (lf 83572212875288) (lf 747672309632122888) (lf 1335431)) (node (lf 1008894837687255184) (lf 1116976278525132824) (lf 909831584239665214) (lf 1008894837687255184)) (node (lf 12027628456416746422278) (lf 963869282075770932) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1657386792661942320) (lf 15435907162) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 81000834017446539126980612) (lf 1026919677798285323) (lf 5903651734897633214476) (lf 81000834017446539126980612)) (node (lf 58827831861283) (lf 774704901707366428) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027448523) (lf 117656200593466) (lf 14027448523) (lf 14027448523)) (node (lf 17248952513) (lf 1130496974353940492) (lf 17248952513) (lf 17248952513))) (node (node (lf 7748434236364146507923) (lf 1008916276754251848) (lf 855765300040679444) (lf 7748434236364146507923)) (node (lf 11216124826914795126800) (lf 8265105201110486532124) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769417) (lf 1008911878103760960) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162411) (lf 1130496975964553252) (lf 3162411) (lf 3162411))) (node (node (lf 85232590831888008332066826) (lf 125351439925259) (lf 765699903489130528) (lf 85232590831888008332066826)) (node (lf 12685058221) (lf 1026915279751970860) (lf 12685058221) (lf 12685058221)) (node (lf 15504007363) (lf 117656200593484) (lf 15504007363) (lf 15504007363)) (node (lf 3539301) (lf 138004682096728) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483200005) (lf 85771235967004) (lf 7231979435594699227144) (lf 2483200005)) (node (lf 12013887651) (lf 8412616101106624823320) (lf 111056580591686) (lf 12013887651)) (node (lf 57729796874309) (lf 126455917527092) (lf 57729796874309) (lf 57729796874309)) (node (lf 811059) (lf 1080987063388291168) (lf 811059) (lf 811059))) (node (node (lf 647215) (lf 117657073008698) (lf 6272640659568023879692) (lf 647215)) (node (lf 97318390292645) (lf 8264952078723155656732) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595529) (lf 1080989262411497530) (lf 132505178595529) (lf 132505178595529)) (node (lf 3547567) (lf 1130507970007253012) (lf 3547567) (lf 3547567))) (node (node (lf 12147957909) (lf 9329000524) (lf 6272631657866327261206) (lf 12147957909)) (node (lf 16174686353) (lf 9150593952646429409308) (lf 16174686353) (lf 16174686353)) (node (lf 745501) (lf 1008916274136842312) (lf 745501) (lf 745501)) (node (lf 3473717) (lf 1130525563401519142) (lf 3473717) (lf 3473717))) (node (node (lf 2214830093) (lf 131950724382826) (lf 7453250307880231714852) (lf 2214830093)) (node (lf 1573055) (lf 1080958476085837868) (lf 1573055) (lf 1573055)) (node (lf 131407143526567) (lf 1080989262411497548) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424627) (lf 630578721601978376) (lf 3424627) (lf 3424627)))) (node (node (node (lf 319495) (lf 94567060308012) (lf 909801897425715208) (lf 319495)) (node (lf 125906229436579) (lf 8412679151501408124952) (lf 125906229436579) (lf 125906229436579)) (node (lf 50033081294923) (lf 1080962875072053300) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121147479) (lf 136354877866090) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957261) (lf 9329164346) (lf 76971720097804) (lf 5435957261)) (node (lf 8707709974640019669132) (lf 1116978477548388380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12470404365078690807826) (lf 1035937878343483456) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3260687) (lf 137998776336406) (lf 3260687) (lf 3260687))) (node (node (lf 117657878806662) (lf 126458199195659) (lf 855766398478565398) (lf 117657878806662)) (node (lf 1387137825643986964) (lf 810742496027377708) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 105785658223678075989245982) (lf 1026930672914874440) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3547567) (lf 1130517867491098672) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 8264843990133075312664) (lf 8191210143922015158310) (lf 4228128799)) (node (lf 12953559201) (lf 1080958476085968940) (lf 12953559201) (lf 12953559201)) (node (lf 1630363545429098538) (lf 117654858448982) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3441023) (lf 675614715594063880) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548875) (lf 1008889888475185176) (lf 6272631650169745866760) (lf 548875)) (node (lf 87046201075363972919820304) (lf 810731501850624024) (lf 855780693203468336) (lf 87046201075363972919820304)) (node (lf 11953832472922519257092) (lf 8412580087702768582708) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131957436235950) (lf 1117010363788755030) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 614411) (lf 900818890580885556) (lf 7453151215494289850380) (lf 614411)) (node (lf 1450151) (lf 1026904285038542872) (lf 1450151) (lf 1450151)) (node (lf 5167947789) (lf 1117002666804314170) (lf 5167947789) (lf 5167947789)) (node (lf 2105581) (lf 1130514566271811592) (lf 2105581) (lf 2105581))) (node (node (lf 1812111379) (lf 105562176995392) (lf 6272613642368306118676) (lf 1812111379)) (node (lf 12819226791) (lf 9150485866255372320796) (lf 12819226791) (lf 12819226791)) (node (lf 135254830145746) (lf 1008911876090445888) (lf 135254830145746) (lf 135254830145746)) (node (lf 3211553) (lf 1130496975696117792) (lf 3211553) (lf 3211553))) (node (node (lf 10268893321) (lf 9329164378) (lf 6272640667264605274138) (lf 10268893321)) (node (lf 2040001) (lf 9150449846254446313516) (lf 2040001) (lf 2040001)) (node (lf 140752589668560) (lf 1080973869248757832) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227993) (lf 16845176902) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597579) (lf 85771235573788) (lf 747672311913824264) (lf 1597579)) (node (lf 1335331) (lf 7896071238244798824472) (lf 936853183077679166) (lf 1335331)) (node (lf 1646665) (lf 126455917412404) (lf 1646665) (lf 1646665)) (node (lf 132507191877809) (lf 131948912394330) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6346382602072256233604) (lf 98965375500340) (lf 6493947545257412608012) (lf 6346382602072256233604)) (node (lf 783720904639398026) (lf 7895981168451274506268) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 7114276922) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 1130514566540247052) (lf 3195139) (lf 3195139))) (node (node (lf 29139004465171) (lf 117656804573260) (lf 999880487445659668) (lf 29139004465171)) (node (lf 11879702701) (lf 8855401011470265925660) (lf 11879702701) (lf 11879702701)) (node (lf 12691900407449987498056) (lf 9150611986836148224064) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3309867) (lf 1130514568150859812) (lf 3309867) (lf 3309867))) (node (node (lf 10470252682) (lf 1117018061242564708) (lf 855771896036704288) (lf 10470252682)) (node (lf 1564735) (lf 94566456328236) (lf 1564735) (lf 1564735)) (node (lf 57731139264549) (lf 7114276940) (lf 57731139264549) (lf 57731139264549)) (node (lf 3391851) (lf 5460866824533992112136) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000343173) (lf 1080949681804935196) (lf 8191210127429340741640) (lf 10000343173)) (node (lf 29140078338083) (lf 900803496814116888) (lf 122052099637318) (lf 29140078338083)) (node (lf 57729259970569) (lf 98964502954036) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023651) (lf 1080987064327864416) (lf 2023651) (lf 2023651))) (node (node (lf 1433745) (lf 125351036928011) (lf 765688907164893196) (lf 1433745)) (node (lf 103915460059301) (lf 9150395794262824747036) (lf 103915460059301) (lf 103915460059301)) (node (lf 132505178546321) (lf 136354877866042) (lf 132505178546321) (lf 132505178546321)) (node (lf 3227913) (lf 1130525562193559572) (lf 3227913) (lf 3227913))) (node (node (lf 12147925125) (lf 136347495530507) (lf 747680006213517334) (lf 12147925125)) (node (lf 434227) (lf 9150611967044938924060) (lf 434227) (lf 434227)) (node (lf 1567305452923486236) (lf 1080973869248512072) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3424567) (lf 1130507971483648042) (lf 3424567) (lf 3424567))) (node (node (lf 86322065875085) (lf 1117024658312331376) (lf 7453277329477995986980) (lf 86322065875085)) (node (lf 1581121) (lf 1035951071141036076) (lf 1581121) (lf 1581121)) (node (lf 130857387704486) (lf 131956831289420) (lf 130857387704486) (lf 130857387704486)) (node (lf 3408249) (lf 7010429355525432049672) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1368199) (lf 94564040146951) (lf 936823496263729160) (lf 1368199)) (node (lf 12148056197) (lf 9150548914451132366872) (lf 12148056197) (lf 12148056197)) (node (lf 58829174300739) (lf 963875879145439290) (lf 58829174300739) (lf 58829174300739)) (node (lf 974935) (lf 136354877915256) (lf 974935) (lf 974935))) (node (node (lf 3288604689) (lf 105562445021248) (lf 76972793987084) (lf 3288604689)) (node (lf 3288719399) (lf 7896071240443822080028) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 900825487046672448) (lf 14430134467) (lf 14430134467)) (node (lf 3195157) (lf 1130491477735243802) (lf 3195157) (lf 3195157))) (node (node (lf 48929945346069) (lf 117656804900950) (lf 999881586957139990) (lf 48929945346069)) (node (lf 12685058197) (lf 864785690750566444) (lf 12685058197) (lf 12685058197)) (node (lf 15034212558) (lf 1117002666804461640) (lf 15034212558) (lf 15034212558)) (node (lf 3211591) (lf 1130534360165761072) (lf 3211591) (lf 3211591))) (node (node (lf 6375596059) (lf 8855139800492854706200) (lf 999890383050309670) (lf 6375596059)) (node (lf 1597507) (lf 1116987274044571692) (lf 1597507) (lf 1597507)) (node (lf 16175177901) (lf 8412724221582542372950) (lf 16175177901) (lf 16175177901)) (node (lf 123154362793995) (lf 675614717875765256) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83572212711448) (lf 7453223270889304653832) (lf 77978150488493595035746308)) (node (lf 106113677893785) (lf 900803493190123544) (lf 96764003287088) (lf 106113677893785)) (node (lf 15369576645) (lf 7896107282434980642868) (lf 15369576645) (lf 15369576645)) (node (lf 131407076245678) (lf 1080987063388209242) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1663115) (lf 98965375254580) (lf 666609717644263436) (lf 1663115)) (node (lf 11879620745) (lf 126454038609944) (lf 11879620745) (lf 11879620745)) (node (lf 6376005711) (lf 125351037075514) (lf 6376005711) (lf 6376005711)) (node (lf 69826438225983) (lf 137997836943368) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403094675) (lf 109960491532360) (lf 6272640663966070390804) (lf 10403094675)) (node (lf 1450033) (lf 1008892084881031196) (lf 1450033) (lf 1450033)) (node (lf 135254830145686) (lf 1080969471202115648) (lf 135254830145686) (lf 135254830145686)) (node (lf 3195173) (lf 137999447277600) (lf 3195173) (lf 3195173))) (node (node (lf 10805780617) (lf 1117015860944044039) (lf 855768597501820954) (lf 10805780617)) (node (lf 34638576115755) (lf 900814489514475564) (lf 34638576115755) (lf 34638576115755)) (node (lf 140752589553824) (lf 1080973870188331080) (lf 140752589553824) (lf 140752589553824)) (node (lf 3211615) (lf 1130525565817438282) (lf 3211615) (lf 3211615)))) (node (node (node (lf 7158066364012550996100) (lf 900805696441352220) (lf 765686709349597192) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 864774698452910104) (lf 999903577860980798) (lf 2886000675)) (node (lf 40136939708425) (lf 98964502839348) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153054011731837104) (lf 136347898544218) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 774704907278172292) (lf 98965107228724) (lf 6272613637970259607564) (lf 774704907278172292)) (node (lf 95668988559498) (lf 9150359765465805717532) (lf 95668988559498) (lf 95668988559498)) (node (lf 62127843418185) (lf 1026943867054456890) (lf 62127843418185) (lf 62127843418185)) (node (lf 3285391) (lf 137998105378828) (lf 3285391) (lf 3285391))) (node (node (lf 10268876947) (lf 123151745384455) (lf 693636811892932630) (lf 10268876947)) (node (lf 132504104607919) (lf 85769021243420) (lf 132504104607919) (lf 132504104607919)) (node (lf 12691900407449987383320) (lf 1117019164310962240) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3211569) (lf 1130534359360454692) (lf 3211569) (lf 3211569))) (node (node (lf 18143888236565) (lf 131956831477872) (lf 87967910117408) (lf 18143888236565)) (node (lf 4362592287) (lf 1035945573582815276) (lf 4362592287) (lf 4362592287)) (node (lf 1603336999258325028) (lf 1026943867054456908) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244399) (lf 6051162634893771505672) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074117765) (lf 1116978478823964700) (lf 882780299661443080) (lf 11074117765)) (node (lf 55528894275589) (lf 1026904284635693080) (lf 111057654448202) (lf 55528894275589)) (node (lf 57730333745161) (lf 1008905281033994292) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056403) (lf 1117019166726881380) (lf 2056403) (lf 2056403))) (node (node (lf 1433735) (lf 9060565050) (lf 7010555458514021908492) (lf 1433735)) (node (lf 130304007577765) (lf 85767007715356) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080978823360086160) (lf 8456585274) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3178765) (lf 1130493676490096662) (lf 3178765) (lf 3178765))) (node (node (lf 2080579607) (lf 117656804606038) (lf 6494019608349008805910) (lf 2080579607)) (node (lf 417827) (lf 1117019161895043100) (lf 417827) (lf 417827)) (node (lf 69825498701911) (lf 8265105225299742343240) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440955) (lf 1130517867088445482) (lf 3440955) (lf 3440955))) (node (node (lf 103914654638221) (lf 136348771008632) (lf 7453340379872779288612) (lf 103914654638221)) (node (lf 1441187619047604256) (lf 1035953270164324396) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66528037642341) (lf 136347495776332) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506553) (lf 8191020976244990836744) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9740205138888510980100) (lf 126455381024812) (lf 999873891047030792) (lf 9740205138888510980100)) (node (lf 125906229502117) (lf 126454038478872) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291179273090748661770) (lf 126456722620474) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136356019618006) (lf 1117024657439916144) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 10805715085) (lf 1008911878707740736) (lf 7010438369321756573716) (lf 10805715085)) (node (lf 4228243499) (lf 1035933477880987676) (lf 4228243499) (lf 4228243499)) (node (lf 1720468) (lf 1026926274868248640) (lf 1720468) (lf 1720468)) (node (lf 3211543) (lf 1130500273828397082) (lf 3211543) (lf 3211543))) (node (node (lf 18143619751945) (lf 123151745499147) (lf 999881586957287446) (lf 18143619751945)) (node (lf 3422871575) (lf 1008900880973905964) (lf 3422871575) (lf 3422871575)) (node (lf 6510338137) (lf 1008916274808094792) (lf 6510338137) (lf 6510338137)) (node (lf 3342663) (lf 1130517868430622782) (lf 3342663) (lf 3342663))) (node (node (lf 1318945) (lf 7379472332187444281368) (lf 7453277332776530870314) (lf 1318945)) (node (lf 5570650179) (lf 1008905279020417076) (lf 5570650179) (lf 5570650179)) (node (lf 69826572574827) (lf 9150593984532266614870) (lf 69826572574827) (lf 69826572574827)) (node (lf 774702708119928856) (lf 6493947543058389352456) (lf 774702708119928856) (lf 774702708119928856))))) (node (node (node (node (lf 1335429) (lf 1116976279532273688) (lf 8781388844198808289288) (lf 1335429)) (node (lf 123708011454621) (lf 1008889885857628184) (lf 104459510792254) (lf 123708011454621)) (node (lf 1026930679425286276) (lf 1035937877538177076) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856716849) (lf 125351439925338) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 42333143932933) (lf 1008905279020367879) (lf 6272568601973985820684) (lf 42333143932933)) (node (lf 1400875) (lf 1116976278525526040) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 136347495530554) (lf 7449731147) (lf 7449731147)) (node (lf 17249018097) (lf 1130488178260787212) (lf 17249018097) (lf 17249018097))) (node (node (lf 12013723795) (lf 963880280748900424) (lf 765693306419363860) (lf 12013723795)) (node (lf 62126769446957) (lf 1080949679992700956) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287348761) (lf 1035951072483213376) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227943) (lf 1130525562998865952) (lf 3227943) (lf 3227943))) (node (node (lf 50031738724379) (lf 123154363039840) (lf 909811793030365210) (lf 50031738724379)) (node (lf 1414162721943142426) (lf 900814491930394668) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181459523) (lf 1026938369496236108) (lf 7181459523) (lf 7181459523)) (node (lf 3342687) (lf 1130525566220091472) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483101701) (lf 963856091493089308) (lf 792708305905909768) (lf 2483101701)) (node (lf 15235063971) (lf 900803493458673688) (lf 107759119417412) (lf 15235063971)) (node (lf 57730333745223) (lf 1035945574119686196) (lf 57730333745223) (lf 57730333745223)) (node (lf 1153054011597390000) (lf 1026943868799320160) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 647185) (lf 105562444922938) (lf 7010501415318493364236) (lf 647185)) (node (lf 24741897609229) (lf 7379508363183486566428) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 1117015860944044090) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3350935) (lf 1130493676355878932) (lf 3350935) (lf 3350935))) (node (node (lf 86321931657349) (lf 125353654517836) (lf 720658408449245206) (lf 86321931657349)) (node (lf 132504104607917) (lf 8412724189696705167388) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107521051) (lf 1080969472141819968) (lf 6107521051) (lf 6107521051)) (node (lf 3326257) (lf 137999849930790) (lf 3326257) (lf 3326257))) (node (node (lf 1946378261) (lf 136354878021752) (lf 6272640672762163413028) (lf 1946378261)) (node (lf 8523341883) (lf 1008900880974168108) (lf 8523341883) (lf 8523341883)) (node (lf 129757741858980) (lf 1117015860944044108) (lf 129757741858980) (lf 129757741858980)) (node (lf 3457393) (lf 630578719320277000) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221798021) (lf 94561892663307) (lf 936823494653034504) (lf 13221798021)) (node (lf 12148056227) (lf 1116976278525280280) (lf 130849266532440) (lf 12148056227)) (node (lf 13490487432) (lf 1080990366486626356) (lf 13490487432) (lf 13490487432)) (node (lf 1728691) (lf 125352782151780) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 131950724382778) (lf 7453340366678639755276) (lf 1187857)) (node (lf 6936768500368374268044) (lf 1026906483658801180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 7896107289032050409536) (lf 1728595) (lf 1728595)) (node (lf 3326221) (lf 1130507970141470742) (lf 3326221) (lf 3326221))) (node (node (lf 118207768879251) (lf 1008923973604081750) (lf 792716002487304214) (lf 118207768879251)) (node (lf 98968060313746) (lf 9150666010240467468316) (lf 98968060313746) (lf 98968060313746)) (node (lf 69825364418639) (lf 8855401035659521736776) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375425) (lf 1130534359763107882) (lf 3375425) (lf 3375425))) (node (node (lf 846763051944411276) (lf 7379400274593406222360) (lf 90166933520420) (lf 846763051944411276)) (node (lf 12953575585) (lf 126455380787244) (lf 12953575585) (lf 12953575585)) (node (lf 1621357445551784008) (lf 136347898544204) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3416479) (lf 6051207670890045292552) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13490004101) (lf 1116987274916986924) (lf 5903624713299868942348) (lf 13490004101)) (node (lf 1324083581831888902) (lf 83571340165144) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 13826089098) (lf 105561572507706) (lf 13826089098) (lf 13826089098)) (node (lf 206716307161192) (lf 1130488177992351752) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 11879456905) (lf 126456723202112) (lf 5903651739295679725588) (lf 11879456905)) (node (lf 7449600047) (lf 900805692481929244) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 1116998268757835840) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326231) (lf 1130514567479771162) (lf 3326231) (lf 3326231))) (node (node (lf 10330573015638421454868) (lf 15436144730) (lf 6272613645666841002010) (lf 10330573015638421454868)) (node (lf 1396180759832051734) (lf 1116987273641410604) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 53332690018337) (lf 1035953272043372616) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342667) (lf 1130534361105285182) (lf 3342667) (lf 3342667))) (node (node (lf 53328528777241) (lf 8412490000317058220056) (lf 7453340383171314171946) (lf 53328528777241)) (node (lf 15235326147) (lf 1080962874132086836) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574767) (lf 8855464093750886432854) (lf 69826572574767) (lf 69826572574767)) (node (lf 864774700667502616) (lf 693629115311538184) (lf 864774700667502616) (lf 864774700667502616)))))) (node (node (node (node (node (lf 548869) (lf 963853892201398296) (lf 720650713075810312) (lf 548869)) (node (lf 53330676293657) (lf 7379508360984463310872) (lf 93465468403754) (lf 53330676293657)) (node (lf 55530236715075) (lf 7896071253637961613364) (lf 55530236715075) (lf 55530236715075)) (node (lf 132507192058063) (lf 1080981565830152278) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 106507) (lf 864790088797028363) (lf 7010429357724455305228) (lf 106507)) (node (lf 11879637157) (lf 9150593950447406153752) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921869) (lf 126457259556922) (lf 44535388921869) (lf 44535388921869)) (node (lf 2105595) (lf 1130500272620437512) (lf 2105595) (lf 2105595))) (node (node (lf 7674638256168252833928) (lf 1116998269764829248) (lf 693635711173345300) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 1035937875927564316) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 963875880487796800) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244315) (lf 1130534358689366042) (lf 3244315) (lf 3244315))) (node (node (lf 10268893333) (lf 136347495645195) (lf 720660609754202138) (lf 10268893333)) (node (lf 2039989) (lf 864785692495446060) (lf 2039989) (lf 2039989)) (node (lf 123710025113761) (lf 126457259835464) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277139) (lf 138002668585030) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1597575) (lf 774704907143184412) (lf 7453232278088559411208) (lf 1597575)) (node (lf 1008911880453062808) (lf 83571339903000) (lf 909831585313407038) (lf 1008911880453062808)) (node (lf 12027664485213765386246) (lf 98962086920244) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1657386792259289136) (lf 131956831289434) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 81000834017453136398098442) (lf 1026919680415924276) (lf 6051225687487578062860) (lf 81000834017453136398098442)) (node (lf 90067113590792198824411146) (lf 7084324429206577840156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 123151745499194) (lf 14966989007) (lf 14966989007)) (node (lf 17248821441) (lf 1130500272888872972) (lf 17248821441) (lf 17248821441))) (node (node (lf 1220629) (lf 126457260073032) (lf 909808493555925012) (lf 1220629)) (node (lf 91882494649641645491191824) (lf 8412679153700431380508) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287234073) (lf 1035953271506501696) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195179) (lf 1130500274499485732) (lf 3195179) (lf 3195179))) (node (node (lf 85232590957989897477251082) (lf 1080989262411497479) (lf 792721501253402656) (lf 85232590957989897477251082)) (node (lf 12685058205) (lf 126455380541484) (lf 12685058205) (lf 12685058205)) (node (lf 15504007331) (lf 123151745499212) (lf 15504007331) (lf 15504007331)) (node (lf 3178857) (lf 138003608305758) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630683653) (lf 1080949679992307719) (lf 855758700689211400) (lf 4630683653)) (node (lf 15235113123) (lf 1035937875659128856) (lf 111057654333510) (lf 15235113123)) (node (lf 44535120437257) (lf 98963160776756) (lf 44535120437257) (lf 44535120437257)) (node (lf 679987) (lf 1117015860944126048) (lf 679987) (lf 679987))) (node (node (lf 81605370723245044590002182) (lf 9060433978) (lf 747674509863337996) (lf 81605370723245044590002182)) (node (lf 103915728511147) (lf 8412526031313100505116) (lf 103915728511147) (lf 103915728511147)) (node (lf 132506252353743) (lf 125352782102586) (lf 132506252353743) (lf 132506252353743)) (node (lf 3383707) (lf 137998641971220) (lf 3383707) (lf 3383707))) (node (node (lf 99516339626117) (lf 131950455947340) (lf 6493992586751244533782) (lf 99516339626117)) (node (lf 132504104607889) (lf 1008892086894460956) (lf 132504104607889) (lf 132504104607889)) (node (lf 794701) (lf 1026930672914759752) (lf 794701) (lf 794701)) (node (lf 3522869) (lf 137999850209318) (lf 3522869) (lf 3522869))) (node (node (lf 88521223397525) (lf 136348770959466) (lf 765702102512386084) (lf 88521223397525)) (node (lf 12886466734) (lf 1116987273641672748) (lf 12886466734) (lf 12886466734)) (node (lf 135805726941351) (lf 1117018059967332428) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539315) (lf 5534689829625983565832) (lf 3539315) (lf 3539315)))) (node (node (node (lf 581639) (lf 94567328743468) (lf 8191264170624869285896) (lf 581639)) (node (lf 12148121765) (lf 1035945572240637976) (lf 12148121765) (lf 12148121765)) (node (lf 58829174317131) (lf 1116991672091082804) (lf 58829174317131) (lf 58829174317131)) (node (lf 991351) (lf 15436071018) (lf 991351) (lf 991351))) (node (node (lf 2214731785) (lf 900825487650652224) (lf 999876089399001100) (lf 2214731785)) (node (lf 8707709976289488437388) (lf 85770363158556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1761491) (lf 900825485704495168) (lf 1761491) (lf 1761491)) (node (lf 3293455) (lf 1130525562327777302) (lf 3293455) (lf 3293455))) (node (node (lf 1253401) (lf 126458199629910) (lf 8191210135125922136086) (lf 1253401)) (node (lf 169328347742228) (lf 8412526040109193527340) (lf 169328347742228) (lf 169328347742228)) (node (lf 123710025162959) (lf 126457259704392) (lf 123710025162959) (lf 123710025162959)) (node (lf 3490115) (lf 138000521166896) (lf 3490115) (lf 3490115))) (node (node (lf 6375612447) (lf 8412417942723020161048) (lf 91265371258918) (lf 6375612447)) (node (lf 12953460897) (lf 1116987273641803820) (lf 12953460897) (lf 12953460897)) (node (lf 1630363545428901930) (lf 1080981565830021206) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3473791) (lf 7453160220494521352200) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 286739) (lf 1026904286984699928) (lf 6493992579054663139336) (lf 286739)) (node (lf 87046201075363972919787536) (lf 8264952076524132401176) (lf 96762929397808) (lf 87046201075363972919787536)) (node (lf 13490495683) (lf 1035933479491600436) (lf 13490495683) (lf 13490495683)) (node (lf 1080995317645164718) (lf 1026943867054456922) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1155211) (lf 98961147199495) (lf 7674512144379207122956) (lf 1155211)) (node (lf 11879637129) (lf 8855464059666025971736) (lf 11879637129) (lf 11879637129)) (node (lf 1695823) (lf 109959619084346) (lf 1695823) (lf 1695823)) (node (lf 2105533) (lf 1130517864806744072) (lf 2105533) (lf 2105533))) (node (node (lf 5570207763) (lf 105562445430848) (lf 7010483405318030360596) (lf 5570207763)) (node (lf 16040452263) (lf 900805695837372444) (lf 16040452263) (lf 16040452263)) (node (lf 122060220809366) (lf 1026926274868363328) (lf 122060220809366) (lf 122060220809366)) (node (lf 3244321) (lf 1130500274231050272) (lf 3244321) (lf 3244321))) (node (node (lf 88520954912905) (lf 126458870685792) (lf 6494019610548032061466) (lf 88520954912905)) (node (lf 16711688345) (lf 864785694911365164) (lf 16711688345) (lf 16711688345)) (node (lf 123709957996704) (lf 1117002666804592712) (lf 123709957996704) (lf 123709957996704)) (node (lf 3277145) (lf 138004682096710) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335443) (lf 864776894657298439) (lf 6494019600652427411464) (lf 1335443)) (node (lf 2617548835) (lf 864774697379168280) (lf 999903577189843006) (lf 2617548835)) (node (lf 44535120453701) (lf 98963160662068) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057660081) (lf 136347495776346) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 702640716170477700) (lf 1080962875944468532) (lf 7010456379322219577356) (lf 702640716170477700)) (node (lf 783720904639398026) (lf 774704903854850076) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 131948912263226) (lf 16040845519) (lf 16040845519)) (node (lf 3219847) (lf 1130517865075179532) (lf 3219847) (lf 3219847))) (node (node (lf 29139004497941) (lf 117657073008716) (lf 81370840498196) (lf 29139004497941)) (node (lf 132503030849709) (lf 1008892084881145884) (lf 132503030849709) (lf 132503030849709)) (node (lf 12691792317210438467608) (lf 1026926276613275712) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3391789) (lf 1130517866685792292) (lf 3391789) (lf 3391789))) (node (node (lf 85772310036618) (lf 125353386295396) (lf 8191210140623480274976) (lf 85772310036618)) (node (lf 4362592315) (lf 963864884297777196) (lf 4362592315) (lf 4362592315)) (node (lf 57731139018789) (lf 131948912263244) (lf 57731139018789) (lf 57731139018789)) (node (lf 3441003) (lf 5534653800828964536328) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074084997) (lf 1116978477548142599) (lf 855758702970912776) (lf 11074084997)) (node (lf 55528894275619) (lf 963853888912982040) (lf 6980042822) (lf 55528894275619)) (node (lf 57730333810761) (lf 8412724202890844700724) (lf 57730333810761) (lf 57730333810761)) (node (lf 2023635) (lf 1117015861346893920) (lf 2023635) (lf 2023635))) (node (node (lf 1695889) (lf 125353654517818) (lf 7453250294686092181516) (lf 1695889)) (node (lf 95119232770189) (lf 810733703289798684) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353681) (lf 15436070970) (lf 132506252353681) (lf 132506252353681)) (node (lf 3260681) (lf 1130534358286712852) (lf 3260681) (lf 3260681))) (node (node (lf 6641530511650192507012) (lf 136348770959436) (lf 747680007421476886) (lf 6641530511650192507012)) (node (lf 3959857203) (lf 1026906485403975708) (lf 3959857203) (lf 3959857203)) (node (lf 1826911) (lf 1117002666804346952) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 1130511270018580522) (lf 3522871) (lf 3522871))) (node (node (lf 103914386186389) (lf 131950456062064) (lf 792723700276658212) (lf 103914386186389)) (node (lf 35738356162593) (lf 8855446056262632734764) (lf 35738356162593) (lf 35738356162593)) (node (lf 135255434215590) (lf 136354877866060) (lf 135255434215590) (lf 135255434215590)) (node (lf 3424633) (lf 666607516339306504) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122313) (lf 94567328858156) (lf 999873890375893000) (lf 1122313)) (node (lf 15369412773) (lf 963853891597418520) (lf 15369412773) (lf 15369412773)) (node (lf 58829979639883) (lf 105559156588602) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712130791) (lf 1117024657037197418) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436088337) (lf 963875882433953856) (lf 5682272796012252938260) (lf 5436088337)) (node (lf 4228259887) (lf 864776896402423836) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 963875879145537600) (lf 14430134419) (lf 14430134419)) (node (lf 3227925) (lf 1130493676758532122) (lf 3227925) (lf 3227925))) (node (node (lf 18143619768329) (lf 117656200593419) (lf 82470351978518) (lf 18143619768329)) (node (lf 12148056213) (lf 900814488306401324) (lf 12148056213) (lf 12148056213)) (node (lf 123160269340878) (lf 109959619231816) (lf 123160269340878) (lf 123160269340878)) (node (lf 3227975) (lf 1130511271360757822) (lf 3227975) (lf 3227975))) (node (node (lf 4228112407) (lf 9150287705672744402968) (lf 91266445148198) (lf 4228112407)) (node (lf 4765294659) (lf 900818886352912436) (lf 4765294659) (lf 4765294659)) (node (lf 15906676909) (lf 1035951073959608406) (lf 15906676909) (lf 15906676909)) (node (lf 136348770959367) (lf 8781325793804024987656) (lf 136348770959367) (lf 136348770959367))))) (node (node (node (node (lf 1106053) (lf 1080947482513244184) (lf 738665111585325064) (lf 1106053)) (node (lf 123705863938201) (lf 83567984459800) (lf 8781650074967428808752) (lf 123705863938201)) (node (lf 13490495621) (lf 900818887560986676) (lf 13490495621) (lf 13490495621)) (node (lf 1974385) (lf 1117015860944044122) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 963869285364187188) (lf 8781316788803793485836) (lf 1155085)) (node (lf 1351817) (lf 1080990364607578136) (lf 1351817) (lf 1351817)) (node (lf 7449747535) (lf 15435661370) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884563640414) (lf 1130534357481406472) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12013707411) (lf 963880277192015879) (lf 747678907909849108) (lf 12013707411)) (node (lf 35737416622125) (lf 1026906483658948636) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568553951382) (lf 1116998268757950528) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260709) (lf 1130514567882424352) (lf 3260709) (lf 3260709))) (node (node (lf 720660063086346376) (lf 1117015861950873696) (lf 8191210137324945391642) (lf 720660063086346376)) (node (lf 34638576050203) (lf 8265042159511796252716) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 1117002667207360584) (lf 1859683) (lf 1859683)) (node (lf 3244383) (lf 138002266128458) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1089541) (lf 85770967285788) (lf 8191120055436793167880) (lf 1089541)) (node (lf 11208532131) (lf 8855301930079440338968) (lf 1071961172301643838) (lf 11208532131)) (node (lf 48933703852103) (lf 963869282344288308) (lf 48933703852103) (lf 48933703852103)) (node (lf 1085498367919390896) (lf 1035953273653985376) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 139271) (lf 98964502642699) (lf 7010483400919983849484) (lf 139271)) (node (lf 1417261) (lf 774704906270769180) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 126458870366266) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293443) (lf 1130534357749841932) (lf 3293443) (lf 3293443))) (node (node (lf 99516339626131) (lf 123151745384459) (lf 8191048005539336503318) (lf 99516339626131)) (node (lf 12953460909) (lf 1080949679992815644) (lf 12953460909) (lf 12953460909)) (node (lf 6376087635) (lf 126456723128384) (lf 6376087635) (lf 6376087635)) (node (lf 3244337) (lf 1130496976098770982) (lf 3244337) (lf 3244337))) (node (node (lf 18143888236557) (lf 131956831289355) (lf 909815091565248544) (lf 18143888236557)) (node (lf 8523358271) (lf 8855401020266358947884) (lf 8523358271) (lf 8523358271)) (node (lf 1603338648727093284) (lf 126458870366284) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3285391) (lf 6272523563778688778248) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 85771236130844) (lf 8191237149027105013768) (lf 13221601413)) (node (lf 10773132750418740527108) (lf 126454038364184) (lf 999913472794493008) (lf 10773132750418740527108)) (node (lf 114912455598217) (lf 1035953270701195316) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056371) (lf 126459139047524) (lf 2056371) (lf 2056371))) (node (node (lf 1695879) (lf 7114014731) (lf 7231916387398939181068) (lf 1695879)) (node (lf 130304007577741) (lf 963856087936090140) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898670224) (lf 131949851967546) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3195149) (lf 1130494776001740822) (lf 3195149) (lf 3195149))) (node (node (lf 5838675991) (lf 117657073041494) (lf 7453250300183650320406) (lf 5838675991)) (node (lf 417811) (lf 1080949679992946716) (lf 417811) (lf 417811)) (node (lf 69825498701903) (lf 8412679177889687191624) (lf 69825498701903) (lf 69825498701903)) (node (lf 3473723) (lf 138000118513706) (lf 3473723) (lf 3473723))) (node (node (lf 720662262378037388) (lf 6346382606463792283672) (lf 855774096133701668) (lf 720662262378037388)) (node (lf 175926222913568) (lf 1026915280154820652) (lf 175926222913568) (lf 175926222913568)) (node (lf 62129454227529) (lf 8456585292) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539321) (lf 666607518621007880) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9740205143286557491204) (lf 126455381057580) (lf 1071931485487693832) (lf 9740205143286557491204)) (node (lf 125906229436549) (lf 83569997987864) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385855918090) (lf 105560230330426) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2039929) (lf 1130480481410842632) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 1026926277217255488) (lf 675621312663830548) (lf 11879456909)) (node (lf 7449468971) (lf 864776897476165660) (lf 7449468971) (lf 7449468971)) (node (lf 14094467220) (lf 126456722718784) (lf 14094467220) (lf 14094467220)) (node (lf 3227927) (lf 1130507970409906202) (lf 3227927) (lf 3227927))) (node (node (lf 48930482233365) (lf 123154631229530) (lf 82470352125974) (lf 48930482233365)) (node (lf 4228177943) (lf 126455380394028) (lf 4228177943) (lf 4228177943)) (node (lf 6510338129) (lf 8855446071655795523656) (lf 6510338129) (lf 6510338129)) (node (lf 3195211) (lf 138001460691006) (lf 3195211) (lf 3195211))) (node (node (lf 35736342749213) (lf 774702703892070424) (lf 792726998811541546) (lf 35736342749213)) (node (lf 97322144410151951708749891) (lf 1026919677798334516) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 62129856929871) (lf 1008923972731666518) (lf 62129856929871) (lf 62129856929871)) (node (lf 810731505138958360) (lf 7010456377123196321800) (lf 810731505138958360) (lf 810731505138958360))))) (node (node (node (node (lf 1597573) (lf 1116976278524854283) (lf 6272640657369000624136) (lf 1597573)) (node (lf 123708011454617) (lf 1026904284635545624) (lf 999903577189695550) (lf 123708011454617)) (node (lf 47833655337027) (lf 8855337974269622157364) (lf 47833655337027) (lf 47833655337027)) (node (lf 62129454063665) (lf 1080989262411497562) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 42334217805837) (lf 1008905281637974068) (lf 6493929530858903093260) (lf 42334217805837)) (node (lf 32438747504683) (lf 83571340296216) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 8456339514) (lf 6375989319) (lf 6375989319)) (node (lf 17249018081) (lf 1130491476795719692) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161207443) (lf 109960223211592) (lf 7010555462912068419604) (lf 14161207443)) (node (lf 62125695672337) (lf 1116978477548535836) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426882121) (lf 1008911876761583680) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260711) (lf 137999447556128) (lf 3260711) (lf 3260711))) (node (node (lf 50031738740763) (lf 123153758814219) (lf 84669375381530) (lf 50031738740763)) (node (lf 12953559221) (lf 963864884029259820) (lf 12953559221) (lf 12953559221)) (node (lf 15504023779) (lf 126458199195724) (lf 15504023779) (lf 15504023779)) (node (lf 3514795) (lf 138002668781648) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 85771235835932) (lf 7453277314084833198088) (lf 4630585349)) (node (lf 11476983971) (lf 7896107267041817853976) (lf 936856480538820676) (lf 11476983971)) (node (lf 48933166964745) (lf 8855401024664405458996) (lf 48933166964745) (lf 48933166964745)) (node (lf 974947) (lf 126458870448224) (lf 974947) (lf 974947))) (node (node (lf 253963) (lf 109960223064122) (lf 7453223273088327909388) (lf 253963)) (node (lf 26941055082509) (lf 810733699934355484) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901283135817486237712) (lf 123153758814266) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3449251) (lf 1130494775867523092) (lf 3449251) (lf 3449251))) (node (node (lf 99516339658901) (lf 15436144716) (lf 720658409657204758) (lf 99516339658901)) (node (lf 132503030833297) (lf 1035951070067294236) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909840411) (lf 1116998269160849472) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375413) (lf 1130514568285077542) (lf 3375413) (lf 3375413))) (node (node (lf 1946378253) (lf 15436144766) (lf 6494019616045590200356) (lf 1946378253)) (node (lf 69823216705567) (lf 1026915279752085548) (lf 69823216705567) (lf 69823216705567)) (node (lf 125909249589412) (lf 123153758814284) (lf 125909249589412) (lf 125909249589412)) (node (lf 3482023) (lf 7674476113383164837896) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 94567328596012) (lf 74772696842248) (lf 1105927)) (node (lf 15369281699) (lf 83571340050456) (lf 15369281699) (lf 15369281699)) (node (lf 13960290440) (lf 126455917822004) (lf 13960290440) (lf 13960290440)) (node (lf 1126035161941164210) (lf 1080989263351119972) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1140957193) (lf 136348502523962) (lf 855760900920426508) (lf 1140957193)) (node (lf 8707709976289488486564) (lf 126454306652188) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107619411) (lf 900825484630753344) (lf 6107619411) (lf 6107619411)) (node (lf 3162383) (lf 137998776188950) (lf 3162383) (lf 3162383))) (node (node (lf 83573018345606) (lf 1026938372113596502) (lf 792716003695263766) (lf 83573018345606)) (node (lf 1482805) (lf 1080949680932519964) (lf 1482805) (lf 1482805)) (node (lf 69825364418591) (lf 9150548940839411433544) (lf 69825364418591) (lf 69825364418591)) (node (lf 3408193) (lf 1130507971886301232) (lf 3408193) (lf 3408193))) (node (node (lf 846764701413179532) (lf 702645109854011416) (lf 6494019617145101828134) (lf 846764701413179532)) (node (lf 17248559295) (lf 1080990365949755436) (lf 17248559295) (lf 17248559295)) (node (lf 1621361844068098120) (lf 1008923970718351446) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3359103) (lf 6272568599774962565128) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13490069641) (lf 94566456066055) (lf 6051198665889813790732) (lf 13490069641)) (node (lf 11745419427) (lf 8412724187497681911832) (lf 11745419427) (lf 11745419427)) (node (lf 13624688778) (lf 109956263641146) (lf 13624688778) (lf 13624688778)) (node (lf 206716307161176) (lf 1130491476527284232) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14026940553) (lf 126456723234880) (lf 6051225691885624573972) (lf 14026940553)) (node (lf 11879702699) (lf 7896107269240841109532) (lf 11879702699) (lf 11879702699)) (node (lf 65427317923927) (lf 105561572606016) (lf 65427317923927) (lf 65427317923927)) (node (lf 3408153) (lf 1130517866014703642) (lf 3408153) (lf 3408153))) (node (node (lf 10330573011789929414664) (lf 15435776011) (lf 6493974574551758274586) (lf 10330573011789929414664)) (node (lf 1396180759026647062) (lf 94566456180780) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 53332689952801) (lf 1026930673317609544) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178833) (lf 138001863196740) (lf 3178833) (lf 3178833))) (node (node (lf 35736342732817) (lf 1035922482496110616) (lf 855777393594843178) (lf 35736342732817)) (node (lf 14161633475) (lf 1116991671687921716) (lf 14161633475) (lf 14161633475)) (node (lf 69826438324303) (lf 1026938371241181270) (lf 69826438324303) (lf 69826438324303)) (node (lf 900803497418096664) (lf 8191047997842755108872) (lf 900803497418096664) (lf 900803497418096664)))))))
set_option maxRecDepth 524288 in
private def p37855 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c1478784751db64d540f8932b1ed208742b64475846a0bec03293071dea07b47b4827d250a11d47b2530583c2078c77a93051db54dfe11a82fb00ca4df6371937b8d621c7413e5379878a3a9c07083dd1e1d4dde2508f6088eb021c24b87210d721dcc38d86af0eee4dd42558f631ec2178424383f308e94dd624b80650ae213ec7b38f61086e10a29b9c61d0c363e7a193c327018d4d969b284971d1d4dc605083230dae4dbe3ed8734a6db025425280daa6d71f2437b53698d121a1c31a53678dee1f24371536585e24d6c74780c70c3a0c9e37383270e771ae439d5363800e10929b0c2f12606018c0338edea6bf1784770535d8112022c779535b81e203a47475359811e02c29abc30d07954d5677a81e91db54d4e77981e91db14bde04781d125ed4d463ec86f2a647018c991534f80c600f4073816f269b01c406392fda5fa1b2299ec61b1eb54c363db87088d6b1a2c34486b5267a023c9869309061a4ca416f9349847e0ad2984d30d0d6a1a2c344934926123c8499882df26970c241e553498d6a4d247b68303066e0f1a9a4d30d1e924cf404786b5056e1a2c344831505be0c2415a802f257e3c1c0449349268e03b49928f20a6930c2499e808f056a00943de848f01b54d1e176806526064d161e683c4a61b4cf498681b300aa1ef4990c08f015d2f0e5e18718a62b0724995530da61a4c8499e86b5059e3d741e5830d1e9208d406a82d31eda0bac1e283cd26294d0e3ec8718a6830f6c1e3533f8fb61c1299ec6b526720c0c1e386b507b64ce6345868905c60b9c049830926714cee173933984720ad299bc7d90ed54cd638293338fb61b82998c30307c20f1a997c70b04154cb606392fd0e154cae04881aca5f34be40db808f1d6d1ad635a80d507954ca61ed83c4a64f1aac3648070a64b0f741e346b58d6a0f2a991c111018e1b7c37086e30d561abc358870b0e0a1bdc10581a50aa2056a35ac6b526223d7406680d105d20c341818f491eda08d415c82bb1e6a3adc02a80ad03660f141e683dd1e424c54990c2971d2d4c5698a816702ea05bc7678eeb2637044c0af531581da4c2403282090e161aac38c827ca61f1be43db871e97871f643644bb18e1a21fe3ed86ec8d6b1ad41e2486d8a1a058a35ac3cb079a4c447ae887f16e62f0c151886f10da4c3c04586b490ff4c3c9888f5d01162ec443f888316fe2fa415183c5079a0f2c35ac0cd01b20c0c7b686b507ba3c82988c09326212ec61e283cd261e022c5d88fa90796033406880d905d20c341818f491eda019498d4bb197624c541e5531f811e4c7602580b0a62b034406c930526292ec61e28bb11f523bac031930f079a0f2c06680d101b20ba418183091eda3d74045931b8d6a4bec79092851f414a5e04a929697633bac03192f51762023429f8f07078a0f341e58091035a4c3c06680d905d20c0c7b686b526063c8407181c91d6d4c6635c87209763154c2ac854f0d0e19543258f99012a145c5d8853b1e0e06b40d880310902036425283c7262f08742c953159e0e14fc23e8f988f5b1f743d653138e42031c35c86e6a6230c24158530fa6124c36790930b87ba0f12984c1e103c63c1c775930781224c1608d81b0a6070c8c980c0c725ff1ccc97ec7d90dbd4bee07883230e661aac36f80c709263e3a35ac0ed06461ccc39c86ab0d6a1b7c38880c725ea3ea42b68573041a06cc97c81ad1e0d4be60d981b5036e3b3c75b92f780a602b297ac49f1f1d1ef606683ca8d831b043de52f38cc61a64978d26f0cf54bbe20a84f2a57f02440d852738cc649ca3a7c311078d1b16362874e84874afc3a842418482090c32f52eda5a24b7e96f87dea5d7049c0cb52e98cc61a6a95dd2bb0ea14b9e1a792e58cfe4b8e1b192e18f9a1d063ee87408d7f1f3c35f876107a14b7e36387cb0cfd4b760938362a5b71a7434252d98cc619fa96bc23b00694b56363875ca5a7139c96652d18cd61a6a967c20707a54b360a584f4a5971b1c3ae83d2a5930f4c1be92c78eba1d263f08748a58b139c961c14109e91d0e3a183d30d7e1d82960c7df257f1f8439f52bd869a0d8a3e2c15706f91c063e286488d871b0c38052bb8fc21f2a95cc21d0b294ade35f874d06f91e263f08788868f1f443a14335868e0cd406d52b5805e00c42d452b382ae1422958c307055d4abe32684db8d3e1a12268c4d1019e136a956c66b076e0dea955c1830226053a954cdc11b9a17546e752a7a54e41ac21c905ea54f4a74836843d20b94a9619292a38e324a863ec8732a53f0e84349529d889e10dc831529b80d203ec0c78082a5331edc37c423d81a6035c01a423b847608f432f52978956120294ac6330c7a0c14949c4af01b5144632686590a214a462538568a51f4a149434229819608a2946c76b0fb21dfa28ac5150c9e143a945c6870b29162e2c58692a513161434952879d1a14fc749447b812a0fe423d52858b0e129c2b6528380d203fc22b808288f7129423d426584ee099401a52818cce14a433f527f87521a4a93ec3a30d2549ee18582b0855b08fc15652798cfa16cc93bc7cd0f431f743d052758986132c06d52738cfa49c634c926f8f9649b63f087dea4d71994291867e8357048c0d552698cce19fa933c4e909d600d2932c31d0c4d498e1a983af0731498611f83070509497e25a84b91b79) (ReplayFast.packedGroup 6 0x11d49ab93e11db2024c18482b1056a4c9415b802f1da64afc0768ed103c24d1a9f0c5e11dd14f7e393936f06493ba634486870ca6192c31a85cb27b23ba2750c2b91d414a6e026929aa7bb00ec03853d78d6a4d5c23a860327ae3cdc2f093dca5c74b8c33e53dd8d121a1c329864b0c6a172c9edcf4727b3186c73153d79dae018c24e808d05e2024c18482b1056a0adc01792bf1de207a49928f0b01da4c0430d8f46a7ab1f6c36b5301a6020c929e9c0f101c63d049828ea2a79f4c1431c46bd811e1af2363c6c70fbe1a6a9e5c40509e54ebe07c93ab80aa02b27a7c08b00ca08d49bf82a90e362dde3ed87268f6b172c71246bd81f202c2357c06526fd180e98386b508ea0bc49ab86890d0e194c32585d31e9e2ddc04786af056e0ae435e86b90c7203e498286030bc24e047964603a72e4e9471286030f6a1ac438e937f1de214f479f46bd85720adc04593a505e2187430d93c5063e0a847338e250d7a17ec07c93ab018e067c78253ab811e4e9437186b10e3a4dfc791938180aa02c235ec08b274a3d047c38eff26fe128435e871c8d734e0473146af96ee3d3c0459357274a192c32985d3260e1ad423a82f10d121a1c35c8ef1046a4dfc38c871b0d561abc39987270552178477e93050c723bfc078861d27551ae63448f4f16ee4d5c32586530ba61ad423a86870d7218e49e593cf275d4f462fa8e2aa79f023c23e93cd81b20f2a9d7c08b1f224e5c79f80f10c3a4d1c713819f19951ae67a78b770d724d5c9d2864b0ca6174c98386b508ea0bc407c930526d24f2c9e693af275a4a929e6c61b1f2d4f2e2f0853d1c494a9679f8e8d26fe03a49524b779e9e4d5c9d2864b0ca6174c98386b508ea0bc434593392616076c9e593cd05760f2c06c8b76a79b022c7518e9d1d3e4dfc07681e126252dde43b8bc116ee2f7455885e1033a11f477e53cb891e4e5c945c09508f92f8e5ee8be30bea2f7a7a7d357274a1ad423a82f125164d2c79b8f511d0a12840748f4f1d4a4cf49ce53c18dbe1f6436a4f4fa7964a2c9a58e851ea2023c9e0843b086a3d547a780f900ae02c29e5d28b26963a147a8933927824cf621f8f56a5174d2c35c93570c96194c2e993070d6a11d434486871de64a2c07f93ad267a18d49d753c9811e012c05653c795622b241298b48a78b333c2fa8cc8a75f389c665819d16a54eb6035868b2746020c0c4818503b14e8e345804b009a0772945c6b51ea21ae49ab864b0ca6174c23a86890d0e18e47aa861d1b1210dc7ab46b9a6ae4e9432586530ba64c1c35a847505e21a2c3448687085a4a2c99c93110d723a9479b8ef31ea2038c250939d1d0a4ebc31c8f550c3a389c665819d16a64c2c0ed539d80724d8c03a827d0d92004c355876b08491ae6983928b26724c449ae842d26ae192c32985d30d6a11d49d1939d275a1ae49e1c095094a11f29cec0ed01d2038c74f8e77250a4e729d1d3a301e2038c757528b885a4d5c32586530ba64c1c23a86b525164d2c9ae93c127864d6c9d153c38d724c1625293048d730bc49cb86b901da03a473f8e7d1d1a4a3c2f08e24a72f12742508f848d734e9435c8f3d1df63e149bf85e10e3a332471286bd8d62067c9dd46b98d7a4dfc39093630d723a343b993968d7b3bc479f85e107e633247128425033e1dd406386bd0dd14d8e38c87210d561ae4364877326c54f069ab934b274a1ad423a82f11e6e3d4474284a101d20f2c06c93051ea60fcc212876b0ee61aac35c86c90e4201d49dfc00504f94ef635893bb8dc6031a9dcd35b05e24d747798f511eaa3a14250861d1c4e332c0cf93b7818e1b7c37186ab0d621b243b79363a6c601d2945c081275e4a2a9dac0c7084a1b8c9d9c7c90edd4ec616782b0a51701ac32a864b26160f2c0b1928b01b215b428653af88ae195427953ad885a19549d1845709e54ea6390879b0ee54e8e04593a50c96194c2e982f10d121a1c31c93a327524dfc38c871d0d561ac439986e3275618747c38eff1f3a12840f680c6a757398c66582a106494ea604582f11e823bc47a284970c3a07b47318ccb018e0a8437393a78e760c929d2c06500ce3cf29d1c08b05e24e8c24b861d1cc6389c66582a1064a1ccc35586df0e32031c9bf819f1de14e8e7a08f8726fe128439086b90ee6109421483f309f63e442558570a74309f411682b4a73b03b49ce939fa6163c729cec0ed016e0bc49ce937f26163c2a9cec0f101da02f405b87210d721dcc9ce930b1e294e76216842508520fbc27e8f9b08ae3e029cdc77327331ae4390827ca72f0fcc2125395894e4ddc03293051ec64e4e2b884fb1ec24e461f9842aa71f0bec9c6c06504f94e2e15b80b0a60b023c23e4475a60a11d474380e727134c2c787538783a2088a23ac47526964c1406e804b011e4e16345868926eb0a5c9ba53818542332a9bac2df01614d561f9850708554c1623a808f26ae3ce435a938526963d2c1e580d9260a4d549c05305846a0bec032827d260e3bd49bb82fb00ca1c7439086b10d721b8c3b980c7260a07b47878f69250a4dd47b253858112022c77a8f4b257e0c249c1c02f05694e069bb82fb00ca031c37186b10e3a0f2c1848f4b26ff08d413e5355811e4c149aa9379a62a3c3a23ac6b526ee4d5c79c82fb00ca4ce47539311010e3d2c1e2937926fe031c1e580d101b2)) (q (ReplayFast.packedGroup 6 0x3354329868902623bdc1498eef0b7a330c1298bfb0702288a098c31519aa194c344828d052616f4661813118ee0e341c0834319a62fec7998cd082630adca029307076e0f4476e8f4d1e761d7c17983750e8204c2366c29f19aa4fdc37686cd1ebe234c511c3b718ed234e15b94051e964c1c76d8f5f0d161a1c1f593ff06ee0a2479c46cd856e501446c868b0d0e1b3463b838d07020e2c1f58cd317f6288c1a681ad262a08747508cb904964a04394d2e106c11b3666a83b706360c5c15b9405260e235c4698edd1e9a502415c82bb1e763ca47548235052e07341558e891d8a1ca49fc816b0f921b3403846ed9dea0a7c9fb8ef711b20adca0680cd0dda3bbc15c82bf1de63a74159801d01614e0610e83ea8ddb0a7c9fb88d9056e0a243768ef11dee3bd417788d711a64e04779540d85de0a7c46b88d911a60adc1588ef305723bbc1448ef1270308d415586b10e513c9633485550d350e561a78360853f0e549c087510fc21cfc15b83531e4a4fdca028f4d053e04c479d940985120a3479482b91ebd04c69fb82b7280a3d34045813105720af47af8ea905325024744540ba5163dcaa04c0f7260e3b7404881b1262a008c0188f1103c64d3c24780db09020c14a03cf73093a3df2a02c091280904c604882b71e520d8414b82931d123d7c0988ea905763d34376c239056504c607493f9260e3b740e68ec5021605ac5ef86ed02613c961ca93f71ded0e5615b839506a60ef41d789cb139234ec7928ef3056600bc11f8ef106ee0e2c0af8ed09e4b272c1d682b727fa0e046308f25280b0acca00c02f257d3c96329868928023c92a01c22d05654e069fd839506a60e721cac395075a0adc3458687077a0ebc4e58d3b28060a4c77a83eb05763a7407a9380a807194c3448eef07023184a00c2530b7a39721cac395075a0ef41d78d3b27fa5002799c2530baa3ccaa00c38b153e0e0463093070122194c34481b1022a4ffc2de8e5d04a63af478453ff853a0f9c98a8ea11d4e0af479353fd84960244345868705260e341c0838b07d639cc6308a9f035a0d8410e87471c921d943eb9280a7f70d4c1cd4131812207347628131036606b20e6c09103994fe6048803900763aa476281cd822a07340d753f787964fd6188830308e94fce1a983bd07354bde07a92f69d7705bc0b58ebb262a3a623efc7e10fbe4ba2376c6ed0fb61b2a9f8c34f07364fbe3a887e10f9619f29f6cef30bc23bf2943d2871cf94fae3438689250a12bc9f4c63d0c214f9e329864b27cb173c30a53e18952036a9eec2eb05da3cda9edd28b1f094f6624f8f3ca7af045495f4ebd9d7a05a476a53d380d6057a9ded361270f0c441e55361862a11d299cc34f270d3ba606393330e4d3a867748ea11d494c961e68328a54b1f2438e4f4781d2038c73b4ee9857e0aec7924e638e1e2f8e3e486cc97bf01949ee49b782de0822355c4a11e7911d623a83c48c0713ec28385711e8911d635593571cc63cfc35a84750c064d2c79b808b1e7a128432586530ba64f4c76b8ee90d121a1c1e683dd1e16078c9b086351e8e0a8430d8cca8d7303c406346ab80ca3ba473186030d6a11d417893570d121a1c329864b27d21aac14b86350b9626dc7708e8d1f2e186c54b816f1e2e4c941848f530d724a924dbc2970496019417883ad268a2f7c5f1933904ce4c149b98e6b136e389c6658c5d0bfe4c041a7819f270f0d84121839aa6a71f843a84bdfa6964d141788bdf0c364f141508f5a97bf4fa40328e6b136e2a5c35c85ff1d0a3d4476c8f5b26a605ac2208f0d1d824e7499283dd1d4a03349c346ab9cc611d49ab86b50d161a2434386530c9618d42e586ab1e664d2c30d82df1e4a1ae45f146ab8d120a6c34586ab26960b7c5ef861b1eb60ae45f14bdf812a2f7c15c82bf1d4a03cc98e46ab845e0194178868b0d123e5c9de827d17c6186c38c82df0d560c243999325064a03b478b53bd856e0ae49888f52a6b710fc7c9534581d2038c9ad93051ced3ba61e286031dd24d149a58ed8a68b3ba4731847526ae1ad4329864b268a174c04a806305e24fa41ee83cb01b20c242408f511e1a00c41f684a101da078c95f8a9502ae10ac3b7935d27794d169a58f529f1b03649454ee98116180c23a93570d6a1a2434386530c960f7431a85cb27b63ba49ec93e703c603b49f284a11f194c7e07680e91cfd398e23a93570d6a4c7c2f08e6301da0f141ee93e69cc71ad498f85e127c24f5c24e808d08ea0bc49ab93e503c64d149f383dd0d121a1c329864b0c6a172c698831d1cc54d1611a82a90e4a1aac399934506454fa61c583c4a7cf1a2434386530c9618d42e593d91e3d4f9603282f127c7031c37186b18d621c749bf53bf86c24d1e970867ca63f4f849eb80650d6a1274046847505e24d1c988931f26163c340f180c70dc61ac438e93531d0a0a5c792822f04f94d4e03281e3018e1b8c358871d0dbe1aac364816f277e01c298fd31101ba03a40718e85263e3a929a3d3e127ae019435a849d011a180c23a82f10d161a2415b9339268e0b7c14b8f5b1d0a186c074930103c64d4c98a8f0ca68f4ce404782b727c24f5c35a849d011a11d49ab86890d0e194c3258309056a4c9401792bf27c64d1c07686350b963c7c30d8e271cc611ac6e653e383c607a477653e1a7ae1ad424e808d0c06) (q (ReplayFast.packedGroup 6 0x13ec0b154a7a90a528aa52c0e909325182a51c53b0a7a3e52a4fc49100c20fcca4f54a180c2527e21d8424a93b018478d82b51e8a08e417c94751e61526e07480df1d4d5266074849f28c1525e25486110c5a522ca4b949901b601b49f354999ec61a2c3449498a917024c15a8025291552660478ead05c60aec42f54979ec63d4c1d6868b0d0e1a2408180f91e2e0faca4acead05c6515e15d9456a9171a2c344809305620ad406d82392915524e24a80eb00c210ec2608551085152462118073291f13ec0b38160a91b009c06d548b81f20b9aa44c09306160ad401984ad09013cb60308f531f22024c78d830b01d63cb2a43c4a90ca6192c0498f1b06164f92a42c095095a11f2796c2b508763cfc11c82f91e5a51d6063803d28e9520e7d485071dd5520675993051f3951fe7ac8ea51eaa14fc9828f52a8fb3d2c3168f54a8f7119c6485479a5164e5a97ccf211efa4be41cb82b70352003c15346e98dd2031aa0dd42d1e9a0bdc7be4edda6ba506c65981a902223b72a0dd41b072e3b647ac86950a0e1592a3bc0c728eb1b7c3ec86c900e951ce21d816b00e551c60b5815aa8df01840b7815aa8db04c49f68f06a8d73ab475b853f28d3178423c54678d2a14fc59d542d85ea50b2a32c5e128b9518e17a83970022004c0d484710555518622093b780c24edaa2fc5450345517629e8caca8b717dc2fd8d3aa72f4e5c7c784991f31516636f80c6a8af0f3c1cb8b6ca8ab50bc1778f4ca8a74d749f18ef2a8a3127c77d52ff818e0f3c97f8328a89f513c17d82fd1e75513e7a482f91ef951367a68f5328971a5429f8e2aa6274c4c13e54498ca6192ca23c5d3199151162508f14a88717cc23a47c38fba1f0c3245441846a0e5c15b82a6a87f0ebc1db8cb2a87b34641de8c6ea86b0184a1a543b97c61cdaa1cc06100f150de27d85730ad550d601e8070a8673d741628f3492b7192c34386550116021c0468f0d1d4a3d4c7a893050a0e145c2c98f550afe256aa18c061269950be17a82eb1ebd4c9e0309326839b00e401d8ea3039a3afaa16c2fd1eb950ae1e78328a85315fc26052f589464bd2993d3270dbd509e24f8edea84b126c063542388fa3dcaa10cf5f06ee3b6a383d36b0e0d4cce00a80c726661ab2373c6e7054e1cb63cd872ca83f0c1430a541ba8363c1a162c239058950763b78422a8370e5c7ae541985fe3cdaa0bc11327a550563ad87748593023c16482b0a7834f0406354138dc2031a99ac397018e4cd40d154119e960e5c7af540f81263c6a162c093058a0aca4e4ce630411234e4e488d2a81b0ef473554098ca6192c2e753ff80c2037c050807327fb2f8c36c53f7872e0a9a9fac08b054d2f965f280c6a7574afc08a81dea69305e40b98eb8a65b0ec41e852fd85fe0ad296ac1f103de4ba41cd92cb8fc61d4e3ee8752a5431edc39546dd8eb61b72169c08f01ee0b4c9d54f338e6a1d8278dc23f060e0ad235bc79b0d6d3b7677386951dd5334e06392fd00e53186996820c97cb1edc37249c993923b4c0bd8e7a939305cc0b88e7e91a73b9478d816f1d2121e631686108f9f198c33e4751a5961d4239ac7d10f9d1c9637380c68d9b3bdc9838edc853f05a41b141ad869e0d8a098c131053e4fdc366930711a63b743928f1103c6018c7af88790d1606c40d6802f004600c408a81df17ca3d344e48c611efa1cd4247849d09023dca39ac2eb011603b439a4c619e223b7432586870caa318425484af1eea3de42c98f710a2e15fc2838df098c31a1c34480db0c2203e431e49c99ebe3d34175887901b212047b989c9061e3d3c79d49c99ebe3d34175808b01da27247be4be5a60e3b740f180ed00c60ad406c82e9061611f47be8f73011a272624e8735a602186c7bd472590f2234c9838edd00c63d7c0d881ad262a00bc018811503663aa4762808701c6010405086d70daa1f6c3ec86e10e6a1c944e482b501b20ba41858481064a3df47b9861d093a3dd4063928503e23de24e4cea9010e3d7c7a682eb055208d41188f3b05123ca246acf5f0d161a1c1e683eb036206b498a802f022a06cc7548ec5010e038c02080a10dae1f6c39a832305d20bac15a8f4c91a721e434586530c961a1c34488d51392234c1f5838103624c5401782e305ce0ad4144830b0b9633245f28c61069e4ff25f2c3bd19911b369fb8ef70d9a23561e68be5076e3352366c13127ee3bdc4e4829f1dea0bbc345868911aa3bcc9ae86cd05be3bc414b82351cfa0aa40748bfb8e4a4a8419148d5a7ee3bdc469838b11aa035432a83071de20ddc768815f022613d25f3c61d19a1288e09384f491ab4fdc14f8131144623547784a2390f24d24366cef70d161a2436689c997ce2de246ac131053e21e4511838b11a921e634586890126023c171887891ab235414f8ef527ee3bdc1778131077a0ddc4e48bfa91ab0a7c77a93f71dee0bbc09888d506ee2fee768815f005e0ad47a78ef294474fdc77b8bfb144633525fdd3f717ca3bda469c8d318ed1b3614482de853f04c414f83db02620a7c9fa83c6853f0a7c3668be5066e2f9e1de8be897cb0ebc469c3bd1a751b367bd86cd053e0c541a986ed07351b3632982930d1216f4366828d0c96173c69846ed87a24b543a846cd866e0e341a18be517ae17545f3429f8ca6192c14685cf199104c69fb86cd053e) (ReplayFast.packedGroup 6 0x1dbca50846583d6066c044801107e606a41cb8f2c83374e7c232819b01ce03a407594f9265253820cdd4b30336510c994819aa96711940cd93eba70e1ad20cdc19b08ca3dc29b3c0c726ce056a9f4c31127d1066e9cf94ef0ae213ec232808900c2066ca7994fd27d61ad49ab84a11ebe3ddca7c82f1087e07840bd94b1818e1b7c37187d90f921b243b78073000e108a9f5d39f08ca022418794b127d65214a5993871ebe50bc7bd94a51ee553f6a79819b29de11949cf808900c253f435a84a129ee539c3b787c90dc6031c0f0847529f153f6a7793e529fa126423293e701a20c44a1153e58ca6192c17493e4a9fb53bc23286530c9653f421f8f7706224f92a7ed4f3273e53bc2b884fb01120184a7e94d1818e1b7c37187d90f921b243b794d1084553f6232939f03c24f9c18894f99eea4a1478854f383364e7ca77856d0ae615c427d846500c2124c21d94f329ea1ad49ab8f5f0c3a4a32a7ac30f289153ce21d849303364e7ca77856d0ae615c427d846501120184a7286b529ce53d40cf94f3018d53d632586530ba653d2a72c43b09260184a2482e906220c2c7a68f3b046a4e6c21183ed07e653ec7b9419b851a066aa59c1e107963c42a58d40f07963d32a24c4930c22185c946419ba9de11949cf808900c2520435a84a1296253e4a7b876f0f921b8c06381e10336512478b8f11060652caa24d28526623dd20cdc46529de520435a84a1011252c4a7c8061273e53dc3b787c90dc6031c0cd819f03c21dac3ec86d508c65394a6f8039014611aca2454f7894215c427d806129ee0fb41f994fb26b610a2a7dc095090153e61749341289d53de250857109f6018421554b180c253bc9cf857109f615b42b9846529021ad421d94f30942192c32985d3011252c4a7ac4a1278a4a36214928d098153ce25086e30f921dbc21454b1833e031c17482fb296153c637187c90ede527aa77d39f09560364232853d07963dcaa76c19f19974f1466554c5a9ce022403094c51ec653ae30e9300a9cf0bc417d8f38a773018403793b91e951e0601c83f3090e028c36c86d70f921f6c3b78781299553662538f8688cb4e7c23280e701be03aca73808f01d25384a6f839701ba5364a74847d29c953a6036830101b553669cf84ab29b1539e75792851d3d5396329864b2902174ca7192851e2e3c842f08cc8a9c73e447d085e12891538678792851ec9537ea6e92851e1a0b2474f54dd9d5e0b247aa54db9eba0b2475b54d988ca03ac9cf84a70a7a3e42232d39f298e1192a3ec6870d1212cc24b8f8f28bf0c3c9f44f81887e10d47c04465a8fa4e7ca2f94c91f0a51f4a2f839708ca11bc64c54d7879e31daa64c48f0ada15cc1cb81eb00c21264249939726b63e4494294971e2e3e4c182817b1ec60f3c03c8e63041d517ea2f94c8a9ab12bc7c7545fa8fa0bd404481eb00c2031c37187c90ede1b843ed8397273e14f4a6a857109f64d6c211870501120044a2f54d5a8fa0bd429e939f094e3e4421d808903d6018406386e30f921dbc36f87d90d925284a69c06129a3001c03a54cf8ae213ec21554cd894e12bc7d054cb80c210ec2119437097951f69cf947d298f0254a53c4ab08f951f69cf947d272e529c17e81eb273e022403080c70dc61f243b794c7281e3d4c7a8940f07e6532c030857109f64cf421154cba81e129ca4f8f54a98f529c9cf94c1298e532629e8f84a98f024c17e808903d6018406386e30f921c743b786df0fb21b24a628f3f04fa08b4009800506ee0ad421580711dc2035427d94b6a98b022403080c70dc61f243b783f3298a532406c857109f6531c21154c981261b7c3ec86c900c20ad411c8f23007a01d4a63c43f1e8553161f9809300c2031c37187c90ede10ac27d857101b20ad41169312a987018498954c185fa02240f58061018e1b8c3e4876f1ea63d4403083f30856527c27d8f55296b129c2b854a7a73e51f47cc93971eba024c78d83ad289e07ac0448061018e1b7c37187d90f921b243b78f8f27630fcc9d88fa5887e3e929d8c09300c2108c03a84fb007200f42b88eb71e6a03649d854338dbe1f643648f5d01263c6c7a4943305fe50d415a8167004a00bc1bb815f1dd551f60f5808900c212bc2b68573296a503c18786111ea252fc30b94a71eb61dac3b784410fb21f243bf86e30982031c177947ca96b528ca5d94b5297f52f47c28f510922521c7c354bd8932124c7a994871f2152ee17782f91e7152d60f5808900c2031c37187c90ede1c74a5393a0a95b1a1c344830b0c22522c31e53a180c23cf47a8809306164e82a53c4af0ae213ec03093911e5b3d4ca438f2ca94712bca40c6530c960c149f2539fa94e14eca518f8b295a52047c18f79296a07849cf54b59f5252d417b84a1011252e603093e29f07520404481eb1f05520606f80eb29013e0e7d482f71f063e2c25093b6a96f059c0b154ada94e14ec7d494a31f16128404a80891eb23c6c7a282fb295a4d2c7bc81eb296d52b629d8f59294603a4a5682ff1ed152de7c193b71f153e0e7c5843508763e0c23d8f9c85930bfc16454b5a6ae3d127bec0951efa5282a59d48d26623c62a58d3411e75523604a84a5020a523424054af88463df61f6847e8d6b1ad47be54ad812a037407480df01d651fc15a802501b612947b282c91d5d52ae01c80a4a953)))) (q (q (ReplayFast.packedGroup 6 0x11d40df947527724ec432586530ba612cc34386890c7210eca6c8f3b1e920e5c66554d9811253baa62cf5f28d23db29dcd44f29ce4c229d8c1bf01b2034c0cc84b3087651d49dc82b1056a0adc019808900c2031c36f86e30fb21f24364876f08fe12c4a6293b11f314ee632586530ba61a1c344863927723d72a3ac0d9095e51d4a6ac3cb08c951d606c83cb28e95306a7880c6a8eb12bc21d808928ea3d147bc82f929dd51d625680d901a610ec0df808900c25354a6082b50472532c79d8f5f1e520bb4a3a54cb837e022403094bb2995535625681bf01120184a69d42f29970cbc06354c1895a06fc04480611e963d34a21c2ef018e510ca59c4fd1ead51e69458f90a7b7123c249849127b53e2ea6c8f5128ce3dc47c59469872e1a5465954679f1e50ce2548f86a833031ca2086e0a73f12bc2548f9ca5f316542b64fa58a2615c27c1c19b01123ea47ac8f8317823e527c4c43b00c215c42b684fb0ae653d2795c48712652f061f994688dbb32cc6538555194111de0d4800300e911960f581ed1ef106fe14681be865f1b8c3e4876f0dc21f6c382949f294211947b941bfa652066c23b81bf1eea041436e848f065d1b7623b81bf1eea04140cd86dd1ef2129c19746dd88ee06fc7ba8105033607b436e832f90f21ad4329864b0ba625f44c08e25195638ac06d85f505fe389c7a6832f05422f0243cc30510f11b7623b81bf1eea022403084a509523dcc7b8944f07e6031c37187c90ede10942208f7a837f06fc247948105a7123ca3c41bf837e11dc36e81eb01120184a40944f018e1b8c3e4876f1f4a53dc36f87d90e161b242b685731f0e4a1478a8f8902f6082ca1a81b3036e3cac1698eaa9f4b15c427d80611f1e3e9421446dd8336194c32580d301b2129c25784ab299a3e442e98e25195638ac2f083b10bea53046888e27067a0ac20dfc47703361b74a4081bf1e8a3d047a48695020a32cc4c5898d01b60e5ca0c41bf83d6022403086dd2902513c0df80c69f373e747ac8105273d0cfe0db9466837f513c23b819b0ca6192c2e981bf12fa38946558e2b072e1a542fa8f59067e389a0dfc6e10fb61c9c38281eb033602247d09433020a0e5c11a81a703520a9c97c810d056e3b3c0df92f71d6d1b7636e86530c96174c0cd8f7f99560ef4715476b872e518c0d3854b08e51b760f584770112018425684a91f223d047c383f305f2031c37187c90ede109421f8f9a88ef3dfc23b86dd033652cc2b8856d290213ec2b986b51ee2194c325843b1e5a174c3b58e2b1c4a1f642fa877f098152ce0cd8089095e12ac7b886b51ee60fcca4f94b3295f1db4a20c7db0eed11de23b8f7f891e124c24b94811f1d11de36e84772902513c7bf539f81260bfc06d4f7f8ae213eca40808903d6018406386e30f921dbc79686e10fb61ddc36f87d90efe1b242b685731f1e3e2422884bd27b6066c04494d3090e51a475582c91ea13cb6030843b085111de0f586dd0336022403084af0956513c06386df0dc21b8c3ec87db0f921dfc3bb876f08ee3cf479f8f4907e652bca654477811207ac03080c70dc21f6c3bb87270dbe1f6436a84ab01b2034c0cd939f087653547c28f2d08ee11cc2f080071efd4e7e04481eb00c2031c37087db0eee1c9c36f87d90d9212ac0cd939f1f0a3cb4a698472a73f02240f593b68dbb1b747b8939f0dba066ca409440a9e7040406d433f85fe0cfaa77c061018e1b7c3ec86c900ea0014989433f81260ac419f80daa73f1b749cf8f70a96751a42398f4d090e0b24754539f8dba066c030939f2955159634a8564a957066ca20c6530c963e2c7c785d329394e7e0f5848f01b2034c04484ad1f0a3cf417c80c70dbe1b843ec87db0daa1c1439387771e5a11cc00394631eff3d4416482b11d560adc0524f2d85f2033c06980890906121c7bf8eab0592015c7a8944101611b760cd808900c2194c325849308761b74a40944f0ba63cb47bc86b503da4e7a796c6dd2902513c21d8493033602240cc806103d6031c37086e30dca1f6c3e487b70e0a1dbc3cc842909f63cb408094ab012a1204013803101b60bfc76e818b02c152ae37187c90ede192c32985d30926066ca5594a0a95f51a42438f3705923a8aa55c3f31f2a3e64a4ec6951c553cb6a4086e30f921dbc37087db0e0a1b7c3ec86c903d6192c32985d3251612cc34385930876124ca50819b01120184003801107e601cc0d28f1703fa384236ec43b0926066c04480610ca6192c36e8f791e7607b479686b5289e174c9cfc0c71c56389436f86e30bea1f643e4877f0ede13042aa84289e5b124c0cd808900c212b47b983f3293e1db43b787db0f921ddc3718473018e121c17987759d520b247a646dd8876124c259808900c207ac36e944f0962031c36f86e30fb21f24364876f0eea13ec796939f02ce01cc00394a0a73f035c06981611e8700c423f4f2d811207ac03080c70dca1edc3cc86e10fb61c1406c80d30336066476e949d056a141c11694c31dad1dd637187c90ede034c21d849300c252ba36ec1eb0926022403086dd273e031c17c8f4509fa3d0a36ec4ad03d60364069843b092602240309443018e0bd417c8f2d1e6e0fcc16482b108463a8c15b8775090e1b74a55544380c21b8437187db0f921c143b7846508454e7e25684930dc21b8c3ed87c90e0a) (ReplayFast.packedGroup 6 0x3dc47c59455267a02241cb8cad119206a40d38f5b001e04340d982a7056e0aec15c928b251a17847c24f839dba3ad403c933d0112018419781bf1e46503ca2a80c70dc21f6c3bb819b1f063dd435a8bc127863dca7c1cedd1d6a01e499e808900c20cbc0df8f23281e515406386e30f921dbc37087db0eee1c9c382819b072e23240d481a70022003c08681b3054e0adc15d82b91eb64ebc9469469299e3e0a9d8c4fb0ae14a367678eb71e6a016494653af83360e5c4648cb30112033c25384a51f0651ac34a80ad1d9e016479a4f5b996632b434386890c72534c7d04edd9e46503c76e8f509e5f186c7194edd9e46503c03c8f551e9a3ad47ae933d0112018419781bf28aa031c37287b70f321b843ed87770e0a01b40cd81990d161a1ca1f943d07d64a1476e8f83031652a42b24eb580f24cf40448061065e06fc791940f28aa031c37087db0e4e1c147ad8eb51ee251847bd4eb5861e01b403c81bf033602241cb88c90352069c007810d03660a9c15b82bb05723cbc254948501b6525c07c8eb5294a3aaa797cecb1d5e3cbca2f8059019e02b27add40f1ea251847ad53578ca6192c2e54f7f856e0c8a791c079267a02240308f23289e031c37187c90e3a3dfc9ab839727434dfc79d53578c96194c2e9819b19554a3607c80ac9eff192c79186530ba6513c03c933d065e066c04480611efe3cec7a686b5012638949898e2b045a17d415982b726013dfe0cd8f230c96194c2e98f7e9e4701e499e81bf01124a34a1793571e4652e479d4f238112018406386e10fb61c9c382832f03360e5c46481a9034e003c0d982a7056e0aec15c94c31e454d5e03c933d011206fc946942f29723d02946c079267a4a34a1981bf26ae52b47a6535780f24cf49469433065e06fc17794ad28ea3d6c22a8f56a67b07ac0f094f908c94a36946933d037e50bc197819b0112018406386e10fb61c1439393571e760e5c46481a9034e003c0d982a7056e0aec15c8f239d464ebc79153578dc61f2438e806126fd4cf60df942f00f202240308f411eea08d40f59312a51b4a34254948727ca3d340f5933d28e94a3619780791e823d547ba82f901260c2c15881eb056e4a32197c1bf065e11d41979309875a17cc9f5432f837e0cbc7b044858d2a194c32585cb1c550cbe0df8f5f03d6022403084851eda0bf406386e30f921dbc03c819b2612503c19753099eda3d949f484a729ed12160df8f61037e3d7c0f580791eca521c197cf4b277210fc7b34079a7b606fc197847500f111de98982b7280501e623b8079090a3dc4a0784b3037e1a1c344832f0c7201e40cd8f8f1ea218741cb8cae890b11dc25981bf0d0e1a24197863900f2066c242528d811201840cd943f26051216329864b1f1e174ca474477837e01e47b0432fa70e01e425981bf03360224030832f08ee503ca2f9455095e12b42328f851ee23d4406386e10fb61c14393877728c61214239447780f211dc0f58f7088ef01e41978477037e02249468f3b295a0bb4a5c8f4ca51b12cc0df86870d1218f4044806100f20cbc17780c70dc21f6c382819b251a0e5c0d4800f29863cf2946c07908ee1844185947508a63d6a23bc08900c212bc2328f3d1ee20be406386e30f921c7479e806126fe4e82197c1bf1ec101e625981bf0336194c32586870d120cbc31c807926ae4c242e98e2727a2389203cc4b3037e1a1c344832f0c724ec421d819b00c201e4a0794d508ee07ac23286b50ae215b430e84fb0ae64a3223bc32f00f2503ca0d819b037e12cc34386890c7253549d8808900c2031c37087db0eee11dc35a8f4d0c3a2f044c2942288ef0cbc03c940f2836022403080c70dc21f6c38286df0fb21dfc364819b037e12cc34386890c7253549d8843b296e0e5c23b54b79eba187471984c10d2a15cc2b68f5880f312cc0df86870d120cbc31c93b10336022403086530c96513c2e98079018e07ac35a948f1ebd01e632586530ba612cc34386890c7210ec36f86e30fb21f24364876f1e5a13ec2b893e9291e520c0358078a91f1874713407989f60184a4194b700f14fa632586530ba63d7c7b6949d1ed10cbe9d884b3037e1a1c34493e9037e12cc9d8945f065e07ac23285710ada13ec2b994e4a8bf1a1c344945e865f10ec0df808900c20cbca1780c70dbe1b843ec87db0d921c1423b839729de3cea9dcc08900c206fca1780c70dc61f243b786e10fb61c1436f87d90d920a740cd9411118e06a40848011000604442118073291e3b6a197c1bf27720cbca5d82ed1e750cbe21d808900c2031ca3a9489065d51d604494ef1e6d4ee60df8f5f1e965224a6553b1896606fc0cd86870d124ec4a0793b926ae18e4a6a947503d6119435a8f4d095618747b985e11c5951d60cd81bf2762503c9dc935709661a1c344863929aa506c21d808900c2031c36f86e10dc61f643ed87c90d921dfc382876f28ea11dc1cb86b50c3a13042a384be88ef066c044806108ed5356a088f6d195a32cca69c5f5195d51d625986870d1218e47a68f4b1eba187471986951eb2527c2558f52a773036425794d501b20f2c25681bf01120184a6993b8a88706cc05753b9895a12bc9d8940f087606fc04480611e9a3d64a218f4aa76312cc0df819b0ca6192c343868928ea18e42e993b103d61ad4713861d279a3d7a9d8c1bf28ea)) (q (ReplayFast.packedGroup 6 0xbf406c80790caa4e74a468fa11dfe3e7498386951dc6145c9d7c5071c094e7603c81bf08e2513c06c80d3273a4c1c0d8802f27130ad49c4539d891e0364069807902623c1c7788efd27da023416482b51d3a08b406f94c285fb0a3417e8f2b1e7b4c1c79e83771dbd4e2603c81311bd64e0c2f08f22a7073bac1bb8f489e5701e477d4557887603ac24780d901a601840cd85571dc23b24045803b02d6334a17ec47105fa0a34258c0d901a606c401782b5260e01e409884b109563cac9abc1ef1dd63b847cdc5e11db13caea1680eb091e066c791ccab1e7d12c606981b1006212cc23f84b09e373c8498a8eb69dcf3d14761c3771dcd37ae79b877586ee3b6217ec0eb091e01e409880611e0e0bf46f5940f26ba4fb425581bf0ee937ae03c8f0705fa10ec075848f02623bc46f593ed09561ed26f5c07900c20b249ce8e9c8f6b01e4783864b0ca6174c17e80eb0966123c03081bf09623c0c34a89c10eeb031c37187c90ede3df2238c0790d160c1443c8fa308e23bdc7ba8091265606c401181151e3601e43668ef7012206c408a8ec502d64fe4030848f095a12bc7b98f791ee20fcc761447190f20c1403c868b0eea4d5c3ba847100f237ac18286110f6a52026f5c091011e025474e8f2b1df91ed61a294e88eeb11c443c80790c96195425787b50eea3bfc9cf93071dc6145c2838deb077a32823dac079095e06fc24780d310f23e8c18280610f6a022c17a80c70dbe1f643648f9a8eeb0a343ba4ecd8a0e51c23bac079095a1dd479f8ecd1df91dd603c84af037e123c06983050eea06c401782b51e460bd49bbc2f91e6d3c8e43c8fa303351dd603c84af037e123c43c8fa31de20be40cd447190f23e8c18280790d161dd477b8f7501224cac0d88023022a3c6c03c86cd1dee02440d881151d8a05ac9fc813100c2123c25684af1ee63de42388f708eeb21e47d1830500f21a2c791877526af3bfc7c4c091265606c401181151e373c6c06d477590f23e8c79180790d161dd47c48efb01224cac0d894e9022a3c6a7c4c8791f463c8ca404775860a21e47d18f230c22185c3ba82f5011601e4030849329023e240df80c703361b7c37187d90f921dfc3b794931e063e5423ec09108f93e8e03c80e701be03ac78c8eaf262a3bfa791c079095e06fc256848f01a61dd417a808b10f2018406386df0dc61f643e486c90dee3e6c7918eff273e4c1c0d88ee30212045428394711d953e6e03c80611df64c1c0d88edf022a3b1c7b3c03b1ec305ac0384f2380f201840cd8efd1f2a4c1c0d88ee10212045428394711d913b369838cab86ee3b823bac879060a01e43458cab0eea503c7aa8ef327b6024499581b1022a3b34a748f1b81ee04040ef4ecd80f23bcc9838ed9012206c408a8ec102d600ec0988061095a12bc2ab8f590f6a11c62388ec38876141c0398eb5884625f699b86c890f312a443c432f80f23bdc7a68091065d1dd6a408cab060a01e406984ad095e1dd43da8557037e0be44be4cab81be03aca6e497d811a123c03c8061018e1b8c3e4876f03363bfc9cf930726aa3b8a3dac0791df60cbc7a8477580f23bc41978f368aaf01e477e8f53065f4e0c0d841bf83de07cc77393071e05066e030808d298101e603c80e701d2066c9c49329033701e407580e901ce066c0df8557065e5384a628f68865f0a342ab819b00f203a406f80eb037e0cbc329864b0eea3aa435a93051ee617843da48c78ca6192c3da47758336155c1cb81bf0ca6192c2e98caa8aaf066c03c80e901d606fc073855729c23d7c7b68f690d2a38ac03c80e90aae06fca4d808f1e963c6c9ab4557833601e407480df01d606fc19780e70ca6192ca6d94df0eea155ca0783011eb252342e4944c8aaf01e406f80e701d6537c0df94db0336155c329864b0ba625f471586951f35155e0cd807901d2037c07581bf065e194c32585d3295638ac2ab869508823e9a2abce251c56359c2fa84c51c4d0cbe7b28f751f4253741cb9469195a3e742f08f91095651e20dfc07901d603a406e819b037e12a443c8eb529363d7c0478397118e036c1878f39267a50841c58a1b02be044c7b381791d8506fe03c80eb01be03a40cd8f651eea53741cb828d0ca6192c2e78caa80f306fc03c8475261201e2169c3cf18dd01e619782d31e460cbc03c8557061e52147668f7109323dca766d48503360e5ca4b947b1959155e9bb8f7126ee01e47b08f23037e066c3458687072e155c94283eb18de0f3c78a45578aae066c7918397118e3d1499e83771dce0e2c50d815f02263e8c0bc8ecc8aaf0cbc247928b1e460e5c0cd8cb3065e155c653849b27b2231c0df868b0d0e4cf41bb83eb043a087c1c0942715b2286c5f9815f025e044c764537780f23d84791832f091e1264a05832f093e12640df819b072e4ddca6394c8a6ef0a7434586891f2a4c141718eb31f070aec5b9407980f23e1c19780790932127c7c894c71f393d860df8f831ec14cf6a1f943c9f070cbc0df8499093e3d8ca638f689e473c8c7c1528d8d161a1c35a8fa9250a0fac7908f8b879e50f27c1c2d3065d3d6e9bb8f6c9e470cbc0df8edd1ea2127ca5e94c71eb13b7624794ac9d6b3d947a5830b29150cbe0df832f08ea4c24197c32f00f206fc0cd808900c24cf4791940f28aa031c37087db0e0a1c9c75a8edd1f06) (q (ReplayFast.packedGroup 6 0x1bc3458687011a145c23880c70936127423784911d9e3ea47d0816b250a0fac7908197079e28ba238c0790262503c28b80610dbe1f6436484710bc23d9c76044718dbe1f6436480611ece3b3a0e6c19b1e564c1c0e681ef1dbd07360cd8f2b260e3c8c05f944f05fa066c7958079026211c40e68f5b093612742378491251a3e820e6d405011a02440d881151d964c1c03080c70dbe1f6436485570c06073476b8f611d7d180e0468061018e1b7c3ec86d5056e01e40989303287e4c4c2358005045e0ddc0528ed5059e3a6a2abcedb06ee3ce2238d3071d3a4e0a0cdc0bf05fa01e4098819b281e4e749838ecb065e4d5c9ce809103620454983942d272e018423885571ea63b84764808b007605ac06386df0fb21b249ad80728aaf4c1c32586551f4a50b4030808d018e1b7c3ec870b0d9201e409893070a2e02440d88115265606cc25393b913821e042f08ebb1e360f3c1044471a73a02440d8811502124c1c9cb807902620184238808d018e1b8c3e486f70a2e155c2f0948328e23b3a2abc0611d823b347ac45179f363baa238c0611ea63b847648f95011605ac2839366865f3d8c7a585e11ed9066e05f82fd00f2513c0cd9307065e06fc77384b127710cbe17e80bf289e066c04881b1005e192c9838655065e3e9405f944f05fa066c04893071d9606c40178109022a0cbc9cb80610a2e031c37187c90dee180c05f82fd289e066c98385171d964e5c2389421280a0adc2ab45178caa192c28b86530ba602347708f950a0e25922abc64b0ca6174c030935f26064c041d793c488e3066c9838ecb272e01846f5808b27c50cbe06c93888337192c32985d3272e01e434386891e0e3bd477e819b03ca06fc77692850c723bfc665861d077e39aa0cdc08d00f23bd407494611e0902fe17e807903360cbc05f806d28be0c3c77d8091265606c406d81150aad02fe197819b05fa01e47958091260e4cac0d881b300460454796830b08e202fc0f781e5037e3b6c75c8ed91da600ec98a92851dca3a6c7c39349057611449ff447185fa066c1978f2b01224c1c9958ecb0362008c08a8f2d06160424a5d80611d8615c427d87751e6e3b5c75f8f3f011605ac0ad86f30df21f643db86c90dca11c40634cab899218f23bac19b1d860bf41978f2b01224c1c9958ecb0362008c08a8f2d061652ec030877526fe022c11a872129861e6c3688cab08e30bf403c81310d161a1c248846f08e24cf494283ea9d870bf40cd832f1e560244983932b1d9606c401181151e5a0c2ca5d80611d863cdc0e68ed71d7e3d14045816b27b24d32761c2fd03360cbc7958091260e4cac76581b100460454796830b29761dd465582350116530c24d8ec29e5b1a1c344861101b618f42abc68b1e590cbe0cd82fd0d16155c048932b0362008c08a832f28be0c3c06d8f2d820603e40ef432f8336155c9838ee705fa3b2c9f3830b065e3c8a773c0790c9619547d281be9d97039c074937929350cbe1f98499011a52ec04881b1022a04249838061018e1b7c37086e30fb21f6c3e486c90d5a1bdc1978ecb0c073b5c75f860328e13b2e04881b1022a04249838061046a005401d83771d710cbe04881b1022a4c1c7608ed9065e3cda2abc19b05fa01e477a8efd05de02342ab945f1e0a52940f281bf250a3bb22abc3f309320bf403c8ef505de3bc49f3830b1de608d42ab8f010ae213ec030843f1d8f4e6c211455780f2023417781bf1e065264782419b85fa01e403080d301b2123c25484af1f4606fc0cd9307036200bc08a82b519a6155c7c28edf1d8e023401d816b2699155e17e80d901a6066c0d8802f056a334c08a930700f212bc0df84a90aad334ea1794551e95155e2ab8f9f1eaa3e447b2808b294927067d180611d823b647aa803b28e511c67d18f411dc63b2c197c16b17bd066e03c84af037e12a47d1848f1dea3bf477f8efb05de066a17ec0790262018423882fd1dee1b3435a809103624fe401881151d8a05ac197808b05ee17847b984811ee2123c25284ab1f463dd47bc843b03e2334a197c2fd065e0bfc7a642fd88e20bf44e0940f06023e24945939c93830bf403c89c11dce02542408efb006206c2773c9c108e20bf47958f8905fe4c1c9af8f231d3b4c1c03c81310bc237aa4e0c471289e0bf403c8061138215c427d8e9d012a1204019803107da4afc7838ef1094210ac3b9879b0e424bf403c806126fe3bca74ec2fd138215c427d8471289e192c32a8e9d260e144a74ed39700f201847788efd273a0fcc162842b1dde1dcc11793989383192c23886530ba6513c17e807900c206fc7738095090200c41f683f9257e3be47838f03086a128434a842513821dbc3e486e3018e037c7d193051d393b9e32584710ca6174c17e8079026219547738f2d260e3e2428b82ff1bd64d7c2f08f951dc21a549d7535fa60e4e0a796c64b0ca6174c03c8eff1e0e3c0c9ce81050d2a024c17f89bf01b53b9e238939700f206fca2782fd0262018407593d1260e3e2417f8deb1dce022c06386e30f921dbc79693830a0e4d7a9e8c0eb272e01e40cd8efc9f131a2c7c4539d80f251b217ec28d00f20bf49dc80d901a604c49ce94671df606c401782b51ea217847c2948d1f0d4ee606c80d300f204c425394cd09563bfc7c881b10bc200bc15a8f54a73b192c23886530ba6) (ReplayFast.packedGroup 6 0x182a072c29705bd013e257857109f615b42b9806529761a2c34482e31d3a0e5c0278f651d5e0aec5bc8b7308d62dc2027c06503d60224248804f1d4e3ac407880c70dc61f246f58eaa809f12441cb80fb00ca01a40f5808901ca121c063837716e21b7c15d82bd0fb23b6c793877f0312013c25e842d01053a76257857109f652ec0f580891e963a947aa8f5701c6124406386e31ea21f246f5c3f3086e507256acad519a7012c04780fb27092b56345868905c62b541cb8ad119a63d947ce82bb0a7e2dca568c68b0d120b8c7538eb30a7e2b445b94cd3890e2dc464882bb0a7e3da256ac68b0d120b8c7a58ea51eb23d5429f848717422b4614b8ea0858b029430194bb0d161a1c1f582c5067e28be03281eb01121e041cb823513821b843ed8727054e0adc3da49c193823d9478c8f9d01da50924e0c491018e03c40778f0e8f6b012c07993588f031a1c2c98f4b1e1a3d647aa86dd879e14fc2bf8d0c858b1a1c34580a507d6076c19f868b0d120b8c34385930dba0e5c162853f15b232446538c6f16e6027c1018e9e8dbb1a1c2c98f4b1d4a3c347ac8f55090e0f3c2bf8cf28c0752ec0f5808900f23a0c7478e851d0e01940788491072e08d406386e10fb61c1439382a7056e0aec15c8e771d02023c02a860325ee03d473c80ad021a06cc0d14603872e1a1c0cd833f895e4be2164c0790d163a5c9438e931cfe51a474282c903b60cfc73b44b18a7e51a436e42c59d663c747ce81b7090e2b520cdc6870b2601e49438e931d1e39fc2bf8ca6814b029403c8602814b12c404481eb0f024e5c9d2819b01260bfc15a802505620adc16482c50f6a02944b2c105118f129c06d47b58f020a6432586530ba601e474b9287293a3a4a3c0c0790c0601e423880890f0221e40cd809305fe0ac415b82c9058a0a749d294bf014b0a6403c8e8d00f23a0c7478e811cee0be4021848701ca4f04052419b8ca6192c0cd878128da07ac7b98f4d0d6a17842e988c7033e33223c0c7811dee528c0df4781a94611923bbc64b0caa3e922abc3b715a1066e0cd8299097701e47418e7b06ee3a220cdc557033612eca364775872e519236ecfa90d0e1b723b5c33101b51c7619980da8dbb164c36e8fa089770a6425d46dd872e51a4653857f1e4112ee03c86530c963a247468e97072e1784a23419ba90201e430184af00f212ec0cd82991d2512ee03c82991d19066e9d2848f0336155c25f935d0dba1f6c370876d018e0a6425d46f38b9e183225dc53f274a12bc247887900f21a1c7448e8f1d160e5c1f98cb30976163465344bb8aaa12ea36ec53f095e123c069810110f21a1c3bb86dd03121bcc7ba8f7107e611cc2438ea9009602c419b858d04551bce24786f28dbb1ddc39387050a7e01e43b58e88833721e425f86dd1dfe3bb4077819b29011b7636e94808df303bc98946dd90f2155c25f84af03361be438c86dd1e3a03bc9cf47199f2203bc78b46dd872e1a1c2c9864b0caa14fc28686dc897712ec21146f99eea03bc78846f38eee1c9c382853f0ed51bc603c8e7f01de3a3a2abc07905323a1225fc4bf05ea0bcc79d44bfa6ee3d320cdd3a5095e123c43c935d018e066c25f85568c070a6473e4557891e4e9406386e30f921c7425793a100f24cf414c92868a2f0a9c007823503523cfc29f8f44897f0c141a194090c1912c603c847185323a220cdc6e50f6e1e642478f531de63d447aa8f591e1a14fc2bf94b30ac102fe257945e80f302fc03c819b08e90bf63db86f083374c2403c40bfa65201e603c80bf1dee02440d88031033611fc7b9419b80f202fc3668ef7012206c408a8ec502d60bf476593f9026202340cd8f3b281e3d3466985e10d6a0734a1881f103c63de478884af250a517a0e6c4991ee1066e0468079017e1b3477b809103620454762816b265606cc17e8ecb27f22f7c36587db0dae066c0f881e31ef23c44a7c93151d52121c051419b85fa02fc7af80790d9a3bdc04881b1022a3b140b58ecb17be1b243ec86f30dbe0bb4046810900c2031c0ad848f093613ec2b88f78817f0bf403c80bf012a066c036940f19a652140e694a7037d073604a8079039a12c477d41cd812a11c40e684b19e8606c2240c61d097d073603c80611dea3b449ae8f0701d2128406386e30f921dbc0e694fb07da0fe477c8435084613ec28385711e0511c603c8061260e3bd49ae8f0701d2128406386df0dc61f643e486c90ede0734a7d803107da0fe477c803f086a52420e6c0791e0e12842528f7d1dfd066e05f807900c2066c05c80c3037e12ac2b894fb1dce13ec1f683f9260e3be477d8f81007e3ad403a419b80f2066c79e8efa83370bf405f94bb033602540e69307036200c424084b1094a3b8c1bb8f40839b52ec0cd807900c23c1c77a8ef1094203a40e694fb07f23be421a94ef26c6002c13e41cd80f2129425587b51dfd066e03c8061095a5224a7d803107f24afc77c8ef51df63bc4779803f086a03a403a86c90fb21c649bf40bf80f204c405f81cd281e4e749839357017e0734a07939d012206c408a82fd1d964c1c03c8131065e50b40cd806100de1a2c34384711f1e3b847648f53007605ac0459327018e123ca3e92f50bfe3e447ca928507d651141e78197147511c605f81cd281e4e7404881b1022a0bf4765930700f204c4197942d00c2))))) (q (q (q (ReplayFast.packedGroup 6 0x192c3438689094e18e47a085d305a51b7607683cf012607ac04480650dba127406386df0fb21c2c37386f30c0615b2379c0650126036415882b726051b9e0f5808901da019424e80c70dc61f243b783cf00f21b9c2b884fb27223a2a373c09300f2036425382b1056e4d9236ec06501da0f3c04981eb011201e474b84b10ada180c38887b70dca031c24c8f8e8c0715cc079804b28860832258c06501260364a6682b1056e4bea19fd4bb03d6022434581db054e03642b685710ae613ec19f8f0b1e42511474f806501c6121e06386e30f921dbc9c88f14867f07ac04483cf01da0cfc75181b7105e2b5219fc1eb0112019456a81b71d6e127406386e31d561f241f9876f08550cbe052804f065e1a1c3448f211e3a14fc34a86351e5e3c7a197c6870d160fac1e7832f0a7a344c68c85f526d23452197cfa90a7e3e2a162c6870d160faca5d81eb01123ce47878f5b1eda180c7b482c5065e15b42ca833f272a4ea49c6433f812608b411782b3059e3c9a197c0651e1e024c06c84a7056a3d9411686f8858b01940f580891d4e038406386e30f921dbc15380d927250a9e049868b0d124cec15840b18d0e1a2c05283eb009e52ec0f580890ca6192c3448313065e02c41538069058a023c07980db094e18e49d285d3067e0e5ca7186b90dc21f6c3828727090e003c29e81a8890f0aac2f08f21079e31e430f8faa867f3d747868f55079e0b4e30e8d32858b029402786870d160fac19781db058a0e5c34482e30a7a121a162d4bb1e6e3c347528065079e06dc5f2854115dd0a9e03c8e971d0a39fc2f0839729ad02c6052804f0d0e1a2c1f580b1058a0cfc15342c585a60b14a5d8a2f09623d12197c32f28225172027c0a50d161a24027809306160ac415a802504720b9c36e80f501b612a4329864b0d0e1a2431e86f28dbb013c185809305620adc05294bb03d6022436e8f3f1ec63c5c03283cf01da3b7498146dd814a013c344868b01260c2c15882b504720b9c1168025056e52ec0f5808900f23b7436e84af01b603cc3958e868dbb1a1c34583eb297607ac04486e70e5603cc06d84a90b264e943c08f411e161b747a24781811207aca5d937d13811cae03c8e831cfe4c7c03283cf26051b9e03c86871d0e3c3c7b480f30a7e036c25485931eca15fc358cd0d194e0ec470c42a79e8a14fc66940b18d0e1a2c05283eb1e6e0cfc3c0404f814a52ec0f5808900f21a2c344804f1d1a3cfc7a98065046a0e5c35880b1054d1b560788495018d0a9e7a98f630d161a241718ead0576038c5b982a716fe1c9c3ed86e1018e156c7ca92851f22124c7c246b19ea60e5c79f806500f23a340348f63297607ac345868707d63c5c1e780ed01ca03cc02584bb095e15b42b985950daa020c0b3820f0d621c3a36ac6530c9613246f544bb98de31f43438f950aa6164463840e59ea63d8c34586892929013e052868b0d12013c072928502061b5475486e7011e3aec0819285014a52ec03c8e8309764a1c11a818b00d6023c1cb81eb0112057c00d810903521c243db872b27160a9a373c397014a52ec0f580890d161a241718eaf15a20aec0718b7310b62de429f846f1e8a031c11a86e69d5f01e49438f831ced3aa61cb8103250a01e434586891d0e3da429f88c9052e0b7c7938b73057a4c7475346d582064a14a5d81eb00f21a2c3448e851e963cdc7ac8065093614fc36a808f1d751b5603c8e85032a4a147ac810301123a9407180c70dbe1b8437287d90fb61edc36a87050f323aa411285730ac23d5c27e8f509d53038c04481b3034a0a5c0018ea101410396052868b0d0e0fac0728f371e723c2c74ec3971d510396343868b014a0fac02784a929761a24032833f0ada15c42b984fb1d3a03e475983971d7e3b0c99e8eb11d923ad4757831b076e03945bf4ec989323c5275ac235072e01940f58089018e0ddc37086e31da61f6c3e487050e4e1dbc75a8f149d8701e473f8ea9879e31dc7548c6e9d7f0294027833f29761a1c34583eb095215b42b98e9d01f2023c03c86891d0e3aee02593749d6b518c1538423056e10b49d693c89d6712a42b685730d0e1a2c1f594bb1e963c341e780ed267a3abc0f58089033a083438887b70dca52fc0634e9d80ca07ac044868b0d120b8c0ed8be5072e08d474e84871d663a7c15d80e316f20a9c2378ee89d670e5c2438eb1879e3abe63b8ea988d631aa74ec39700f23a1c7878ea7036e2a9415e82971e4d2f960f580891e963a9478681b701c60f3c56ac20d15ee2bbc388846f17c9145e37280c6867f0194343868b014a0faca5d81eb01120b14169833f072e2b54669853f1e3a0f3c0768c7708de031c37087db0e0a1c9c28b82b9052e3cc2669c6870d160fac99e4ad59ed2180e29f933c867f025c343868b07d612cc7a58f0d28fe3e2a169c68b0d120b8c0ed82d3072e0cfc243853f1e3a515c759448798de2dcc1e782bb1d3d0cfe7878ea71ed206dc29f8ad885a73d2c7528f0d1eb206dc1e7853f15dd0b1603c8e851d0e39fc943839705a5013e052868b0d12180c0278f37072e0b1419f80b181ca02c219fcf391e6e3d04345868905c63a8c24382bb16e10b160278f37072e029479c868b0d0e0fac78583cf18de14fc19f8f44809f029430182c515aa334c02746b989221ae2058c04b011e03ec0584deb8b9e) (ReplayFast.packedGroup 6 0x1f6c37086b9018e3a3c24d92851d250a9e03c82b70576501474241cda60e01e4743931f1cf639fc0f783cf27ae39e4085816900f24c1c73d8063011a4cac0d982090e1e1c443e487b70dee1b940ad80c709f6123c24d85711d25029614680a4833702444b240a580f2029423840e58caa0cfc27940a5809e0a6405240bf80c6019476b40a5a60e01e474183771cf5013e03c804f014a0a4473e40a5809e01e4072804f052207341cb819b014a013ca0782a7017e0a2403c8e870d161a2474082df05890b26036815e817f01e4943928f017d0a9e03c8e871d1a1a1c3448e9706424a1431c8312839b013ca07807905223a120cdc28d009d0296052804f00f203961488e88814b1a1c34580a507d6013ca0780790d12066c7468f631e2e3d4c07283cf072e31f463b84bb039a3e642fa863518f10736025940f0d161a24257945f039a0a2c16f41cd81fe4d620cdc04f014a1a1c34583eb0522503c03c8e851d0e3a7473f40a5809e01e40e6804f00f2066c052804f051e503c03c8e970eea3a12052c04f00f207340278301014a12bc308861710f2503c9ae81eb054e3d4c7c887191f0a3e5c17a8067092610e406386df0dc61f643e4877f0ede1304a1b8428854f07ac0278879281e4d7414780791d0a1bc47478e8b1d2a0bd4248806707e610e49da40a5809e01e405281cd851e3a22052c04f00f202940cdc28f1d19029602780a5051e0b22052c04f281e21e414780791d0a0e5c0cd404f8d0e1a24052804f1dee3bf477a94bb011a0a9c0e692851dfe1244078832f1e0e18e430e8f071de2019403c8e7d0ca6192c14b8eef0b9608bc7359313077e332a197cef5250a3bfc07884911de2019477b94bb095e15b42b8857309f63c0477d83f3086e5124211830b273608d477941cd854e013c77e808d014a073478180791cfa194c32586890caa065414b833f1dde3be42e08f011e0a16bc77d850d0b9e13f46fc41cd9e06514477b81bf1de20194a5d8ef500f239f477f80f10daa1b7c3ec877f039a0654782861f065d073677b81bf1dea019478186d50dbe1f6439980f1079a073419442a7809e3bc40328efd011a029477b94bb1dea3bb40f283cf01da0a9ca368f070126127423b9302854f3bdc77882a709323bea153c0ed03ca02343018617039a0a9c77f460381da079403292fe85a7024c93d42a780ca12a4308830b28a5073630f8f04809f029434386890112013c7b98f3b1ebe07340fa82d3280e0a9c94294f90c7203c430186b50ca6192c2e994ed291d180e03c8e89052e3ca4258c22f090d0a9e15382d383ea3cec7af80791d120b4ca7c8f7709620a5c79444b1895e15c427d849105da01941178f7107e610dc763448785da1216032931285a73cec04484651ef2126c29f80791d12194c3448195052e0b4c19f8f6f0b82521c7948f5f0d161a247a682df05722efc2d78f7a867f014494142d39ebe01e474482971e5208bc17680651eea03c498941cd809e02940e68f72854f3de429f86b51ebe194c32586870d1218d42e58f7b0c36389a0e6cf5f1e223cec0e680791d120a5c794822f01da0784176806501124c4a058c30b0c29013e04480a500f207aca5d804f01620b4c94282a71d1a3cfc7b18f991f22019424b80f10c3a031c36f87d90e661dfc19f8195065f03ec034822304564e8c2b9832e867f4c947b142a7814a013c05882d3250a1a1c3448639054e121c24284b10ca6192c2e59373067d12c6329864b0b964dcc6994487a97607ac0448f6d1e923e84032849101e2031c36f87d90efe03c403c8e9701f601a40ca822304563eac9d185730c3e0cbe041842d09810a9e3438689250a18e4a5d81eb0112194c32582a7090a172c9b9832e890b1a1c34492850c7207d4329864b29c2172c7b586190a7a389a189c0791d0a3a3c1cb85e117cd0a9e1e6928500f23a5c7b68f491f4203ec14b849101e23cd418982a71d6e0adc15c93c91eba0874258856c867f332c1d88e6a864301e4742928728d23a4a169c04f014a194c32586870d120b4c7b18f991f2a1a5431a85cb1f2e186c73542d3814a02c4027832105a6194c32586870d1218d42e5944b1f4e186c197d40d19950c8603c8e971e9206541bb8eeb00f23a5c034864b0caa21b2189cf3501c60afc15342d39eda3da429f8484858b0ae45b942a79e92019498140b18d0e1a2c05283eb009e52ec0f5808900f202c47468f3f1ec63e6478b8065079e03b4162809305a63e5415383130ada180c38887b70dca1ce4063945b28550c4e24786f2854f3d8c78b80ed01121a2c75681db054e06dc06c8afb15ee15b42ff857318c10b4e78b8f9903d6022497a8695018e346463e86df033a1f64385820d0afa3e4a162cf631e2e0f3c03c8e8d00d23e64343868b07d61a241898f5301ca0e5c04780f318ee31f425d80db0bea129c31c8c7881631a1c34580a507d6013ca5d81eb011202c4162832f067e0b4c7858f210d561b742b6857109f6121c190868700f239fc079804b0b2a01a4329864b0d1219542e98513031a020c9418297099216ec7898f1f1e1216bc72946dd80ca511404980d9094e0ac478c82b701e253aa355c6530c96174c29e8d10890f0194a2281eb0112121a169c093297607ac0448079079e03b436e8f491d061aac169856d0c061c443db86e5274a031a169cf490ca6)) (q (ReplayFast.packedGroup 6 0x480a2adc55b0bfe1a5a774c3bd25d93b9e08a81ae9dc717d434c4ee189e63b7e32c85ba9db71a743494ed78bd618f276ac6850c9a16f2769c74706c125fe0fa8590928325fc4a042c1810e022c160497f8a8625fa768c6a5068618d2767c4e709ed3b3620a84f89d971a9c2c64ec98d461a4a763c6a309921652762c34d076e0df2761c4e709e93b061cf86929d7f1d541a381ac8bcf17d42f34ebd8102118275dc7cd0cfd3ae635286929d6f168c2d080349d6b3ccc1e9421b8436036a759c14b06e10b0618e82c09d630d3c1ce4eaf811a022c7534eab8e6a19fa754c4a7099e036a753c5990bd1002e032877327664c649dd800b27193a8e07c8ea180ae4c8274fcea103d23a7a750cea1226607c48cb4ea183de07ac0f991369d3f07b40f591669d3b0fcc2208e9b884a25f64be8074918f040c4634e97807e03a422680749d2b00fc21a84251d2725f4039460f8952183a748c0cf019a1842665c0a11996082a747c121035d061e0c393d29d1b197c11d80350b4209e225dc3cf03ca12ea3bfc2b904621dfa745c05726b13a261f0822a9d0f16a432f4e8581160bd499a4bc3888201dc5e1938c9d07015c27c4e8189ce13ca73fc05326b139f62c3822a9cf70f8c3494e7980b2044c1b78e77830e053a6f5c18b044534ce00b93208c6301ac06d462f8c6218bc3494d1981be00e40384d15875217b41724cd382260592665d3d50e1931be01c81b7097531869c6801308490b8625782e097f70c449494be79cc6082a5f2c34f07312f7e0dd813297830d843a0875f07a12b562c1820a95a30c4430842db819a0f1a16cc2db05b21a4a1efc3df0d2528be019841c8dd7056c9a886ea93931dbc99749c1805e09e24adc38b07912356099886d85fa1aca42dc6bb0e7d0b86188861285bb0b8434882dc8eff0bac9ef82a8897b1dfc25e482f80aa03d416c81d501591f8607a93588fbb0f341e147db97c601c225fc2bb05d6022c3db8005097d1f663b183d287f70ff41fd865e8fa3015416d93588f931d2439f47c781c6010c15f87b68f83150c0d240af80a602ba3dfd3a908491ee60f69322897f0bac25f47b7810e4dc23d9c66727e11ec604694a48f570bb4a4c47a983d24b523d1c06726c51e7e0f1934e8f3b022c9fb479b892a50a23ccc54f12b51e4e177942a8f2302345e04565894615923c7c49b26a91e360f1946e8f0f124ca50478585e63d3a3c0c451253901d6030807480e30184038407780c201da039c06100e5068e04481a28553022c15441a5811206920d4c0890351109e0338426884b019c21240a1810e0282211c067084510ae033842a8853019c21441a78112069a0adc06302b511ce04684728147021c05140a7810e029a155c08b055511e604684788efb062c16447018fa21c023a6c7d10e991cbe3ee872e8eeb1f243c646ef8f921bba3b7c7d928b11aa63ec86a88ecb1f643d947638eca1d8a3acc7650eb11d1e3b2874687ef1e7c1fb47698f7e1ec23b3c7bf0f451aee3f086ba8eb71d6c3d547318eb61e72395c75b0f211c9e3ad87848e431d6c3b447198f361ee238ac79b0f5113963db84e48e231edc3cc47098f6e1e3a382c7b70e211ab63ed86ac8e071f6c38a46498f8e192235dc7c10c9115363c9854c89cb1e1c27243f78ece0fda00ac6bb00291ace35980148d5b1ab400a46a98d52005225dc0e700c212ea37cc36f00b206440a746f781264ac205ac08f016911fe04a847e850b01b414242b581260ad2157c093055d0ac604982b0855b024c15642b381260aca0b1c06b02c505960358164810701a404140ad811e02b2059c08f016505860358160835702440d541af812206ba063c463018d06fe0f581be8de7061ca0b46f18cde4b6a373c06d24c11b9603c8e968dc701e474946e180f23a4236fc0791d1d1b7603c8e8c8db301e474546d780f23a1a36ac0791d051b3603c8e7e8d7301e473d46b780f239f235ac0791d111aae03c8e94815f0744057460386224f8225fcbfb0551057e035818b02bd12ee4e48070892301ac0c1931a88ef0b0c3a287bf0e6111c6029932088df03a45ef446d87420b7a1dfc69f065f19c4342432185de03b41e7832286274dbc39342c5809603cc99040af811e03d405742a7a5421c2213ec10309a907362aa8bae83631d6c3be40c7a652013a052c7d90e05013e052804f260e01e40638e8d1ee63b8414883771e7d04c604380e3057e010c05040c7a60e024434586570d1202340e68291052e02fc0639315032a4cac17381b3038e50141b884bf02620b1475081b1079a087446a808d03de09f4981848f093615b41bb8f4484fb038c1bb8ea28363192c3438685072504c605f8ed71db63b5474d8eb91d4208bc071804101424dec36c40c7a60e02fc0cc80c70d9a3cec7888f5f1e52078c07692bf045e0bb404681990262042408a8ec5008a4c4c13e846d0361031e343868b07d602340cc8131267a11bc98380bf29760a9c06383771e1506c600a86b70e41031e04881b1022a4cac0d981ef29764c1c05f82c501da0f3c06393030dbe0adc3ec94050e1608240b48ebd05723b02162d4211e710a9e9838ed31db63b540f280ed079e4c0c15b82b9280a3b620e6c0791d123a1c15382ef03990a9e046932b038e06cc98a930700f23a1c73d8f471cee39e4177806303de010415380a10dae) (q (ReplayFast.packedGroup 6 0x3d0c1c683bb077220b4453886f104e3d442a08870904f21bc1c0885907161fd404888271ed204bc0ce90ef02ae3b0c43548a7866e229a457c54b0a8a24ca453cf6f0742023c04982e305ba17bc12588a71356271433383530b320e0445783950e8a1cfc3b386bb0b6a22b626e93ca914f092c1c583810cce233c3e687a10e820e544568f4f114d25163b38744919f19f42ea8811134649ac4a2895e905b0ee41c683bb011e024c42f86671ede237441687cd0cfa175419b88cf110b09ac16e482d8772217c1c683bb1eb620b43a088849edf0e840478093067a3d7a442c38b07021fe44428f6d869a04bc1b14f69805200647b0c38b0702053a7adcf511ec2232c1258f5b024e0dbc442834d06ca1d1c3eb928107161fe27adc3a1102b023c04881dc87730e341dd8f43077220527a8c3a3011e02447b8494589ce20ae3398512902b199c04a80290032024c1c583810ff222141a68815029e20b409783630e7e1e244648ec3118a148c0ab84df0a1243cc87c853f1f0d2056442834d0ff2023c04883a31e6e087446592810f9a1d047b4836287730e341dd8f43011e024c048838b070220ac1d18f3707ce0f7410e88151f120e2c1c083a31e6e0f9c1ee821d102a02540478093128a3d441dc8f5b057e42741bb90c49eb745541bb91de87730a441dc4f51811e024c8f882bf21950ee60f583b91ea2433c86490d31f6e1ec48664f51857e010c81791f923ea037c74e91f28e33127430287190e4925161c5838107463cdc1f383dd043a205404a8093128a47047b691c5237e07ac1dc8291239240343d891c2928b25147a88747072a151c44a4f518fae4a042a38804928b0a241d18f37043a0f747b78938902b023c1508945072e3dec40a494585423ddc40ac8ad102a264c1ca92e1250120ae1c0838b1e86023c0488f5107ce0f744158f5b05423df47bb8f6305123e0404f89449efb00a400c814f011e06741cb8f8b210e0aec88f4f5b87ba0f9c0148019029e023c04980911f1206747be8f8b21060afc7ad4f8b901604bc44d4f5b9eb6446c8898377051244527c4d0ab2262463c8c88377057e463414491889057023c049809110560d4c7c48f8b073a42ac8c78755057e0d1c1ca4f89812a024c42b883f077a2114150853d23f93d461c583811e863d447c48f8b854221127c4c7f3005200640a780931f124434879817122393e263f980931f1244e40b691a49f1305a40bb91589ea300a41c580190702053c7a1808f01223d5c1508f511f0e3e2484c90a502d220527a8c38b070200a400c814f1eae0a847a84f8985760af40e0917f052645ea7c3c08f012241ec15d82bd22060a4c87f4f85877a49ca7c1d0e1057a475a7c0d09921520ddc8574f7d811e024c86481bb22313dee15e82b921a93de63e6874107293dde0478091057a0ae48564f75a17a0aec8e54f738b3216ca7abc0931eae3dcc0db81bb22193dce7ab808f0126420c0da90b49ea33d444224f71843a076a7b7c095012625dc4cd89929edb47048a2837723793da609381dc9eb73d6c7b383dd21e93d967b2817306ee445a7b3d0ef20f206dc8784f659f9a05cc8914f5ba1e60e5c87745e98cda1f121ddc8e1077617a442a819d1311266e150846b23fa455c1bb91e08bd30e8c79b821d133615044c444678b320a8423585e88777023c04883bb10aa0e8c7ad8f6110fa119c047809301223d8c4e382a121560afc8c74f63811e024c04890a723120aec8c54f5b870222cc1258f5b26713d861d1808f0126024416e846787ce076a1ddc3bb08ce06cc04780290032024c048838b070220840a788b3025e41ec87f82bd2201119e0d9808f00520064049809107160a4c1c08821029e22cc097907b22060aec88043bb86a621f47b183b907760e2c43e808f01263d84410887d03661fbc1e68095011e0214014801901220a4c133814f116604bc4e3894f20f64424881809b08ce4c0a7b1c08f01260e6c3aa8347066e0b741258395070222ca7b0c33705b93d361d28f4c9ebf17b41714f5d8ed21d5a7adc3bd13a93d5e0478093012242ac8be81c122013d561de890e9d3b126474e4f51833a260a7a7c5990baa16ca7a6c26705c93d2e04780911e5f3cb47974f43805205947a18ec29e8f199c7a34f2d9e5a443c0dd90b69e934adc3f24f2f9e5e46027a2cf4506f93d1e1be867f1e8b1b143eb4f438052061a7a0c66706a60d8c79fc7c906f93cf60478091042e076a79dc8f30a8623b279cc66706a60ebc9644f37811e02440ed4f358e021f92798c4151d013cbe88281c1215d3cb60da81b7210d3cae0dd90ba848f154c4644245848a091c32f4f298d7a0ea4990447989320fcc21594af08f11aa6032822f0d513c9e24e83f308553c8e0888ef89e43023424d876e9e3f0be40f993ba9b1317642ea8d888fbf1f7c3e54f1d8baa16dc78dd2770cf93c6603585149e2f16642da4f158c463c4e36087d29e233ad49344f0f89ce144a786ce9308453c2e848817320f11cae39586d29e13040c07a908e834707a408881a29e0f4ff40504f058b0e134a781c04702653c06049830901b53bfe09092be9df71ab43654ef980c64d9a383c10b037607a40d1870702b53bde11882bd27e90c4e175832306264fd277ac4a108493bc608d81649ddf0c241e142d785ae03dc9ac4eed868e1d82775c2a10bea) (ReplayFast.packedGroup 6 0x13542108009087a11247f2900520a649840b891791f7a073c31685cd1026050442181b7035e3fe20e7c777039e47cc034806b1fca01b481280d506ee47d20e7c06d2349002621685850eee002406580d709aa01a49308fc4801301b4034902d084201a443a90630eee10b406580d709aa45e494480870b0e01ac034805f1fda402c281817103c603840e7862d20ee0bec2508008839f01a482180690b0e402c070806b1fda05c40e7847b1e4521d6034906308624162004cef900120044215442180d2417c2109055086641c2210c0690eee1614065842d01ae13549308fc1004e005c20e87770b0a49ec1b6858700d2401c070806b1fd2078c011801708420adc1d481cf029e3ff40b381b71996010c1359016884301b4034902920be161c80380e1010e01ac7f481e30842479431685cd20e60a4c43a88a905f6128480b824d0909108603680692052417c070808700d63fa40f180d5004a0bb421082bb055e40d2210c61700be21d498090ad084149ee034905f085a1a4c838917908664152930c0cb002e3ca435e92038bda1a4a8fac3c3208d479603491e49e4701b40358069087a3fb4816900b20d2400428182ed03c6023424c8f228eef035c0358776a3e70dbc011801725120e8c8f4c38b029d4796821903d087a41028f0c66723bf4d1c95e51d785760afc806512d857a40ba434c06920c241bc21e9074818f035c034802729f6031c36e4421884221a2815d12d2056460e21d8441230540ae880898f01ae462c4ac856f2055472e3e691c38e824af2896c42d01ae032c03484d3238644b482ed12b20b9470e21680d70196134c034912b20bd44b60348780a25744ac2288453249d44ae924845524953f467e880691f9e440e895845522513f467e8843f1d8644b406b85709fa33b0c0348fd5085a440c7e890ff1fa53f46034806b1f8e3f447e58fd3234305c428188069fa3161c7e984371fa1440e0348fd500d63f1c88091031f963f4c21b85031fa2161c4ac510380d201ac0fa8196a20310b406b80cb00d215cc8bd91032202134c7e840098ee24ecc94c93bb0012056a880c57322060e3c8bd91a1085a01a4880906aa37f167c2de51bd8cb2193428951a580d20a6a8d0c5250a4e20740a091918a9221428c6c96b231719cc7875183885a035c065843f2305440e8bd842d2316440c22a91012491440e21680d70196134c9254eb9a2063ae4115518b887e10b422080d7019645ec8c1c4d324b117463a083668b9b174432685cca2fb10b488050b9801a10aa699c0cb1a6542c68589183037642e2858c1c1036a42c28bdd17d08a611448bd924ea31305bc87d50ad8ce642b28c0c6630d2d45f68bd838f00d245f429285270b0614644b5881d200a45fe0c88ec2a2fb45ec034905ea2f710ec21c843700d241c28bcc027002e17ac20e5157a83211ca8a0c3b125d144e60f48f22a26f008c95f513181aa3fc61ec83c89f671d041b04fb19f623ecc0dd8ff09f6307040da8fb09d37004c0028e9aa23f17ac2dd415382aa054c99951198bde1a4a368c15722e90e3e88c838f0da2444c034906f08764932368c38f096644741c89119019601ac3ff838d045642d489f91b902ae1b447878918a2330e3c2598391223a446433890fea23b01a422f4bc1869a2f0274ac3ef1d29446e3388f0e90b7216c1b0438fa2260e3a88ccf0f21fd4456036806b00d240a48a7816f234143fe87f911512b2149c48c51158a3a148449250ff901a1ffc28c88069e1f01ac78746d181ae19c42b7438f871a01b41c791ed00d645d406a8377079248ba1c7c38f00d643fc8b9838d072240ac035916d087e032c115914101ce05ec035867701ae032ca1c91790da21c5426b86170bbd43fe1c6838f0a0601b48f480d506ee0f2490f502b80d601a48378feb0a0641821c7c06b0a2a0354034902b222a41bc1c783c921fd0e3e03580691fd60e3c403817121fe0f748045115871a445288bc6110ba14456035851512da0354477911507920edc8b3511580d61454477895901960e441158807040e05cc8dc502b80d614544b680d500da01a48f6902b22a205cc403838f11de0f241db91e4a227035c2b65103819608ac1d18224a203035c06584d2a1ff01ac0348feb06ee413287cc3b725a243561e890cd8ec61fa2864c547100543163a08362a17b092c85bc315053542d649287ff040e239a857c377236142b603690a98b3e173a3d1c7a32719429e0f481eb2591429696383d2a133196432e82489f572c9c28d8b3c9f5308bc9c7404b809603cc0414fa7803e009c01680331f4b499c27b4fa3819e033430a4fa187f253ea7cfc53f0351060e0c181608c77016c22f841c8c6f18dc346863a9f3b06cc0ce932b1ff53e6e75a8680839f073c7734f9987523e5e9d581da9f2b01ac034821f032d3e4e03581610052036a7c8c6a7253d3e3e27c84e908393e2e2cc85b09f1310242ec85b09f0f1a4434693809f03198c33d4e7f8d22076c73f81d89efb167c2dd441986b604ec1b844118822106401a4f71876e0f4a7b7c05701693b4e2cc85b30f4b3b4c3d24f698e820d927adc08f012617bc13a82e49e9f023c049833718df099c16e49c5882a11724d5c7890a11233e25a8620914f255c4ae855312e121c60f08c6e90b322bc416c83f0a8620e2413d26d0d310eee2f586928773)))) (q (q (ReplayFast.packedGroup 6 0xde6023918303ab011c004812703aa140c1bc8ec312b21494216877721fd0de602381d5086e0de4004816d0a06049c7618127019601ac0348023002e201c4aa8197042e20ec0d78f9d1ff61c1c9908fbe86f300240ea816d008e140c09383790dea1f6c2c382171e3220ec2a289548fb73b0c4ac85250eef0e444b546f580d6201c28a854f0b0e1f6a1bcc16d0a06049c216806b00d2065c40385150eee0de406391370de91f6e406838f0a4a207237ac12700d23ec40eb87f086f3201c0938ece83ab0de40348009024e01ac37a8197200e01b481486e1008e10b41bb904b03aa41c42199055018e3f040e087f12262077a0eac0690012049c0358197200e41ac0ea880d12d2165237ac04710d210b406b80cb0012011c1bc84d3019601a401180170b0e3c648378507100e085c41d81af1ffa06ec9908fc086f30024093837909f111be09384f886f3011c216800902ce01a40b4900710d201a437080cb08f63f44832846f0b0e162c78c906f20e6141c11181cb06f23ff2237cfd101ae032c75c84d8818f3f4406b80cb002e134c26a8f291d91017e0f8850702b5011e02380090dea40ac3ed80c70012011c43f816b01d210b406b80cb00da017c895847b199611548f5924705da11bc3648f0517ce494a665c16b01d2035c065806d00be479c92282ed08de1b24782924d17cf07c4790487f80d641623edc44d008d1f4618e83d68deb1bd42168fd722551bd6093842d004e005c226841d09ea1964375c2930b79031e02380c7236a11548d941d58ae60752063c0c7199516160738be6818f0354035858503c607948b18ff10b0a078c03581e722da011c004817500d21b64093842d22fa4a240638197215a077c3f84585885a035c06584d3008e00240ba80e7007616142c4c7db0e1d16162b98047001205d40738023041606cc2c281af2161031e00480470b0a07040ba8127085a031c7e890e308964392063c06b214201a436c928921ce065c8728f19018d16160d98d32818f1404403404780d20024063804720bd07562bf917a8393022c11a86ac808f01a40358fe502da049c01185851f7a011c7fc81af03921622023c06900d63f940b685851f7a032c00b932100d201ac7f2816d021607a40ad86f510fe4cfc2c28fbd024e035c0d98133034a011c022905320263e8482d853f20c207542c4c1971d86201a0eac0cb0fa201a436c80d703aa1a4c2c48ec30ad11616034806b1fca042c89b8ff903d21bac5ef40c780d216140634bdf80822f7a2c2d10100d201ac7f28009024e440c8028169220601a40358fe520be065c280851f20c220742c286852253193c27a510380d201ac7f2858720c2140482f510180d201ac7f2905f0a02146428f838f132d42b634680d70196498426a507780da19cc2e74be782de2f9c0384e7b8d9201c21f4c3e91cf521d60e493208fd70a8493143798a7e25520e7c6650cfd00260048cca818f4a9c831400980d621d41bc8441087e45dc2168009018e21d403c917d06f210d4220843f20ee153c78c9243225e48547e881cf0fd6162c0b791baa0ef01b48f7437990ea01b41bc91e708aa47aa1bcc87500d60de482cd16b08aa45ba815d20f08aa48421bcc00910ea45f403c854f085a0de40b9816f225246cc0e78fd70b150de643a800922fa153c78c837706f20dd481584550a02201c1c8838512d64b8c44b502b80f210b4894921d039e25a43498fd79fa211324b4c0d50d4e0f223f5c49f00be07c428387eb01d20bb43b78ef90d92000c0384875a2fa0024034887520be01ac7f4850700da1b842a78fd7039e3c642169071086641544b18fd10b9a1a4c2c5862b0d3e416243ac0090a9e3f5c0e78f19085a01a443a8fd112d210f435586930b161a7c815496980d601a436c8fe520c61a4c280869f0d4625a243ac06910ea10f42249052839f1a3c0e785909faf01a47eb50738d4e1a4c1f28590818f01a406390731faf3f3c7e9843d1fad41ce063910320bb110421f912e818f00240638ccb0d1e153c21680d70196073c2c884d2818f031c665486980d240b443440c7818e10b406b80cb0c5e135282cc0090a9e3c64035806920563fa4838850712d140ae004806b00d213f421e896b12da402c7f687cf23421f341c28741257a225a4b4c9690bb625aa226c44d2476115491e444d889611349274f23886a110421f9242999701a4665878120ba10f421f906c9997332c791912a999701a49539070858f08d42424009a0560024163843f19961104036806b23de45dc1bb91312461332e665902d087e110421a8079085a1a4c7e89242a05b10fc791c44108764962163c009225640ac0048f23199601e4216806d00d6161c816916b23ce46cc073816f249e113491d8fd10d260b1c9078377243a0f643a786350b9a494430d89b4858f0f8c14991d9007a01b48f380d5019601c43649343058e0d243168fa924a10b1e163920520870bcc357502d80121154225902b199601e4216923d1fa21a4c8169131244140b6035916f00da0ddc8f54fd181ae032c8bc84d49997332c89585851e47493422a9252999710ec220843f24b6161492c400980d20024953906300d221a6953907100d24a9c21b906c88431f7c3e741cf8322008c00b836d03a6053a004d02b1fa221a42c385850eee440421680d7019601b403580690046) (q (ReplayFast.packedGroup 6 0x7729d6c05105354ea613885c288ef11dc1b053a5869a199c1bd450f8922143a9d1c0090ffd249600489130a8e24927d0c4ab1f414e8628d8c14a73f04e427b539d8b9e17241418610a737151c6184edf89e61a3476f4a0b9416283c2918c38a7330a4c1f54a0b8a52146c5054c29a73230a260ec5db18391bde2fa86f6a733151c2a08c26a72f14a428d8525147d4e56064822b1e6d48a691485230a563552914ca430a3e298a8d5d1ab2456160c8d751ab8afa15ec8d5457fa35a48a42bf922ea133092c84c53938a8e33f29c8c547149d4e2e17f82aea713150c70a538594e2150c529538382662ec410553818bea46029bfc5471b314b7626e864725b94df62f58edaa6f7137427953799e2a1f3a86ad0b1076e43529bbc5590d2d4b7696e84f6a6eb092c9df537382823b329b8cbbd0a862e8a200c4010b754dbe12985d51f67198c7d9506b87f211fa6c6c4e720d535fe6c685d50bb635fa6c6ce590bb236329b4c25f24cd3ece3e78645a4f21f343228fb28c8319043d25367a6ce151c2a08daca6cf384c2a18db8a6cb050427c52f58be618d25a0d2f516814d8e2a38d4aa5eb152497a4b419b72152c5a0535f8a3614946ad535d8a8e15046d4535b876e3c929abc12f03f641ba619cc4b0a8630ca6ded3570a8615046de53579c2e151c6d85355851e173270cce210a8238ea620c5590aa637d2614cc290a8631026d9ce190a82151c6d9534f869a4b9270ccdbf0a863862686d34f19e6150c686534f8a82151c67853499b6a150c707533da58a355a91cd26709e5113e2278449087a48e299dc51f1bd92b36566854b18654cd62028f1aa65f49dc33d532980b61072993c12725794c962d1825f0b794c8e2f58f7ca63b19cc32f4945928a3c5a5a2d31d163e151c5a2531d8a9615246de531b81da12c2989c3b7262616042ba83d3219a4b42989c3b724d244043e58579261349b49684b3d967a151c2a48b1695e34c14679854b15e14c162a3854915d52cf66da854b16794bfe97f8dbf0a962d1a97fc5470a922c8297ece3d0a8e3722562d2fd1852152c56252fd8a8e152455f4ac79856152c56352fb80b213da94ec5eb25391afe35f867ca5f30edc5e052f78c6e1734147845e9e373c6c7c552f58a822cd275dc34d0f863aea979cbbb02ae280a978c4c90c6d1c5638a8772928b25141b352e1a1aa42c296fd41f0c794b5612991cba39649a2394c34d0e5219fa38ec3450e394b2602a80b4a5630c5431b52a7843e1642950c253253f0d341b0529d8d3a18ca949c24b237d4a3e1298366a51b1324319528780aa4c82941c33b05bd49ee18a82dea4c30cec8f2506f876e41ba928c2df05c618f4134924581f24c82908c2c505cd483e25284ad0c71481625294faa407132487351f3867618f28f5c6730b91479e22c805108bd1f663ec87e8a3cb09ac16f51d9801224928e5c34d0e5140b61d0902ca36b067458245d18ba219fa8d2c6670cf546862ea85d9183d460e2ea85d9161545f62928529148945ee09a8034a2f307ec880516f8baa175c6c74eab8cc63aaa8b6c115029d44c6292851f1be144ae1d78f109253002449448e78012239a881c20322030edc7884f05805e00c478282b4a1ff0d341b250e78d461632871c33b05cd42c633583b70d31090e1218be4a15b06b497087ce9faf3f5c3f250a1a5821a62837c743257941b62cf87daa0d719c428647db8cde17222e8c5d10f991e063ed8780a0b33bb41eb5053a4da3bf2816c33705cd40ae06a8034a05317d49794ffba39649a23f3c7690fce1a627f8c2031e213f5e39a87ce911b00244464fbf84d6170a7d8cb0d0baa2c2a7cfc66324f13e7618586349f2b02040cb4f7ba5961a627bac30b0c213ba63358ee89d0b07ac74247b781c61eda791cf7b1ee93c7e0328f1e897f038c25f4e8982023a225efc10d17bd072603281c8889b3c8c2264f5b83da3e7a794c4a1085132ae3518caa8f3b0bd43ce479b81de1e6a3ccc1510f311e4e07687928f2312643c8456583e615923c7c0670f1d3bf61db92d09de703e479445d38112023477e808b1de6503ca4486530c96174a795c0d5004e035ca7d83cb009d3c861d28f5a926315042a389309e1b10742794f07853218da782c0d929f53ae6044808b1d61174e2e989409d370eb47c34e558c9e1a126c5d4b1000200347864d338cb6173a665c0e90f452f9e1f7842692d303e4059432185720c823d1ce9b0f4521fe257856c836b06d4795918490d3175c2ed8e548fb71f6c95347818fb641b43c090708fb740b489547778bae17546c546fd80721bf2398c65f07f61c1e2d380348def198c9788696847f08fc37b46fd81be3c1c03846f582464afa306c11b27a5182e1d486a32405158e11b8284808f182c06c860c801301ac00480470ac610fc22091768ac701ac0348fe9087a3fb21bcd2df0d2d075638d938c818f078c0768ef880f30354065838b06910026023886903aa011c2208435087e490c023800903aa0de4216843f088201e406391bb02d644dc034812700d6065c0eb87f1036b07040da90b286f30de402381d5001205ac2c38f190ac6201c28387068ac7002409383791f2a161c78c81f50ae6011c0ea843f02d61104085870703e2127c283805f0dea23bc37e87310d02158c3eb87631ee11c1e0238441087e496a37ac5070eed) (ReplayFast.packedGroup 6 0x51e62f78fbea14f17bca3c41838226060a0a9c06302a51c6604687189ecb078485347b982d63d92166c0890f7108e616682388f7f1efc9c754e383c652aaa70c0052719416682c81aca9bf013404154dd874a1a4aa6dc10327c153660a284f4a99b17ac2de4eb59d6a19f2a61c12f25c9530618294f29ddb3bb4a4b52dfa5be18ca3efc7df1f0152562a992d0a0ab17ac74683a704de16f432d8eb2889b113482a949520e10cce19986090c6d520e327865102493a362f593251d1a0ea4135833b24c246fc2e185bd05ce024c32985a100ae02a47649483004651ca8ecc5a1082616ea746c5eb299a4ea474686a30c7a1af48e6839320570e8c10e8f969d1b17ac74691bf04964c8c20993a9299a4c94a61902b23b251ca815c0c929821a3ca374e8da75253342f593251d1a1a8c31a863d098e53642dd86590b4213dc30a813901a240aaa6cce8d299a17ac351863d098e18d49d493250826185406880d528e552ce2a18c969d1b53342f593251d1a1a3ca594e8d8bd65334a6c94c1124a52cc34393a924ce536c2e185bb09ee196c32681391d19536e2f594cd29b2530449293a9082651ca9d4c5eb08364ea2a6cc3a30d4a3b44a61863d043a131ca4e83eaa9af4cc402754d58cb213caa69c94f0a862622a66c2932999533e402891d8a4614ac48e4805900a150c40554cd868617ac2de865925860e4aa65c5c70cbd53261d1821d03bd53162a78590a9870e8c352946f0c7a086407c8f96a3b322344738929001224ac8ec83b727da0d348e5857d0e8551f620d947ca98320540a09394a8f3168c13185bc9c2f182415a4c41988251e470b5499a93234faa5fd28b009d47360a0821703ae1bd427a4137874e077c0ed8137239942861d890a107292ec65d88132a97b0ae41e84fa788263e9aa5dd4bb194e150c64954bb8a82151c64854af85722f928e6c0910069471634781dea17f42fc8e682bb238947de7d18636a39f3c8c8f890cb057e47028e3c095295d43663478634a18343048fb90d9057a473a860d0c105720afc86850c1a1820aec8e354b987620e6aa5bc6d7277a013a158c2ff056152cea378fa30c6952c61d69272847308e415954af87f200d2a56c47f0b420fe42e05189a94e44448c48fd2a957042c0ad54a9867a0b9aa53d4a51fd205d489f54a582d205ac80354a386120ad2a50d4fb009d0ffe1ff94fa8e871d0c1b0549d86221852a48d49117d9526e3358ec4a273141c89c5499875e3362a4bc3b107a5520e11e803509a60354a4154958866417aa49c111018d522e94f87c91d89483e907928aa8df18f4a4586349e8b198c7a292d8a24751bc891547b876e51ea9cbc3af19a948a69cb9228a92339cc1508cd8a91f16f432d85a10b460dc409b8034a91b0d641ad8034a8fb0e9c209947c8d2b4974918869524b5522e25484d2a90b129c26954838c2a18daa40c6a31d9218d43a7804ea4e3198c938547fa40e48c41cb919e86f3198c1bc547d829651d2a3dc3bd18f551e62aa8de8a8eb10641b883590069262e4ce898b0aa225b2a39d267006a04e427a546fa8de4592a38c3af144d51be0b5904aa7d74fac538855914c551b653e855114dd362e0338d8aa8d71d343f24117822e046432f5469819e08aa109c21301b5519e7bc87cea8cb047428954638152076a7ebcfd72301517e10b8ec68b6b199c2da545d8ce6172aa2dcef1032d51662a18d4ea8af4f4c2894a35946a055c68354559722150c5ca5453982e150c6094f898b323e22a28c5d518b9513e2ac9380988f31242a18c30985f30bc2a18c46a89b31342a18c34a897077ca24c0f91d15297653d854314b9375671785431ba9511e10b859498c7318c2eb8c20a88b16642f1491f8a86247aa21c4c908bd4ace2ac92b2a87f153c77e4fb384a63ecaa1ec6671e3550de1db83d0a86717d478a8f80a567137c959464997d6094c631453784a619ac95093ed069a1d1c29b8648a8631af42ca542fa19a1a623ecc3b70fb242c2a16c66f09b550ae0678570a85329fc2918deca7ef146c2948a648c8315049fb45b38c8216caa13c6590b9d1c1e2d28706a84b169c9e053cb8a462a22976c5431b7d3aae33192ec93570bbc078930290b73c9475587e48ecf26ac3e545b584a6216c26e8253069a0d843a28767279616d23d2c7a51e2d4fc69f884f6a807094c1a69402a84709741368034a84316942e7541f87920c44a0ec30d0b99506e2f985cc9b8f150c6e3541981e2187417893009d77199c75d4345868a133431b52778cf649dc7b954118cd619b46fb48278f920d8a3ddc8270f754b861db85f525c1503628b87110ac1502e2a18d9a90b70d3442d54079b3615646df54058ab23bf2a01c66d10b51c061a6866d0e014ffe0cc81d8938301644e053fd8c9e4b0a9fcc60126014fde2a38ba0a7e310142da4e338a8238ca0e6c55303994fb677e92c1253d11de1298476a7d7154c2aa8a60a42f17d418e92168fcf1f9c9f4c5990bc94f9696e87c29da70d341298ed2a59f4b3c776ceed06c54f8e3a086fea7bf151c6a353db819e15ba938d2710cfd27ee10389faa7b3040c11553d784de16fa13bc5f526f1051e0a3827706e14f463f093c980ae07729e2c5f52161188e18e8622a637079c98d53c18502173a9dfc28b08b94ee62cf85bea76b17ac8df53af8bd6170a3f0c1d90fc2))) (q (ReplayFast.packedGroup 6 0x219c06d8567217a2e828a4c82717561b845b285c90b9e17cc13d8bad069a198c273850d0a26153c0a8918128d60dfa862c05d04f1209e4138b9f077e2e8c3708b6507220e344fb8b83069a2eb41db92cf1d9f049c76148278dc22d947678ba30d3e1a143278661175a13d4093834d07220e344fb8b8302ae209c7624ecf8dc22d945d6834d07220e344fb8b8302ae0edc3b346e18dc20e1c5d546e1974e45245d285d50bb22ea43708b9090b7146c42d47318a523c42370c6e107022e0a370c6e10e62193c3398b9f229a1f9439a926b218a27da398c6e1070a27dc7678b9f09ce1cc2767c6670a4649ac3e5878917424acc5d64731a18a515c09d8ece8dc31b8432c86530cb619344328867082e1cc409d84f48dc3199c370914b0c9e19cc5cf852329b227da8a5cbad0b9217cc85887e50e9a173c13d94ef16e11b8620b886710ca103ca4692690f961f5493686c3229645345d690b10be6172c14086e124ce197a8a6c673173e2eb49ad8efd1746153c901514b80de02044fb914b0c9e19cc5cf8157144605fa8a5c2910b9d4526137859f0b7e4ed45d4913d8bb610545c850f789921182862c14509ed42f62a08ba29e6b3cd434d47958ac2069499f87949ed30ef465a44838bea3c6ca2284830c413d2614e8be4935712540f989aa9e270d0c35293b50c7a18d42e184a90c2a3e8c187829b0716014422b8082891b2c542a18b2e88ef0d3c15087a5091a11da128c2510729332e07884952605263e2fa94b107d60c549bc498b8cd6522a4b6c2ed199525ae3358f4925a1029e1f9849900ce02340f486e9282606c45bb93d508e64fd40ce80a6890303c4240495180c251da496c1f10a0252aa47ac093060e036a211c49907e6108a46fce8b03bd22d60b7914a913f03a403a481d8cca4b9a3b3c6691e923c921c7c03b12a200ec1c7892c8a0b470c3f1438f93160e3c06b856f113e19a401d806d00d6146c92691ed22ea14143b34229845220361c78671131508a645a803b11be08a42a48830845322d446f8229007623d440e85290a3601ac034880d112e201c41d8197040625b4093906e91bf00ec47a881d0a5222d4327896b11be4b143fd496b807614a428d92c3100d237e01d88f5103a14a43398f190a9e237c454806d00d2263a46fd2c51045207647a88b5007601ac0348f13116225ac0fa857d040e20740cb89d3024e237c77e899da58206b24b5c03b232222d478988f50c9e274c4ce896b0a9e237c77e90cd292d267601d851d2586207247ac8b5133a3c4c47a838f116201b403489d3131f43e485e93ec91eb26742a788f512d619bc338896292d73c644b548f5933a00ec27d88f5116a26747898391007613ec065806b0456263c1038157227d3c4e01d8907071e19c447785551219398e2a388ea933b00ec2a4899d0c9e398c96188289cc719844ce88b50c9e01ac034834d258608a497592e4933b22d44aac677072522d601d895112aa203445a803b0a3624b24aac8b512aa0de42f9806d116a19dc40685cd0ce920de2a48547106d265e0a0819692b30d3c1cd4955807620344aa492d8a8e24b24a8c54712a115de2bb86208ecf3aac1bb8767039d22d6406803b12b222c444b838f0aaa22d2104c0e70412398c039498b807625564c585550aa625524c7c8230aaa201a4acc38d101a0e2c40e834d12d6055c01d866100da274c47a86750b9a17cc34b87e50e9a0df41de88de91eb274c2aa896a913f00ec2a3894a9083151c49f480d81ae15b478c45698006056a01dc98f0076462c4ac4233a37a41da01dc03b046615a444f47ed9e2619f237fc16907a508ce4c7803b00da0d342e685f3133a08cc1bb86fe846701b44c785cd0be600ec27d90c5132e035c4ce856f24e21404281921f0466507a37fc23311ea42c4a3592ac8ad3055c1c2880c86e71d041a792dd0d7508ce01d838b02ae203201dd0c5132e01ac01d916b0a46147c8a686650466049c1b94233901a01ac1c2889f069a0e2c47a80691fca43dc1b181910e7e44f43a480e706fa50e41d983cf0d9245749a18293229208bc9c6403b80760e2c1c288f5113e0d3411984fd06e6049c1b1873f24da3bf44ce437380da13d432786590b9e263a119c03b070a227c1a6838b11ea43140b3914d132e199403580691fd21ca47a3822f007a0ecc5e1917680774534862899709f601ac034880d0a4600ec89f918904660e0447a81fb02962102119c06b00d243144cb880d0a463fa427d914d007644fc07394a7001219943f6889f24d64b942e887cb0c8e08cc01e878900ea14243648be3093e26749a18f1f271e49c201dc06b00d23fa440680090fda035c065822b07ba08941e6838107ce459444f915f06e60be407486ff21f600ec03a8be30ad245d424f8f1e8dff06cc0fa812703a205f485186ff0f8e3da28a6d14f00d601b48a690c5132e199427d80d7070a227c1a6837f0d8a1f5c33f84fd0ad245428a7c06b00da43144cb880d0a46453a77dcefb00e94316862838f0a9e3c644ac815729e1431686294f187222032862d0c5070e227a862c38d11ea059c065822b069a03540358069133a0f2433583b71d8a3f8c89d874b02ea4312a77c353075e0deaa76c5ed0d4a0cf431a54eba6420b9aa74c415223d539e03685cca9cb17ac20a8f7ca9c705a4a714147874e051a98bc6a7262d) (q (ReplayFast.packedGroup 6 0x1b6c382820d03c23b9c89a4211842206ac10486a703ea16442ca8b6506ca2d940fa82090356084446984151d8e16162f883e884730f340bd83db00ea459436781e50b0908460d58209038a2d941e685730662162410881f516ca010410481ab11a6059c02d81c50d4e0dbc0a7802f218a0a2420a85b915fa1bbc554869304722b4c1ec8b0113362c22108c1f516ca010410481ab0d4e16542c881c50e160842198c33102f605bc8af433186623f82385c42d06cb07d446984a707c508461b2842d0d4e0f342b98211102e162609881c1838205ec45a413181c204c43e386db01821616382820c842307d4469816700b603841e68ec11dce053c89a802f03c20834389873b056647b410843659f9205bc198c171208108467e7803902f616148ac41c1a02e05c47ee41ab83ea2d9437783310b1252dc0fa80e116ca07140208209079a15cc108870f0e1a4f5437783310eea2f7c0d586a70b2a1644253870b17c63b9c0e081271d823e445c8838b13b6275c4ec834f06ca1cfc4f5935305423ac44388fcfa06a40cc21e9038972306ac7c886a71d8201045ef805b0716053c01782b28d5300bc0a745898d4e16540828591094e2e420e0c1c1020a2e420e0c04301420adc09880871f9216240e08ff5207e40f411f811107e61aa481041ab8eea0cc437783cd0ae6071407082110e1a4f543878be3276607d40208b6503553f268af8fe1087e457240bc05b06de16e48f441ab8d4e16443488595094e1a248d583eb1fa2016c7e984cf0bd618a42f68f01083a00cc01680310ae213ec7e78fc90356205c01c80a09f930dbc89e4817812e430440b8fc89fa7129c3de84d49f9f16240e04fc9a03610fc8ed4aaf8a862aba5efc1f5012e14d240bc43d08aa475c81e480f8222056a3bac1c5066207d404b838b13ba14d61d18f9686631bbc1e68573038a0384108870f17c60824020805b16ca10b4207841522ea0e2c2b983cd04221c3c3ba842d17be07d476387130e764a949d986a70b2a3f247a88535102e51cc93a822d05d24e3454b832905060cc481045359ea20e8c2b9842d17be07d435385950996164429a880f28e649d45458331050217345fd83ea8a6b175429a905f22f641927e4c9e713da17541c689ee97bf3fb4838919120c51bbe35381f508f616522c4c04300e108263798040835707040d590148383010c098912d014106ae80e8f272025028e1d181da80832d940fa838b014601040bb9203231105d6830853f20b501060708b65038a025ca6480a30ae60f340e080410716084438786ef17be06ac9018fd8808315cc1e680e1014601040e281750b120842051c1f50d4e16545b2838b012e53240e280a31f9200e41e68fcf240606ac87d90ef02f607841044fcf83c605bc1044fc99d86480c7e98fce8147025ca6481ab01c22d940e283cd0ae63f240f0820d0e1a4f549268fcf0072028c23d848b224d49360e28b651d860e2c04b94c9249a480c7e9524d96ca3f240f081c50ae600e421f838b2406161487d4fd39fa63f1c0b8850313c1480e76184f509d605827e4cfc9220e10fc88551ed85760bac1915151a8760c8a89ad1511ffa05bc89a41ab835613d28f4c41d006247a28e1d1c3087e10f480051c39ffa11048cf43e387c646ae317810509a94646281852e9cef044c73b517b87e612642125175807201ca8a8c17b02e23f628a7c11f02c92e8e00d8ba296f72dac0d68b7aa29b43bc0b78fc8a293034c2b8513d80ba00d420990c4a17b08c415c831297530bcc0ea4ba5a5e6027c52f81571b49070608581c0974700c420e43fb806600c41fd41c183c605a40e080411762083a1fdc35d07f512fe2f084be96cb07d4353838b16c92e7e175832897230d0c26a4b65867e165256acb0f1606154c58049f18d3e1652433c0ef15a915fe8d5857e90cb046c0b0482781f608aa3adcfa90e461d6c2ee472980161094370c00d002612120fec6e11a4a28ec0fe8afa8dc31b845a381fb15111b86103820313e119162f58ed08b67018c032837e83ab07240ea446d8bda11b22cbc11302c11046208863f0b651046322867c86f3209c5d58379175217545d28ba70b3e10442df824b0b2d10464138bab06f22ea42ea913d17490de64328827175610445cf86650dc22d941bc8b910bb22e945d393b504961ca22cbc827175610445cf86e116ca2194332846f0ba1158e187856286f32e9c432882717560de45d692d90f9649b48a68b831742209c5d5886525b21f2c3c48411173e1994959838b13ed0de65d086e116ca209c5d5886508222e7c26f8bad0ab23aec1bc85970be61722432c411173e209c5d5851b1746148c4fb851f1722219443384ef175217545d28ba70b3e105476685bf09e6050c9b444ef8102510a208c4110ce62e9a208c827175610445c885d90bb62e945d38ba9264617ac9da932504e213bc43288670a5627dc209917b1d8513be20886e116ca209c5d58b910bb62ea42ec8ba5174e2eb433193b504963b3c2e84411904e2eac85e8ba9174e17545d2859f0b9e10449df85be8823453c3448827175642f45d48ba70baa2e942cf942510ca219c20884ef2291453e4138bab217a2ea45d385d5174a167c8a5c5cf051216f28a4d4650cbd42f65d3886510ce42f4303860901b6133403fc07f08bd42f68a486590b9a0a0c286834510ca) (ReplayFast.packedGroup 6 0x2448198fdd1ff102862cf866f229502062d78779048e1be41d88081052e023c04991ce81031de4123856d0df20ec47a180a1019200640d1886f01020e44041408181020cbc3fa886b0e5b055c2ac91668df31be405088828df30ebc4e5808f01260a8493190cb23e21d5415f834723824a7c13788b88adb034c068808f01261a34347869f0d3a0b8c2b6861120da1cb44e8888313960ebc18e86f88e5b26e443b83b101260c74775920b1326154c4c142478ef2034c068808f01262364396868d0d1e1a7c34e82e30ada232c472861111ba217c12392168e5b02843bc885f0e5a17ac46e831d1e86023c0498391052e0cbc3fc88c502ae451c8aa82bd213d1de61dc88bd077224040508861054223b47aa8095011e024c865876d891647f2396c2971da91be615091f08143023c04988848087010c0508299013216be1dc89090df2023c04982970b5d1be61d788e08b5f0b748e7887c83ab194469940a187220064064808301424b6c32784f31f92115c78341bba0fe16bc84440a180520284338816501a219bc04983cb011e0a6414b82dd01a200ac14280950126260446889431366266c43b40a18d0a0a4434f80a1132215044c041759ec614f485f4043808605d20d3c0d101a618520bac0d10796054e4d98f4301a2034c049861502a605d44e183bd11a105d681885e120a1054e068802b050a02548248fe706ee409a050c0d301a2445a04dc1b70415010e021809981a20f2a021c17500ce02540478085012602440218f430136028474f81531fb23ebc7ef8feb1fce14fc24f80990f223f247f7409985ea14fc1cb877b0ef206c4396930d0dd23d6c0d38099001e1e720d1c0d30ada0efc2b841539e86026c0f78067012a023c0428029012602440a990671f863ffc81b8499072e0bd40ea876d27662ddc99f93bb1dee068c0709019036606ec80486f91fa9075604a906707e612640168019084a10b4219841d20ad054e337850709b63634453409b812a023c042809301223eec8248ff7206202847f1809b2099028633784db01a615b204dc1e902220fcc24c85070a7e1e3c23c876d0ee24cfca2092991eb60694239815b05460a9404d809d02a5010e4ea81750cd602540478085012602441dc8909076e3eec8248ff72062126402188b307260d340b380a104961d0c5e093ed2916038417591388143010c0499031011e404405082dd11c23d0c14681d48087025482483f30932024c818808f1f760d7c1c28f4310423f8c0ab842b0eda1dcc38193192086408c144828d20223c8c021823104ad075604a808f012226247dd90491fee3f8c811901107e604441798235008607524c4c091072e3fcc1bb8fd890ab3edc80682bf205d05d67e9898901223fe4049903302ea238442a8fdd872e411a42ac0d111c20f1c0ce8f5110a93f4e0499033011e0e341c883871fba0a341448fd3207a0b7480982b90fe93f760488ff9012640cc06880190056409411a90430e362ddc7f0901304f20adc7ee4fe1812640cc11a80911ff2023c7de80d1057a3f763ce91f49fa700a41c893d31fca024c81980c9011e0a34144903d05ba404c15c815710d60efc7e9822b20093f4e0b8905e9f9f253c235898882eb034c2b680911ff202540ba89889f93034c06886110de2185276dc68f0d2247ca321c4dd0c864fc23d7c5ed1db51c0626f846b0e021ebc2f14fa18bb219947bfd32f1f15329e7bf8ca70a922b627bfc5450a822b6a7b4cbf123963272760c2e501ee4c8275ac3a504ce0b7a1a8c3b1285e525a096c351025a0d8a758d45118ad39de3339347253d31d610e8590961311745848ea097bf199c75a4b919ed238f2319c7bf0c652d963048634961303e4079845e945f4faca368a8893d70d3c150839c93cb0ebc93183d1053a49ea1b9c5990cfa1f343e58f1b080a0dca469c253082122d600e8a2e90e3294c2a589e4902f09ac3f6c5ef0b791efe25794c08f6f17ac3194775853602041c9473980c2018c0338fe48e2703a430f8b9e8e1b1a440ed470ba2a250d2377c5431621042e08581e327051bb6a5083f9009d1b6e2738ec309e6016c73b46279d86162602d84f2897f0ef41a9839887c712bc568436581260c2ca6d433183ae3bcc0ec43238ce65094a10803485ab34dc1de8c7485a312843d1423981be01d2108c30b0569083693183af0dd908268668f708383163408185908357424488581b7222104c611a84a10f7d03063f68626814326b443e8253116501060fa86a7079a15cc5b281c50082164410481ab11a608440a583a30d263e8406081c101420f6c0988330814303845b28041041206ac0e28211029607d446986a707461a4c2c88fa1018207040218595094e0f342b983eb07c618bc2168415047217c415b80a10db61c1410681e503c63f8a11cc16f047103060fa86a707464e640fa86a70b2a1644253805b01c20f342b983db05120cc419182b70bda0b4416a820d0182078c568836500721eda1b2cfdf1fce12fc7f742d585a20adc19880e10e1a4f5416a80a105d60bb401c901e864716e48628033083a3b1c2f842d58e261cec19880e11efd08460708b65008208240d581f511a6059c353859500b607141e6857304220adc7c8836503820b541b788170662053c0148023022a49d489a82e903c20c8c10687050e710d9607080430142)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29cc2a18a548e07124c2c1843709810bf617e87168b5f450c85791a28adb0a7c1e9448b81fe537a244cca5075e342a235c1fb0fb111166bd85471aa10f0e60c81ad1905095e9828ce0848f111492440a189ce4c72021c043011e024442c8141014106d63b1932c82eb05940cb40a18142075a053c0a710c1028610b8174808702840218018835749a495d9262814f20cc48088f311da029c45e4137811e024c2f68f4c814f0a8404a808f0126024404f90cf215611ac0ce88d8804309bc9da40198042023c0168019005622bc37c81371059010e05080a700863b1c0ba4043814e0d7c05080430cee00b401480190356049c0a781b5299e091c2a188c9103a255a123c8c3103a24ba0e9c93d0a8625ea0dac4e709e63a3420e41ab811e02440eb8858814f0d7c05080430912176c05381d3011e0244123882d036a06aa123c08f01221c3412389150a862482123c4151dc106ae0478029003202440a781ab1059029e02184890bb617541af80a10052029c40889a30a46257c273867328ad029e06980c9011e00a400c8091014e053c3868f370d1e05d440285950a46135420a8f7d1d02259a053cecd1d86247440040a187861be405381f5008603241dc82230142049c40a83a9091217542ed8257048e23e476688e884af049c12b8ecd10c5091e18e8246891326142a189488143029c05081d383a6150c02189850baa25ea0e9c0431292175449e40a1814e0ee40fa80d10192024c04880a103a6150c47689491286167c40b834906f20c743e8875f0a7a1d048c78f7706cd074e02180d10192023c47989851266176c49089810b3e205c1a4886f063a122c244841521ad028640280c90772029c02180d1012a15b447989850bb624844c0859f082a205c74083490142255c18e81d28adb201406483b9014e010c06880950a8623b44a485db122a250c2cf8817082a0d241bc8e81063a24bc0e9c5232425029e053817582ea24e42a0893282eb150c2a38976814f07d402180c90772088c053831502ea074c79d824787ae1d8439a85ae82eb024406483b9044600641e1856d014e05d412387e1024e0c540fa86f90e06150c476905911851be644d85431129091e04780931a2905d600c802b048d029e06483b9044615b41e18019005605d413c83a9014d05d61dc856d078607d437c81270126023c16e809501421c0c2a1893d112a094c0ba470391e6226c46482a313191be6049808f05ba03241dc82230ada00b400c80910fc21a44655841d09f11b2e32e84f48adb0ee42b645af900a3b0c2d7854324d624ba2d7d26b12ad15b62f580c904461a8c1e180430cee034c74684c929ca4b7a1e1c0c90772088c152c3a70296205212bc04310f61754439420984123bf2123c33b04f1068e3479394810b0cec31a4043810a010c1c389bc808702141c380850086023c04988e10346173412383b910fa026448483af138e0a84865803901be025404991fd1d3a47ea123c08f0126099c14682dc8473194432d85c88347010c04288e106be034404a808f0126068c15b8f4f04ce3c8448483c305ba26b41d7833b139a271c4a785d7048e08e4152876c848f02540478fcf21b908e606f803904721b2c381825723a63a748ea41a391c20ee443e89090be6271c4ea82a1097e4b2c858408580860214a6940e385420832053c08f01263d7a042c5af00520e449e9824707720344064801901220f0c0d1814f0446021405383b722663d2c0b587f2814f0064014814f1172239441280a710ad021604a808f010a0244071907b2212441488390fd01be00e417a81e5088212644a841a381a20ee41e185af00520e449e98247011e02442b681d7024e068c6c686f911ca25c441283af02ae44ca2d7c02907224f4c12383b900de023c048872d0ada075c09385ae8e5b1ff444480c900520064048814f044620cc097914d21f9091e1c883b901a2023c04882470ada075c09383c3034636342d786f9117220944b888e506a60ebc0d6866d02ae3cfa37cc6f900524f4c3fc88c511920edc39646f980524f4c37c87f7101620240d6855920a61cfa37cc3b10df2226c39688988df319ac0d682a30e7e05bc3a48ec48b5f22243fe88bd121e0d3c0d687c90cd60ef40d1837d1b1a055c478456d877203240fa822b0d3e1a14327866f09ea049c46888ff138622ac151c34f1dd9091e1dc80c904460064014814f048e4f4c03782a302f2529a123c0190052053c06882a3071a15b442b883327a60f241db82468adb023c0148091035605cc9e98f668547034404780910fe620941c683c90ffa0edc79740e381263d5c88680e321e5091e0478f2d221e43d4071c16f0fe5029e0648093012206cc0fd812f044643f48868397221d02062f58f128087010c04080a70772038a0a9c6110b99038e2cf881701a203241a482932769029e04c80810532054a040c099010102861bc854310dd027642a809d1f6a0ae47dc409d85760af48074081808602540478085012602441dc808101421fbc4e389091e86238412383af1fee40c47dd904920763f8c15182a1054a038c24c83f303d204440538517266611ac986809d0349028602183b90ada028447f456d8086020406980d1014218542b6869d0bd618d22b6c0d101a618544dc89c3136617d41db90508143034c068906d0c2217ac05042478126) (ReplayFast.packedGroup 6 0xfcc28b86e9261a06c40d2854b08e507e611a848f023641ec17a938f0e460b1ca0a81ed08f2424c1f984ab2119075e0d487032106123c08e9081023641ec17a84a7212607b416341a98352421c08e811b20f603ac2b2908f212e129c252908b2126423429f81d71f5a03a4073908520fa424427e843f2836378c6b3815d09863a220ebd07b01d6423c252908d094e424c29f90970312075c2e6818920fa03b484280eb211e2ccc10081f9052a384453a907f0986063223cc48f0e2a10920d4c11b20f6042401784790e224c340d484af095a1e1c849489983d60bd401882c7103b126429ed4fb211906a6018881d03524a5c84641a9823641ec0f58711261a042401782b521060e5c29e81a8903b046c83d80310e224c34084802f212653ec3c3d08d1eb60e5c4534711823a420438f802f2086229a2b2c0230052037407580db0952423a23cc11b20f6008c014909708f2037407580db211e129c252908b2126423429f881d1e4e1c442b24479a12e046c83d81eb023a420403282f5005e0ad48418235072e11e415585e1211a0b1c018848f29f511e604482f516ee1864a09411f894206ec7d6843b276d04768458e99023e047401782850b8a425c08d907b05ea22641488fad08f2226c0f690930956129c846908f0f0e202a23cc02f01d6423c25284a7211a424c29f8479114f0ad4841489b9d3217141488fad212e1284044889a91333a6408f811d005e0a142e29097004600a406d88991f5a06ec07f908e913300a401180db01ba3a6408f811d005e0a142e290970942046c83d808905ea226444dc15f276d2266014802301b6078483e8f0929e6202a0adc6af02b51efe8478f0901fe41f47d6816f088250e23c3d08b050a0a1c9aa907f1f5a1efc84a42f585d200bc15a908305ea1c9e1e590868b8b1714a654703805e0ad230cc4a1211515ee3c3908a831b4204117908b271e1c8ca0a88990af6059c0c6908f212203ac840908b045e4e3c3918727031241f4381861921292266250880908511cf618293e089b31c8c9a194150d9210940038076831b424407f84a72116062483e8069212a010c21e80db05324214076818d0e7a0c3c18590872102420c0f283cf20861c7c95287050e6e083c5cf85730c2e13620c6d095210a01a407f804301b60ba40c688f505160a0c84182dd20fe0ae45cd418da116425c250818920fa421407690810b9a1ca452381e3031a41e2441c189110641f244ac4512121220e0b8909081d703ac077888291133c2c7d6488581da03a4441d07d03123eb22eec2f10bb91c4638887709043141c214475b85223eb2318c28d21090ab67d69087079e0bbc073828920fe1c2c15b82b9055a420a2eec61b0651112605d8e9d007a2182147d08907de17720ddc28f104242120c4c291212206ec8409095008603ec0348189211e12a422490831e020c2c8438631090111268409095211606ec0c4908f0eb64224224804300d2536c1889087032a0ddc82190790e4650545f384fb02c506260c49094837706ec3adc1952122425419f908f0313062484541bba12a420484b90890eb64244224829703751d6e84a861b104906ee83f81bb0eb5181630e80f105d20c3418490812106181483f904325460c9243dd08110ef0ddc843487387b61d3a437c16702de4f4c83c47dd85d60ae43ee870a90cb4cdc845815f0851218e0bd943890c30a2483f485f852e41fa008c0110026056c987938c801f1dc43b992992632056c007938c90ab06cc0d7483381160bd49dd482d81f63c247d68715007a121a3dfc03d1d391abe28190908af72074849448781d601d20c4c0430d5e003400983f3211a20b42bd84ad01f61c540348493085213ec28184fd20f2424c0c488651f261efc5fd907b061e421484381eb210203c424346af8d5e20b684b83ed10491abe38a8493084a15ee02180fb00d21dcc98c86af27661e0c38a8493095e424c2bd84c1104b0a6484244c181e2187c26046af81b60ba4185830f21061abc840482187da425238ac43721210c9615c83248bbb42240dd84331dea1c542ee44798bc211e440ec4fd21210b1e04582c68c0b2044302481589424ecc952842500264e3a408c0f105f610ec168476588f6422239ec06901fe2fec399c0432129181614b8fac89030ddc83c43ed88721874078849307da10949d9848087db1874078843909260fb4240c78309010fb600980070c3a0bc407883ed064a0adc21c8be3254a01d49c68fad21020a2c83f82b9047e420a1f6c43905e2187407884930e6e1ccc39e93b30eca1c9c77a84290c0a13041f683f30aaa423494b90929017421417880f108760b448408289210a10ec30e849301e241fc01e80750da61c9c240c4810a8e1302404d091087a4252402c18d10033eb40afc43f212104c6098907d02be046c83d81eb2616421a098c1e103ca41ec843860d02624204186895a82633bc49a59083211618340c68fad212210fc27d816702624e1c84b413182623ca40038e928ffb0fbc250842a8ff33afc4ac47f78a8a36a23f7c5ed06763ad216ac2d5075e333a3f0cd2f075e331a3e4c3b7077a31ca3cec3b705a91e463c88b6d077a2e3a3c8c3b7075e2dfa3c7d47114751deea3d94988ef30ef4638476d82e605e40bd90f08e5b039c4db47178e2e0af415c909e8e2f426c15d91468e1b)) (q (ReplayFast.packedGroup 6 0xc845800f88821e8a001c05f1f5a003c00140778086017c7d68109060a423c06d80eb08a6123c25684af21164234849949f011a4ecca0a86d31d3a00f483f82872102017c7d6802f1e3e50e4843886f07920f8483e405f904a017c84780ff212a010c0c4907d00d201dc84b84a901b60c3c18583112102420c8439043254a1cdc190885e80ef422c02f908f212a186c14b907f051e0cfc22b82910319017e145909500be422c1768493087213043c193b3254a318202fc18920fa160c8484011805e13ec281816520f1003e073907d031600bc9e94003a11641e43578f0b20f2010c442908501d6423c037811b2116110405e80b90176000c849896500da4204008800f0849000e78590792116110405e882108821dc4a0a92990da6017c001807682373eb44429085017a00bc182830105fe425c840908320861c8ca0a908b08823ca426c84fb02ce05847854109820a1cf2063c0c70e66046c1828964818f031c03681092101046e83e90850236420408f8fad018e0ab208fc11b2102031c43f907d1f5a05bc0a8848f24ea3aa4848819705c2171c845905d0932140c51f908d07fe144a08dc0c702130ddc39340c7861e0c4443d402f8062422c017848f103900be08f907b023641e417a8109004600a40ad909308e604840919097055612bc06d802f211e3c240cd80ff20fa42147d6816f018d00be090815b21260ca4239802f2102422c08d907905ea049483e81e30015049609082ab02b6424c19484732116046c83c806305ea062438a8fad29a20494a0a86d302aa50e2092d08b0e2a048c84b815b212611cc2578031084614f2091c12102b6424c011811f20f6048c842819b211e422c0179081065211cc08d907905ea002c0f1907d031206a2091d08b005e42040ad909302420ca4239811b20f20bd401180290016078c83e8189118e3eb4408908e824311cc01790812116046c83c8121212e0ddc84383030612421484186052086423c39194151e4e1ff41f94121847200be0ad9093005e0c1c841808b05ea0c048428885023641e4031830d210e07bc9dd936b01b20424090907d27621e343ad4121823641e484586af03123eb40178301210a221408d9079061a421c0f783072106022c17a8124805f047c83d8123024200bc74c81bb212e171414241bb885606ec7d6908b051a202a239d08b02361abc83c41bb8376422a215c15b21260ca4845811b20f2008c014908f118e129c83e80db03c603fc7d6816f0d5e422c08d907905ea042477c8d8b011a10d41f9c76521190ca6011802901ba03ac06d84a7211d0a56045940f2105056e0ad9081023641e40f8908b0a0e0bd41469085110a0a4414482951f5a41fc01e80750da62544a0a90b8852b0a44400415b852a4214194811b02b641e2194c11b20f20c0c43b42ab805e022c4534295910a046c83c81f12116141c17a800a824b04247858ef88017002c370842a823f046c83c811f21020ddc84383cb024a425c08f8239a102046c83c831110ed049608f9081023641e40f4908b05ea128409283770556421a092c11f2102046c83c8125110a42140adc3772682421a092d08b0942047c840811b20f207a4044806305ea1c943749319282a04948428295271e3eb400980050856055c9a64125823641e408f9081211612840f482f50112018c392931905263ea483f411f805e047c0928885210a0c041424125823e049408d907903d2022484582f5052208e484a4125a11600bc2509097061e0a1208fc1990236049408f908f03320fcc1868473023641e40f4908b0212008c01484a929b6425406d907d0f7e03fc3648fad26a205bc0ad411f851a42140cc83f3061a11cc08d907903d20224845806305ea124c08f8725212e1cec84a861f06520f343a744738236159409243f3a12a0664845811b20f2008c0148125061e0fcc247849301b6423c784810501fe41f48428fad055b05bc15643f382360664092830f0aca046c83c81e90112422c17a8291047351847d64125a90608e42e4865902490aae1818309210a420c44282c685170a44840420186ee42020fcd079110622220ebc28d210104767859438823704740eb9097061e42041859083060a42144428311210e036408d907b1132422a0ebc2010e3604740eb90850602420417f81f88403046c83d811d03ae4214181908705fe420c1cb8301210208d406c82f500622ddc15585e10a79075e845820121020a2c7d68061023641ec08e830d210e0c1c841888503ae033404482f5021212843928e850e7606cc1f983cd079e37ac83e43f3910a177484a428b823641ec08e820121020c34843830721060e5c843818920fa0f3c44290bd051641fa14ac8850962217a100c61900ca22140eb811d023641ec04482f50e4a1cec98c8201210e0a547d6818920fa1e4c30d9094852b075c032811b20f6022417a93bb2116057c40a4201861207e68418235271d075e08e80cd023641ec17a8023005202e40f681e103d6424c83e908717f6062418690971f5a420484581b182be0b420d4c71505a23eb208ec1a90062422c29e8029004606a406d80dd023a420408d907b05ea12640d881e120fa062478487150f463eb20d8c8090e5106a684581d7211e047484081a90e06420c2478065023641ec04482f5021207e484b84af095a424c84681ed0a7e) (q (ReplayFast.packedGroup 6 0x9d4a3a418d80a649120bec12f02fa4f8c95e418b9882393a001c00310d2062c2ec8e52831721a473441898baa49ca0afc5ed1cfd056e2f6826921c504c61d781fb17bd049694f92c12161048e35285ed067a18f2090c3a528e9047e2df85c30cb61a441b8411d83f63e6a08dc3a903b1041e340817d0d861f52080c4b51b4d03ae597854b1b4d0376273850c818f00c400f814e800f001c86d90c30572434a062c2f3058d030e1a694c2817b17bc2e040bba816377a056cdb3036600ec33986610c9a194432780ad12ba328c1a983bd017644a4093814b029230e47a087a909e6103ca3980bd035a0a04125873f04924d4c7a440bd872a4ce439f811124da4ba434c84a30a761e5205dc0bb017a4b643e68741072a4b3461c40bda58648a205dc24b017230e496184f52452049c97340b9874e3aca056c64f015a13cc65c80ad27fa2874291926b0f9a1e840ab86730cde193c20280b9196a3c5c7d0824b1906103c20b84f5015a193c337867327fa28740ab8523017232d493587d50d86232c01d8127029604e40bf8bf5006a01bc96a828107260a6c19b8b74817310546498c8320aa13d465d84d10b2e12d48b840ad9b6619cc327807125860ef451792d10fc61d0427a8127029606b4507408981da4c0203bc37d0a024b4203ac4bf27e60aa415381a480e30ef41a9805f82ae148c7a2403f854212fa01ed2d9076e1f5c93887630be64ac41e840378c9e4bba017c273029a0dc2009c0f9015900462f7826b237d003e24a81f30edd00363c783b7077a284a005c3a307d5001e00391f9057a4742003c2bf05764722002c3050c5a0d22001cd7d1b121ddc6c94001800e420414680072102002c83c805f1f5a001483e816f0002031400180dd020e422c84a8449211a3a543b2400780020be484382fb212e0bb44399084800b0004062805f1f5a422c00286c910ca0044848400580060404842908b00020bb4840882d10c10006000908b001641e4001805f0926128424f908f1e12425c06390928003003c0059079002600140018013001641e40f4907b000e00048408295001a421406e80cd00be3eb4017803721061f744304037835e086477740138002420414a800d210a000c06e805f1f5a01849a68037007e00f403b90888003002c02f8fad1e16001c00590790006037402f8fad01120f3400086cf07ba1c1483e81e30e5a152410740018006037402f8fad00e201d400080128113001c16d800280eb000c005907903c641f478480dd00be3eb444a94388027000c06e805f1f5a01849dd934d254a5382006c00b20f2000c080907d03c6041484780dd00be3eb4030876f0d92004a003c00b20f2421c1008631001641e48438201001641e484381ef00be3eb4030800301ba00343b786c9000e422403a8037007a01de83f82370006032c02f8fad005e471c846908b0f62425203ac00b20f2421c0f7805f1f5a018400180dd001a1dbc364802f269a21bc83e80b91e11001e02f8fad007e000c06e805f1f5a00bc00380711e1201da006c003210e022483e8f0900be3eb4006800101ba425422980750d924cdc2bd408980be3eb4044907b0002002c83c802f02de215425d40b980be3eb400180dd112a01d2007c1f90017422c05c93370006003c082908f001613ec02f8fad0876124c21440b98d92000c007810120fa041484780dd00be3eb4009d09108a2218a007d08b210a003c84082ed001613ec05c86c9266e4d0c404938d0026109a05cc05f1f5a000c06e802f27a6059c4029438801f00bc164908b02ce000c06e805f1f5a003c364815f2871003e00584fb0006017c01793370efa20140838423211a2f9c3b2400b805e0592001c0032115001e01f8447090d00160f1907c800700bc00180c3000a001c27d8164800702e4840800305da017c7d6888502be1e8a003c00500d6002c24c80072119002e00180b921020bb4442800a800f02ec847805f1f5a4db40af800301724204176805f1f5a221416890970616420c8218723268650543648427000e227a002c0bb211e000c05c908105da017c7d6888520f2001405e9097212a12a4021800f093e424c063858706ee421c5fd82330add02f602f8fad000602e484082ed110a06c2002d079000602e484082ed00be3eb44428061017a425c250800b128212143b7800502ae39ea05ed0790176423c00180b921020bb402f8fad110a4254220894112da1ec43d5908d2126031c05e908320864d0c364811c817b0d9401392968177000c05c908105da017c7d688850876124c3d140b980060c5402f8fad01720c3c84b80bb211e202c84540bb81720c1c841830f212e000c442805f1f5a425430d828920fe1dfc05d85e10e6e42345f1847b1d2e422205cc06d017a423c9b6908d211602f4847806d0172424c253873301b502e605e908f00da4254001888500be3eb402180db0952425c17880b90f6102f603690950086036c84a908b091e017c7d684530006187c44283ed212e12bc2569093211a527c3b993b3282a1cec3c186d309821e6ca1c857320fa059c11583cd0e260cac84182b7047d02ee1758324817304c40f8907880074214001909480ef21bc83e4003800601dc06a934080ef01b4840806b0902421a001c1d700ee425c021805f1f5a0bec00180db0236422c250800e80070bec02f8fad091e) (ReplayFast.packedGroup 6 0x152c24647038a56147c5354511899e18e2168c703163a15246dd41b18a22517206fc0df05a1026e0d8809b15cd1dce934926f2161018e031806522a51dc66a3854b160913ee27d92291af21474525476f8d1a511a184c3091cd91d9632e84e909d6508c05c44fda45229b46af85271be912ae27e850122c511f6255847c8eb7194432d85ca810b1a3c34880848e9f150c59c473389e613e475e872389d6053a2d7c68f0d2216ba164c2c907a516be19d85af0c691b4e33881868b5f0ea4347869104d616bc7df4039864200e43694633875e1d44374432180720e841d48af11d9e18cc19084fb0e4514be2a4852e8e4706b43a387d70a0a49a238bcb3f0a8a3842389c5451ac51c261db8c8e8c6700e41d483a5158914be2a08547162511e62a38b1886430ea465380399d9e00e217bc54f0a5d00e638b8479075e0d4c01c83bf09f60ea41d28633159a0d8c39f874124da1d249a9875f24c64fec75c8321054642c477e949b265a128c17b8171292518ce38b84790d1e00e41df84fb07520e9428287130c6607d43998f390a9e054428a46338cce0ebc1a984fb0b22153c8a0873312d605c431946cf8ea61d342ee837a8c670d4c3f187e50ea61d341bd85dd06f916be8538ed71d460c1a282c3af06a63d041b1873f0e821d249a9875f274a0f4c0b885dc88f31a3c1df84790e2e0ea41d28691056e3b3c2d787231d86139c17f854f076e4ba421082090fc607d43a085950a0a176c2ea86331e624af45fb4633a57a2fba282c3b70a9e4ba43f487630fca1d343f1874121f20c54210804309f6141431986351d5218245fc45af99b22ffc83792bd03ea1cfc2c8926d287d141666b8bfd0a0a3bf223cd11b08f114be0fa820888f3462c01c8f190a9e0e841e2806b226e01a438b857309f60e941c9800902ce1d3c0cb81270a5e1e2c38493510d9e11e4494892b111a181445f447989f63cc476385af137e0024035806921f20edc07694391fc611e47fb45af841201b403589cf13a626bc2ea85ae8e9f0e841d2917f07251cf67e6817321e91cee0b88fc6872f0e5c8ad4737858a0b72399c3b105460f4c3ae926d25d22b32396ca7b0a8a27ba394c9d90a8a2832389c713159d1c9e2a18b208e4b32c42a28ae48e4732cc2a28ae68e2f0e841d486fd8dfa2bbc2a18aea8dfb15142a58cf08c4f337c2ec8d0e8aaf117c47340398c4e00e4347917f0b2907ae1a686671d9e4b920d8c09b0aad038612d82690069026e1d783bd15f500e631383a9074a0e8415b86db1d0211ec347832b0b0e3b0c2b981931d46139c0b384fb007220ac1e280e1013611e47f4913f036e1bf204dd36b25321c3c367809b1a32401a070c1eb0e7242ec85190eb1f82437c872847901ce12649b583771066431c37390d080733a8c7739185233a42cc7fe80e100723ff427d9199238606c2313c3a107520e9431341eb83d607a48b24715a50a1452313c4e70c4d1c4e2a28c4c8383070411185908e232d342eb8b5c8c4f189c1c9470583ea5312369c6d307522d12381c5470df7152c5a146e9875e4fea370d1a118c51b4e347832e8d93080ca4b432986524b62357c20703f62b6a32bd3f325964b42319c34d076e526c87c83d3255a0d8ca7180ed05da4e9c37d46319a5633141568e5e8c4f19c436d8512845308a47874619801242d2302c99d2281180e3e487e08bcb460c5a545dda7f60e6423c930f2085171632d86510cae1974122940f0422172a2c1c3bd1e4915ee1de92d08973310471a4101897204020a1c135028600d204dc1e101350ab610382ac8adf1a9c95345658d4e31d2017c3a5005d0016082800488db0cf4236453d8ce6508228bc16d1259124e2f684928a1f139c313450d8c96194c2e7804689b3040c795860300864cc49de8f6a89830e9ca474497892e506225dc06f0f7112c63458f96894319a4959449f82da5292249c3a12951121e2f79260890b354c6b785551ac503d607a88748903016496b409b81c2026a23cc1e9101d11ce0c9848a88a7016401a8279082648e2228c69f0b1911260a481390e0d111e8c3919f02f6400221dc1451d850ab6a4b8f33055910ae2f6927e88530ebc1ff44278e9a0dea083c157020d10960ab91708847050c20b84f687ff0d4c2f443f38cd20ec499690cd0d350fb68a78cd309e90f8620784f2878f3c5433e4365824e4ffa0dac1b50fad037633980dc86573b0c27382fe86533ccca4b43258bde0e8419b91e4864338d40ce8b60861339a42fa8e6483cb079c0f287de860f084416e43038f761882180c6330c79025e04b871721390bfe28785908227144c089945685eb0e1c5b18b6f024e0e444fa82f5071a2e0217ac3af069a0d8c39f87490bd22e4c1df92cf172d0b860ab837e85b708d45d4418789ce3b0c279805b083a00c40c3851285934b1c1bd42c7877a2df215ec3530f850606031806103010ab629492d885573de496c42a99b2e35ec28d8d60854f0cd4352800a852b175c2ea8d9684730c4411c874f07464eaa147c4af29390a2e5208543147908e605183c6846f05dc43342338d3a0212107c6a70d3e0e4a04bc0970e2e451415f91548403033411140b381ea02ca0fcc5f527d107be641820718d1075e1d783bd19d906ee0ed805303b106c64be8422835f159c28a41a98bca3d741cc40bd9d6e09d405e419b874a)))) (q (q (ReplayFast.packedGroup 6 0x9e0138d729017353c2a38d78900b30642a38c1281af32146c18d8119c6035c60d480380ba107206ac0d51919200615287ff82961ff63b284f4866347349618141042e13e42ca80570dea0cc234bd3df1ae10d061a0869689e3041c6a24009801213c23f8c0091f49120600484808ecb00243b240e1801203820a1c0090285112600484488603002418044538012114a38ec0090e39066e004819a8243002409040bd801202f2383c0090e0d0a9e00482a682130024084476b80123ada34bc0090ed5161600492388647002419142138012084a260c0090981153600494728a0f0024a4644fd801251f227dc00928e90fa600494228437002410d438f80123aa219ac00917f50b5e004896484cb002419a423380124a52114c00904c9036e00480da839f002493a4035801200d20d2c00924cd041e2a18d62814b0d4c37483af1e8e3d941e9811103720694052854c81af0ebc333834f25c61ecc35f8bdf024e066418e81f502362e6206acc850baa322a03ccce90baa33aa035c5ed046501a62a18d648077152c2a28d42804f151c6a4402589f613f200bc6a325190026013838d0012201400b4009802e009c004833706861054795858480471a9c95c4017804e008c00b821d0d4e0e8c0048f2b01ae46ac2ca4017804624a401383a3001201e4795801700760e041f383e9274622342948667069a4b9409382d703bd008e0138381002e008c03c814f1d8601e434b8803004e199c00483e7002e008c03c880d029e01ac03480251076225c061812f0a0d0096291802480db148c0834025804e01ac03483e72311002603c8025071e002406b80d5102a202c4dd4025801220341c78815004e1a9c034845d080a01b414d824b1e56008c00b8025082a43140e782d90452053c27a86670ffa1fc2114c02700da08747c382390b9a2002004c80d0012009c795806d00d2008c00b829b049624a444691cb0ffe08a478c8ec31d02053c7e883a32511204e3a08f6c900f1a9476b41cf804e3cac7c8838e82fb049c26e84f480134474492880712523b0c013838b101a1ffc00493a3111a24640e787cb0e92199400480270d4e0d3406181570bd220d40be83ad001520361c08026900f249401386a70b2a087440647ff8ffe14ac28f88068fff1ffc2918918901b009c01180171ec1037e06f837083a3052c0e846cb82961b2c05c46198d960dc20bec02703ea08740be88348a0f1db439d881c897702748608173012d12662dc869286ef44a426d41d18172037e32e84f6819717bc93f40c184ce02e2013c0270182035403685cd01ae1842060c027001201a449389b508ba117c20284b3137e037c4dd80c10195037e01389b500d20024493845d08be12cc1bb89bf01aa035c30980791026141c036806b070e22a41e49357076e210c91991e322ca487482585fd02de12ec06f91ad03a2437a1bbc9bf080a141c03c88130012249c06a806b082a268406089bb070e446c45483c912c60d341db8157095625aa060c06d00d2198c78e85d5049642dc06040cb882a2682013c079001201a44068027125626fc411845d08be2054a73862d08f61262013c0790012009c40a89292746249c065852323162462065c06d0b9a17cc3b98506804f01e400480cb00da01ac01d822b004e24a49d18619124e14a42e69115227e17cc1bb9270804f00ec03c80d700da01a4013845f10821734a7d862d2192126603c80cb045600ec0048507040e1264294851d231912660349115200e46cc8db91a7093225b2406c0090de2249c40a880c903b01ac034876d1fb605b47e5480d901a4b6a40ac069288520461d794bd24c5203e29181fb020d2016034845c8ff71d043bfca23257901e60048079123e244a312c77f22cd01e63fd80790c4a0e4412580d701aa01a422e8405100a202e30894e6900b26ec400c6670fe326d478e89a08c4b01a44e2407980da01a43fd8625053601e43a2c5ef082a3efa312c8010ff61fc41c2839100d601a40cb81270c4a1d14401c8510a96252a3a2c6670cfa1f343a092bd1052152c4484625824e01b4034829b08be0c5425986251092152c4a3462580da200c95e87450d8218942f985cd134217544dd48039162175445148018fe2064427a87fd1086152c49f47fd8cb2193c03685ce8ff71fc4034845f099220dc01d47f18fe2517c1c747f181ae032c03580690282065c10b84d708bd0e3e035838f2226145234bc8030a961fc22abc5ed29b9141e48687fd0a0e201447745078ff6155c40089070d2e141c47380690baa117420a88f68a0f01ac8bb8507249d20263bf91648d2f1fec40089070cc619fc3e5926d0d2e17cca7388fc8ff7201447787fb1062152c475480580d646f483b88fc8ff701ac0348801120e148c3fd8217132d2006a1688fc8aaf240c3fe88e70992155a3fece630075155e03485568fc30864a3147dd80b64f223e4c309246d1efe2a38c7e8f77105476f86848f73055c4c547b1a46e489c2f0920089e3045c27884808f472cbc5928559168d1e6ea0782de886735fc72d916f1cdd091e2198246885f490c927842f24b11e4e574819d19bd1e3e422884d0bea215a0dbd1a921b606dc8c9478d8116021c04690ce8f0f17b46554783877a31e23bfc77f0a0e140490e477fa43e140c91743cfa28645a41e791608efb132422c47778a8e) (q (ReplayFast.packedGroup 6 0x17cca2e42cd82960e0c76181ee85530aa46bd41b5888a4b643e5926d0f7e0ef416682ff292a0bcc1de92d90f9a1d4c60b82ab25aa2f9412581b517290bce1de92d90f9649b4a4a83530e92198c1bd827b24e21f342f987a10cc635a42cc82bd05e6359a17fc35325b21f2c3a48663077a0dec13d92710be61f343d08d750b320af46b982f303d23062179c14b0c86092c3ad80b8859b0ef496c87cb24da35c4a4a8d6483df290c0388d54837b046c0afc3a300ea0ee4352821d066215942ca84cf1006208409c848b0686225c19a838f1da253b4186815f05361bd422988b509e506d614e846c8237075c03a811b03de035c0da8ce110b633749628a290a523ba42a98cde836b0d4c33382cd037a0bcc96292c309ba0bfc40a8329036a1082194c4850aa615646aa42ffa5860a943b242f3804a3b0c093814b05e6290c50386050afa0a8a179c2ad18323d040b882a2837b0d4c0d99269065206f47a387cd03ea05a415687410ea60f0ca5c83a702964ffa166cd71055a216c99e8a4481af035c03a41ef80ea075c08d8c69059a320c42d8c81258a28540f78730859b31a433386a30662285416685231902139c9698ec317de049c17f834d06c6153c363873e859b1a8c755854f052b25fc880411b991e361467682951af6046c154c52905524b14526411ba4d244ac3e681f5040e1d4c52693fb028206640ec811b074e2e7496a8c22852b323c3518331149a0a542918d6125a63b0c61181270a090a561a986671e8e44ac0ab81691ac24b949698c22846b160410441e98e821d4c9508395097e2e5c125829d0bda0ea494141bd86a649a4774877306523d1c3e687d709461d4c3b184bf29724cb417582cc83131a8c77487050651035e351833101ab20041c9407985421f9a03bc1570ecd01d603a8d6d28b201d603c807500ee3ec42ea885e80ef01e43b8407580f201dc43080d510de0ef438487cd0ea64fec44f83bd0e121f343a993fb0e820d4c03a8545037a0d8c60b40d59b0a306c1de88850f6501e606b800301aa0a5403c81890baa20743538331149201c40c38d5c83131a5c3538331148a01c46ab81878ce6061a03cc0d701aa0a5403b818900f217543708353077a198c1c98141258a13d46ae8d6b09ba15640dacf350b5a4fb20c4c0d701aa000c0218077036a062443a880d1ae106261c98141042e13d419884f90c9e196427491c500ae173c140854c81af06cc03b80d7031207a414f883300eb0ef41a986670e123e1421087cd0f9617f43a9926d0e9212fc9f9837d06f607b4088823500e90a7e6a885431add07a61d18d8518360ef43d990ad0332049c0ec821d0d2d06266428c8b17de323c9b78b6f112a0cdc1d688970f7d035e0d9807703ae035c38487cd0f961d043a9926d0e920624333835327f60e641be837b03320bcc0f48111046a0e7c7c28421094601d460f8ce917be1afc14f82cd81da0b3203ac42127f6199c771853b182e4dbc03a439f8cce308c67692e311a62f7c0938b9d03ea046a0c4c7090f961d240eb8c8b11822fbc6478c690312199c20893a508422f7c35f85fb263501de1c0889100ee0a541de800306a6199c400839f1f62175403c80c509220b2410483511e7209ec2a785f302a214040d88d5c892307ec1c28a48873f20043b84077900222444328077077a21ba03bc77110de01dc58587cf0f9a1d4c44d93fa80ef1f7c33388a70d4e0e7c1a986670f9e10843e687cb0a9e1d4c93687490b2216349fd807709221c5429d8d52873f0e7c27c887b0c311f7e333867b0fbe1f343a993fb0a7600ec580486f961e15146b74865900222440eb88651132228c5858ce9070a21ba451c1d7114605143e784210f9a1d4c9fd853b1602337c0988a409147075c45148a7884215d43898ad4914713d427c865d080a199c3e78f1d0f9a1f5c125875310aa1d8c1b893fb17be20441d281b91551226644c87cd0e1121961c28864913f2c2c44dc19d1ad522663a993fb161e33b40dc8bde912321843338c851122322a44bc6a7043a002a44ac7cf0f9649b43338ee3191122460a586cb09f221ee125887a911b1e149d240c5877a0d4c331877324d244ac3e687cb0fae3ba40f387530e921d8c25184bf06f64cb407680c4836b0a546c08ce30ee649a430d81b491131f8c7714885a36a359214acd85052a3652384c6670cf9075e38481d718d11c261d7870891074594825816f235921fe2a58d4090e700ec43945b5972e15045ca409d8b3216d204bc09702e6027243dc4051e3921de0d284f490eb360c8be8d7090e72c042a18afc904707ec411486f9b2604c4524486989be14ec284486795a615246414865990a360c6718b0502622912431c2730a9615246a242739606151c57e4261874a13dc06f84eb09d209cc130803490c32b4c2a58c7e836f0c740db4339865a0ce406d485f8a96353242bcd4f0a962c3242acae90a96336a428c0cf0445212627a84eb257e0772410c4f509f213ac27492bf1041210e35e92bf014521066108a070a46305241dcd83148a148c6ab48379a9e150c6b648358a86359a419cd6b0a863532418c40525ba3aea416c5231a8101a60348d468f7f1efc641482999b6151c6704825875e081c411d0a507fd200e0a584f50d9613e4274880290431f7420e481d9a9a151c6bb4815a7423062406c51b2679) (ReplayFast.packedGroup 6 0x7c430a80431232052c969876509ee189c15683a70296199c33f87d70ec6247e3b985f3286e440418a81f5289618da313c6670cfe1f2c3c48d2f1462340c250862692330e0c48981f10c2a25520f8c913070624642ec860303e2199c483867f0f9a1d4c4938921123d249e5c48d29007e31ca0f8c919070a07c2492cb891a52346c6818c731e4a4b2c01f41f18bb2180c33b8667120e19fc3e5926d123e3c940f8839292433c440628207143d247e68d80c51969247652a91791b91244e2ec84210bb21fde2a587f687070e041c1851f0a56244c48c86150e1f061c38749198a4a14ac2ec8697258a29fa489c3830a561764489854b0716279a489c38b14a90e0e2ec86670cfe1f343a9838312262d9a48ac5431885244e61786e1007e2fda410c3430cce19fc3e58749112e0eb49d2827b23964d3c125812705361ed4a6443838706199c1d1934f024e2082487c89119690e0e2ec8ac70716108433380c307052436641928114291dbe348821728961dba143c635050e1732044c3b70ee6022475549079a5e39745ed8cc70aeb0a840d540898c0249a43eb87630ee6128c880943703ce022211ac575046910ce33b80750bb610cc5ec8cc50e6349a495d803e8e3f03b4a0641f18bb2059c96c87cd0f961d043a4838b0c0649c475581f1120e1cc20f8d1cb274a0d3495e8fa91e8e1c7c0f892992955241e0628c0c92071c1c2e549019816151c60248ff8826153247ed2110535121e2d7848691f3015402c81de91ef151c2a08d430bb636ba47ac3790a8e150c5de48f398a2151c61648f1983a317208fc26f023d23be20a88ca91db23b46cf48cb8086232a476c5431bc523ae6cf854b165123a62a58a5691cf36842a18de691cb36842a58b2c91b3152c6e648d1882a232e27985a309d213ac46248c98c863732463c6a724f92316138825f0069230e02191bf264a09c401a45bf834a1e5a2d1d4d50b7d047e02185bf023e16842d1848081b3033406c84d68b7b2b146d983df855652ea1ecc3d907bd066e240819a8417006c20d820b0b7923062a2854b1b5522fea5083ab1d91082e8ec80430b761964329864d04151c5e7518ea101ee47da23cc4790e2d22f694382e284cb09941f548b98d4a0eb41ed92f524e116f602185c30b7a106c3b548078686201a459cac90a9630b2458caf51157152c67b48a98d460cec2f683a90c7a4f0ca4048a7a5b21f5c3b187cd0ea60ec415594af2659228e67a85431a1d227e5a4854b1b81185635183308403010c76388510e3a132476386370402185244dcb070a96352244cc9e714aa027c4fe44779c7e31445e68cb71b6e094c23b48958bb238da101c529040522462a38c94910b14a42a38a5690f7151c67b48759c86151c6e8486f8a8e367a23cc54908f1219e68e851b1a09219600d935890c329cc2a08a7e837706ec9ac80a290bf4d7c6ba485b8d4a010c1328b6501b5215e02b81de903b181c2e4480d85a6092203dc07b082e1172405cc350fbf151c62a47c1898a133406d47b38d2243622d2c6590b4a13d4240c14d09011ea62d386590b4a1e5e0a184f48f2719642d285891e191e1e26780da8b13162427a477192fe0f4a3b3c33f0535017602e93ac8e632fbc2ec8bf68e2b13d427980c726511c4e2958d608e1f28fc2ec8a648e130cec3c3421b84363b1a370cc230bb2316a367ce3d0bb235ea364cb250a96366a363c6c71bee14a453746c78a364f2a34bc5250bb24cea321c5431c4d181620780348bbb1d041a783950b5a1f0a2b7c6590893112427a45619c663932282c5051be6148c54245058a52146c5354491a736314a245c5471b411216287841d1d010ca633b83291c35120609d803488a7151470f44219662150c58b43c395e60e7e2a28d0e871f279c1c1c54514e50ca62a192a885ff148c179cde10a863672156ce23052b150c6e442738a8e371212bc5472551082e24084f68407151c52a41ef8a8e36720f4c5411c35075e30d83d0837b35c42ed8e38836b0d349ba41b1a6c635d20c4c8ad0d75057e1d6889682a34c9c761411b80ea215c03a880b02be035e03a880b00ea035c42b4075807601d408d815103122b4c1398353077a199c35281b10a9e1a6c4b587e30fca1d4c3a6837b27e612fc3d4811120861c6c99f87c115f906c62b789dd00e20cac57f4189823621ba0a8c11b00ea075c43781890362219c12b8151036a080c38941b586a6199c1e982091e7207bc164875f0a020ab40de415186a6199c5818151055a216c2be869b12d61f8c36787e483634b6475581b50f9a1f5c3a9876327f62b540ce8cdf0d92358a0c4c1d70312218442a86a30ae6199c0d881ef03ea16442a7869b05e61f8a0d8c3530ae6199c0a881f50b22153c34d90f912d61f8c3f280ed0f5205c43a9874d041612fc1bd81e90e1d05461a9866704120d4479c82c90a9e17cc0a8850104f62c1c0d88afe83131a8c96c8eab0f9a153c3a9829527f606243c94295852a31a2179c75303724fea166c6a30b2107be1a9866707a608241a88f390c660b243af84a30a021ea40ce87530ac212fc3cb81e9a54a410a0dec7530bb906d66348ad32206320a08dc11b074601d41dc81bd036a0aa40f481ef028220820f7c5290a8229020f4c663190635c41a983bd059a30641c581e903de1d2c3f18ec31ae60dec34c844904f6))) (q (ReplayFast.packedGroup 6 0x7ae1a380090552042c33b800304de010c26985db03d60aa608582a90cee415440142a9868e0024085841f00860aa422985eb04de1304a66865b028d114e0858009083e200c154441f874a17b43f7826706761b9c173829b070a012a154c5d90216002444f85eb05520e0420f854b16a22ac457a857515bd107e2298dca8217002408588351a910d1e004889a8217002402185d9021623c462b93a90bd64764992854d1165042e2ed8009021623220f5c00911b22d4a085c5d9001219dc0f5810b0bda415419d83470c2a22a45458e57112e14ac45c43478bb219dc82a8346821707ac33b905503d6107c30a85d900122a2c295810b0bb21854545852b1041107e0f58043083e17ac8ec820b264a1532234c5430a8e3842229cba719ee15d464b441f8bb200241a3c1e9112907fe2f6833b0b5e3efc135871705cd07ae00481eb0bd607fc154c20b23b2010c2959325034a1e5c139c8e913d107fe0f5800903fe2c64128c543166507fe02185eb04164c940d291d90f2e002433380c311d107ae00485d9113d04ae45e82de821717640048bd51ca233042ba8d2681f30a841a69263075e08343aa875306360d1c3a6875f035a09441be83d30b02042a004c009002203e208fc60701b5002600486770236047c095826f04e504ae0f586770256002408d8697023d04ae004812b03fd07ae1c081ea84e7010c27e93b883d707ac095811f0d4e159495c84a709aa0414114c0cd0a7907fe47b84f083d7002433b811f0f7e06c433381eb0716009433f85b50f9a0a843a981f7897e36ca0f5c677100a0d340d892c503d60aa4761812706c61cfc3a393530fae243401f9454830f052c7d386cb09ea13ac114412b8cee03e482a811f801221ca07cc00900bd01c676180c70909017e33b8074801317642ed800900e2017c28f852b00220adc3338e591352269c6fe8a8f1d864b141c282731cbe049c2f28c591a560edc95e906f1c3e1cfc3a081f703fe49b43af90b10ab64fe41e8405f80e2004403880f90012176c2ec805f1a56114c5a583a9023e2a3c0958dfd24d21f2c3a484291989017e333833704e60e0462c834d01862d2c44b83ad030e37f402f8e5e86470c8c58e8543166d0c8e2a585451b5d09362a58a5b22f2376a0deccfb0a962be2095cec325a6049c7fd8c58823f010c3d48217258605040ef8e83083d01c603880f90012176c2ec8677023e147c295812b049a06f406a424d801217642ed811f0a3e14ac09588e5049a232c209841b0b3e010c234813502860a040218322825737f454792c508a6179208fc0710bb600242ec83c1023e19dc07c812b0d2f0e4c0dec1bd2586476427588c2823f167c021826f023e46fc20d84130d2213ec28386458902155e140843384920b4c2e6412b801217642ed8071078204ac2ec85db001201c41e0859f0cce0e14465841b08d2049c33f87cd0e8210ca234c41f09e910ce7fd8b7b185e30442ba8bfc883f010c1fbc64f278206921e0ce5917b233142ba8d2a84e70e2c547407180e203e435380090bb609cc19886450e0509ce00485db00e214ac1c5824d94b6152c4f641bd82821dbc27c412b8bb6199c139834d1ff6472c219867f024e0114125884b16ae2acc4238b1d13da2d7c3e587d51d864ee4126812b0e922cb420285e902ae0f041bf938d0e361ab42ce841f09c211a41fb40718702002407c80710bb2176c2ab81bc8c8b08743538ec30a1e4ae409c88428aaf155c6178b6b17fa1cc46324557843a0e8c7fd91cb024e092c0ef93b901ef3a2c06680f70a7b0f2c44b4071870200242ed838b04e63fec0938ec308662cb44f68ae300e22d7a219c6670a96030c52d42739862152c56541bd8866397a07cc0f9002200242ed82730a3e14ac2928df3037a2a12269c4fd023d09ce00485db0cce23dc5e78e4519763934150867f257612fa0decdbb258a1bea07cc0090bb6176413981bc8013002407c86a30bda010c19d86350c7a181c304878683e310f482341938aae1fbca44804e81f30024008800901f2099c00480f9074a17b419d87ef070a0b9ca07804b053503e600480f90bb2180c0c986970cce19fc3e6874103e2092c15685f324e24a7c37042ad851217320f8c6670cfe1f5c3b187cd0ea6180c2f682ad0be649c46978cc703e20ea44f242ad867617b404282df050f503c2e641f19a5e1b3c7f88b4e8327002407c833b0bda19dc190819304b60e4c02182890a7a050c761419385be503c14d839303263b0a07cc00901f20a2435281f1281210aa0f8c00929da1824091833d074217b412d8269056a491417140f9a9da181c091849301f2134a004c1f1276a0ab4004826f0bd6476433b90550d464ed41438607078a22fa004c2ad03e24c8c20d85eb23b219dc021905500420024322851f0a564c940d28797149e152c4f04645a76a17ac351867720aa092c14385f30c8a472ca264645a3961914364cabf0a862b0a322c67724e20ef42a58f68801317ac99191d9276a010c2cf86731d86191440e80090c120f2c37642ad83e20ab4292851f0cee1c3c82a86c900860f14991859f276a17ac8ec8673103a52840048ec28e1f07c433b905507160ab42dec52b0a4a21c2156c1f1276a09bc9da824b0cee41542de41f1922607c430a82ad0a3e14ac38746278ce6139c1c1c1131d850ab62ec83831226) (q (ReplayFast.packedGroup 6 0x2b6333867f0f961d241a6815706fe09ec7fd81270f9a1d0412d800b015a4b7427b8ebb0c9e19642cc85cf1ca50b762458df2815b002c05685410a8e36ba056c09d0432002c00480431c8202b420b840f284a153216ac043001208640a583a70eca13dc20b840f09f609742a6409d8016096c33b809d0c4e190c954409d8016027452d854314f1027633b821910020e4c00580090432200412d81630cce010c35383a3043a159495c82d50a46381c7018dfd187e02745db833707d60f8ca0e81ce85ab19fc3e587490f12239c147c5650a9e1a9c0ab8ee50a1249f432385f10bd20cdc74d428785f24e32142cb5715662be43f58ae284d3002447782190baa09963fb842084b723bc00442358a822c52112c915185508660058322828738e428d8dfc8257193c32c939c8217010c27e40f9834a042a044c4f30e4613e203dc4a90c21002e0048043001602241d2807b0296098420b840f04ce13ea03dc00b00f60864044c009001601ec02186770bda0cec04481231db618dc11a826904b602147d1812a81130024005870900f617b426684c501f253b435293c3011249f4a4e804e81130e2c1d0808881f3002c19d807b0bda002433b804301f20ea40ad8287046903e6004800b067601ec2f68677008607fc07c822504d2096c0d282650d160c840a184f5256a19d408b4265801619dc00485ed00f60cec07c822504b61334095c2110255089611a87750dce0c3c16e8285003a3bca07cc00b001201ec266833b0bda19dc02187b3046a03e413482648407105c02c84f880f7002c19d85ed00f63b6c31b8203044a099c3f7820b0b8a030416242258016002403d8edb067617b4091867700860894134825b04cb06940858392810b02142a64143834a042c0a78035081e1fc2085c14309e901ee00585ed00121334132810b0012002c33b833b0bda010c03d83a902b60894143c25b034a13d409c80e1010b103c2c2407b801600242668677008601ec9438287010a18243e0414387c2050a143c4cd067617b41018287025501ee19d85ed044a1dd40428281060e4c8403d839284cb17b43f7940f0b9a521c31594dc846b1dd437382de82b70ea4055815a84330cec2f683a504321fba112c79b0ee90866373826711f9082e3cd829a84070cec2f682e705c6096c70b40f9803a096ca75408980860224a7640178f3a0b52005c009002e03e4005407f808601fa07cc5eb008653a420a820b0cb24e7c3b5407f84de1302005c01700fe002433b80f928be002c06a40f9801201fc07c8225002e0864242834681f3005c00480f90992517c35192b9040320044aa40f9802e01fc00486770402080c07c8225072608661d3814b083d03e63ce81b30cce059c9b292c502824b0c10c80f9074e086e37a93d081f3249411a890f18524d9c07c8bca84334b0c962804310ce1d9411a84768407080400b807f00860e8c06e82f7083e049c0a582190406114c6274219843227fc2948bcc8433221471f809d18a1080600b807f25b21f343a9833304022f54660803f1ca1080610083790a8e2f32100d2d90f9a1d4c10d92d5007e2fe2005c6a30992087498b834300160a3c31b4017801201fc10c86a30992080476b85eb002e4b7c2778fa3095e0d0c111858e8403002410c807f04ca0e141c0820084cb01fc1328345090b395c733809d18bd0d1655b854517910996132807f04320024277820084cb0e04004807f04321a8c26483430c6e17cc2c6854f23021f8c3d091e70e66101444f88c1278e3c5c5a84089a93a0222112cfa30689086603f847881131a94112826480ff002403f8043043201fc02187ff00120224021807f09a6121427686c726ca4b0c20b84fd8c9e13c6a1281a489db0024021856f0cf219dc1c9804326ca4b0c20b864f18523434a5d81a50502172c2f982d321324282269d2c50c4d1216044807f00860e8c06e82f70c4e282c363841f024e114ea5d9367035a1cfc9a9803f11e9107e27c8e8b1091022603f80890667052c02187fc8557105c207850681130024a728617066636cc04482ab018a2402155c8f505564b643e6875304a6229c4934089921e0224480931317e9022696c87cb0e92198c1a692d50b662de442e808916d90cce1998db2868f2eb42a38bd2866700241c586270cce19fc3e587890f9a539461494bb25ce049c27a84dd0bba4d746f68e0f094229fa17bc3a326ca050410a88de8433132410c42a994be36942148c9e854f33fc1d78c9e84374b5461742198666086c30392f6806300c42769456823f19741ad94568217216c3038ed081bb0334067821907960a9a03fc0090216047c06e84c91d8e0e1403f822281bb4bfc08f810b15e20e14989848d2626152c52981fb041244042a7852301ba366a0f5cc6b007e33e208fc38102170024a728009023e2b142648ec721ce042c0fa854f03d6152c55d8209159d07ae61a82091809047e08f82a9001207ac1e18b3d169e132476382f721cd07ae00481eb09923b1c87381f50a9e0d1c55b8209154d0d1e129809d15ee4fb45ad42a98012042c59e81eb8eee0de404e8b1a823f00242a4854b06f2047c2648ec721ce042c0fa854f03d60f0c1048dc883d7094c04e8dd727da33e208fcb3d013a36e2085c3430086132476383330c6e088408f400980120aa40858677000607ac137804309a5) (ReplayFast.packedGroup 6 0xd1c2a5891d0012199c33d87cd0f961d243ea86c30fae1d8c1a3854b0f5a1d4c3d08f7305ca151412d8a171d5e07ec08e83d703020ed41d983450f210d260fd811d07ae44040c083b507660c6c15c8ea70e324fa21a3c667001219ec3e687a1160e2d247c48b18868b0c6c15c8ea727d212748ab4333850a34c45a88a95001204c466441938bda099c19d83a505ce1a8c76483c5009e064c9e741618cee0e4c0b0819b84d6066a05ec3a5083202f40a680de83373c842f791d9214e170c20d819a82c319dc1c98267074a10640b0805f050a199c004867b0f9a1e8444f9177066616647c5840509e613743e18375089a0a448f7433380120e9420c816122ee38040ab8a9486531a8c28842a587421f820c3c2a5030d0c7e0818e7c860f1a2c344809880c3018477d41ed83da1e52061c667018503a6074870a817b3c8405e42f99022330a172c4070b3616c2171c54314ed0b7625a926485ab1a043e687410f4216644188f8a851f2aec5658143159d0a16017895484c3101403a4257957e074e2a28c2683a330c460281431869071629581c4805f0e14017413783f63dc204cc2e705ca0cb415a4075a6ce3e2c117403d85c62c6a017c677007a004412b8137005e099c0e8809900ea13cc3c981d307ed095e01e801104ce1b2c202800904ad074e16a81d3115e102441c41378cba0da427b4099870200f413383a5013217b43f781370676503c04e88fc813300f41338667013207441308093011e31bc18a8009060e0f1c457878e84c300f404c8261029a13f427942699eea172a04cc03d0022101404c8405007a00441d282670012027412bc6670cfa1f343d082f881330a9416a403d870a0e0401e826f237e1a449da859f27ae002420c84130836189c12b802b0126032406883490131095e283855700690936209850681331064209841b02c200d404780c901320a940038223014e1fd416e886a807b0e141c0803c83d709a427941c58a3e28b201ec257049a19dc313828500ea0a3c01e83a7054a052c3b284f727a2066420280090cce19ec3eb87630f9a1d4c0e2891f27e6249c7bf8c76838b0024333867b0f961d244838f7f153e335470484291a7500f60048667051e19ec3e68753007a0f0c06281c50a9610247bf8af6838b07ac5c1409b818a1e4404d854b03d5031657d854b19fd00f60048667051e19ec3eb8763078a0c7c1db9101007a0314a1b896921c2071456e8aa515c20afc93b431f8012199c147867b0f961d2448382a90a9610247bf8b5a851f199c004852b0a3e29a453789f914324fbc01f428590021a8c2648ec70b1a09b6428857084af0d7c00c87ff0c4e095c97f8af12202031498986af1439095e1af80190d8e199c004825d0cfa1b2c3e58af124da0edc9898efd17be4fac0fd87a2845702842d385a4803303241158018849b0e141c0824c837306e41ce424d851e199c00486770cfa1f343d0862704ae046c38183c1049a0a940a5876509ee10147c5826c849b199c004867d0f9a1d4c126828484db39c41948cd0849b09340de42579002095a12ec25d04da0dbc43b430790322414426813111b905ae0b5917685ff1514393428f870a0ccc147867702360d1c183838100120c7c00486670cf61f5c3b1832918ee0bfc5bc4329801219ec3e587890f9a1d4c06293f31a0e28d44348d12860f0d1c1c08667120e002433d87d70ec61f2c3a487cd0f5a0c1c1a28f7f24ee166475784050816092c0e883591476242c63e83291a150d662ba87d115ce07ec51343478a3e14ac5378a1913f229945348353077a0a842fa859903510d1669d87d70ec61f2c3a482ff060d0cce21d8626863f3e043e687ad0cc640a42fa94330c061e449f4831f24ee0c7415090bc86530d4c15e84e304310c862408ec2860f2e3c5bf8a0308522eea17fc31d07a250dc9cb428f90020e0414742f9801209947c582f785c62cd42a18b1a85c715142a58dac822b00242028b3d0cce0452147c38504af189c0b18009051e13cc27c864f0cb2197427584e9029a095c06480d10132029c4578223069220f43f982dd82ae0f3a12bc03507d2095a147c405051e0b5600481d3115e50f4422428f882e103c28382690b4e09742ab4269882e103c240887684b715d437483af225606e455683ff13ad095e140824905a6172a08acf1b1681028e10e94c9022a028a060d46b1dc5027606081d108320d6420b86048013096c04e85d5001208be9ae934883d34fdca14400b83d238da004c009001609a40a092c5015b085c056400b84b602742ea800b045e189c17f870c8017096c04e867704ae0b5413483930cce19fc3e587890e9249b431381630baa002c2b2854f05ba4e04546828f1bf50b76549828f1bfd0b562ea880104c9095e12d809d045f1754005832884331d240ab85e906fe08bc17c938d0e361ab42ce84e10d75050e2fa8772813b0b54183821905ee027400580090086095c0a092c509f24b0c2b7841709ba193c0d284910502172c2f9832102860b74171851b0b3236ec3808e148643472c75d85ad26ba38e212bc67704ae3902183c009013a4dcc10c42f7813a09a49628009013a09a410b8141015b0fb47ca409d84b6027400582d5015a189c7618e411d622a5c09385291ff502b6005809d05aa124428282dd05c602b4542854714b50b8e72285471ba5))))) (q (q (q (ReplayFast.packedGroup 6 0x199c33e87cd0e824af455d854518110186686801900c200be01780bd8d1e0cc2030c019070a002400c8d0d028202b40368061017a147c02f40bd8cce050433d87cd0f4213e42028f8b114501b610b83a903be02ac7c792c2805f3cf410b92c30282077c0ec84f91de2106c0cb81a5214e1ed200cc02f00320b8c52c401980da006401780bd0cce002433e87d70ec6189c0a840bd805e189c698406d803200bc333800909ce200427a8c2f024e477a00cc0190a4600bc33380090cee341c33e87d70ec6035459581fb1ee23822017c06d025202f4036802f0cce00640048677030e047433e87cd0fa61d043608219046a3b0c0939055257a28444f98a0905ba281a11ac28b0a3e293c2a18a608433061c76681c5824e04b695e82fe823b061c3338a05069a04745148285038904761398ecc817b01b4094806d00322004004870d002a0bfa036c6670032002429580bd023a0bcc33e87cd0e8201b47618f31024e4af44398f3110022fba036c019005e148c29580bd023a0024333867d0fae1d8c3e687410cee01b45c9812d10fe2bfa096c801182a415495e8d5d02ee1f42036c019005e148c05e811d0012199c33e87d70ec61f343a08ecd082a049c27992bd0cb2447c096820100da07ec2a587d11b4108065d78545155904b640082e4823b02f400c852b0a4600bc3338009023a3cc45c08ced0cfa1f343a9803f18d104763338cdd1d9a049c680867d0f9a1d0495e8c071002151457640bd8cce002433e87cd0f4202f44008235003202f4400852300dd02f633380090cfa1f343a087a1017a3a047618405024e3e2c95e862718ad02f600c8523057901866038b851da6340a017c061033600bc05e854b14aa00bc333800904b60d4c2a28a1a817b00bc10086670012279c12d835313b500be00c852b00c2002408e82f3025a02f40178c86825b199c004811d0cfa1f5c3b187cd0f4204b40fd854b1ee2086474084051f16372210cc12d023a002400c82f30a461514650412d8cce002408e867d0f9a1e8400c82f30a46080411a8ad6823b006429580610402047405e8854823b002433382010032148c08e867d0f9a1e842a5812d1d0210147c58cf4825b006429186670012340c12d835318d90476576821915e502f613a841501790186100801900c2047200ac6670cfa1f343a092bd1cee01143e58749069a16cc3d685991d5e3c6c12783210f8604b42a5854507e21acc00a84e50e42147c206411d8e52199c004867d0f9a1e841a692e3024e3b0c27c84051f160e3c766811d0a960cce527851f147904764f0851f13b9018600c852b0a46080433380090cee19f43e6874100c204747988872823b1d144208f6d15fd018633380090cfa1f343a087a100c23a047618405024e3e2c95e8ac680c3199c33e87cd0e82018478d840509f2049c95e811c8643011433e87cd0f5a16647578f1b049e1f0c08783f110da3c0a17fca0d0a86282217cca170a86286a179c6670cfa1f2c3a48353075e0df40b88bde857b002415e82e5984a150c61b42bd8cce0d3412d82f2850b3b0c139c12725c5096e33e87cd0b323c6c45687c284334cd474041bd876a2722062c14902721daa04dc741069a4f92024c5f5286640a49c089ab0c41006604d802f0092031400c80090cce19ec3eb876302a32d4454a81371ccd012602492d30135031604d8019005e34c204dc0090cce006433d87cd0e8201240a88c2e803300644aa802f04b6026c191814305fe38aa04dc01904320024333867b0f9a1d4c12d81bd018a026c81442198432066c4aa401984322554024826f299a194c2f5932500323b0c1b68ec8803316841af80190641096e10c818712a908664aa8049001249a43e687a1043208d674084051f16099210cd2d3009108160a384c083732fd42a38bf0816b0be45eb4049840202d4024817f882a117414b85a282c32bb42a58cee825304a42a5854514a104a64f1854313bd04765608545186d01be036854b0a8a3662036c6ef1645018661d8b271eda2992024c0b5050a199c004867b0f961d240dc895500de22c433d87cd0f421eb43ea86c30fae1d8c08e889f0cf61f343d08f730b323e2c0248405128210b433d87cd09e613e426e81270f860d5c1aa82730cf61f5436187cb0f12055c036850b02fe08141f78060823b2ed46828b2914ce37e40fd8f730fa20d22037c2850cce002433d87cd0f421f2c3a481b9128202d43ea86c3074a099c475811d15ea28cc47d8d271ee63e2c202804900de049c094837106960862037c15702fe01bc22e411d80120a14333867b0f9a1f2c3a481b911d6047413383a50f42199c2cc8f8b080a037c09384f309ba0af4510880f15bd02d633b8393100202d2098cc3b1f12309208eca8b1bf210a466040b592aa08d408e8161050a199c004867b04b602d414288aa816b1f5c3b1854b05ca09bc00485eb275202d499282b30262285c2ba89f6826304c40fd8b7107ae0c5400342e594ae07ec3eb87631b9a1f445d3425b850a2bd40b08235050a199c004867b0f9a1d4c55887eb15bd08d61428667001219ec3e587490373380454a8d31085233220c0c235162504760b082850666017c08e8347073e199c004867b0f9a1e847c48a2b0cf61f343d08f8b080a3e242cc875318d60af426e84f7024e0d4c5c18cef054206e4036411d80be) (ReplayFast.packedGroup 6 0xb5210ccaf1076e4bfa0a1c21924be050a17ec1e3139101e654e8a2515222a8c03c8a008127034c06880150c22024a04ac61105f9024e021809501260f144e3877b0f610bf604983c5138e21f447089d5139a1dec77542f381fe135a175ccbf075e3492172c0cd019e184a16ec2dd09110b8e3358699084e1f9216ec3bd076e31b2123c247089e0b7492084372479091e2178247247e10e491d42dd888610c492542db9d820b7a16ac0030f910af600a83091cda42c469a42bb95ce327c04f8b7e85570aac73641eb834a07aa0c5d201241a0aec87041338ad637d40c5813322cd054615e8150858348948ff85e124650af62ed85d9151d0ae600a8b4482b3056422d42ab9cd6175472b428f9bba152c5b04275963e15146d84273855613da0b0c161154109862a28e30831731040c584b90aa2383212dc0070135096629185291b35095e2a88da483c307840f186b7260e1ae211fc5950b22041431784a709a905ae897816b20e108d677f8370846314fc83442199b26353c25b8d788403169c2e68249061601ea0ffc0412375074e32e84e903a312041b8412982522d620a8caa10bae2a42012c025245205420dec05f149506ae26a84a90b99065e8dd907102de45da0c7ca010a422ee20c0c4a70b2105f603d85cc82c329b4551866d0bea0c0a0acd3c3080505460a885270a3229b20a8ca870a4237d20a1ce4b0a4e2a8209fc4d10f0104ce0ab8a868253151471741159b321514588410d9d161af4a15858e81df11a46d585411b6d03a64608b1881bf1ddc0c080d58a9215146d340b58a56147c532409b8136152c557409b955615145d0406d828201b2017c24b058500661258410802b065c00a8c2f069a002433392e3024e037c04d801905ee3b0c017409b832e0054074809b185e002473b86670cfa1f5c3b187cd0ea602d433380090cfa1f343a987cb0e92234c5bc92630f0a53ba04dc0151a52005467c80ef01aa005467c80e9003210ec04d810c81df00540748b8b0012234c61740e9802a0bdc00c80df01d24b14017801881d303bc00c815101bf00549b340d58a8e347a00ac015003210ec00a80e901be045406a40e9802a03a435180d50cce002433e87cb24da1f343a08ec30656049c2a792bd1dfa513206ac009002a037c761812701a9045633380090cfa1f2c93687cd0e823b0c09392bd06464f14a26410d8a96150c57740efa58a0062074c015003210ec33380090cfa1f343a080df002a139c3bf8ac481bf00649628014815b21cc28f806e8137085c09f83a703be07643da945a80c33e9c06f841b09f5005600c838500c2026c00a8019015a00bc08e40ad815a20549b98ac4815b149428f8c3880c3002400c8061002a026c077810d0ae6199c33e87cd0e824af40938e7704961f5c3b1816701d23b341918873022a147c10087d1038602b208acecd10e6147c00888ea821b199c33e87cd0e824af409387771d9a0434292851f1b3504366a0851b1a8903be0308015003200bc00486670cfa1f343a092bd1cee01141a687cb0e921d4c96184dd29761f0c374926329de167408682da815b199c33e87cb0e920d342d987d70ec61f4c36087cd0e5e0b043e88623063a499407785f90bee06f435f40a5802207fa04dc0150032026c052802f015a045208ec1290d910456147854b03a102b600a801901361be40c740a59852026e00a85ab0cce0184004867d0fae1d8c3e687530e8200640b38e77257a092c09380ad0ae600bc07483230136152c2a280a51921026e0a1809b1642150c56c40e989ea1964a6640ad80c202b407482d102864bfa074c0ad0012005473b824b276a11e2056c01500c2002400c81670b5606cca5d809b9cee199c33e87cd0e824af4022834d0f961d243a98575075e1ba40d5837d022208c412c82fd0265005603080090032026c08a80e9015a0994004801900c2026c08a80e9015a199c33e87cd0f421f2c0b3801503120d4c08e41298a96074a056c6670cfa1f4c3608141015a054427c805f080a147c78d8dfd1766188c2fa8dfe81d300240b381610cce03a208ac1150252026c03081590286241a0acc667001219f43e5926d1bfa387ca028e5e82530454094801904ca05460a080ad00d9045600c809b0cce0184004867d0f9a1d042cc8f7f022a101427c81410646050ca264129801204a41174131876a05641be411d957215145f9409b8032047404d817d04ca199c004867d0f9a1e840b38f1b002a101427c815128a6147c098417d84ca199c004867d0f9a1e847bf82d5080a13e40a894531f12095a08ad2bd02fa3aea04dc11d0cce002433e87cd022a2cf45628599013505860b08015158905867d5854b1b6a146c6ce411d8cce0472094c2d51851047600c861501d3002433e87cd0f4209849b24061832e0182053c5f5119d018603081610032018408e88b10432167c053866702ce002433e87cd10aa04a428f864f0b9e08fc14682910512481c90a907123ba0bac15c80e88433018408e80111161029e20a8ecd28f213cc09a85a309d2029c4624197870a00620c7c5eb264a4ea48ec85be82531d0427a8129024e152c95e8aba825313d409392bd1809047609480610032051427c8667080a002408e412980c204a20c4c599031216c20a8cec7031e43da094c0090cce035409384f9080a047678d83c281ab)) (q (ReplayFast.packedGroup 6 0x25e2a2838b012d01067618673022e43b40a78041043e46ea053d1a50fa61b042a188730a962cd40538b3a818703a42a58250814316f4431409d8e0635742918a48812f309c0618a50812b0b6c23880cd056900b6015802d0b51024e2f58caa80ff02cc4b4859480fb08ec743407b88b2117425282f280f337c42918a8280c310542d1404d84ea152c3a740218cee02d441d40038006066c030400387020e1c001806104de00543bd94cd0cb617ac9928021275e0f141c282b300f202843518f6f009a01ec5f68b612922377404f90ca80f71cb4666807d16a901e61378205028e01fc047832110f901861c08061070e0cc2030c0610702000c0c9809707020e1c03c8cd91cc22fb416a8e731bba1d5c3b484671c6901e6400807900f60e1c04b800300c21a8c2b9872500fa2d644278853156a02545a6407d83f60f4c31982090ec206742a7874d07fe0cac6f4407980f6025c0308573070a0e1c5128a01103e206c1a9866b00fa06cc54e8079007e0a8430085ff0eaa1d4c106874d0ebe0c6c1be82fd07a501f61c28387012e1cb203dc06100060e040c98381070e025c6968b8d18f60d4c69f866b070a28e448483c51a7201f42cc82a10eaa1d5c0d4874d0ed217cc1ff837b1d4e34d4684827b08c61d6c027822a80c30e041c380150ef6000c1c2809300c2393c03d829d0fde5242030c09307020e1c00a877b00060e140308e47197a265471d8a87133219ac1a9809517a21fbc14e84bf041a1f9c3aa87570eb21d4c30085ff0e9a1da43f4875f0bd20df475392d107a6055429c871e812b0d4c335803f05421d543ab8759041a1f9c3a687690fd20c6c18b85ff0bd20df475392d102aa14e4a06406187020e1c00a806081270e041c380152726348a03dccd91546081c3a8926280c70bac1db877880c3151c2a08db0808f04440f640319f460ca2001c003030e0e041c38015051e0e041c38047070a00c4026c0151a69011e001826f070e0e048df859f27720044348809501a2104c32280608063005415e90cd153204dc5aa400387020e1c00a877b078a00c4184804700060aac91b400380620e0400a8387070a000c026826700c60e9400a8309153226f4666866b06a207ec04e8b5480c70e1c1c08d34809b0054026826110022d72026ce6d0ef634d46668be106a60c7499690f90ebe1d4c1cd853b1c5100c60018381070e013413383a50062024c04e403187020e1c00a877b00620e1403d80631c1a2a8c5b08cd9104634fa03dc65d06d213d2031c3870cd60e0400a877b009a0e94133800306e20284132807b081e018c07d812880c7099c031863b161231bc146832d02f903ee14e940f28361f9a03dc4590986099c279864f0cb203ec0318461031a31bc146832d00f6172a07dc6590c9e503c13440a187020e1c15c406385321cda018c04d04ce0e943399425070a028401880631e86074203ec0151a722e3401f8c7a809b0e041c3804d012a0972026c381070e0254001804d0cba0da4139404d87020e1c04a8003009a0db403e828109ea13e420b81a480fb025427a84f90c9e196427484eb082e240c4068034809b0e041c3809500060dc403e82810522013422e407d86e20e041c38095000603ec03e813b0e0e10cc0f540fb86e20e041c3809500060a6c158813b029a1c1c1248035009a074c0ac40d781ae05ec0b88fe281af400c0b9913a814320ac28a91bd23d612bc09540638ca2047a026c40f090100160b7916880070e1c00183810499000e1c2800500960a5c00183a7029608d40ee4003800a0a5c14c83850096013400183a502c231ba001c381070e0e140028299052e0a4400a804d0ef60f1406b804b00060dc41ad875b1d223a3c11193d31e5e0284388806280070e1400180050d1e04cc028833f010603ec2ca4133800a013414880c909ed018e892916902d246c2026c385000a0a4402680831d221732002c8010266063c751800504ce0e940a1806302c317141b840638266063c75180050286099c1d2836900c5050e637828d020a06aa031d40f053608041658098800b04cc0a184f5031e04cc04b81b7070e3a8c23d84b307020e1406b836f0b2e0014140828d050601ec1e2877b0252018c0b041b7870e0e047618369078a1dec04a86b50455063e099814309e5054619c829a8287193c32c812b0952172209fcdc71c4104ce04b8385070e0e043c080d7837a364c5868ceb1b2e363c2fa846a81730a0414d40a182a227bc5508a39036e280204bc3810029001614d80050b99018e15982c1012e063a001c385070e0e04050813f05320a5c14888010006018c1e28ec3004a005c9184063878a012c001804d08e6020c172941700c602e43bd9231028648b205cc11b000602e42958525150102e611391dd24ba43b490a91bb24b2021c15f81fd03ca125a050c13f052e0a4405081d50171028609f829101420db427a80c98c9e509a050c381070e0e1409f82970c32106411380d7078a01341b48473010603240678707282e52fc050802527b608643bd857f026508661e28345043248c21a2c1510bb617643188e38827f0e041c3813f01ad0cc600a877a86433e0c900430b80a2020a16ac01517da00547398cd90fd634fa126c047002a0f1416a40d18836093204ac01501a2034c04a4161953a05440b04303877a0edc63542d58ef6) (q (ReplayFast.packedGroup 6 0x49cc7eb867d05de07cc3e986c10c4206346654173807e06046b08d57018217cc6ad81891abe198c004817324e619f412587cd0f5a4fa414e846d19ba06361d88c80831319bc6a0854709b635520c0c59f102e00fe0608d610cd6356c2f98b93190200fc1de8f7a82fb092c01e40c1800630540608d5f001205f473b41739ab616640b98d6082fb03041258d5f007a05646ab40c19ab6000c60a838d19ba35840be8d570b321bc46ae85f5030209541a6866b076e4f1406087e70fc6410c3a087ad0f861c6c95e944507ea043c0e441819ac20e3466e8003024a30520becd61071a33743378d5b000630542cf80110b962e4c13d834d076e4ab4060874b1aba1d0494f824b04a64ed46ab417380123e7a060c66b01820dea0b7c00904ed05b68f1904b243a48bc91887ab241105a6902847b0801058627a821b09f10566024801482ab05c40b9900a829b0f14027414b8ce6044a0a3d1890eda051c24f81771fb5051e3b6873b1f95035e06b8882828712ac312413d8afa298a09bd1230e7a05e40b68fe2818b105406285ba824709e486292fa816f02f405b411782921f7427b40f78b12021202acb9d04a6308a009c0550025039612282da81bb02f479e40b7a6ca05049628417026d02ce3a0875300e1012600180090091029e352842a80f3192c3494071835a0d944ac4049809201c461a8c9f0cce0dcc6eb40718a8e039402487df197e199c1b98e488093029c15b8071009214a41c58547141202cc50b4049879a029c15b8079009202dc038854701b902de3318373016d03760598c9880930f3405382b70f9e1f4c360807100f21f2c9368547111e224c0248c2e80f3037405382b700f230c464d80b38f9e1f2c3a487cd0ea6198c1de8373027901e62a380718f9e1f343d087cb0cc6039405980f700e200641c5807909a638fa07bc38b01ed02ce07280dd0f9e1f2c3a4926d0fa61b043e68753014e0adc1e680b30246045c49b89350092050c649411781ba039405380b30246045c3e787cb0e921f343a982b71972050e1de813d911a2f92091d3891b7502ce07280dd0f9e1f2c93687d30d82029c15b83cd18a6227445080490f9e1f2c3a487cd0ea6198c5fa83bd06a602ca08bc7cf0fa61b043e687ad0cc6120a05bc7cf0f9649b43e986c10f9a1eb4331827724ee3abc0fc824f009202dc18940a781ca029a07bca0b0c4e3142053cc2911a6029a072c0dd00321a9c10e8f5101ca0cdc1c5889701ee16441f1802308ea130c0e7830d1f3215c416c87671d0103de072833701ba006407b889682231bcc30681d881ef4f341e580cd09aa008a072c019043a1a9c06e85ab0be249f432a84f301ee12c206ec0190d4a0e2c06e842b0246039435540dd81ba045c333880b0222234c1b98b7e822f037433187cf0f961d2409e8f85077a0d4c08b85f306f609ec2e6413d8f9e1f2c3e687a10cc606e47d9834d03122de208bc7cf0f9a1d4c33181171f660dcc5ee4117985e00fc5b440dd80320e2c1a186a5043a225c76380dd0856056c3de80830d55037600c8f5101ba045a088c8d317d102ce25f878506f5006600180188133199c0da80068033002400c80090132001c12580b30f9a1e847b98c2e81671f3c61a409b879a005204cc54b0012026400cc019000d02665678663000e092c00487cf24f21f342cc87a10e8230bc2db90ff080a11ba029c0530131001e00a80df000e00f404d82650baa0c8a056c0030239026e001803d0cce047433e87cd0f961e8413282f700e30d340c4400780120d0c00385ed0742124c384838b0096082a003c071068602cc04d82d3000d01c61a1863712d201c4988825a806f00dc3dd4071871601c4001803d25fe2cf404d8fb3158901c61a18071015a4a1431b40ad80e202cc352832b1d96058c110834325e20ee41e684c701b60ba408880ad0d29044609490ed23ba04448bb407186864bc43528003007a0fac3488639098e04f40388570827b1a942c84111a42a2e943e3407980f2146c2948a68816725a40598110808f128c023413b86220faa09bc217021a077a099c13d10ad02560c0859480a7014c04a412ba262217a094c1290a46147c52641298e2629ba062c659018a13da08fcf51039e008a07dc0fb0a3614946b040fb81f635ea08bc115257e21948154115843a0e8c0dd41118d4e165207ed4ad009d03ee28f8df681870f943494061866614ac416403d8012018401e8015064a0a74333867d0f9a1d4c0fb94ba807b018401e8015074600240018667185219f48ef87cd26ce52ec0938753014e27ac0cc93d1277203ba053c64126e1018603085ef002a3e4432987ec80c300f400a85650046129c0618689043a1a9c1d180a700c208fc11484d481d32e742958a0281ab0cdc23a40a7807a029c1d1801481a3263c61140c3843a231c32994ad0b82013c25887bd1d15029e2f58ec90ca6533204bc0fd05cd010661184b5186900f600a803d0bde40b4162833700220c94373829a807b00540408003007a01840048041023a025c333834d0509010608e854b0a86199c1a682850081025e08a851f10e50106580851f164500f601e82d1007a00243bb91a50fa61b0406a8b1b091a2c8437b85f50aed00f61918061002a000c00480c30b3e46fc9dc86891ede106c02091a50f9649b4053803d022a025c590944f1625) (ReplayFast.packedGroup 6 0x2bca184083a85a250203fc12706ed01f678292be80eb261c2a1894c80a73afc75c403992ea150c49b402d834e30a2015c4e709ea4b1401681cb00a6139c279803900524b14015811700ea04e401682a500fa104c08d878109aa13449e981ae80fb139c01c802b022e04e41dc803509e600a485388b480a74b14029802d014e072a03ad29b010603cc0ed4053a58a139c3258112805b4b140c0402b9d8604e495f40298052189c029802b005a01d4024804c80a700ac01680750092014c6de407580fa00ac74084151c323a0420a8667001201f420280750cf901f6740841504ca014e0168ec31d02103c014811f1ea2008c09c833701c2058419f827f053500b60158029039500ae1df80ee80533a04014840f09ce108c016802b00a605140904053a58a037c0168029258a022403e8ec3258a00a4273842325560614015807f0072014c120868d012a0542044d2c50052139c289807d800e19c4026402da58a00a4003840f082a139c7618797087604d47a1835d10560224016402980fe00a4273842300fa08ec07c407da58a01f40ae81352656520a03ec07f0052103c0704029881e1054273802b00523d0c415807d01120ee400a407d89ce01f2044c671137901f603e800306b901fe740906b009e0f141c58e8120d6013c1e293cd09ce13d40a5949d01a900b6015808f005a0c1c32f40758f9a1e8403a405380a60074072404b8096025c041406f832e05547f6817b228501860ab828a8077005435380210012018404e803d00de0e0401d8271052e0f9404486ab093100ee03786a704e201fc01d808880df08747a883a311f2097c037409d802a027401194b50ac90276001806102c605640108009000e4b2414b809d21da05ac44c409d938203f2030c38b002900ee0ff90ec804305640108543007603ec04e806126ca085c8e680bd01ba4b0c0a08133034a072401e826302190276010854300760024094803d030e4dcc766824b024e02741b387470fae1f3c33e86651b49027604e8c24825300842a180fb007600246ce8dc30a46199452a867d0c2a1f2c6e2926d036e3722010c0fb00760024333867d0f9649b400a81591ea20e2c0d6802111a204aa010c5650a9e0e2c0109381025106b66f2852314ed04ae6f0852314e5027629182fe80df23fc2c2403b8076002403786650cfa1f343d081bb05ed00ee037851f013a15142a5803b0fee24cc468409d813a20fc58088d1166102762a1887304ca20e44684021813a00c401040fb81be03ec09581ad270a148c6ef854304b106b69b9936526ce199c20281d32691069e0d694ba8257151c2a0851b1b3103ee06f8677004a04ac07d814109f2079429281a683cb198c20281d300124d2401e818703c3092c61481dfa8ce52ea0eec003185107562738112839f0e54a5d41cb80060e4a0e1c031297507063338735001219f20ddc0e91ee501e603c942d13fd01e62f6869f03760ea403c84da837716ac1af87150c9e136a087c5f5076e4f141a6866b0fc61fa43a087ad0f861d8c95e85e307ea043c1e981c311a9003e00487cf0bea05bc3e9854924e63f5c177854b0d82003c31040fd86de03f2031c69f00c506a608181ce821b015c08641318cda04c20d3c51b007d03c60be9466801f03c424a800e80d7429c0358211090d062e339942502c105b633790a8818b17ac0624169877a06a20b0c4e701ed018e350806281d3092c00340db80060bfa058c3a302c1029620a8ecd00b3016408c4031814a00c416640a5814a00c476340a5814a17ac351914902d902961df9055009a17ac35181bb0c6a3b5c26785670162036c18783350be60efc82a80a512d24c940ea8003298e153c018803d00120054138838b01064cac7eb81a70db605a4074818b03822a7c52f899b14f907062238155072d02c61df80b083770efc82a856710b21c720d3d0ed28fe0aea0b6d42b296a08ca0b4c2bb191e077487640938f9e1f343a08367023900c601885eb0d46024c2c382930c7902c682a8858812717ac8738169016217ac351858b01261364a6b8634829f005402640fd80b2053a058c6a30b1a1324058803106d60f942d781a6816317ac0dd816900621a8c3428079105e1bc426380fd077e13242c3864b20e61bac31a80b10f1a158ca4e8297072207040b181cb1d3e005c0a1816d03be00fa0ddc5eb0d464a747e4830121cd03f6351864d0d0900c62f586a31daa00c401e8217009900c62f5803107ce000c19d94cd0ca603f4264858b034f41541d540fda76a17ac35187b721ce069c1804031806217ac35183dd07ca03f41dd40938bd61a8c26381ba80634ed404985eb20aa00c411141df83be115421f922083bf07c482741dd83ba43a421f8fc483bb10f422a8fbc83ab0abc9c58f9c83a7002478d41d181661f32002d04f000a46c20e7c5872909072645a88768233053c08c84f283530a842fa839903521d6431f87e91dc506f60f086cc801f003c25e41bba97e1a4a062c0c520a906e671485431b9d06de33485f526ed050e0a18808836b129c06d41ab803a1aa20cdc335011e08e20c9c109095e164a0c7c243035906360ab85e912d61d342a787610ee106261a683b7259d06062738671070505ce0be8e76818309ac01e403f9ab206240c08d6102e635746ab803f056e03042f9891b122e357c33185d526f2)))) (q (q (ReplayFast.packedGroup 6 0xd3c0b44019806236f2003c019009a0e44003403f876e1cfc3a0926d0ebe015477e4007800e278c2a58a5080330064001811d007e002404c403f817a1fda003c00302ce01d4007803f000e029402f403f80c20134a16803f166501d603a804d014e02b409786670a56020a053c0751672002403a8b390133000c561817300bd01d601f8b33285a018201fc03f00ea4d5c02c403f807e1bf203ac003010e0182034ccaf006232a2030c52f01d500fe1c6804d00be000c030803f001d01867668415007a080c1c58118807f00fc2ed805f000605cc08e405f803201d201fc38d00be00fc71880191c3d00fe01f806100120262030c6a500be00fc1c68b391c4201841d085ed067a0e2c02c8a5d196204bc1de818f053a4942030c061071a2f1c129834d1c5e1e94202877d001e10246d84061871a2d1202fc0af064500fe001838d1892312c00c8c43000600c456240278e7e1d04936875f03ae1a62007c003001e0e34013402f8cd20ef43e24027804e00bc007402799ca0a7ca29800f004e1a7c01f864f0cc213d409383b7257a1cfc3a0926d0ebe1a6c02ac70507a500fe01384db001d00bea168027801e0e344148445001e01540138b03000630a49ab83910515009e00780270cde00bc76192c503a900be02a800318520d3402f81b31246009c017803f00e21d04030929f252601a2038c3b70e961d7c3f192ad0bd204c41e88efd21620bec076855d014d018602a80031852017c0fa87410ea64a845cb83a900e252ea02fc055076e009c00783d30ebe1d843a0874d000630a41a6949b255a09ec02f816d00d1017e00792a1172e00ac1c88061007d015602a828b040e0edc01383d30eba49b4104805f10664f142a98d6880bf1bc400740558722003a017c02f0006514a017c05f00aa33b4348800f0d1200bc034937d1066017c02a8ce70d1a44645c0834d02d231a202ac6910d1200bc034868d2232515402a86910d1200bc034800f26fa20cc18e92e1036250b46c340558d22003c344802f00d24df4419868d22322e746c8831d01c6323a017c02f0b5603ec5ce834d06be01540078d910b321e9420286d3007e4deca0140fb80be03ec66d80fb001e03f441986f11a9103ee01785ab00be003c2a3839105161b4c01f80fb172e338412987b881f7003c2d586d3007e017c017837709b6049c32784f3080a0bd4129894519ce0d3407d40fd805e515418e825325f100be01780fd1a8a15046a140fd805e151c083402f8d22003c34487af1066017c07e8d511a96244466d834d0bea16649e283b7024a04243f187e904aa093c3a087630ada00ba084d3c528d6526a07ec5ab01fa01b443940fd81fa150c02c40fd8b56150c1a6800f0da600fc145805f19be03ee34680d1876e063202fc38d001f20dc02f883701f602f401888330006222c61780d1157a003c61140d1800630bc0188833001203f435383a3043a034207ec00301822d8c61780311066300c18e816f184503ee07d8069106e002400a838102e630a207dc159106d01c61d8807081f319ac1de80b3111103ce92a925b0a7e467a077d1cb023903a6a5d83ff1bd90396254827c81c30c1409d40b59d8602d206ec14311d9031e06385eb0d3a0a4c76a40c78bd61a7431a80310de23e8c01b946e8187073c614409d9c0a030c6fc8003187a2ed41298e010b32039468292a10e821d7c39f926d27da14dc7b885790139030e07080e51a0a2ed40018c3d01ba030c39f874124da1d7c06340e5871a06e407080491bf103860dc8003017a30f206ec86f1bdd02764b08e051dfa0edc7b890b109460f4407681e705e20272063c69f1c0a3bf43828f70818721bc6f7834d06c20d8c950824b024e37e401e8377037102f60be80091ced02be01880de805f00bc087400f805e003a053c02f13910276017940c813700bc24b4097805e0c9a04ac02f0f3d024e0179302811f1e0c69e408d82121732045cb8713f62ef2043d42d188901f629085271bbd01d6598854b1b5101666d9805900fa38d202cc059001219dc03a8e7702fa388a041c0e90ba101f6a168e2a80eb056471a405980063132029c0390716053a01cc0df00620a5c02c85b90072014a02cc36f00b100e6144803880a70dbc14b8e790496072c7c882890356031c093847f009a002404981cb00a60f6403782b305f229f45018a5f13362a7a029c1cb041e030a01cc64b0ca61aac28680090b960c24372402f8072026c01c802f00fa00e4331807500a600e433188e280a700e4331866500a63b3c4b7407d801219f401c402f805e01f43e68003012a25e42a1893a80fb01f40e188da80fb000c3e687531d72311c01887cd0ea63ae4614402f81061f34017807d007201244d28039018200ba03ec3a1007201243d6808d0116179c4d8807d0d4e023a03ec07d223100be01787cd0ea6022c44084bf10b900be0438003005d021e3e6872f0116021c161824b0ea63ae401c8049007a2332017c03900921f34397808701162294017803d007102563d68eaf0ea630bc75c88d6810702541af803903821d544438eb9117501d600188b6807301d40418038811f023c4cf40958006221a01cc9310071023e2a3895280fb0234043808b0ba6023c752807d1d59023e2e99401262a023ca5182b51f1a013a047c5d3260e02340458ed91ea61e6423e8f588113) (q (ReplayFast.packedGroup 6 0x2d62a5805880e710b4039407b885a01ea03bc42d00ed014e2168052801f10d400740b3887e003a057c441001d02b6225800e815710c400740a98a42003a053c5d7001d02960118114812302440da40a1818e031204fc0d303250276305807c80e30edc3af807107a5026e3d28008813348c42819168812f1164123800e81271e040074039807230a2045c01101010006000813e8113000452e4087800230ca041c001058d020600081b880ff0004324404d8002013203ec0011b7901ee000852c80ef00042994075800214c2035c0011c1501a60008baa80cf00046d14065800233f2030c0011bb101660008b5c80ab00045ff40538002177a027c00117d500f60008bec8077000473a402980023772010c00119b100560008c9c8027000463340099baa000600a80010772002446886a7005205640098ec30a1e0994044902a80270024014803a80130ee40008003009e00f420a800904be09c47988667004219ec3e687f10e82004a027c159045d00a60ac8001018200a4333838b00a6008c0f4867f0f9649b43a4886100aa013c02c858325f901660ac81ee80ab05645c880e880a705640608264809f0564448404b86060a9a024c3a30d121a1c029833705be012410a934b07d50126029868907460cdc17380ab0046012402580550d0e1a241ee804f20d6483c03d405587460cdc34383eb270e0352024c0530d120e8c19b82df281e0b9c0558687056e0f3436b86d500ca0bb402481bd07d64c7c9b08edd012501261e683dd01ea013c35b928b298e4d14232804880a70e2c14b83cd00a61ad402783370db2019c15b86d705de4d149e1928b298e1b7c24784ad037e025c30e86e480a71a1c34482b707460f341ee853507b60a2408881bd01520b3c36b80bf27ba4d8498f819b0dc6014c30b920f012e126c36e4053817e0f345688049891e024a011c21d0d4e00ac2c894b5004501060238cee80731fe4a5d40378cda0b82009c127005900060098037000219dc01c80531d8500e600980010006092c01080ee800300541c5800f0006004c0048015000200e461782ff0a561a043e986c1009201043108c5f0be60ab2024c003286640a418a815f1851011e2a18006800300040018c47007300240b98036802700f401b4001806e030400a8037006219dc82a838b0142000c01780810496201c00980310cee30a424683df151236fc5e9812f013e00e40004037802a0e2c01b8049001e011c05a812700124782023c049000e0a5401b838b00924b647fd8127000e1f2c3c48ec30a8636742508a54806f0e040248224805f1504003401990f63472003c019005e001c686402f8032001c01b8d1080330e3400c40078006001c00c80871851001e00383910031001e017804700c2001c103805900320d3433583b703120b2403b812704f63b0c0b68de0805f01840038207005e01641298068808f0184003802f056e01641a683b7031201dc0938ec30139001e02c8019000e384434f803f00fe4af2003c059005e001c00c80371c1e031c70a831d25c2384a01bd42d0031001e0038059005e006434f8054800f00bc030805904a60d7c00381b32976030c1a78046805f00dc003802b005d01a61a683b70e8500be017806912e6377c02c8061079a1ac41a681570bd225ac3a586c50e9a058c2af87410fd21d8495e90b107a20f4c093809b03ea05dc27c8147067e45c2034c05900c24dfc02fc2070aaa082201bc02f00b20f345de808b006e07341044037805e0f3404580591d86049c1518b72805f016401783b7069a006434f8061065e06345d7402f806e017c00c87090d3e0cbc03484db0cc250b4017406980321a7c02c806100d2379a017c0070752016401781f500d603e4712402f80d60164017835080d7006434f805900c23284034c34d01a1017e02c83b700be0d3402c806100321a7c0c6942d11d9017e3698018806f006400380370d3e017c0658653102d017e01b806100b20d341db80190d3e06340c08bae806f018402c8037177a0d341db818900ee049c7618bae806f01842d58019018e0164003834d076e00ac01b8163001e134402f807726fd017e003802b00fa017c6ef810108490186528854714e20064a168a7480bf006470a8bbd00d6383a017c5f51c49006601780150031015601f92a0805f00bc02a822f00be0cdc01780551952000c621801900b2001c1d1821d112e00241d681d10f9d017e01780551952000c621801900b2001c1d18bbf00c2383c10e805e80c300bc02a935c80bf002402f8e1c80ab012400c402f80aa00640048007018216ac0018059074600bc018821d18922f14716806900bf1f3c3e68753215a0d944f5405580320164004800300aa078401e40558032002402c800700060e8c353821d131e30bc0788cac805f00640048059007a092c0ef81dc803336f40018c4b000e32c400c83a900b200bc52e8615042e38c407c8e2e805f32c402c83bd000e00640158de90752000c625834f1b7a00bc3a5874d01661d840fa821d292e345a00cc003189632c41a78db10a8e36f400c8e21000e06cc5e3825300aa003c02c80b714ba0d84023c73f24da1d249a9866b077a15ec01793f30d32011c1be40559b62006471084090006312c5e3825319620d3c3d28e2e8033006400881b880332f1c00c8e311962016471780031896) (ReplayFast.packedGroup 6 0x8c008c40f0322049c20b802508ae0a5c1488003000e005409c801100aa013a008c013008e07d42a7856b0ae20104024823d0ca2092414e94b300a2063c008820918bd01462a1804a804b006c207817f0c7606440288013008e060c030401b80b6000c012929b000e024c0d4847b003500960c881c722d900560098025002a015200dc00b01e6006c059806680a7154c12b4047803e00d401e803b004a011c029856f007e4e72034c54125d9019e92392530a7e466a032c01307d9018e268809280c300a400b80dc80bf495c0b891728023004403c404b8022012a02ec011011d0006031800080b300449ec405780220b7202ac4510001005e0088016801b004400640538022068a028c011063d013e0088826809b27c4000404989b60002023c01128d1010e72a800080834abc000403f8de2000201ec685000100ee34f8000806f1a0c00040358cde0002019c69d000100c6008804080570044679402980220f12013c01107910096008822680470ddc000401f8722000200ec0730e5601da00cd42d000100561368011871a0002007c011001e411c056921c801f02ac007904a8023486c82280b32431002628e855123710006004808b000100260088023000e00742a180690a8600542a18001002601f4033803100c20c7400f40018002007400340018022008c00380270762009400c834f0002004c00485990a86019c33484df1e6900960098025000d009e02380148047011c03240218cd202bc34d401f815e0fca00cc003010d004e009801903960046008807c80274b1400c804c802300442b2838d0006008c2a7804d003e225c1d687bd014a066401080130cae0152010d2bd0ff21cfc9848020804b15642a180668047008c14683e707721a9c1a0809f0b99008e1c68080803f0e34026838b024e08741d181d900465324306838d01121ed40a3401d8a8600a200dd07504624002008c38d0099002e008801f003600940058043003a12a422487da803b007c00d80250016010c2248011003e006c012800b0cde007426d80430b92173c01392db0a9a103c268402780660904a7d8879296d009600580110cde010c278401f8022002c33784db01bd00761c8833e8037004420b800b0cde136c96d84d08023002c012807d0022007400d801f082e106c028805b00ae143c0008003014e01ac6238027011200ac13d81cb069a532401b805910261d2a015c043011a0172013c0430f2e1ea4327817501ca1722008c02700160044a24841300fa010c01a810501fe00ac12f80b8806b0094013841500160044a24841300fa010c26a84a90b9a0a04015c0350b7e072c051804c804f00ac0008027014e0134207807d0996002c021854d016e0a042e681cb043a0e8c35380a50aca03840484027804e0094005803b00c2000c0858c4709ea049c015804f016a014c3d393430002010c0c580f7258601ac116928f011219a439f834d02ae1d241bf82870bd100ae005810b00fa013496180230395009e5d18027009a009403e802b00da01ac0b28089067e02a2013c0250006311c000807f069a101404d4025809a009400580270b9a18b402e4027804a014400580270a1e010c0a4801b050600fc32786590b9212a40e5821302e9009e0ad81490161009602180a1004e000c005805f05060a040d280490c9619cc2e3807107f2002404e944902460abc01f83430716058c044833f0a7a00941e584bb0582020c01e40498016009c001804300e201241fe85c8809312a423d83fb029a1bb426c8049289212c2038c0a10839017e00580c90016173425486090c5618a49f3927d007f4b0c0e540278016010c20b810b009a021496194250502192c2e6862b0c5249f40e5400b801600fc03e400b807e002c34e8e55071a009c0388095017a4d6c02f87e30e82000c1c881c509e902f61c6887b012b3474001839118522a041a683b70bd21fec3a54071807e390c1c68d37004e002c34e8e55065e000c1c884f5024e01c495e812d104a3002038c73f0e92151c154402780161a7419788ec801700fc268803f0016115c1c680d9079200641c8929102c64f6401380711a4234f40208a370a3a15543684071876e1582013c14301ae29aa00cc3910301002e30b803f09a200fc22b8415001621d430b838d01b20f2402180270bf6186c2fe8019076e01c477e87e50fd21d343b180bd017e0f5406092f9012a526a060c17b01b60e2461440bfa4120b5c91740bda09a0b5c81d40718a9e363447683ed0285009e30b838d01b20f24307802700f20edc919905100e2036c1c488f280e305ec3ec40278cd60d3403883b7024a435401382e32466488c828824f04aa0c6495e8179178501c61c68018807f01c420a803f0006011c61640798006303a01fc4c900f21a7c197803e815f1564003403f869a0ddc093869f11da02f495e873f007e0e443a480af153502f61a68377024e0e341c88a33257a1cfc3a480af8bd20e3400b4079808e4aa2038c081072202041bb8473077e334c39c81270d3e39541c680030ae602fc0188715036602f417f807100f223b40578a9b007e4a3a038c2ff069a2a4c5328a31257a1d0403840bf81020e341df800306ee136c66984730cc223b405780bf01522a6a05fc127017a0bfc54b92bd076e009a05ec0a911d902be51980a98152055c8b580af1fd1))) (q (ReplayFast.packedGroup 4 0x1247718df0800b004c0048005001e013405d400f8002011c0074005801200a40008013007a193c27a84f319a600440058457000a48c48b4904f236201ec07381e30f1600749a88568801300240148001002600f432784f309ea002c9108cd30131003e02184f2801b11cc00740098012003400ac023012e005400d400d80520194006401f832a0c2a006c0130ad6050a004c04d03ba0134a5d802906be0d340048007001a007c0ce819f034201a42ac8021245e46bc91587e30e82030c016804502ee2ec411b401fa32a465c4ac84ff0a024adc3aa400d809a00040cc8039024e010c27a4009802615aa000c013004e002400080068013009c027801f006e01040098163007600cc00380290ad615fc0068057009600242a8805f040e12dc02e4001805200ec0198001297615ac0348543004a36ec6cd802b07e648d430f922a804f013c01b801f0082004c0b1803b00664a4406c833f0016009c037800d028648d48d8813d246100de009803b09e615ac32c801f02c6013c01b845d0522173c030404f807600cc268804f003e0a440098163007600cc04b830b019a033c9ed815300c1013e01d803300c5006600f801300324e445314049869a1f8c3f287e90e821d343b183630dfe526a023c01f0083005402c804f08bd00960299406802b) (q (ReplayFast.packedGroup 2 0x4dc006400fa44a48bc29f9194801b01d43c59351001a02cc90f91630a2e4482006d04d1fc6145c7e6400b80360032001c0050052003c00880030016008a008c03f00260024476400b801a11cc005904f246202cc910400f802600240268003007e23b2001c013001200c46fb9411000630a46f988ed0032) (ReplayFast.packedGroup 1 0x5e000c000803d006a005a001c0290026002400280030176019400a81030b0e002c00384f909ea11ec37a800f003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37855 : (runProg 6 (evenMask 217) (s37855,get4 s37855 0) p37855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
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
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h51 h64 h79 h84 h92 h93 h99 h102 h106 h108 h109 h116 h117 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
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
  have good : Claims4 f s37855 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4004,(R Z6777 u116 116),(R u1 Z4 1)⟩,⟨Z773,Z4782,(R Z7658 u116 116),Z773⟩,⟨(R u65 Z1704 65),(R (R Z5339 u93 93) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2840,(R (R Z5807 u51 51) u117 117),Z2840,Z2840⟩⟩,⟨⟨(R u84 Z187 84),(R Z4251 u127 127),Z6888,(R u84 Z187 84)⟩,⟨(R u84 Z947 84),(R Z4884 u51 51),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5523 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z5976,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4456 u117 117),Z7056,(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R Z4994 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2196,(R Z5617 u109 109),Z2196,Z2196⟩,⟨Z3437,(R Z6280 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4632 u51 51) u109 109),Z7298,(R Z571 u28 28)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5235,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u46 Z2467 46),Z5695,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3690,(R Z6616 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4044,Z6807,(R u65 Z24 65)⟩,⟨Z804,(R (R Z4821 u51 51) u93 93),(R (R Z7780 u99 99) u116 116),Z804⟩,⟨Z1770,Z5361,Z1770,Z1770⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z5826 u109 109),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z268,Z4287,(R Z6910 u99 99),Z268⟩,⟨Z1032,Z4901,Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R (R Z5551 u93 93) u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3303 126),Z6048,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4484 u109 109),(R Z7138 u99 99),(R u65 Z430 65)⟩,⟨Z1202,(R (R Z5011 u102 102) u127 127),Z1202,Z1202⟩,⟨Z2251,Z5635,Z2251,Z2251⟩,⟨Z3505,Z6348,Z3505,Z3505⟩⟩,⟨⟨Z618,(R Z4674 u51 51),(R Z7419 u108 108),Z618⟩,⟨(R u126 Z1541 126),(R (R Z5260 u102 102) u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),(R Z5722 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3776,Z6688,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4094,(R Z6835 u108 108),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R Z4841 u109 109),(R Z7810 u116 116),(R u65 Z851 65)⟩,⟨Z1828,(R Z5390 u109 109),Z1828,Z1828⟩,⟨(R u57 Z2941 57),(R Z5844 u51 51),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4375 u93 93),(R Z6955 u108 108),(R u7 Z314 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4943,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2055,(R (R Z5572 u51 51) u93 93),Z2055,Z2055⟩,⟨Z3335,Z6124,Z3335,Z3335⟩⟩,⟨⟨(R u106 Z479 106),(R (R Z4535 u51 51) u102 102),Z7199,(R u106 Z479 106)⟩,⟨(R u84 Z1225 84),(R Z5038 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5654 u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3564,Z6432,Z3564,Z3564⟩⟩,⟨⟨Z663,(R (R Z4707 u51 51) u127 127),Z7503,Z663⟩,⟨(R u27 Z1571 27),(R (R Z5287 u51 51) u109 109),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2611 u122 122),(R (R Z5738 u51 51) u102 102),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3833,(R Z6727 u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4204,(R Z6866 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,(R Z4868 u109 109),Z895,Z895⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z5414 u117 117) u127 127),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z3018,(R Z5862 u127 127),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z336 7),(R Z4416 u93 93),(R Z7007 u116 116),(R u7 Z336 7)⟩,⟨Z1125,(R (R Z4975 u93 93) u117 117),Z1125,Z1125⟩,⟨(R u57 Z2097 57),Z5591,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3384,Z6212,Z3384,Z3384⟩⟩,⟨⟨(R Z541 u79 79),(R Z4601 u51 51),(R Z7246 u116 116),(R Z541 u79 79)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5056 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2423,(R Z5679 u127 127),Z2423,Z2423⟩,⟨Z3616,(R Z6508 u99 99),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z707 7),Z4742,Z7572,(R u7 Z707 7)⟩,⟨Z1640,(R Z5305 u51 51),Z1640,Z1640⟩,⟨Z2735,(R Z5790 u109 109),Z2735,Z2735⟩,⟨Z3881,Z6753,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4016,Z6790,(R u1 Z12 1)⟩,⟨Z779,(R Z4788 u102 102),(R Z7701 u108 108),Z779⟩,⟨Z1724,(R Z5344 u109 109),Z1724,Z1724⟩,⟨Z2858,(R (R Z5813 u117 117) u127 127),Z2858,Z2858⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4264,Z6893,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4888 u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u46 Z1929 46),(R (R Z5528 u93 93) u117 117),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u126 Z3197 126),Z5996,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z387,Z4464,Z7062,Z387⟩,⟨(R u71 Z1169 71),(R Z4998 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2212,Z5623,Z2212,Z2212⟩,⟨Z3446,Z6296,Z3446,Z3446⟩⟩,⟨⟨Z577,(R Z4644 u109 109),Z7308,Z577⟩,⟨(R u92 Z1436 92),Z5241,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2490,(R Z5699 u51 51),Z2490,Z2490⟩,⟨Z3716,(R (R Z6640 u99 99) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4058,(R Z6814 u108 108),(R u65 Z28 65)⟩,⟨(R Z808 u79 79),Z4826,(R Z7787 u108 108),(R Z808 u79 79)⟩,⟨(R Z1790 u51 51),(R Z5366 u102 102),(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨Z2907,(R (R Z5830 u51 51) u109 109),Z2907,Z2907⟩⟩,⟨⟨Z287,(R Z4294 u51 51),Z6919,Z287⟩,⟨Z1046,Z4925,Z1046,Z1046⟩,⟨(R u71 Z2013 71),(R (R Z5560 u93 93) u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3317,Z6068,Z3317,Z3317⟩⟩,⟨⟨Z441,Z4506,(R (R Z7154 u99 99) u108 108),Z441⟩,⟨(R Z1207 u20 20),(R Z5024 u51 51),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2261,(R Z5639 u117 117),Z2261,Z2261⟩,⟨Z3521,Z6368,Z3521,Z3521⟩⟩,⟨⟨Z625,Z4683,(R Z7442 u116 116),Z625⟩,⟨(R u126 Z1546 126),(R Z5265 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2556 u117 117),(R (R Z5726 u102 102) u109 109),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3799,Z6708,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4110,Z6850,(R u1 Z45 1)⟩,⟨Z859,Z4846,(R (R Z7823 u99 99) u108 108),Z859⟩,⟨Z1832,(R Z5394 u109 109),Z1832,Z1832⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5849 u117 117) u127 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4392 u93 93) u109 109),Z6971,(R u71 Z318 71)⟩,⟨Z1105,(R Z4947 u51 51),Z1105,Z1105⟩,⟨Z2073,(R (R (R Z5577 u51 51) u93 93) u117 117),Z2073,Z2073⟩,⟨Z3351,Z6148,Z3351,Z3351⟩⟩,⟨⟨(R u106 Z484 106),(R Z4544 u102 102),(R Z7208 u99 99),(R u106 Z484 106)⟩,⟨Z1232,(R Z5042 u51 51),Z1232,Z1232⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5658 u51 51) u102 102),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3572,Z6448,Z3572,Z3572⟩⟩,⟨⟨Z680,(R (R Z4718 u117 117) u127 127),(R Z7510 u116 116),Z680⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R Z5291 u109 109) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R Z5742 u102 102) u127 127),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3854,Z6732,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4218,(R Z6872 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z902 84),(R Z4872 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1877,(R Z5509 u93 93),Z1877,Z1877⟩,⟨(R u57 Z3030 57),(R Z5866 u51 51),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4424,(R (R Z7020 u99 99) u116 116),(R u7 Z340 7)⟩,⟨Z1129,Z4979,Z1129,Z1129⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5595,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3390,(R Z6228 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z547,Z4610,(R Z7263 u116 116),Z547⟩,⟨(R u92 Z1317 92),(R Z5203 u51 51),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z5683 u109 109) u117 117),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3641,Z6524,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z716 7),(R Z4746 u51 51),(R Z7615 u99 99),(R u7 Z716 7)⟩,⟨(R u92 Z1650 92),(R (R Z5309 u117 117) u127 127),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5794 u109 109),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3886,(R Z6760 u108 108),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4028,Z6797,(R u1 Z16 1)⟩,⟨Z784,Z4796,(R (R Z7716 u99 99) u116 116),Z784⟩,⟨Z1741,Z5349,Z1741,Z1741⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z5818 u51 51) u109 109),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4270 u102 102),(R Z6897 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4892,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u7 Z1981 7),(R (R (R Z5534 u93 93) u102 102) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3208 126),(R Z6016 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4469 u102 102),(R Z7078 u108 108),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R Z5003 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2238 u108 108),(R (R Z5627 u51 51) u109 109),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3472,Z6316,Z3472,Z3472⟩⟩,⟨⟨(R u92 Z584 92),(R Z4656 u51 51),Z7334,(R u92 Z584 92)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5247 u102 102),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z5704 u117 117) u127 127),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3732,Z6656,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4070,Z6820,(R u65 Z32 65)⟩,⟨(R u1 Z817 1),Z4832,(R (R Z7792 u108 108) u116 116),(R u1 Z817 1)⟩,⟨Z1820,(R Z5370 u102 102),Z1820,Z1820⟩,⟨Z2924,(R Z5835 u109 109),Z2924,Z2924⟩⟩,⟨⟨(R Z296 u102 102),Z4306,(R Z6925 u99 99),(R Z296 u102 102)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4932 u51 51),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2024 u99 99),(R (R Z5564 u93 93) u109 109),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3322,(R Z6088 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z461,(R (R Z4523 u102 102) u109 109),Z7176,Z461⟩,⟨(R u84 Z1213 84),(R Z5030 u109 109),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2265 u42 42),(R (R Z5643 u51 51) u117 117),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3531,Z6392,Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4691 u127 127),(R Z7459 u116 116),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1557,Z5278,Z1557,Z1557⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z5730 u102 102) u109 109),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3806,Z6715,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4114,Z6855,(R u65 Z65 65)⟩,⟨Z881,(R (R Z4851 u102 102) u109 109),(R (R Z7829 u99 99) u108 108),Z881⟩,⟨Z1836,(R Z5398 u51 51),Z1836,Z1836⟩,⟨(R u121 Z2957 121),(R (R Z5853 u51 51) u117 117),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4404 u51 51) u93 93),(R Z6978 u108 108),(R u71 Z325 71)⟩,⟨Z1109,(R Z4966 u93 93),Z1109,Z1109⟩,⟨(R Z2077 u102 102),(R (R Z5581 u93 93) u117 117),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3357,Z6172,Z3357,Z3357⟩⟩,⟨⟨Z493,(R (R Z4550 u102 102) u127 127),Z7224,Z493⟩,⟨(R u57 Z1245 57),(R (R Z5047 u51 51) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2402,(R (R Z5662 u102 102) u127 127),Z2402,Z2402⟩,⟨Z3589,(R Z6468 u99 99),Z3589,Z3589⟩⟩,⟨⟨Z689,(R Z4728 u127 127),(R Z7520 u116 116),Z689⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5296,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R (R Z5746 u51 51) u102 102) u127 127),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3861,Z6743,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4228,(R (R Z6879 u108 108) u116 116),(R Z162 u20 20)⟩,⟨(R u84 Z906 84),(R Z4876 u109 109),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1888,(R Z5514 u93 93),Z1888,Z1888⟩,⟨(R u121 Z3047 121),(R (R Z5870 u117 117) u127 127),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4436,Z7038,(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),Z4984,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u106 Z2171 106),(R (R Z5600 u102 102) u109 109),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3417,Z6244,Z3417,Z3417⟩⟩,⟨⟨Z553,(R Z4620 u127 127),(R Z7283 u108 108),Z553⟩,⟨(R Z1339 u122 122),(R (R Z5224 u93 93) u102 102),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z5687,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3647,(R Z6576 u99 99),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z723 7),(R Z4750 u127 127),Z7634,(R u7 Z723 7)⟩,⟨(R u1 Z1668 1),(R (R Z5329 u93 93) u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z5798 u117 117),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z3974,Z6764,Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4040,Z6803,(R u65 Z20 65)⟩,⟨Z798,(R Z4817 u93 93),(R Z7769 u99 99),Z798⟩,⟨Z1754,Z5356,Z1754,Z1754⟩,⟨Z2884,(R (R Z5822 u109 109) u127 127),Z2884,Z2884⟩⟩,⟨⟨Z261,Z4280,Z6901,Z261⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4896 u51 51),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u7 Z1990 7),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6032,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4478,Z7107,(R u65 Z422 65)⟩,⟨Z1191,(R (R Z5007 u51 51) u102 102),Z1191,Z1191⟩,⟨Z2247,(R (R Z5631 u109 109) u127 127),Z2247,Z2247⟩,⟨Z3498,Z6332,Z3498,Z3498⟩⟩,⟨⟨Z599,Z4667,(R (R Z7379 u99 99) u108 108),Z599⟩,⟨(R (R Z1469 u30 30) u61 61),Z5252,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),(R (R Z5717 u102 102) u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3754,Z6672,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4080 u102 102),(R Z6827 u116 116),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),Z4836,(R Z7798 u99 99),(R u65 Z843 65)⟩,⟨Z1824,Z5383,Z1824,Z1824⟩,⟨Z2928,Z5840,Z2928,Z2928⟩⟩,⟨⟨(R u7 Z304 7),(R Z4312 u127 127),(R Z6939 u99 99),(R u7 Z304 7)⟩,⟨Z1077,(R Z4938 u93 93),Z1077,Z1077⟩,⟨Z2047,(R (R Z5568 u93 93) u117 117),Z2047,Z2047⟩,⟨Z3326,Z6104,Z3326,Z3326⟩⟩,⟨⟨(R u106 Z473 106),(R Z4528 u102 102),Z7190,(R u106 Z473 106)⟩,⟨(R u84 Z1220 84),(R Z5034 u109 109),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u46 Z2297 46),(R Z5648 u117 117),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3548,Z6408,Z3548,Z3548⟩⟩,⟨⟨(R u46 Z656 46),(R Z4700 u51 51),(R Z7483 u108 108),(R u46 Z656 46)⟩,⟨(R u27 Z1564 27),Z5283,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2605,(R (R Z5734 u102 102) u117 117),Z2605,Z2605⟩,⟨Z3824,Z6720,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4192,(R Z6861 u116 116),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),(R (R Z4855 u102 102) u117 117),(R (R Z7844 u108 108) u116 116),(R Z887 u20 20)⟩,⟨(R (R (R Z1865 u99 99) u108 108) u116 116),Z5405,(R (R (R Z1865 u99 99) u108 108) u116 116),(R (R (R Z1865 u99 99) u108 108) u116 116)⟩,⟨(R u121 Z2961 121),(R Z5857 u117 117),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4408 u93 93) u117 117),(R Z6988 u108 108),(R u71 Z332 71)⟩,⟨Z1119,(R (R Z4971 u93 93) u109 109),Z1119,Z1119⟩,⟨Z2081,(R (R Z5586 u93 93) u127 127),Z2081,Z2081⟩,⟨Z3375,Z6188,Z3375,Z3375⟩⟩,⟨⟨(R u27 Z512 27),Z4594,(R Z7234 u108 108),(R u27 Z512 27)⟩,⟨(R u121 Z1270 121),(R Z5052 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2413,(R Z5675 u51 51),Z2413,Z2413⟩,⟨Z3596,Z6484,Z3596,Z3596⟩⟩,⟨⟨(R Z701 u110 110),Z4735,(R (R Z7548 u99 99) u108 108),(R Z701 u110 110)⟩,⟨(R u92 Z1633 92),Z5300,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2680,(R Z5750 u102 102),Z2680,Z2680⟩,⟨Z3866,Z6748,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4240 u117 117),Z6884,(R Z166 u20 20)⟩,⟨Z915,(R Z4880 u109 109),Z915,Z915⟩,⟨Z1897,(R Z5518 u93 93),Z1897,Z1897⟩,⟨Z3079,Z5960,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z364 71),Z4448,Z7047,(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),Z4988,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R Z5604 u102 102) u117 117),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3427,Z6264,Z3427,Z3427⟩⟩,⟨⟨Z561,(R Z4627 u109 109),(R Z7290 u116 116),Z561⟩,⟨(R u27 Z1361 27),(R (R Z5231 u93 93) u117 117),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u46 Z2458 46),Z5691,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3666,Z6592,Z3666,Z3666⟩⟩,⟨⟨Z769,Z4775,(R Z7641 u116 116),Z769⟩,⟨(R u65 Z1692 65),(R (R Z5335 u51 51) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2829,(R Z5802 u51 51),Z2829,Z2829⟩,⟨(R Z3996 u93 93),(R Z6772 u99 99),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4006 u102 102),Z6784,(R u1 Z5 1)⟩,⟨Z774,(R Z4783 u127 127),Z7659,Z774⟩,⟨(R Z1706 u99 99),Z5340,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2848 u51 51),(R Z5808 u51 51),(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨Z189,(R Z4252 u127 127),Z6889,Z189⟩,⟨(R u84 Z950 84),(R Z4885 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1925,(R Z5525 u93 93),Z1925,Z1925⟩,⟨(R u92 Z3104 92),Z5980,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R u71 Z369 71),Z4458,Z7057,(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),Z4995,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2198,Z5619,Z2198,Z2198⟩,⟨Z3441,Z6284,Z3441,Z3441⟩⟩,⟨⟨Z573,(R (R Z4636 u109 109) u117 117),(R Z7300 u99 99),Z573⟩,⟨(R u92 Z1432 92),(R Z5236 u102 102),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2472,Z5696,Z2472,Z2472⟩,⟨Z3691,Z6620,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4046 u127 127),Z6809,(R u65 Z25 65)⟩,⟨(R Z805 u79 79),(R (R Z4822 u93 93) u117 117),(R Z7781 u99 99),(R Z805 u79 79)⟩,⟨Z1787,(R Z5362 u127 127),Z1787,Z1787⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z5827 u109 109) u127 127),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z269,Z4290,(R Z6913 u108 108),Z269⟩,⟨Z1038,(R Z4903 u127 127),Z1038,Z1038⟩,⟨(R u7 Z1997 7),(R Z5552 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3304 126),Z6052,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4485,(R Z7141 u108 108),(R u65 Z431 65)⟩,⟨(R Z1203 u20 20),(R Z5021 u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2252,Z5636,Z2252,Z2252⟩,⟨Z3506,Z6352,Z3506,Z3506⟩⟩,⟨⟨Z620,(R Z4676 u51 51),(R Z7421 u116 116),Z620⟩,⟨(R u126 Z1542 126),(R Z5261 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2542 121),(R Z5723 u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3780,(R Z6692 u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4102 u51 51),(R Z6837 u116 116),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),Z4842,(R (R Z7813 u108 108) u116 116),(R u65 Z853 65)⟩,⟨Z1829,(R Z5391 u109 109),Z1829,Z1829⟩,⟨(R u57 Z2945 57),(R (R Z5846 u51 51) u127 127),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4380 u93 93) u102 102),(R Z6957 u116 116),(R u7 Z315 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4944 u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2061,(R (R Z5573 u93 93) u117 117),Z2061,Z2061⟩,⟨Z3337,Z6128,Z3337,Z3337⟩⟩,⟨⟨(R u106 Z481 106),(R (R Z4536 u51 51) u102 102),(R Z7200 u116 116),(R u106 Z481 106)⟩,⟨(R u84 Z1226 84),Z5039,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5655 u102 102) u109 109),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3566,(R Z6436 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4708 u51 51) u127 127),(R Z7505 u99 99),(R u46 Z665 46)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u93 93),(R (R Z5288 u109 109) u117 117),(R (R (R Z1600 u79 79) u91 91) u93 93),(R (R (R Z1600 u79 79) u91 91) u93 93)⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R Z5739 u102 102) u117 117),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3835,Z6728,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4208,(R (R Z6867 u99 99) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z4869,Z897,Z897⟩,⟨Z1871,Z5415,Z1871,Z1871⟩,⟨(R u57 Z3019 57),(R (R Z5863 u51 51) u117 117),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4419 u93 93) u127 127),(R Z7009 u99 99),(R u7 Z337 7)⟩,⟨Z1126,(R Z4976 u93 93),Z1126,Z1126⟩,⟨(R u57 Z2099 57),Z5592,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3385,Z6216,Z3385,Z3385⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4602 u51 51),(R Z7258 u99 99),(R (R Z544 u79 79) u91 91)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5196,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2426,(R Z5680 u109 109),Z2426,Z2426⟩,⟨Z3619,Z6512,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z710 7),(R Z4743 u109 109),(R Z7601 u108 108),(R u7 Z710 7)⟩,⟨(R u92 Z1643 92),(R (R Z5306 u51 51) u127 127),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z5791 u51 51) u109 109),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3882,Z6755,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4020 u109 109),(R Z6791 u116 116),(R u1 Z13 1)⟩,⟨Z780,Z4790,Z7702,Z780⟩,⟨Z1728,Z5345,Z1728,Z1728⟩,⟨(R (R Z2872 u117 117) u127 127),Z5814,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4265,(R Z6894 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),(R Z4889 u51 51),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u46 Z1933 46),(R Z5529 u93 93),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u126 Z3199 126),(R Z6004 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4465 u127 127),(R Z7064 u108 108),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),Z4999,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2213,(R Z5624 u127 127),Z2213,Z2213⟩,⟨Z3469,Z6300,Z3469,Z3469⟩⟩,⟨⟨(R u92 Z578 92),(R (R Z4646 u109 109) u127 127),Z7309,(R u92 Z578 92)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5243 u117 117),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2500,(R Z5700 u51 51),Z2500,Z2500⟩,⟨Z3725,(R Z6644 u99 99),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4060,Z6815,(R u65 Z29 65)⟩,⟨(R Z809 u79 79),(R Z4827 u102 102),Z7788,(R Z809 u79 79)⟩,⟨(R Z1791 u51 51),(R Z5367 u102 102),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨Z2912,(R (R (R Z5831 u51 51) u109 109) u127 127),Z2912,Z2912⟩⟩,⟨⟨Z290,(R Z4296 u51 51),Z6920,Z290⟩,⟨Z1049,(R Z4926 u102 102),Z1049,Z1049⟩,⟨(R u71 Z2018 71),(R (R (R Z5561 u51 51) u93 93) u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,(R Z6076 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z443,(R Z4510 u127 127),(R (R Z7156 u99 99) u116 116),Z443⟩,⟨(R Z1208 u20 20),(R Z5025 u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2262,Z5640,Z2262,Z2262⟩,⟨Z3522,(R Z6376 u99 99),Z3522,Z3522⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4684,Z7456,(R (R Z647 u79 79) u109 109)⟩,⟨(R Z1547 u93 93),(R Z5266 u102 102),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2560,(R (R (R Z5727 u51 51) u102 102) u109 109),Z2560,Z2560⟩,⟨Z3800,(R Z6712 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4111,(R Z6852 u108 108),(R u65 Z62 65)⟩,⟨Z864,Z4847,(R (R Z7825 u99 99) u116 116),Z864⟩,⟨Z1833,(R Z5395 u109 109),Z1833,Z1833⟩,⟨(R u121 Z2954 121),Z5850,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4396 u93 93),Z6973,(R u71 Z319 71)⟩,⟨Z1106,Z4949,Z1106,Z1106⟩,⟨Z2074,(R (R Z5578 u51 51) u93 93),Z2074,Z2074⟩,⟨Z3352,Z6152,Z3352,Z3352⟩⟩,⟨⟨(R u106 Z485 106),(R Z4546 u102 102),(R Z7211 u108 108),(R u106 Z485 106)⟩,⟨Z1235,Z5044,Z1235,Z1235⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5659 u102 102) u117 117),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3574,Z6452,Z3574,Z3574⟩⟩,⟨⟨Z681,(R (R Z4720 u117 117) u127 127),Z7513,Z681⟩,⟨(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),Z5292,(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127)⟩,⟨(R Z2661 u116 116),(R (R (R Z5743 u51 51) u102 102) u117 117),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3858,Z6733,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4220,(R Z6874 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z903 84),Z4873,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1879,(R (R Z5510 u93 93) u102 102),Z1879,Z1879⟩,⟨(R u57 (R u27 Z3031 27) 57),(R (R Z5867 u51 51) u127 127),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4426 u102 102),(R Z7023 u108 108),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R Z4980 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5596,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3412,Z6232,Z3412,Z3412⟩⟩,⟨⟨Z548,Z4614,(R (R Z7274 u99 99) u108 108),Z548⟩,⟨(R u92 Z1325 92),Z5205,(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5684 u109 109),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3642,(R Z6528 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z719 7),(R Z4747 u117 117),(R (R Z7616 u99 99) u116 116),(R u7 Z719 7)⟩,⟨Z1656,Z5310,Z1656,Z1656⟩,⟨(R u126 Z2809 126),(R (R Z5795 u109 109) u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3939,Z6761,Z3939,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4030 u51 51),(R Z6799 u99 99),(R u1 Z17 1)⟩,⟨Z795,(R Z4813 u93 93),(R Z7719 u108 108),Z795⟩,⟨(R u106 Z1746 106),(R Z5352 u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2876 u127 127),(R (R Z5819 u109 109) u117 117),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4271 u102 102),Z6898,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z4893 u127 127),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u7 Z1984 7),(R (R Z5535 u93 93) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6020,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4470 u102 102),Z7083,(R u65 Z415 65)⟩,⟨Z1177,(R (R Z5004 u102 102) u109 109),Z1177,Z1177⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z5628 u109 109) u117 117),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3473,Z6320,Z3473,Z3473⟩⟩,⟨⟨(R u92 Z586 92),(R Z4660 u117 117),(R Z7351 u116 116),(R u92 Z586 92)⟩,⟨(R u92 (R Z1443 u91 91) 92),Z5249,(R u92 (R Z1443 u91 91) 92),(R u92 (R Z1443 u91 91) 92)⟩,⟨(R Z2504 u110 110),Z5705,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3742,(R Z6660 u108 108),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4072,(R Z6822 u99 99),(R u65 Z33 65)⟩,⟨(R u1 Z819 1),(R Z4833 u51 51),(R Z7793 u108 108),(R u1 Z819 1)⟩,⟨Z1821,(R Z5371 u102 102),Z1821,Z1821⟩,⟨(R Z2925 u116 116),(R (R Z5836 u109 109) u127 127),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R Z297 u102 102),Z4308,(R Z6928 u108 108),(R Z297 u102 102)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4934,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2030,(R (R (R Z5565 u93 93) u109 109) u127 127),Z2030,Z2030⟩,⟨Z3323,Z6092,Z3323,Z3323⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4524 u102 102) u109 109),Z7179,(R Z462 u42 42)⟩,⟨(R u84 Z1215 84),(R (R Z5031 u51 51) u109 109),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2266 u42 42),(R Z5644 u51 51),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3545,(R Z6396 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z652,(R (R Z4696 u51 51) u117 117),(R (R Z7470 u99 99) u108 108),Z652⟩,⟨(R u27 Z1558 27),Z5279,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R (R Z5731 u102 102) u109 109) u127 127),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3818,Z6716,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4115,(R Z6856 u99 99),(R u65 Z66 65)⟩,⟨Z882,(R Z4852 u102 102),(R (R Z7830 u99 99) u116 116),Z882⟩,⟨Z1837,Z5400,Z1837,Z1837⟩,⟨(R u121 Z2958 121),(R Z5854 u51 51),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4405 u93 93) u117 117),(R Z6980 u116 116),(R u71 Z326 71)⟩,⟨Z1114,(R Z4967 u93 93),Z1114,Z1114⟩,⟨(R Z2078 u102 102),(R (R Z5582 u93 93) u117 117),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3359,Z6176,Z3359,Z3359⟩⟩,⟨⟨(R u27 Z496 27),(R (R Z4551 u102 102) u127 127),(R Z7225 u116 116),(R u27 Z496 27)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5048 u51 51),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2404,(R Z5672 u109 109),Z2404,Z2404⟩,⟨Z3591,Z6472,Z3591,Z3591⟩⟩,⟨⟨Z690,(R Z4730 u127 127),(R Z7532 u99 99),Z690⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5297 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2665 u99 99),(R (R Z5747 u102 102) u117 117),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3862,(R Z6744 u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z163,Z4232,(R Z6880 u108 108),Z163⟩,⟨Z907,(R Z4877 u109 109),Z907,Z907⟩,⟨Z1893,(R Z5515 u93 93),Z1893,Z1893⟩,⟨(R u121 Z3058 121),(R (R Z5871 u117 117) u127 127),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4440 u109 109),Z7041,(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),Z4985,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z5601 u102 102),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3422,Z6248,Z3422,Z3422⟩⟩,⟨⟨Z555,(R Z4621 u109 109),Z7284,Z555⟩,⟨(R u27 Z1352 27),(R (R Z5227 u93 93) u109 109),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2454,(R Z5688 u51 51),Z2454,Z2454⟩,⟨Z3649,Z6580,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z725 7),Z4768,(R Z7636 u99 99),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R (R Z5332 u93 93) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2825,Z5799,Z2825,Z2825⟩,⟨Z3976,Z6766,Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4041,(R Z6804 u116 116),(R u65 Z21 65)⟩,⟨Z799,(R (R Z4818 u93 93) u109 109),(R Z7772 u108 108),Z799⟩,⟨(R u106 Z1758 106),Z5357,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2885,(R (R Z5823 u51 51) u109 109),Z2885,Z2885⟩⟩,⟨⟨Z262,(R Z4284 u109 109),Z6903,Z262⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4897 u51 51) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1992 7),(R (R Z5539 u93 93) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6036,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4479,Z7109,(R u65 Z424 65)⟩,⟨Z1196,(R (R Z5008 u102 102) u117 117),Z1196,Z1196⟩,⟨Z2248,Z5632,Z2248,Z2248⟩,⟨Z3500,(R Z6336 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z603,Z4668,(R (R Z7381 u99 99) u116 116),Z603⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5253 u51 51),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2515 57),(R Z5718 u102 102),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3756,(R Z6676 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4086,Z6830,(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R Z4837 u127 127),(R (R Z7799 u99 99) u108 108),(R u65 Z845 65)⟩,⟨Z1825,Z5384,Z1825,Z1825⟩,⟨(R Z2929 u116 116),Z5841,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4371 u93 93),(R Z6942 u108 108),(R u7 Z305 7)⟩,⟨Z1079,Z4939,Z1079,Z1079⟩,⟨Z2048,(R Z5569 u93 93),Z2048,Z2048⟩,⟨Z3327,Z6112,Z3327,Z3327⟩⟩,⟨⟨(R u106 Z476 106),(R Z4531 u102 102),Z7193,(R u106 Z476 106)⟩,⟨(R u84 Z1221 84),(R (R Z5035 u109 109) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 Z2299 46),(R (R Z5649 u117 117) u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3550,Z6416,Z3550,Z3550⟩⟩,⟨⟨Z657,(R Z4702 u51 51),(R (R Z7484 u108 108) u116 116),Z657⟩,⟨(R u27 Z1565 27),(R Z5284 u127 127),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z5735 u102 102),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3826,Z6722,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4197 u93 93),(R Z6863 u99 99),(R u65 Z70 65)⟩,⟨(R u84 Z891 84),(R Z4856 u102 102),(R (R Z7849 u108 108) u116 116),(R u84 Z891 84)⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5407 u127 127),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u121 Z2962 121),(R Z5858 u117 117),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4411 u93 93),(R Z6990 u116 116),(R (R u71 Z333 71) u79 79)⟩,⟨Z1121,(R Z4972 u93 93),Z1121,Z1121⟩,⟨(R Z2082 u102 102),(R Z5587 u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3376,Z6192,Z3376,Z3376⟩⟩,⟨⟨Z515,Z4595,(R Z7236 u116 116),Z515⟩,⟨(R u121 Z1271 121),(R (R Z5053 u117 117) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2415,(R Z5676 u117 117),Z2415,Z2415⟩,⟨Z3613,(R Z6488 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R Z702 u110 110),(R Z4737 u93 93),(R (R Z7550 u99 99) u116 116),(R Z702 u110 110)⟩,⟨(R u92 Z1637 92),(R Z5302 u127 127),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2683,(R (R Z5751 u102 102) u127 127),Z2683,Z2683⟩,⟨Z3868,Z6749,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z182,Z4244,Z6885,Z182⟩,⟨Z917,(R Z4881 u109 109),Z917,Z917⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5519 u93 93),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R (R Z3092 u58 58) u64 64),Z5964,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4449 u51 51),(R Z7049 u108 108),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),(R Z4990 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,(R Z5605 u102 102),Z2189,Z2189⟩,⟨Z3428,(R Z6268 u99 99),Z3428,Z3428⟩⟩,⟨⟨Z564,(R Z4628 u109 109),Z7293,Z564⟩,⟨(R (R u27 Z1363 27) u28 28),(R Z5232 u93 93),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨Z2459,(R Z5692 u127 127),Z2459,Z2459⟩,⟨Z3668,(R Z6596 u116 116),Z3668,Z3668⟩⟩,⟨⟨Z770,(R Z4776 u109 109),(R Z7653 u99 99),Z770⟩,⟨(R u65 Z1694 65),(R (R Z5336 u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2833,(R Z5803 u117 117),Z2833,Z2833⟩,⟨Z3998,Z6774,Z3998,Z3998⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4008 u102 102),(R Z6786 u99 99),(R u1 Z6 1)⟩,⟨Z775,Z4786,(R (R Z7669 u99 99) u108 108),Z775⟩,⟨Z1712,(R Z5341 u102 102),Z1712,Z1712⟩,⟨(R Z2850 u51 51),(R (R Z5810 u51 51) u127 127),(R Z2850 u51 51),(R Z2850 u51 51)⟩⟩,⟨⟨Z194,(R Z4260 u93 93),Z6890,Z194⟩,⟨(R Z969 u91 91),Z4886,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u46 Z1926 46),(R Z5526 u93 93),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z5984,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z370 71),Z4460,Z7059,(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),Z4996,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2204,(R Z5620 u51 51),Z2204,Z2204⟩,⟨Z3443,(R Z6288 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z574,(R Z4640 u109 109),(R Z7303 u108 108),Z574⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5238,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2488,(R Z5697 u127 127),Z2488,Z2488⟩,⟨Z3696,(R Z6632 u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4048 u127 127),(R Z6811 u99 99),(R u65 Z26 65)⟩,⟨(R Z806 u79 79),(R Z4824 u93 93),(R Z7783 u108 108),(R Z806 u79 79)⟩,⟨(R Z1788 u51 51),(R Z5364 u102 102),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R (R Z5828 u51 51) u109 109) u117 117),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z270,Z4291,Z6917,Z270⟩,⟨Z1041,(R Z4923 u93 93),Z1041,Z1041⟩,⟨(R u71 Z2007 71),(R (R Z5558 u93 93) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3305 126),Z6056,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z436,Z4486,(R Z7143 u116 116),Z436⟩,⟨(R Z1205 u20 20),Z5022,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2259,(R Z5637 u127 127),Z2259,Z2259⟩,⟨Z3517,Z6356,Z3517,Z3517⟩⟩,⟨⟨Z621,(R Z4679 u117 117),(R Z7430 u108 108),Z621⟩,⟨(R u126 Z1544 126),(R Z5262 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2547 121),(R (R Z5724 u102 102) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3783,(R Z6700 u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4108 u117 117),Z6848,(R u1 Z43 1)⟩,⟨(R u65 Z854 65),Z4843,(R (R Z7819 u99 99) u108 108),(R u65 Z854 65)⟩,⟨Z1830,(R (R Z5392 u51 51) u109 109),Z1830,Z1830⟩,⟨(R u57 Z2946 57),(R Z5847 u117 117),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4388 u93 93),Z6959,(R u7 Z316 7)⟩,⟨Z1103,Z4945,Z1103,Z1103⟩,⟨Z2062,(R Z5574 u93 93),Z2062,Z2062⟩,⟨Z3339,Z6136,Z3339,Z3339⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4540 u102 102) u117 117),Z7203,(R u106 Z482 106)⟩,⟨(R u84 Z1227 84),Z5040,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5656 u102 102),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3568,Z6440,Z3568,Z3568⟩⟩,⟨⟨(R u46 Z667 46),(R Z4712 u117 117),Z7506,(R u46 Z667 46)⟩,⟨(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),(R Z5289 u109 109),(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127)⟩,⟨Z2652,(R Z5740 u102 102),Z2652,Z2652⟩,⟨Z3837,(R Z6729 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4210 u102 102),(R Z6870 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,Z4870,Z899,Z899⟩,⟨Z1873,(R Z5416 u127 127),Z1873,Z1873⟩,⟨(R u57 Z3021 57),(R (R Z5864 u51 51) u117 117),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4420 u93 93) u127 127),(R (R Z7018 u99 99) u108 108),(R u7 Z338 7)⟩,⟨Z1127,(R Z4977 u93 93),Z1127,Z1127⟩,⟨(R Z2105 u42 42),(R Z5593 u51 51),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3386,(R Z6220 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4603 u51 51),(R Z7261 u108 108),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5197 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2427,(R Z5681 u109 109),Z2427,Z2427⟩,⟨Z3620,Z6516,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z713 7),Z4744,Z7602,(R u7 Z713 7)⟩,⟨(R u92 Z1644 92),(R Z5307 u117 117),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5792 u109 109) u117 117),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3883,(R Z6757 u99 99),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4022,Z6794,(R u1 Z14 1)⟩,⟨Z782,(R Z4791 u109 109),(R Z7703 u116 116),Z782⟩,⟨(R Z1734 u42 42),Z5346,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z5816 u127 127),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4266,Z6895,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4890 u117 117),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u46 Z1942 46),(R Z5530 u93 93),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u126 Z3201 126),Z6008,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4466 u127 127),Z7070,(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),Z5000,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5625 u109 109),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3470,Z6304,Z3470,Z3470⟩⟩,⟨⟨(R u92 Z580 92),(R (R Z4648 u109 109) u127 127),Z7320,(R u92 Z580 92)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5245,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z5702 u117 117),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3727,(R (R Z6648 u99 99) u116 116),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4068 u93 93),(R Z6816 u116 116),(R u65 Z30 65)⟩,⟨Z811,Z4829,(R Z7789 u116 116),Z811⟩,⟨Z1818,(R (R Z5368 u51 51) u102 102),Z1818,Z1818⟩,⟨Z2914,(R (R Z5832 u109 109) u117 117),Z2914,Z2914⟩⟩,⟨⟨Z294,(R Z4300 u117 117),Z6921,Z294⟩,⟨(R Z1070 u93 93),Z4928,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2019 71),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,Z6080,Z3319,Z3319⟩⟩,⟨⟨Z446,(R Z4518 u102 102),(R Z7167 u108 108),Z446⟩,⟨(R u84 Z1209 84),Z5026,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2263 u42 42),Z5641,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3524,Z6380,Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4688,(R Z7457 u108 108),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1553,(R (R Z5267 u102 102) u127 127),Z1553,Z1553⟩,⟨Z2564,(R (R (R Z5728 u102 102) u109 109) u117 117),Z2564,Z2564⟩,⟨Z3803,Z6713,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4112,Z6853,(R u65 Z63 65)⟩,⟨Z869,(R Z4848 u127 127),(R (R Z7827 u99 99) u108 108),Z869⟩,⟨Z1834,(R (R Z5396 u109 109) u127 127),Z1834,Z1834⟩,⟨(R u121 Z2955 121),(R Z5851 u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4399 u93 93),(R Z6975 u99 99),(R u71 Z321 71)⟩,⟨Z1107,Z4950,Z1107,Z1107⟩,⟨Z2075,(R (R Z5579 u51 51) u93 93),Z2075,Z2075⟩,⟨Z3353,Z6160,Z3353,Z3353⟩⟩,⟨⟨(R u106 Z486 106),(R Z4547 u102 102),(R Z7220 u99 99),(R u106 Z486 106)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5045,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5660 u102 102),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3575,Z6460,Z3575,Z3575⟩⟩,⟨⟨Z683,Z4724,Z7516,Z683⟩,⟨Z1606,(R Z5293 u51 51),Z1606,Z1606⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z5744 u51 51) u102 102),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3859,Z6739,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4221 u109 109),(R Z6876 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z904 84),Z4874,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1883,(R Z5512 u93 93),Z1883,Z1883⟩,⟨(R u57 (R u27 Z3034 27) 57),(R (R Z5868 u51 51) u127 127),(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4428 u102 102),(R (R Z7032 u108 108) u116 116),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z4982,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),(R Z5597 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3413,Z6236,Z3413,Z3413⟩⟩,⟨⟨Z550,(R Z4618 u127 127),(R Z7275 u99 99),Z550⟩,⟨(R u92 Z1326 92),(R Z5222 u93 93),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5685 u109 109),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3644,Z6532,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z720 7),Z4748,(R Z7627 u108 108),(R u7 Z720 7)⟩,⟨Z1659,(R Z5312 u127 127),Z1659,Z1659⟩,⟨(R u126 Z2813 126),Z5796,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3947,(R Z6762 u116 116),Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4036 u117 117),Z6800,(R u1 Z18 1)⟩,⟨Z796,(R Z4814 u93 93),(R (R Z7728 u108 108) u116 116),Z796⟩,⟨(R u106 Z1752 106),Z5354,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z5820 u109 109),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4272 u102 102),(R Z6899 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z4894 u51 51) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1986 7),(R (R Z5536 u93 93) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3231,(R Z6024 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z418 65),(R Z4472 u102 102),Z7095,(R u65 Z418 65)⟩,⟨Z1182,(R Z5005 u102 102),Z1182,Z1182⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5629 u109 109),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3489,(R Z6324 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u92 Z589 92),Z4665,(R Z7366 u108 108),(R u92 Z589 92)⟩,⟨Z1458,(R Z5250 u109 109),Z1458,Z1458⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z5706 u127 127),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3752,Z6664,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4074,(R Z6825 u108 108),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),(R Z4834 u117 117),(R Z7794 u116 116),(R u1 Z823 1)⟩,⟨Z1822,(R (R Z5372 u102 102) u127 127),Z1822,Z1822⟩,⟨(R Z2926 u116 116),(R (R Z5837 u109 109) u127 127),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4310 u127 127),Z6934,(R Z298 u102 102)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4935,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2042,(R Z5566 u93 93),Z2042,Z2042⟩,⟨Z3324,(R Z6096 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u106 Z470 106),(R Z4525 u102 102),(R Z7184 u108 108),(R u106 Z470 106)⟩,⟨Z1217,(R (R Z5032 u109 109) u117 117),Z1217,Z1217⟩,⟨(R Z2268 u42 42),(R Z5645 u51 51),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3546,Z6400,Z3546,Z3546⟩⟩,⟨⟨Z653,(R Z4698 u51 51),(R (R Z7472 u99 99) u116 116),Z653⟩,⟨(R u27 Z1559 27),(R Z5280 u51 51),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5732 u102 102),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3821,Z6717,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R Z6859 u108 108),(R u65 Z67 65)⟩,⟨Z884,(R Z4853 u102 102),(R (R Z7838 u108 108) u116 116),Z884⟩,⟨Z1838,(R Z5402 u127 127),Z1838,Z1838⟩,⟨(R u121 Z2959 121),(R Z5855 u51 51),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4406 u93 93) u117 117),Z6983,(R u71 Z328 71)⟩,⟨Z1115,(R (R Z4968 u93 93) u102 102),Z1115,Z1115⟩,⟨(R Z2079 u102 102),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3372,Z6180,Z3372,Z3372⟩⟩,⟨⟨(R u27 Z499 27),(R Z4590 u109 109),Z7227,(R u27 Z499 27)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5049 u51 51),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2407,Z5673,Z2407,Z2407⟩,⟨Z3593,Z6476,Z3593,Z3593⟩⟩,⟨⟨Z692,(R Z4732 u127 127),Z7533,Z692⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5298 u51 51),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2677,(R (R Z5748 u102 102) u117 117),Z2677,Z2677⟩,⟨Z3863,Z6745,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4234 u51 51),(R Z6881 u116 116),(R Z164 u20 20)⟩,⟨Z908,(R (R Z4878 u51 51) u109 109),Z908,Z908⟩,⟨Z1894,(R (R Z5516 u51 51) u93 93),Z1894,Z1894⟩,⟨(R (R Z3069 u91 91) u127 127),(R Z5872 u127 127),(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4442,Z7044,(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),(R Z4986 u51 51),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5602 u102 102),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3424,Z6252,Z3424,Z3424⟩⟩,⟨⟨Z557,(R Z4623 u109 109),(R Z7287 u108 108),Z557⟩,⟨(R u27 Z1355 27),(R Z5228 u93 93),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u46 Z2455 46),(R Z5689 u117 117),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3651,Z6584,Z3651,Z3651⟩⟩,⟨⟨Z758,Z4772,Z7637,Z758⟩,⟨(R u1 Z1677 1),(R Z5333 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2827,Z5800,Z2827,Z2827⟩,⟨Z3984,Z6768,Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4042,Z6805,(R u65 Z22 65)⟩,⟨Z800,(R Z4819 u93 93),(R (R Z7778 u99 99) u108 108),Z800⟩,⟨(R Z1761 u102 102),(R Z5358 u51 51),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2888,(R (R Z5824 u109 109) u117 117),Z2888,Z2888⟩⟩,⟨⟨Z265,Z4285,Z6905,Z265⟩,⟨Z1023,(R Z4899 u117 117),Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R (R Z5540 u93 93) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3301 126),Z6040,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4480,(R Z7114 u108 108),(R u65 Z427 65)⟩,⟨Z1197,(R Z5009 u102 102),Z1197,Z1197⟩,⟨Z2249,(R Z5633 u51 51),Z2249,Z2249⟩,⟨Z3501,Z6340,Z3501,Z3501⟩⟩,⟨⟨Z609,(R Z4670 u127 127),(R Z7384 u108 108),Z609⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5257 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2524 57),(R Z5719 u102 102),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3757,Z6680,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4088,(R Z6832 u99 99),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R Z4838 u102 102),(R (R Z7801 u99 99) u116 116),(R u65 Z847 65)⟩,⟨Z1826,(R Z5385 u51 51),Z1826,Z1826⟩,⟨(R Z2930 u116 116),(R Z5842 u127 127),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4372 u93 93),Z6950,(R u7 Z306 7)⟩,⟨Z1082,Z4940,Z1082,Z1082⟩,⟨Z2052,(R Z5570 u93 93),Z2052,Z2052⟩,⟨Z3328,Z6116,Z3328,Z3328⟩⟩,⟨⟨Z477,(R Z4532 u102 102),(R Z7195 u99 99),Z477⟩,⟨Z1223,Z5036,Z1223,Z1223⟩,⟨(R u46 Z2304 46),(R Z5651 u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3551,(R Z6424 u99 99),Z3551,Z3551⟩⟩,⟨⟨(R u46 Z659 46),(R Z4704 u51 51),Z7489,(R u46 Z659 46)⟩,⟨(R u27 Z1566 27),(R Z5285 u109 109),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z5736 u102 102),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3829,(R Z6724 u99 99),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4199 u93 93),(R Z6864 u99 99),(R u65 Z71 65)⟩,⟨(R u84 Z892 84),(R Z4857 u102 102),(R (R Z7851 u108 108) u116 116),(R u84 Z892 84)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),(R Z5409 u51 51),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R u121 Z2963 121),(R (R Z5859 u117 117) u127 127),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,(R Z4412 u93 93),Z7003,Z334⟩,⟨Z1123,(R Z4973 u93 93),Z1123,Z1123⟩,⟨Z2083,Z5589,Z2083,Z2083⟩,⟨Z3380,Z6200,Z3380,Z3380⟩⟩,⟨⟨Z523,Z4596,(R Z7241 u99 99),Z523⟩,⟨(R (R Z1282 u91 91) u93 93),Z5054,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2418,Z5677,Z2418,Z2418⟩,⟨Z3614,Z6492,Z3614,Z3614⟩⟩,⟨⟨(R Z703 u110 110),Z4739,(R (R Z7562 u108 108) u116 116),(R Z703 u110 110)⟩,⟨(R u92 Z1638 92),(R (R Z5303 u51 51) u117 117),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R (R Z2689 u20 20) u51 51),(R (R Z5752 u102 102) u127 127),(R (R Z2689 u20 20) u51 51),(R (R Z2689 u20 20) u51 51)⟩,⟨Z3875,Z6750,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4248,Z6886,(R u84 Z183 84)⟩,⟨(R (R Z940 u20 20) u51 51),(R (R Z4882 u109 109) u127 127),(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5520 u93 93) u127 127),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z5968,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4450 u51 51),Z7053,(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),(R Z4991 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,(R Z5606 u102 102),Z2194,Z2194⟩,⟨Z3430,Z6272,Z3430,Z3430⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4630 u51 51) u109 109),Z7295,(R Z569 u28 28)⟩,⟨(R (R u27 Z1364 27) u28 28),(R Z5233 u93 93),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨Z2461,(R Z5693 u51 51),Z2461,Z2461⟩,⟨Z3670,Z6600,Z3670,Z3670⟩⟩,⟨⟨Z771,Z4778,Z7654,Z771⟩,⟨(R u65 Z1695 65),(R Z5337 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2834,Z5804,Z2834,Z2834⟩,⟨Z4000,(R Z6775 u108 108),Z4000,Z4000⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4014,(R Z6789 u108 108),(R u1 Z7 1)⟩,⟨Z777,Z4787,(R (R Z7683 u108 108) u116 116),Z777⟩,⟨Z1715,Z5343,Z1715,Z1715⟩,⟨Z2857,(R Z5811 u117 117),Z2857,Z2857⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4263,Z6892,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z997 84),Z4887,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1928,(R (R Z5527 u51 51) u93 93),Z1928,Z1928⟩,⟨(R u126 Z3195 126),Z5988,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z386,Z4462,(R Z7061 u99 99),Z386⟩,⟨(R u71 Z1167 71),(R Z4997 u51 51),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,(R Z5621 u117 117),Z2207,Z2207⟩,⟨Z3445,Z6292,Z3445,Z3445⟩⟩,⟨⟨(R u92 Z575 92),(R Z4643 u109 109),(R Z7305 u116 116),(R u92 Z575 92)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5239 u109 109),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2489,(R (R Z5698 u51 51) u117 117),Z2489,Z2489⟩,⟨Z3703,(R Z6636 u99 99),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4056,Z6812,(R u65 Z27 65)⟩,⟨(R Z807 u79 79),(R (R Z4825 u93 93) u127 127),(R Z7785 u116 116),(R Z807 u79 79)⟩,⟨(R Z1789 u51 51),(R (R Z5365 u102 102) u109 109),(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z5829 u51 51) u109 109),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z271,Z4292,Z6918,Z271⟩,⟨Z1044,Z4924,Z1044,Z1044⟩,⟨(R u71 Z2012 71),(R (R Z5559 u93 93) u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3306 126),Z6060,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z440,(R Z4494 u51 51),(R Z7152 u99 99),Z440⟩,⟨Z1206,Z5023,Z1206,Z1206⟩,⟨Z2260,(R Z5638 u51 51),Z2260,Z2260⟩,⟨Z3519,Z6360,Z3519,Z3519⟩⟩,⟨⟨Z623,Z4681,(R Z7440 u108 108),Z623⟩,⟨(R u126 Z1545 126),(R (R Z5263 u51 51) u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2548 121),(R (R Z5725 u102 102) u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3793,(R Z6704 u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4109,(R Z6849 u99 99),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),(R Z4844 u51 51),(R (R Z7821 u99 99) u116 116),(R u65 Z856 65)⟩,⟨Z1831,(R (R Z5393 u109 109) u117 117),Z1831,Z1831⟩,⟨(R u57 Z2947 57),(R Z5848 u117 117),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4390 u93 93) u109 109),(R Z6967 u108 108),(R u7 Z317 7)⟩,⟨Z1104,Z4946,Z1104,Z1104⟩,⟨Z2064,(R (R Z5576 u93 93) u127 127),Z2064,Z2064⟩,⟨Z3341,(R Z6144 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z483,(R Z4542 u102 102),Z7204,Z483⟩,⟨Z1228,(R Z5041 u127 127),Z1228,Z1228⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5657 u102 102),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3570,(R Z6444 u116 116),Z3570,Z3570⟩⟩,⟨⟨Z679,(R Z4716 u117 117),(R Z7508 u108 108),Z679⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5290 u109 109),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2657,(R Z5741 u102 102),Z2657,Z2657⟩,⟨Z3841,Z6731,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4212 u102 102),Z6871,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z901 84),(R Z4871 u51 51),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1874,(R Z5417 u127 127),Z1874,Z1874⟩,⟨(R u57 (R u27 Z3022 27) 57),(R (R (R Z5865 u51 51) u117 117) u127 127),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4422,(R Z7019 u99 99),(R u7 Z339 7)⟩,⟨Z1128,(R (R Z4978 u93 93) u127 127),Z1128,Z1128⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5594 u117 117),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3388,Z6224,Z3388,Z3388⟩⟩,⟨⟨Z546,(R Z4604 u51 51),Z7262,Z546⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5202,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2432,(R (R Z5682 u51 51) u109 109),Z2432,Z2432⟩,⟨Z3629,(R Z6520 u108 108),Z3629,Z3629⟩⟩,⟨⟨(R u7 Z714 7),Z4745,(R (R Z7614 u99 99) u108 108),(R u7 Z714 7)⟩,⟨(R u92 Z1649 92),(R Z5308 u117 117),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5793 u109 109),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3884,Z6758,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4026,Z6795,(R u1 Z15 1)⟩,⟨Z783,Z4792,(R (R Z7714 u99 99) u108 108),Z783⟩,⟨(R u106 Z1740 106),(R Z5347 u51 51),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2874 u117 117),(R Z5817 u109 109),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4269 u102 102),Z6896,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1002 84),Z4891,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1977,(R (R Z5531 u93 93) u127 127),Z1977,Z1977⟩,⟨(R u126 Z3203 126),Z6012,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4468 u127 127),Z7073,(R u1 Z396 1)⟩,⟨(R u71 Z1174 71),(R Z5001 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5626 u109 109),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3471,Z6308,Z3471,Z3471⟩⟩,⟨⟨Z583,(R Z4654 u51 51),Z7332,Z583⟩,⟨(R u92 Z1439 92),(R Z5246 u127 127),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z5703 u117 117),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3729,(R Z6652 u99 99),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4069,Z6818,(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R Z4830 u109 109),(R Z7791 u108 108),(R u1 Z814 1)⟩,⟨Z1819,(R (R Z5369 u102 102) u117 117),Z1819,Z1819⟩,⟨Z2920,(R (R Z5833 u109 109) u117 117),Z2920,Z2920⟩⟩,⟨⟨(R Z295 u102 102),Z4304,Z6923,(R Z295 u102 102)⟩,⟨(R Z1072 u117 117),(R Z4929 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2023 71),(R (R Z5563 u93 93) u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3320,Z6084,Z3320,Z3320⟩⟩,⟨⟨Z452,(R Z4520 u102 102),(R (R Z7168 u108 108) u116 116),Z452⟩,⟨Z1212,(R Z5029 u109 109),Z1212,Z1212⟩,⟨(R Z2264 u42 42),(R Z5642 u127 127),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3528,Z6384,Z3528,Z3528⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4690 u127 127),Z7458,(R (R Z650 u93 93) u109 109)⟩,⟨(R u27 Z1554 27),(R Z5277 u109 109),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2576,(R (R Z5729 u102 102) u109 109),Z2576,Z2576⟩,⟨Z3805,Z6714,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4113,(R Z6854 u116 116),(R u65 Z64 65)⟩,⟨Z873,(R Z4850 u102 102),(R (R (R Z7828 u99 99) u108 108) u116 116),Z873⟩,⟨Z1835,Z5397,Z1835,Z1835⟩,⟨(R u121 Z2956 121),(R Z5852 u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4400 u93 93),Z6976,(R u71 Z322 71)⟩,⟨Z1108,(R Z4951 u127 127),Z1108,Z1108⟩,⟨Z2076,(R (R (R Z5580 u51 51) u93 93) u127 127),Z2076,Z2076⟩,⟨Z3355,Z6168,Z3355,Z3355⟩⟩,⟨⟨Z487,(R Z4548 u102 102),(R Z7223 u108 108),Z487⟩,⟨(R u57 Z1242 57),(R Z5046 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2401,(R Z5661 u102 102),Z2401,Z2401⟩,⟨Z3579,Z6464,Z3579,Z3579⟩⟩,⟨⟨Z684,(R Z4726 u127 127),(R Z7518 u108 108),Z684⟩,⟨Z1614,Z5295,Z1614,Z1614⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z5745 u51 51) u102 102),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3860,(R Z6741 u99 99),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z141,(R Z4224 u109 109),(R Z6878 u108 108),Z141⟩,⟨(R u84 Z905 84),(R Z4875 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1885,(R (R Z5513 u93 93) u109 109),Z1885,Z1885⟩,⟨(R u121 Z3046 121),(R Z5869 u117 117),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4434,Z7037,(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),(R Z4983 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),(R Z5599 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3415,Z6240,Z3415,Z3415⟩⟩,⟨⟨Z551,(R Z4619 u127 127),(R (R Z7276 u99 99) u116 116),Z551⟩,⟨(R u92 Z1328 92),(R Z5223 u93 93),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z5686 u109 109) u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3645,Z6572,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z722 7),Z4749,(R (R Z7628 u108 108) u116 116),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R Z5328 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2816 126),(R Z5797 u51 51),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3966,Z6763,Z3966,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4038,(R Z6802 u108 108),(R u65 Z19 65)⟩,⟨Z797,(R (R Z4815 u93 93) u102 102),Z7731,Z797⟩,⟨(R u106 Z1753 106),(R Z5355 u109 109),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2878,(R Z5821 u109 109),Z2878,Z2878⟩⟩,⟨⟨Z247,Z4278,Z6900,Z247⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4895 u51 51),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u7 Z1987 7),(R (R (R Z5537 u51 51) u93 93) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6028,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4477,(R Z7103 u108 108),(R u65 Z421 65)⟩,⟨Z1184,(R Z5006 u102 102),Z1184,Z1184⟩,⟨(R Z2241 u99 99),(R Z5630 u109 109),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3493,Z6328,Z3493,Z3493⟩⟩,⟨⟨(R Z594 u108 108),Z4666,Z7367,(R Z594 u108 108)⟩,⟨Z1461,Z5251,Z1461,Z1461⟩,⟨Z2507,(R Z5707 u127 127),Z2507,Z2507⟩,⟨Z3753,(R Z6668 u116 116),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z35,(R Z4078 u102 102),Z6826,Z35⟩,⟨(R u65 Z840 65),Z4835,(R Z7796 u116 116),(R u65 Z840 65)⟩,⟨Z1823,(R Z5382 u109 109),Z1823,Z1823⟩,⟨(R Z2927 u116 116),(R Z5838 u51 51),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4311 u127 127),Z6937,(R u7 Z303 7)⟩,⟨Z1076,(R Z4936 u127 127),Z1076,Z1076⟩,⟨Z2044,(R (R Z5567 u51 51) u93 93),Z2044,Z2044⟩,⟨Z3325,Z6100,Z3325,Z3325⟩⟩,⟨⟨Z472,(R Z4527 u102 102),Z7185,Z472⟩,⟨(R u84 Z1219 84),(R Z5033 u109 109),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u46 Z2296 46),(R (R Z5646 u51 51) u127 127),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3547,Z6404,Z3547,Z3547⟩⟩,⟨⟨Z654,(R Z4699 u51 51),(R Z7475 u108 108),Z654⟩,⟨(R u27 Z1560 27),Z5282,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z5733 u51 51) u102 102),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3823,Z6719,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4120 u127 127),Z6860,(R u65 Z68 65)⟩,⟨(R Z885 u20 20),(R (R Z4854 u51 51) u102 102),(R Z7843 u108 108),(R Z885 u20 20)⟩,⟨Z1857,(R Z5403 u51 51),Z1857,Z1857⟩,⟨(R u121 Z2960 121),(R (R Z5856 u51 51) u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4407 u93 93) u117 117),Z6984,(R u71 Z329 71)⟩,⟨Z1118,(R Z4970 u93 93),Z1118,Z1118⟩,⟨(R Z2080 u102 102),(R (R Z5585 u93 93) u127 127),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3373,Z6184,Z3373,Z3373⟩⟩,⟨⟨(R u27 Z503 27),(R Z4592 u109 109),Z7232,(R u27 Z503 27)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z5051 u117 117),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2409,Z5674,Z2409,Z2409⟩,⟨Z3594,(R Z6480 u108 108),Z3594,Z3594⟩⟩,⟨⟨(R Z700 u110 110),Z4734,(R Z7537 u116 116),(R Z700 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5299 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2678,(R (R (R Z5749 u102 102) u117 117) u127 127),Z2678,Z2678⟩,⟨Z3864,(R Z6746 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4236 u51 51),(R Z6883 u116 116),(R Z165 u20 20)⟩,⟨Z910,(R (R Z4879 u109 109) u117 117),Z910,Z910⟩,⟨Z1895,(R (R Z5517 u93 93) u117 117),Z1895,Z1895⟩,⟨Z3071,Z5956,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z363 71),Z4446,(R Z7046 u99 99),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R Z4987 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z5603 u51 51) u102 102),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3425,Z6260,Z3425,Z3425⟩⟩,⟨⟨Z559,(R Z4624 u109 109),(R (R Z7288 u108 108) u116 116),Z559⟩,⟨(R u27 Z1358 27),(R (R Z5230 u51 51) u93 93),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u46 Z2456 46),Z5690,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3663,(R Z6588 u108 108),Z3663,Z3663⟩⟩,⟨⟨Z761,(R Z4773 u102 102),(R Z7639 u108 108),Z761⟩,⟨Z1680,(R Z5334 u93 93),Z1680,Z1680⟩,⟨Z2828,(R Z5801 u127 127),Z2828,Z2828⟩,⟨Z3988,Z6770,Z3988,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4043,Z6806,(R u65 Z23 65)⟩,⟨Z803,(R Z4820 u93 93),(R Z7779 u99 99),Z803⟩,⟨Z1767,Z5360,Z1767,Z1767⟩,⟨Z2897,(R Z5825 u109 109),Z2897,Z2897⟩⟩,⟨⟨Z267,Z4286,Z6906,Z267⟩,⟨Z1025,(R (R Z4900 u117 117) u127 127),Z1025,Z1025⟩,⟨(R u7 Z1995 7),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3302 126),Z6044,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4482 u109 109),Z7119,(R u65 Z428 65)⟩,⟨Z1198,(R Z5010 u102 102),Z1198,Z1198⟩,⟨Z2250,(R Z5634 u117 117),Z2250,Z2250⟩,⟨Z3503,(R Z6344 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z615,(R Z4671 u127 127),(R (R Z7393 u108 108) u116 116),Z615⟩,⟨(R u126 Z1539 126),(R Z5259 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2535 121),(R (R Z5720 u51 51) u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3763,(R Z6684 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4092 u109 109),Z6833,(R u1 Z39 1)⟩,⟨(R u65 Z849 65),Z4840,(R Z7808 u108 108),(R u65 Z849 65)⟩,⟨Z1827,Z5387,Z1827,Z1827⟩,⟨(R u57 Z2939 57),(R (R Z5843 u51 51) u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4374 u93 93),Z6953,(R u7 Z308 7)⟩,⟨Z1088,(R Z4941 u102 102),Z1088,Z1088⟩,⟨Z2053,(R (R Z5571 u93 93) u127 127),Z2053,Z2053⟩,⟨Z3333,Z6120,Z3333,Z3333⟩⟩,⟨⟨Z478,(R (R Z4534 u51 51) u102 102),(R Z7198 u108 108),Z478⟩,⟨Z1224,(R Z5037 u51 51),Z1224,Z1224⟩,⟨Z2310,(R Z5652 u127 127),Z2310,Z2310⟩,⟨Z3563,Z6428,Z3563,Z3563⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4706 u51 51) u127 127),Z7501,(R u46 Z661 46)⟩,⟨Z1569,(R Z5286 u109 109),Z1569,Z1569⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z5737 u102 102) u127 127),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3830,Z6726,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z88,(R Z4200 u93 93),(R (R Z6865 u99 99) u108 108),Z88⟩,⟨(R u84 Z894 84),(R (R Z4858 u102 102) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R Z5411 u51 51) u127 127),(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z5861 u127 127),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4414 u93 93),(R Z7005 u108 108),(R u7 Z335 7)⟩,⟨Z1124,(R (R Z4974 u51 51) u93 93),Z1124,Z1124⟩,⟨(R u57 Z2095 57),(R Z5590 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3382,(R Z6208 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4600,(R Z7244 u108 108),(R (R Z540 u79 79) u91 91)⟩,⟨Z1288,(R Z5055 u127 127),Z1288,Z1288⟩,⟨Z2420,Z5678,Z2420,Z2420⟩,⟨Z3615,Z6500,Z3615,Z3615⟩⟩,⟨⟨(R Z704 u110 110),(R Z4740 u102 102),Z7567,(R Z704 u110 110)⟩,⟨(R u92 Z1639 92),(R Z5304 u51 51),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R (R Z2691 u20 20) u51 51),(R Z5789 u109 109),(R (R Z2691 u20 20) u51 51),(R (R Z2691 u20 20) u51 51)⟩,⟨Z3880,Z6752,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4249 u127 127),Z6887,(R u84 Z186 84)⟩,⟨(R u84 Z944 84),Z4883,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5521 u93 93) u102 102),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z5972,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4452 u51 51),Z7054,(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z4993,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2195,(R (R Z5607 u102 102) u127 127),Z2195,Z2195⟩,⟨Z3433,Z6276,Z3433,Z3433⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4631 u51 51) u109 109),Z7296,(R Z570 u28 28)⟩,⟨(R (R u27 Z1365 27) u28 28),(R (R Z5234 u93 93) u127 127),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨Z2463,(R Z5694 u117 117),Z2463,Z2463⟩,⟨Z3689,(R Z6604 u99 99),Z3689,Z3689⟩⟩,⟨⟨Z772,(R Z4779 u51 51),(R Z7656 u108 108),Z772⟩,⟨(R u65 Z1703 65),(R Z5338 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2839,(R Z5806 u127 127),Z2839,Z2839⟩,⟨Z4002,Z6776,Z4002,Z4002⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37855 ok37855)
