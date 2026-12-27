import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s41241 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293515) (lf 792710504929165324) (lf 90117)) (node (lf 6375596059) (lf 6346382606463792283672) (lf 15569977414) (lf 6375596059)) (node (lf 35738356244535) (lf 125356405981236) (lf 35738356244535) (lf 35738356244535)) (node (lf 195719848542276) (lf 1130511268676403222) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1269899) (lf 819738704125280280) (lf 81369766608916) (lf 1269899)) (node (lf 55528894341157) (lf 8855401009271242670104) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151028807) (lf 1080973869248479290) (lf 56630151028807) (lf 56630151028807)) (node (lf 1648378493627318350) (lf 1130525563669954602) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 5570224147) (lf 11543830572) (lf 747682205236772890) (lf 5570224147)) (node (lf 95669055742090) (lf 10469457948) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449862223) (lf 963880277460566088) (lf 7449862223) (lf 7449862223)) (node (lf 2056429) (lf 7010429355525432049672) (lf 2056429) (lf 2056429))) (node (node (lf 10330573011789929414664) (lf 1116998268757737483) (lf 936839987327451174) (lf 10330573011789929414664)) (node (lf 3959873587) (lf 7896107278036934131756) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 131956697071716) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244321) (lf 882780298453483528) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335431) (lf 3391845) (lf 5903633724897170210836) (lf 1335431)) (node (lf 18144022470681) (lf 8412490000317058220056) (lf 18144022470681) (lf 18144022470681)) (node (lf 175926223028272) (lf 8412580088802280210486) (lf 175926223028272) (lf 175926223028272)) (node (lf 65427854647335) (lf 1130514567479771162) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 139275) (lf 1026904287253135384) (lf 7010483406417541988374) (lf 139275)) (node (lf 15369281669) (lf 8855464059666025971736) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852101) (lf 15033172026) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507191877809) (lf 138001460691006) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 29139004497941) (lf 1080962875676033076) (lf 127553684307994) (lf 29139004497941)) (node (lf 103915460059301) (lf 8486466129995403804700) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396716473473078771728) (lf 136352864600136) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3227907) (lf 7674521149379438624776) (lf 3227907) (lf 3227907))) (node (node (lf 32437539397651) (lf 1008923970718318603) (lf 882798991359115306) (lf 32437539397651)) (node (lf 12148170901) (lf 8486511174787770613804) (lf 12148170901) (lf 12148170901)) (node (lf 191321466421276) (lf 1130494775062216712) (lf 191321466421276) (lf 191321466421276)) (node (lf 3391789) (lf 999873890375893000) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3441009) (lf 6493974571253223391252) (lf 4630618117)) (node (lf 106113677910169) (lf 7379517368183718068248) (lf 106113677910169) (lf 106113677910169)) (node (lf 4765294659) (lf 1035927976699183158) (lf 4765294659) (lf 4765294659)) (node (lf 136904835915977) (lf 1130525562998865952) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695879) (lf 963856091493089308) (lf 792716003695263766) (lf 1695879)) (node (lf 127005875298467) (lf 774704904928591900) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979639883) (lf 900825485704495168) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023651) (lf 138002265997386) (lf 2023651) (lf 2023651))) (node (node (lf 30238247673875) (lf 1116992772206690358) (lf 127554086813728) (lf 30238247673875)) (node (lf 11745452199) (lf 1080949679992946716) (lf 11745452199) (lf 11745452199)) (node (lf 5839151123) (lf 9150666042126304673878) (lf 5839151123) (lf 5839151123)) (node (lf 3260681) (lf 720650713075810312) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236565) (lf 1026943869403299936) (lf 127555160703024) (lf 18143888236565)) (node (lf 9076653868811560468630) (lf 8412535051706494795828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690018385) (lf 1130493675819008012) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359031) (lf 5682272791614206427148) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 3416479) (lf 7231889370199221420052) (lf 1368199)) (node (lf 2885984291) (lf 8486367048604578218008) (lf 2885984291) (lf 2885984291)) (node (lf 13490495683) (lf 126456051843126) (lf 13490495683) (lf 13490495683)) (node (lf 1630363545428901930) (lf 1130507971215212582) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 9731940489) (lf 94567328596012) (lf 999881586957287446) (lf 9731940489)) (node (lf 1450121) (lf 819740900128636956) (lf 1450121) (lf 1450121)) (node (lf 15906414733) (lf 12885639232) (lf 15906414733) (lf 15906414733)) (node (lf 7986667575) (lf 5682227753418909384712) (lf 7986667575) (lf 7986667575))) (node (node (lf 7895918115861830975622) (lf 7114014731) (lf 855774093852000292) (lf 7895918115861830975622)) (node (lf 1369155863667154960) (lf 819749697295401004) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 48934106488855) (lf 16107044954) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 765686708141637640) (lf 3162391) (lf 3162391))) (node (node (lf 88521223348365) (lf 126450951569419) (lf 936856480001867844) (lf 88521223348365)) (node (lf 2039961) (lf 8412616116499787612212) (lf 2039961) (lf 2039961)) (node (lf 140752589553824) (lf 1130494775867523092) (lf 140752589553824) (lf 140752589553824)) (node (lf 3178821) (lf 7010483400919983849484) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286731) (lf 3277139) (lf 855760900920426508) (lf 286731)) (node (lf 10805829787) (lf 7084252369413516525592) (lf 127556905533514) (lf 10805829787)) (node (lf 1432179870104240158) (lf 136351522422836) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 195719848296484) (lf 137998776336406) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 80999653353768227677749252) (lf 83572212318232) (lf 909808494495481876) (lf 80999653353768227677749252)) (node (lf 10773348923200854310916) (lf 1026904284635807768) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027664488512367419458) (lf 1026938369496236090) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 131957436039342) (lf 1130511270421233712) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 12013707411) (lf 98965375107124) (lf 765696603746287642) (lf 12013707411)) (node (lf 26941055131685) (lf 8265006121918684200988) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 117661166649416) (lf 14966972619) (lf 14966972619)) (node (lf 1941693) (lf 666607517547266056) (lf 1941693) (lf 1941693))) (node (node (lf 10268893333) (lf 1008916276754251848) (lf 1071947978161831974) (lf 10268893333)) (node (lf 3959840787) (lf 963864884297777196) (lf 3959840787) (lf 3959840787)) (node (lf 53332287234073) (lf 9150666050922397696102) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227941) (lf 8191237149027105013768) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3359079) (lf 7010438369321756573716) (lf 1597579)) (node (lf 53328528777241) (lf 6715425574329711493144) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575601) (lf 105565330604086) (lf 12953575601) (lf 12953575601)) (node (lf 1108016365787996386) (lf 138004279803930) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 647199) (lf 1080947480969019403) (lf 8191075027137100775446) (lf 647199)) (node (lf 125906229436549) (lf 9150666008041444212760) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101460473106039095364) (lf 15301640250) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 132506789224625) (lf 138001863196740) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 99516339626131) (lf 12080021515) (lf 747685504979615776) (lf 99516339626131)) (node (lf 103915728511117) (lf 1116978477548650524) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101206729) (lf 14362034262) (lf 15101206729) (lf 15101206729)) (node (lf 3293443) (lf 5903651732698609958920) (lf 3293443) (lf 3293443))) (node (node (lf 50031738707987) (lf 1117010364392734806) (lf 855780690921766960) (lf 50031738707987)) (node (lf 846776247694688404) (lf 1026915280154820652) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12913153249393756454942) (lf 1130511267736879112) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178801) (lf 5534689831825006821388) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9463472261) (lf 3359091) (lf 720657310145576980) (lf 9463472261)) (node (lf 106113677893777) (lf 8412535036313332006936) (lf 106113677893777) (lf 106113677893777)) (node (lf 5570617411) (lf 8412724203990356328502) (lf 5570617411) (lf 5570617411)) (node (lf 16175145189) (lf 1130496975964553252) (lf 16175145189) (lf 16175145189))) (node (node (lf 7600842271574581133446) (lf 85769020735499) (lf 1044939577221431318) (lf 7600842271574581133446)) (node (lf 11208532105) (lf 6715425576528734748700) (lf 11208532105) (lf 11208532105)) (node (lf 12175328519692063694858) (lf 8412679173491640680512) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2056403) (lf 138002668650576) (lf 2056403) (lf 2056403))) (node (node (lf 47832447000599) (lf 109960223064122) (lf 127554086961184) (lf 47832447000599)) (node (lf 16040452263) (lf 136349911810076) (lf 16040452263) (lf 16040452263)) (node (lf 1728659) (lf 1035951066443415642) (lf 1728659) (lf 1728659)) (node (lf 3244301) (lf 6493992579054663139336) (lf 3244301) (lf 3244301))) (node (node (lf 1946378261) (lf 1117015862219309152) (lf 936853181466984510) (lf 1946378261)) (node (lf 1581239) (lf 98962086772788) (lf 1581239) (lf 1581239)) (node (lf 6510288929) (lf 1130507969470382092) (lf 6510288929) (lf 6510288929)) (node (lf 3440955) (lf 675616914617319436) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740205143287027277828) (lf 100064618266635) (lf 792714902975676436) (lf 9740205143287027277828)) (node (lf 11476967587) (lf 105563317338136) (lf 11476967587) (lf 11476967587)) (node (lf 1646789) (lf 900825483422728250) (lf 1646789) (lf 1646789)) (node (lf 16175177901) (lf 1130517866820010022) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715081) (lf 963864887586111532) (lf 1071984264730230806) (lf 10805715081)) (node (lf 1044931881714614408) (lf 819740901202378780) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 129755929673868) (lf 9150593972437638709312) (lf 129755929673868) (lf 129755929673868)) (node (lf 16577781943) (lf 6493884492663606050824) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 136348770959418) (lf 127554355249188) (lf 1253401)) (node (lf 12953460909) (lf 94564040261676) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151126) (lf 9150612004428334268512) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293463) (lf 792708305905909768) (lf 3293463) (lf 3293463))) (node (node (lf 720662262378037388) (lf 131950455947370) (lf 909834882774548548) (lf 720662262378037388)) (node (lf 32439015923739) (lf 8265105214304626065460) (lf 32439015923739) (lf 32439015923739)) (node (lf 6778806339) (lf 137998641971220) (lf 6778806339) (lf 6778806339)) (node (lf 3342661) (lf 7010501415318493364236) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 9518817198302440800260) (lf 3162463) (lf 76971720097804) (lf 9518817198302440800260)) (node (lf 10671579287) (lf 8412417942723020161048) (lf 127558247759960) (lf 10671579287)) (node (lf 105565935550638) (lf 1026920777309962294) (lf 105565935550638) (lf 105565935550638)) (node (lf 1062977070778040484) (lf 1130491477735243802) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 9887652997285959254020) (lf 900803497686532120) (lf 127553281654804) (lf 9887652997285959254020)) (node (lf 15369281699) (lf 10201284632) (lf 15369281699) (lf 15369281699)) (node (lf 12027736550504854511682) (lf 125351037190202) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129856716849) (lf 138000521166896) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161207443) (lf 963869285364187188) (lf 855768597501820954) (lf 14161207443)) (node (lf 1351106279510458404) (lf 8855301932278463594524) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712209) (lf 123158724870216) (lf 1712209) (lf 1712209)) (node (lf 17248952545) (lf 5903633718300100444168) (lf 17248952545) (lf 17248952545))) (node (node (lf 88520954912905) (lf 109960223342664) (lf 127554489614374) (lf 88520954912905)) (node (lf 12282388643) (lf 9150548925446248644652) (lf 12282388643) (lf 12282388643)) (node (lf 6376087635) (lf 16643981418) (lf 6376087635) (lf 6376087635)) (node (lf 3227943) (lf 74772696842248) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3441003) (lf 8781325800401094754324) (lf 7158066364012550996100)) (node (lf 53330676293657) (lf 7896017195049270280216) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953559201) (lf 109963377180726) (lf 12953559201) (lf 12953559201)) (node (lf 1108016365787996326) (lf 1130496975696117792) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1302673) (lf 774704906874748956) (lf 738672806958759958) (lf 1302673)) (node (lf 161635054706722) (lf 6715389547731715719196) (lf 161635054706722) (lf 161635054706722)) (node (lf 128106595131529) (lf 131948912394298) (lf 128106595131529) (lf 128106595131529)) (node (lf 9445818464107209818288) (lf 1130534361507938372) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10537345173) (lf 963870384875814966) (lf 792721501253402656) (lf 10537345173)) (node (lf 8707655931444491223180) (lf 9150593952646429409308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16174948497) (lf 9150593984532266614870) (lf 16174948497) (lf 16174948497)) (node (lf 3449251) (lf 693629115311538184) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897410068490) (lf 126452897726554) (lf 909823886718713904) (lf 85232590957989897410068490)) (node (lf 65424633159703) (lf 126455380754476) (lf 65424633159703) (lf 65424633159703)) (node (lf 123160269340878) (lf 137997836812296) (lf 123160269340878) (lf 123160269340878)) (node (lf 3309873) (lf 6272559594774731063308) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 6272640663966070390804) (lf 10000375941)) (node (lf 7084274890716363292816) (lf 83568923983896) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 13624713411) (lf 9150593966940080570422) (lf 13624713411) (lf 13624713411)) (node (lf 136905372803273) (lf 137999715713060) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3288473613) (lf 10469212171) (lf 909809593067552790) (lf 3288473613)) (node (lf 15637815463) (lf 810733700873879580) (lf 15637815463) (lf 15637815463)) (node (lf 15906513099) (lf 9150548936441364922432) (lf 15906513099) (lf 15906513099)) (node (lf 1728691) (lf 138003608223832) (lf 1728691) (lf 1728691))) (node (node (lf 10256777031044749778962) (lf 117657073008698) (lf 747687702794911780) (lf 10256777031044749778962)) (node (lf 35737416605713) (lf 98967589650476) (lf 35737416605713) (lf 35737416605713)) (node (lf 1720516) (lf 15301640282) (lf 1720516) (lf 1720516)) (node (lf 3211535) (lf 738665111585325064) (lf 3211535) (lf 3211535))) (node (node (lf 1946329101) (lf 125351439925259) (lf 1071961172301365310) (lf 1946329101)) (node (lf 2039991) (lf 7896071253637961613364) (lf 2039991) (lf 2039991)) (node (lf 141302345490641) (lf 1130517865075179532) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277119) (lf 6051225687487578062860) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13490135177) (lf 126452897726475) (lf 855765297758978068) (lf 13490135177)) (node (lf 12013887651) (lf 8412616101106624823320) (lf 12013887651) (lf 12013887651)) (node (lf 13490495621) (lf 105560230330426) (lf 13490495621) (lf 13490495621)) (node (lf 1957999) (lf 1130534359494672422) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 1026915279751708683) (lf 6493974574551758274586) (lf 14027071633)) (node (lf 58827831861283) (lf 900805692213379100) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465223) (lf 8855464081656258527296) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161176) (lf 7674476113383164837896) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143619768329) (lf 963875879145439243) (lf 6494019617145101828134) (lf 18143619768329)) (node (lf 132504104607917) (lf 1116987273641410604) (lf 132504104607917) (lf 132504104607917)) (node (lf 122060220809366) (lf 9150666047623862812768) (lf 122060220809366) (lf 122060220809366)) (node (lf 3162395) (lf 1044931879700398088) (lf 3162395) (lf 3162395))) (node (node (lf 846764701413179532) (lf 868363) (lf 127556502880324) (lf 846764701413179532)) (node (lf 1414162721943142426) (lf 1008905279020679220) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504023779) (lf 1130534358286712852) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 747674508655378444) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 936825694213242892) (lf 1335429)) (node (lf 14966579351) (lf 85772107743256) (lf 14966579351) (lf 14966579351)) (node (lf 105015575691422) (lf 7379562420672666271798) (lf 105015575691422) (lf 105015575691422)) (node (lf 1892455) (lf 1130500273828397082) (lf 1892455) (lf 1892455))) (node (node (lf 10537246853) (lf 1008889888475185176) (lf 693636810684973078) (lf 10537246853)) (node (lf 11611185285) (lf 9150593950447406153752) (lf 11611185285) (lf 11611185285)) (node (lf 40136939708425) (lf 737338) (lf 40136939708425) (lf 40136939708425)) (node (lf 141303419363561) (lf 1130511271360757822) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1220629) (lf 1008905281906409524) (lf 936833390257684506) (lf 1220629)) (node (lf 97318390292645) (lf 900805693421453340) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750363153) (lf 8855473093253559795784) (lf 53331750363153) (lf 53331750363153)) (node (lf 3162371) (lf 7010438362724686807048) (lf 3162371) (lf 3162371))) (node (node (lf 720660063086346376) (lf 13422878792) (lf 792726997603581994) (lf 720660063086346376)) (node (lf 169328347856916) (lf 1080958476085837868) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909840411) (lf 1130485978969063432) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 1044946173351772168) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 7010456383720266088468) (lf 2483101701)) (node (lf 87046201075363972919820304) (lf 810731502924365848) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 17248559265) (lf 8486466144289054965814) (lf 17248559265) (lf 17248559265)) (node (lf 15638257893) (lf 137999447277600) (lf 15638257893) (lf 15638257893))) (node (node (lf 1433739) (lf 85765799510027) (lf 1044926383081701398) (lf 1433739)) (node (lf 15503515811) (lf 7895981168451274506268) (lf 15503515811) (lf 15503515811)) (node (lf 1044949476249731208) (lf 16643981370) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 811059) (lf 138003608223814) (lf 811059) (lf 811059))) (node (node (lf 12147990677) (lf 1008906381418037302) (lf 1044939577892519968) (lf 12147990677)) (node (lf 11879702699) (lf 125354795368476) (lf 11879702699) (lf 11879702699)) (node (lf 8855446076609906933904) (lf 125358687682646) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3383707) (lf 7231844327605877866504) (lf 3383707) (lf 3383707))) (node (node (lf 86871888846986) (lf 136348770959450) (lf 127555160555568) (lf 86871888846986)) (node (lf 12819292327) (lf 7084369478396991160372) (lf 12819292327) (lf 12819292327)) (node (lf 1008928926440472734) (lf 1130484879725854732) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424565) (lf 666609715362562060) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 747678907909849108) (lf 13221666949)) (node (lf 8265006124671624741008) (lf 10201022488) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1613893) (lf 8855464076158700388406) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063176) (lf 138004279885860) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5435957257) (lf 810742500255236140) (lf 127553415725078) (lf 5435957257)) (node (lf 11879620745) (lf 98966515908636) (lf 11879620745) (lf 11879620745)) (node (lf 15906463885) (lf 1035933474257322048) (lf 15906463885) (lf 15906463885)) (node (lf 8121147479) (lf 1130534363252768862) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782161559) (lf 123154362794042) (lf 1044928583044513828) (lf 118209782161559)) (node (lf 1369129474381414416) (lf 819749696221659180) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1605780) (lf 131948912394330) (lf 1605780) (lf 1605780)) (node (lf 3326223) (lf 7674593206973476683784) (lf 3326223) (lf 3326223))) (node (node (lf 103914654638235) (lf 1117018060974129252) (lf 999903577189843006) (lf 103914654638235)) (node (lf 2039989) (lf 864790091615698996) (lf 2039989) (lf 2039989)) (node (lf 140752589668560) (lf 1130485979774369812) (lf 140752589668560) (lf 140752589668560)) (node (lf 3440961) (lf 693631313126834188) (lf 3440961) (lf 3440961)))) (node (node (node (lf 221195) (lf 774702707851493400) (lf 7453367392674450538516) (lf 221195)) (node (lf 29140078338083) (lf 8265105198911463276568) (lf 29140078338083) (lf 29140078338083)) (node (lf 15369543813) (lf 109957203165242) (lf 15369543813) (lf 15369543813)) (node (lf 61030076833871) (lf 138000118366250) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1812111379) (lf 94567328989228) (lf 6272631660065350516762) (lf 1812111379)) (node (lf 10994736881380117200906) (lf 1026906483658801180) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6375989323) (lf 1080969471202246720) (lf 6375989323) (lf 6375989323)) (node (lf 16712130793) (lf 5903624711100845686792) (lf 16712130793) (lf 16712130793))) (node (node (lf 48930482233365) (lf 1035933476472012864) (lf 8781505954281794551846) (lf 48930482233365)) (node (lf 1466419) (lf 8265006130714777223212) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 8855473108646722584676) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293467) (lf 855758701897170952) (lf 3293467) (lf 3293467))) (node (node (lf 4228128799) (lf 16107233392) (lf 114355115524166) (lf 4228128799)) (node (lf 12685058205) (lf 12080332852) (lf 12685058205) (lf 12685058205)) (node (lf 15504007331) (lf 1130494776001740822) (lf 15504007331) (lf 15504007331)) (node (lf 3490121) (lf 765688907164893196) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 792710506137124876) (lf 155653)) (node (lf 4228112407) (lf 6641530511643681980440) (lf 127558247759942) (lf 4228112407)) (node (lf 35738356244511) (lf 126455917625396) (lf 35738356244511) (lf 35738356244511)) (node (lf 195719848542244) (lf 137998776188950) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1400971) (lf 819738704393715736) (lf 999880487445512212) (lf 1400971)) (node (lf 55528357404677) (lf 9150548914451132366872) (lf 55528357404677) (lf 55528357404677)) (node (lf 56630687899719) (lf 13422362682) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957436235982) (lf 138004279935018) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 5570256915) (lf 11543085067) (lf 747682206444732442) (lf 5570256915)) (node (lf 94569476931722) (lf 7379562406379015110684) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448523) (lf 8265105225299742343240) (lf 14027448523) (lf 14027448523)) (node (lf 2056381) (lf 7231790284410349322248) (lf 2056381) (lf 2056381))) (node (node (lf 10330573015638421438472) (lf 12886007872) (lf 91265371258918) (lf 10330573015638421438472)) (node (lf 3691405347) (lf 900814489514475564) (lf 3691405347) (lf 3691405347)) (node (lf 48934106505241) (lf 136354743648356) (lf 48934106505241) (lf 48934106505241)) (node (lf 3277089) (lf 7453367386077380771848) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597575) (lf 3424613) (lf 6051207677487115059220) (lf 1597575)) (node (lf 35736342749209) (lf 774702705905336344) (lf 35736342749209) (lf 35736342749209)) (node (lf 175926223028256) (lf 8486367065097252634678) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400242012121219142) (lf 1130517866014703642) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 253969) (lf 83571944275992) (lf 720658408449245206) (lf 253969)) (node (lf 99517413499013) (lf 125354526933016) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 1035953265466703930) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057856721) (lf 1130525565012131902) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 83417800140907063963435012) (lf 1116991672695062580) (lf 738678304516898848) (lf 83417800140907063963435012)) (node (lf 95119232770189) (lf 963856089278496796) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298454544) (lf 1026938369496268886) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3252619) (lf 675614716802023432) (lf 3252619) (lf 3252619))) (node (node (lf 50029725442067) (lf 1035945571099918422) (lf 93464394514474) (lf 50029725442067)) (node (lf 99517816152213) (lf 9150593961442522431532) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 1130496974085505032) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 127552476348424) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 7010483405318030360596) (lf 2483200005)) (node (lf 123705863954585) (lf 7896026202248525037592) (lf 123705863954585) (lf 123705863954585)) (node (lf 5033730115) (lf 100062672404534) (lf 5033730115) (lf 5033730115)) (node (lf 16712016103) (lf 138004279853088) (lf 16712016103) (lf 16712016103))) (node (node (lf 1433759) (lf 85771235835932) (lf 855766397270605846) (lf 1433759)) (node (lf 8486322024707295297670) (lf 8855211860285916020764) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979607107) (lf 109964048269376) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023635) (lf 1130525565817438282) (lf 2023635) (lf 2023635))) (node (node (lf 47830433718291) (lf 1116992772475125814) (lf 909815091565248544) (lf 47830433718291)) (node (lf 12819226795) (lf 1116978477548781596) (lf 12819226795) (lf 12819226795)) (node (lf 12470404365078690807826) (lf 131955757547606) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3293449) (lf 8191075019440519381000) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 1035951068658057312) (lf 1071953475720118320) (lf 18143888236557)) (node (lf 12953510069) (lf 819754095341912116) (lf 12953510069) (lf 12953510069)) (node (lf 53332690018337) (lf 1130494775330652172) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522871) (lf 6051207673089068548108) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3383707) (lf 765693306419363860) (lf 1122313)) (node (lf 2886000675) (lf 864774698452910104) (lf 2886000675) (lf 2886000675)) (node (lf 1614019) (lf 12214681654) (lf 1614019) (lf 1614019)) (node (lf 1630361895557480490) (lf 1130511269750145062) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10805715085) (lf 864785690750451723) (lf 127553415872534) (lf 10805715085)) (node (lf 1908913) (lf 8264961085922410414108) (lf 1908913) (lf 1908913)) (node (lf 129756332376260) (lf 8412724209487914467392) (lf 129756332376260) (lf 129756332376260)) (node (lf 16712130791) (lf 5903588682303826657288) (lf 16712130791) (lf 16712130791))) (node (node (lf 7896026202252887867526) (lf 131948912001035) (lf 8781505953182282924068) (lf 7896026202252887867526)) (node (lf 11216124835161333661712) (lf 100067101294636) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 65427317907527) (lf 16643981402) (lf 65427317907527) (lf 65427317907527)) (node (lf 3211543) (lf 7674611221371986198536) (lf 3211543) (lf 3211543))) (node (node (lf 103914654638229) (lf 1117019160485757030) (lf 107758045675588) (lf 103914654638229)) (node (lf 1116998272919437464) (lf 9150485879449511854132) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1859683) (lf 1130496974890811412) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 720652910891106316) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3359063) (lf 882782497476739084) (lf 286739)) (node (lf 10805829783) (lf 7379400274593406222360) (lf 999913472794493008) (lf 10805829783)) (node (lf 1432179870104207390) (lf 864791188308705334) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 128108474425541) (lf 1130525562327777302) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 9887580933094851559428) (lf 864774700399067160) (lf 8781559987581718446100) (lf 9887580933094851559428)) (node (lf 10773348927598900822020) (lf 1035911484024766488) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027736546106405347394) (lf 117654858416186) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1080995317645164718) (lf 138000521019440) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14161191059) (lf 864790093561856052) (lf 792718201510559770) (lf 14161191059)) (node (lf 26941055131661) (lf 8412580074508629049372) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1117002666804461640) (lf 16040714443) (lf 16040714443)) (node (lf 140754267504828) (lf 8191020976244990836744) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 88520954929289) (lf 1008916277022687304) (lf 909818390100131878) (lf 88520954929289)) (node (lf 12282405043) (lf 8265105209906579554348) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769369) (lf 131956831289446) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309861) (lf 1044942874816839688) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3457383) (lf 675621312663830548) (lf 1335443)) (node (lf 35736342732817) (lf 810731499703140376) (lf 35736342732817) (lf 35736342732817)) (node (lf 12953575585) (lf 7896107283534492270646) (lf 12953575585) (lf 12953575585)) (node (lf 9076870068535266394278) (lf 1130534358689366042) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1216014782356914186) (lf 1116976279532273688) (lf 1044923084546768918) (lf 1216014782356914186)) (node (lf 8412526040113556504708) (lf 131951596797976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460473106039078920) (lf 126450951569466) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 141303419117745) (lf 1130517868833275972) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10537312403) (lf 100064886734902) (lf 1044926383752790048) (lf 10537312403)) (node (lf 103915460010125) (lf 10469720092) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948553) (lf 8412724221582542372950) (lf 16174948553) (lf 16174948553)) (node (lf 3318163) (lf 7231817306008113594376) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 14362402902) (lf 8781505959779352690736) (lf 85231410240267290920763402)) (node (lf 1499191) (lf 8855464070661142249516) (lf 1499191) (lf 1499191)) (node (lf 12913153249393488019486) (lf 137997836664840) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211569) (lf 5682263784414951669772) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000343173) (lf 3391859) (lf 8781370836397368541204) (lf 10000343173)) (node (lf 123705863938193) (lf 8486322012608304431128) (lf 123705863938193) (lf 123705863938193)) (node (lf 6644359235) (lf 8486511180285328752694) (lf 6644359235) (lf 6644359235)) (node (lf 136904835899593) (lf 1130500274499485732) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187857) (lf 85771235967004) (lf 882787995034877974) (lf 1187857)) (node (lf 15637733541) (lf 810733698726395932) (lf 15637733541) (lf 15637733541)) (node (lf 99740291233317385788735498) (lf 8486466149786613104704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056371) (lf 1130525566220091472) (lf 2056371) (lf 2056371))) (node (node (lf 47832446984211) (lf 109955995090955) (lf 1071944679627096096) (lf 47832446984211)) (node (lf 16040583343) (lf 7084360466799689891884) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 1117015860944044122) (lf 14430134467) (lf 14430134467)) (node (lf 3260685) (lf 7231862342004387381256) (lf 3260685) (lf 3260685))) (node (node (lf 1946378253) (lf 15033491552) (lf 104459510792254) (lf 1946378253)) (node (lf 12953510041) (lf 1008905279020417076) (lf 12953510041) (lf 12953510041)) (node (lf 6510223393) (lf 1130511268005314572) (lf 6510223393) (lf 6510223393)) (node (lf 3473723) (lf 675616915825278988) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1188989885118226436) (lf 105562176487435) (lf 7453277320681902964756) (lf 1188989885118226436)) (node (lf 12013838499) (lf 7896107267041817853976) (lf 12013838499) (lf 12013838499)) (node (lf 15369576645) (lf 963875879145439290) (lf 15369576645) (lf 15369576645)) (node (lf 1941733) (lf 137999850078246) (lf 1941733) (lf 1941733))) (node (node (lf 11879456905) (lf 94567328858156) (lf 6051252716781923729434) (lf 11879456905)) (node (lf 1400875) (lf 8855256896282189807644) (lf 1400875) (lf 1400875)) (node (lf 129756332327052) (lf 123158187999296) (lf 129756332327052) (lf 129756332327052)) (node (lf 16577650871) (lf 7231754255613330292744) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619768341) (lf 475147) (lf 936838888352776228) (lf 18143619768341)) (node (lf 11879686289) (lf 1026915279751823404) (lf 11879686289) (lf 11879686289)) (node (lf 103367511405016791359471638) (lf 125359358771296) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326231) (lf 7674638242969750470664) (lf 3326231) (lf 3326231))) (node (node (lf 846764701413228692) (lf 136347495776267) (lf 936856480538820676) (lf 846764701413228692)) (node (lf 1414164371814629418) (lf 8412679166894570913844) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181492323) (lf 1130514567077117972) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 738667309400621068) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3277151) (lf 999876089399001100) (lf 1106053)) (node (lf 12819095707) (lf 8486204919017992585240) (lf 130857453863000) (lf 12819095707)) (node (lf 105565935550622) (lf 1035927976698921014) (lf 105565935550622) (lf 105565935550622)) (node (lf 1044961022799544484) (lf 1130493676758532122) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 95118293082253) (lf 963853892201398296) (lf 1071938082557329428) (lf 95118293082253)) (node (lf 125905692565667) (lf 8412724187497681911832) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 126450683035706) (lf 1646665) (lf 1646665)) (node (lf 202317723713616) (lf 1130525564072607792) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 12013756563) (lf 98965106933812) (lf 8191210137324945391642) (lf 12013756563)) (node (lf 1351106279510458380) (lf 9150449837458353291292) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 53331750412361) (lf 8855464086054305038408) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248952513) (lf 6051207670890045292552) (lf 17248952513) (lf 17248952513))) (node (node (lf 10805780629) (lf 1080973870792310856) (lf 1071947978161979430) (lf 10805780629)) (node (lf 12282388627) (lf 117659287601196) (lf 12282388627) (lf 12282388627)) (node (lf 6376087627) (lf 136355548954736) (lf 6376087627) (lf 6376087627)) (node (lf 3260711) (lf 999873890375745544) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3457387) (lf 6051225691885624573972) (lf 1089541)) (node (lf 53330676293649) (lf 810731501850624024) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115557105825) (lf 963870381855916086) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108016365720846502) (lf 1130500274231050272) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433745) (lf 774704907143184412) (lf 738672808166719510) (lf 1433745)) (node (lf 161635054829607) (lf 774704901707366428) (lf 161635054829607) (lf 161635054829607)) (node (lf 128107132035209) (lf 136347495776314) (lf 128107132035209) (lf 128107132035209)) (node (lf 9445818463007429755056) (lf 138002265882694) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10268876933) (lf 100064618561590) (lf 1044931881311010848) (lf 10268876933)) (node (lf 8707709976289488486540) (lf 123155772080156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132506252353737) (lf 123159664394326) (lf 132506252353737) (lf 132506252353737)) (node (lf 3482023) (lf 1044919785072312328) (lf 3482023) (lf 3482023))) (node (node (lf 87421711769747) (lf 126450683035659) (lf 936845484885590064) (lf 87421711769747)) (node (lf 11437512784544503578662) (lf 11543593004) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008928926440472734) (lf 1130525561388253192) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326257) (lf 6493920523659648335884) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 6494001592850987663380) (lf 11074117765)) (node (lf 8264866511433774596240) (lf 1026904284635545624) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14161584323) (lf 123157516910646) (lf 14161584323) (lf 14161584323)) (node (lf 16712081641) (lf 1130514568150859812) (lf 16712081641) (lf 16712081641))) (node (node (lf 5435957261) (lf 10470121500) (lf 936831191234428950) (lf 5435957261)) (node (lf 1368201) (lf 8264952078723155656732) (lf 1368201) (lf 1368201)) (node (lf 14027415693) (lf 117660629778496) (lf 14027415693) (lf 14027415693)) (node (lf 1126035161941164210) (lf 16846225496) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10256777044238889312274) (lf 9060433978) (lf 747687704002871332) (lf 10256777044238889312274)) (node (lf 62126769446957) (lf 819749694074175532) (lf 62126769446957) (lf 62126769446957)) (node (lf 1720468) (lf 126450951569498) (lf 1720468) (lf 1720468)) (node (lf 3244303) (lf 1044925282630533128) (lf 3244303) (lf 3244303))) (node (node (lf 10477894764999764770828) (lf 1080989263955099748) (lf 909831584239665214) (lf 10477894764999764770828)) (node (lf 16711606425) (lf 864790090541957172) (lf 16711606425) (lf 16711606425)) (node (lf 123710025113761) (lf 1130525561656688652) (lf 123710025113761) (lf 123710025113761)) (node (lf 3350935) (lf 6272586616372495335436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7379382255801213173892) (lf 1105931) (lf 855765298966937620) (lf 7379382255801213173892)) (node (lf 15235113123) (lf 9150485864056349065240) (lf 15235113123) (lf 15235113123)) (node (lf 1876165) (lf 1080969471201902650) (lf 1876165) (lf 1876165)) (node (lf 62129856929895) (lf 1130500274902138922) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14027202705) (lf 1026915282369413164) (lf 7010483408616565243930) (lf 14027202705)) (node (lf 10994520700901422022666) (lf 963856087936090140) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6376005711) (lf 125357211287616) (lf 6376005711) (lf 6376005711)) (node (lf 25233924214) (lf 630578720528236552) (lf 25233924214) (lf 25233924214))) (node (node (lf 48930482233367) (lf 1026926277217255488) (lf 792724798580326438) (lf 48930482233367)) (node (lf 132503030833297) (lf 11543199788) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568553951382) (lf 131956428636256) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195163) (lf 7231979435594699227144) (lf 3195163) (lf 3195163))) (node (node (lf 1302559) (lf 1138794) (lf 1071964470836396100) (lf 1302559)) (node (lf 12953559213) (lf 1026919677798596660) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 1130488178931875862) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 747674509863337996) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 999876089399148556) (lf 1597573)) (node (lf 14966841503) (lf 6641602569237720039448) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 7896071254737473241142) (lf 1581121) (lf 1581121)) (node (lf 56631493189671) (lf 1130507970409906202) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 11610988677) (lf 1008889888743620632) (lf 693636811892932630) (lf 11610988677)) (node (lf 15369347237) (lf 123155503644696) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852103) (lf 1026943867054456890) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507192074449) (lf 138001460543550) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15944596496403) (lf 1026919677798285323) (lf 84668301492250) (lf 15944596496403)) (node (lf 103915728511147) (lf 9150485866255372320796) (lf 103915728511147) (lf 103915728511147)) (node (lf 62127843385361) (lf 126457259802696) (lf 62127843385361) (lf 62127843385361)) (node (lf 3187075) (lf 7231799291609604079624) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 13422911560) (lf 1044931881982099498) (lf 1269787)) (node (lf 1387137825643986964) (lf 1116987273641672748) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 794715) (lf 1130488177992351752) (lf 794715) (lf 794715)) (node (lf 3244331) (lf 936823495189987336) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 693635711173345300) (lf 4630585349)) (node (lf 87046201075363972919787536) (lf 98966247473176) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 141300197630113) (lf 117659958689846) (lf 141300197630113) (lf 141300197630113)) (node (lf 136905372803303) (lf 1130514567882424352) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1695883) (lf 85771235573788) (lf 6494019608349008805910) (lf 1695883)) (node (lf 12282355879) (lf 774704903854850076) (lf 12282355879) (lf 12282355879)) (node (lf 127556839309448) (lf 7896107289032050409536) (lf 127556839309448) (lf 127556839309448)) (node (lf 679987) (lf 16846225478) (lf 679987) (lf 679987))) (node (node (lf 12147925125) (lf 100062672109579) (lf 882793492593016864) (lf 12147925125)) (node (lf 11879702695) (lf 1035913683316555804) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1035945569153761366) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 720650711867850760) (lf 3178761) (lf 3178761))) (node (node (lf 85772310036618) (lf 1106010) (lf 909823887658270768) (lf 85772310036618)) (node (lf 12819292311) (lf 7896026217641687826484) (lf 12819292311) (lf 12819292311)) (node (lf 122609909481630) (lf 1130485979237498892) (lf 122609909481630) (lf 122609909481630)) (node (lf 3473717) (lf 7453151215494289850380) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221798021) (lf 3539321) (lf 8781397857995132813332) (lf 13221798021)) (node (lf 8265006124671490523280) (lf 864774697379168280) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 55530236715075) (lf 125356540198966) (lf 55530236715075) (lf 55530236715075)) (node (lf 61030076604459) (lf 1130534359360454692) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288604689) (lf 819749699241558060) (lf 909809594007109654) (lf 3288604689)) (node (lf 1351817) (lf 819740897981153308) (lf 1351817) (lf 1351817)) (node (lf 15906513093) (lf 105560230543424) (lf 15906513093) (lf 15906513093)) (node (lf 8121147447) (lf 138004683096174) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782145171) (lf 123154631229498) (lf 7010555471708161441828) (lf 118209782145171)) (node (lf 1369155863667154988) (lf 8264961094718503436332) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1761367) (lf 136347495776346) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 747672310840082440) (lf 3178773) (lf 3178773))) (node (node (lf 86322065875085) (lf 1117018059967332363) (lf 127556100227134) (lf 86322065875085)) (node (lf 1581209) (lf 105565196386356) (lf 1581209) (lf 1581209)) (node (lf 123709957996704) (lf 1130488178797658132) (lf 123709957996704) (lf 123709957996704)) (node (lf 3473729) (lf 7453178237092054122508) (lf 3473729) (lf 3473729)))) (node (node (node (lf 352267) (lf 774702701744422923) (lf 8781532965983954173972) (lf 352267)) (node (lf 55528357404707) (lf 8412679151501408124952) (lf 55528357404707) (lf 55528357404707)) (node (lf 47833655337027) (lf 1008916274136809530) (lf 47833655337027) (lf 47833655337027)) (node (lf 13503521126143666995278) (lf 1130514568553513002) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 5570207763) (lf 1116987274648551468) (lf 6493992588950267789338) (lf 5570207763)) (node (lf 96218878664867) (lf 1035913683047759900) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731147) (lf 12885770304) (lf 7449731147) (lf 7449731147)) (node (lf 17249018089) (lf 6051198663690790535176) (lf 17249018089) (lf 17249018089))) (node (node (lf 48929945329673) (lf 105562445267008) (lf 882796791127900198) (lf 48929945329673)) (node (lf 3691421747) (lf 864785693569187884) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348809) (lf 126459138850916) (lf 53332287348809) (lf 53332287348809)) (node (lf 3391773) (lf 8191210127429340741640) (lf 3391773) (lf 3391773))) (node (node (lf 6375612447) (lf 16644104312) (lf 999913472794427462) (lf 6375612447)) (node (lf 12684992669) (lf 8412724202890844700724) (lf 12684992669) (lf 12684992669)) (node (lf 1035953273856082082) (lf 1130496975025029142) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195211) (lf 765688908372852748) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 1044931879968833548) (lf 286725)) (node (lf 6375596055) (lf 6715317487938654404632) (lf 130857453862982) (lf 6375596055)) (node (lf 35738356211743) (lf 12080463924) (lf 35738356211743) (lf 35738356211743)) (node (lf 1603336999258325028) (lf 1130514567211335702) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1663115) (lf 83571943882776) (lf 127553281507348) (lf 1663115)) (node (lf 55528894275589) (lf 117657945423896) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687883331) (lf 117653784674362) (lf 56630687883331) (lf 56630687883331)) (node (lf 131957436235950) (lf 1130534359763107882) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10134659219) (lf 11543863340) (lf 6494019610548032061466) (lf 10134659219)) (node (lf 95668988559498) (lf 7896071240443822080028) (lf 95668988559498) (lf 95668988559498)) (node (lf 14966989007) (lf 8412679177889687191624) (lf 14966989007) (lf 14966989007)) (node (lf 2105581) (lf 666607516339306504) (lf 2105581) (lf 2105581))) (node (node (lf 88520954929301) (lf 12885426187) (lf 999890383050162214) (lf 88520954929301)) (node (lf 3691405331) (lf 8412616112101741101100) (lf 3691405331) (lf 3691405331)) (node (lf 66526426882073) (lf 1080990361923174502) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178789) (lf 7674728314962298044424) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3457381) (lf 6124994653782087483412) (lf 1204363)) (node (lf 18143888220177) (lf 9150359763266782461976) (lf 18143888220177) (lf 18143888220177)) (node (lf 175926222913568) (lf 864791191127326774) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400238163494748198) (lf 137999044771866) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 647185) (lf 83572212711448) (lf 7674566193072293806102) (lf 647185)) (node (lf 125906229502117) (lf 1035911484293300248) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 125351439925306) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057660081) (lf 138004280098878) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182728842672787832836) (lf 1116991671687872523) (lf 738678305724858400) (lf 10182728842672787832836)) (node (lf 103915460059277) (lf 117658213859356) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101206735) (lf 117654858448982) (lf 15101206735) (lf 15101206735)) (node (lf 3260675) (lf 8191029983444245594120) (lf 3260675) (lf 3260675))) (node (node (lf 50031738724379) (lf 1035945568885194763) (lf 127554757902378) (lf 50031738724379)) (node (lf 12685058197) (lf 123156845821996) (lf 12685058197) (lf 12685058197)) (node (lf 53332690034775) (lf 1130500272620437512) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457325) (lf 1071931485487562760) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 720657308937617428) (lf 4630683653)) (node (lf 106113677893785) (lf 819738701105381400) (lf 106113677893785) (lf 106113677893785)) (node (lf 5570601027) (lf 1080963973643976758) (lf 5570601027) (lf 5570601027)) (node (lf 15638257865) (lf 1130534359092019232) (lf 15638257865) (lf 15638257865))) (node (node (lf 1695903) (lf 1008892087766876188) (lf 855766398478565398) (lf 1695903)) (node (lf 11879637157) (lf 9150359765465805717532) (lf 11879637157) (lf 11879637157)) (node (lf 12175256455500754599946) (lf 963875879414054976) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023603) (lf 138004280197194) (lf 2023603) (lf 2023603))) (node (node (lf 30238650343447) (lf 12214255627) (lf 936836689329520672) (lf 30238650343447)) (node (lf 16040452267) (lf 10469851164) (lf 16040452267) (lf 16040452267)) (node (lf 1761491) (lf 136353804124246) (lf 1761491) (lf 1761491)) (node (lf 3178765) (lf 1044923083607244808) (lf 3178765) (lf 3178765))) (node (node (lf 2214830107) (lf 123154631311456) (lf 882809985267433534) (lf 2214830107)) (node (lf 1499317) (lf 100067638165556) (lf 1499317) (lf 1499317)) (node (lf 53332689952801) (lf 1130496974353940492) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 6272568601973985820684) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852209157) (lf 83571943604235) (lf 7010555462912068419604) (lf 40133852209157)) (node (lf 6644097059) (lf 8855301930079440338968) (lf 6644097059) (lf 6644097059)) (node (lf 15369543875) (lf 131953610063926) (lf 15369543875) (lf 15369543875)) (node (lf 16175177957) (lf 137999849930790) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 900814492534374444) (lf 1071939182068957206) (lf 11879456909)) (node (lf 15637815433) (lf 8412535038512355262492) (lf 15637815433) (lf 15637815433)) (node (lf 114362766885004) (lf 1008911876761583680) (lf 114362766885004) (lf 114362766885004)) (node (lf 16712130775) (lf 6051162634893771505672) (lf 16712130775) (lf 16712130775))) (node (node (lf 7896026205551489900678) (lf 136348502523962) (lf 936838887815823396) (lf 7896026205551489900678)) (node (lf 11879702701) (lf 864785690750566444) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 8486529217773582450784) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 765686709349597192) (lf 3227927) (lf 3227927))) (node (node (lf 103914654638221) (lf 15436144742) (lf 999906875724578884) (lf 103914654638221)) (node (lf 34638576115755) (lf 109963242962996) (lf 34638576115755) (lf 34638576115755)) (node (lf 6913040483) (lf 1130500273425743892) (lf 6913040483) (lf 6913040483)) (node (lf 3227973) (lf 7453205258689818394636) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548883) (lf 3178841) (lf 882782498684698636) (lf 548883)) (node (lf 12819112095) (lf 7895909108658213191704) (lf 127557308186704) (lf 12819112095)) (node (lf 1432179320012849182) (lf 100061598400566) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 130307766132933) (lf 138004279771158) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9887652990688889487364) (lf 864774695634010123) (lf 936830092259754004) (lf 9887652990688889487364)) (node (lf 11611185315) (lf 83569997987864) (lf 11611185315) (lf 11611185315)) (node (lf 12027736550504451858498) (lf 14362001466) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 131407076245678) (lf 1130514568956166192) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10403111059) (lf 864790088797028363) (lf 792718202718519322) (lf 10403111059)) (node (lf 24741897609229) (lf 8486367050803601473564) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 13422510152) (lf 16040845519) (lf 16040845519)) (node (lf 17249018097) (lf 1044916486537379848) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805780631) (lf 1026930675263766600) (lf 936839987864404006) (lf 10805780631)) (node (lf 12148170915) (lf 8412679162496524402732) (lf 12148170915) (lf 12148170915)) (node (lf 66526426767385) (lf 136354877866086) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162407) (lf 909801896486158344) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3359083) (lf 7453160227091591118868) (lf 1597587)) (node (lf 53330676293661) (lf 7084360455804573614104) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691323553) (lf 8265042165009354391606) (lf 106115691323553) (lf 106115691323553)) (node (lf 1071984270166999206) (lf 1130493677161185312) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1187979) (lf 1116976279800709144) (lf 6272631657866327261206) (lf 1187979)) (node (lf 1368103) (lf 136349643374616) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 1080990361923141690) (lf 128107132035269) (lf 128107132035269)) (node (lf 9445818464107210014928) (lf 138001863344196) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12147925139) (lf 864791188308672523) (lf 765699903489130528) (lf 12147925139)) (node (lf 6936768500368374268044) (lf 8412724189696705167388) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16175079633) (lf 1008923971389489238) (lf 16175079633) (lf 16175079633)) (node (lf 3326211) (lf 693629114103578632) (lf 3326211) (lf 3326211))) (node (node (lf 85232590831888008332066826) (lf 14362001419) (lf 882802288686039088) (lf 85232590831888008332066826)) (node (lf 30239992635415) (lf 125355869110316) (lf 30239992635415) (lf 30239992635415)) (node (lf 12913148743045081579550) (lf 1130514566271811592) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244337) (lf 5903624713299868942348) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 6272631656766815633428) (lf 11074084997)) (node (lf 123708011454621) (lf 8855256894083166552088) (lf 123708011454621) (lf 123708011454621)) (node (lf 5570650179) (lf 1008906379203444790) (lf 5570650179) (lf 5570650179)) (node (lf 16712016101) (lf 1130507971080994852) (lf 16712016101) (lf 16712016101))) (node (node (lf 1140957193) (lf 1116978478555529244) (lf 882787996242837526) (lf 1140957193)) (node (lf 1450151) (lf 7084360458003596869660) (lf 1450151) (lf 1450151)) (node (lf 113263322349706) (lf 963875880487796800) (lf 113263322349706) (lf 113263322349706)) (node (lf 1859795) (lf 138004280246352) (lf 1859795) (lf 1859795))) (node (node (lf 47832447049751) (lf 117656804573242) (lf 1071984265401319456) (lf 47832447049751)) (node (lf 8781505959783715651750) (lf 7896017206044386557996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 15033172058) (lf 14430134419) (lf 14430134419)) (node (lf 3293453) (lf 738665110377365512) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 15033171979) (lf 999903577189695550) (lf 18143888187405)) (node (lf 16711688375) (lf 1026919677798334516) (lf 16711688375) (lf 16711688375)) (node (lf 53332287299617) (lf 137998105100300) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211583) (lf 8191029985643268849676) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1188989885655154697) (lf 117656804573195) (lf 792714904183635988) (lf 1188989885655154697)) (node (lf 15235063971) (lf 900803494398197784) (lf 15235063971) (lf 15235063971)) (node (lf 13490495621) (lf 105559156588602) (lf 13490495621) (lf 13490495621)) (node (lf 15906676909) (lf 1130525563401519142) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940553) (lf 1008900883591462956) (lf 6125039693076896153626) (lf 14026940553)) (node (lf 32438613270563) (lf 100066027552796) (lf 32438613270563) (lf 32438613270563)) (node (lf 1695823) (lf 8486529200181396406336) (lf 1695823) (lf 1695823)) (node (lf 1117028512710705334) (lf 630578719320277000) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 13745439023113) (lf 900825487650652224) (lf 999889283538681892) (lf 13745439023113)) (node (lf 16174686381) (lf 94565114003500) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038939215052822) (lf 1117015860944126048) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3408153) (lf 792708307113869320) (lf 3408153) (lf 3408153))) (node (node (lf 846764701413228684) (lf 136348770959466) (lf 1044949475913236548) (lf 846764701413228684)) (node (lf 1414164371814629402) (lf 8855401024664405458996) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181459523) (lf 1130517865612050452) (lf 7181459523) (lf 7181459523)) (node (lf 3211591) (lf 738667310608580620) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 127552744636428) (lf 1138821)) (node (lf 14966579355) (lf 702645111867277336) (lf 1071984269562069086) (lf 14966579355)) (node (lf 105565935485086) (lf 100062672142390) (lf 105565935485086) (lf 105565935485086)) (node (lf 1062975421309026468) (lf 1130494776270176282) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10537279629) (lf 83571944144920) (lf 6272586621870053474326) (lf 10537279629)) (node (lf 125906229436579) (lf 1008889886529028120) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453701) (lf 7114276922) (lf 44535120453701) (lf 44535120453701)) (node (lf 202317723713584) (lf 138004279984176) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14161240211) (lf 98965375369268) (lf 882790194058133530) (lf 14161240211)) (node (lf 1351104630041640972) (lf 105563585773596) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62127843434569) (lf 9150611991234194735176) (lf 62127843434569) (lf 62127843434569)) (node (lf 17248821441) (lf 6124994647185017716744) (lf 17248821441) (lf 17248821441))) (node (node (lf 10268876937) (lf 1117002667811340360) (lf 1044957170481479718) (lf 10268876937)) (node (lf 1482805) (lf 1035922479141044268) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 1130480481410842632) (lf 6376087579) (lf 6376087579)) (node (lf 3309863) (lf 127552476200968) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3162479) (lf 6272586620770541846548) (lf 872488965)) (node (lf 87045020344130017658339344) (lf 8264952076524132401176) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12953460897) (lf 8265105215404137693238) (lf 12953460897) (lf 12953460897)) (node (lf 132506789404901) (lf 1130507970812559392) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1695889) (lf 810733703893778460) (lf 747680006213517334) (lf 1695889)) (node (lf 1324114369164140578) (lf 7084324429206577840156) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 127557309112516) (lf 868410) (lf 127557309112516) (lf 127557309112516)) (node (lf 974947) (lf 138002668585030) (lf 974947) (lf 974947))) (node (node (lf 12147957909) (lf 100064886997046) (lf 855771894828744736) (lf 12147957909)) (node (lf 8707709974640019669132) (lf 1026906484061798428) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085524113) (lf 8486529212276024311894) (lf 123709085524113) (lf 123709085524113)) (node (lf 3514795) (lf 6051252706886319079432) (lf 3514795) (lf 3514795))) (node (node (lf 711654513434574986) (lf 9329000538) (lf 96762929397808) (lf 711654513434574986)) (node (lf 11437512784544503578646) (lf 131952938975276) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123160269340830) (lf 138004279656456) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375413) (lf 7010429357724455305228) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 7231871355800711905300) (lf 13221601413)) (node (lf 8265006124671624773784) (lf 1035911484024504344) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15235326147) (lf 8486529194683838267446) (lf 15235326147) (lf 15235326147)) (node (lf 16175145161) (lf 1130517866685792292) (lf 16175145161) (lf 16175145161))) (node (node (lf 2214731785) (lf 810742499986800684) (lf 82469278236694) (lf 2214731785)) (node (lf 1908903) (lf 8412526031313100505116) (lf 1908903) (lf 1908903)) (node (lf 15906463941) (lf 1008911876090445888) (lf 15906463941) (lf 15906463941)) (node (lf 2023543) (lf 138004682096728) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044239291973655) (lf 6040272907) (lf 7010528450110397169700) (lf 10256777044239291973655)) (node (lf 62125695672337) (lf 7084369473998944649260) (lf 62125695672337) (lf 62125695672337)) (node (lf 14094467220) (lf 1080990361923141722) (lf 14094467220) (lf 14094467220)) (node (lf 3260687) (lf 7231871349203642138632) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397525) (lf 1080989262411497483) (lf 936853182003937342) (lf 88521223397525)) (node (lf 1581237) (lf 8265006135112823734324) (lf 1581237) (lf 1581237)) (node (lf 141302345490593) (lf 138004279689228) (lf 141302345490593) (lf 141302345490593)) (node (lf 3375425) (lf 6493947545257412608012) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1138699) (lf 702645113813434392) (lf 1044939577087213588) (lf 1138699)) (node (lf 8338730055520019054755) (lf 109961363914776) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613957) (lf 12885426234) (lf 1613957) (lf 1613957)) (node (lf 62129856929871) (lf 1130507971483648042) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1204243) (lf 94567060553772) (lf 720660607472500762) (lf 1204243)) (node (lf 10994736873683535806474) (lf 85767947239452) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7449747535) (lf 1035933474525855808) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161176) (lf 1044912088490803208) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945346057) (lf 1026926274868150283) (lf 855775194571587622) (lf 48929945346057)) (node (lf 16174686353) (lf 7896071249239915102252) (lf 16174686353) (lf 16174686353)) (node (lf 135254360342678) (lf 136354475212896) (lf 135254360342678) (lf 135254360342678)) (node (lf 3244315) (lf 855758700689211400) (lf 3244315) (lf 3244315))) (node (node (lf 2214846491) (lf 1117024658043895920) (lf 111056580591686) (lf 2214846491)) (node (lf 12953559197) (lf 98963160776756) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 1130491477466808342) (lf 15369789603) (lf 15369789603)) (node (lf 3408201) (lf 6494019602851450667020) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 127552744783884) (lf 1138823)) (node (lf 8191210140627843104918) (lf 6715389545532692463640) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356162593) (lf 864791190053584950) (lf 35738356162593) (lf 35738356162593)) (node (lf 65428391780391) (lf 1130511268944838682) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 11611119757) (lf 1026904286984699928) (lf 8191048005539336503318) (lf 11611119757)) (node (lf 12148056197) (lf 8486529178191163850776) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453641) (lf 123152416636986) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192074417) (lf 1130514569895690302) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 29138736029715) (lf 1026919680415924276) (lf 127553684160538) (lf 29138736029715)) (node (lf 97318390292621) (lf 109961632350236) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502259728) (lf 13422641224) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3195139) (lf 675614715594063880) (lf 3195139) (lf 3195139))) (node (node (lf 32437673631771) (lf 117656804606038) (lf 855777392386883626) (lf 32437673631771)) (node (lf 169328347742228) (lf 11543461932) (lf 169328347742228) (lf 169328347742228)) (node (lf 745501) (lf 1130491476527284232) (lf 745501) (lf 745501)) (node (lf 3260715) (lf 8191291192222633558024) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409392645) (lf 3342703) (lf 693635712381304852) (lf 1409392645)) (node (lf 106113677910173) (lf 819738698957897752) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933595480224) (lf 1008906378532306998) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 132506789404873) (lf 1130517866417356832) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1302663) (lf 900805696441352220) (lf 765694405930991638) (lf 1302663)) (node (lf 15503581351) (lf 8412490002516081475612) (lf 15503581351) (lf 15503581351)) (node (lf 127557309112456) (lf 8265042170506912530496) (lf 127557309112456) (lf 127557309112456)) (node (lf 1666396739890462770) (lf 138004682096710) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6641530511650192507012) (lf 100064887128118) (lf 882793493800976416) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 8855473069064303984668) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 126458199326806) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 7453205256490795139080) (lf 3211529) (lf 3211529))) (node (node (lf 86871821664394) (lf 737291) (lf 936845485422542896) (lf 86871821664394)) (node (lf 12282290327) (lf 819754094268170292) (lf 12282290327) (lf 12282290327)) (node (lf 1843297) (lf 1130488178260787212) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 666609716570521612) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122439) (lf 3187075) (lf 6494019607249497178132) (lf 1122439)) (node (lf 1335331) (lf 8265006119719660945432) (lf 1335331) (lf 1335331)) (node (lf 55530236715013) (lf 1035927976967716918) (lf 55530236715013) (lf 55530236715013)) (node (lf 1630363545429098570) (lf 1130496976098770982) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5436088337) (lf 819749693805658123) (lf 8191264178321450680342) (lf 5436088337)) (node (lf 1908901) (lf 7084369465202851627036) (lf 1908901) (lf 1908901)) (node (lf 14027366541) (lf 1080969471202115648) (lf 14027366541) (lf 14027366541)) (node (lf 7986798679) (lf 5460866824533992112136) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782210711) (lf 125351036928011) (lf 792723699068698660) (lf 118209782210711)) (node (lf 1369155862660481040) (lf 8412535047308448284716) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 52232775721031) (lf 868442) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195157) (lf 8191102041038283653128) (lf 3195157) (lf 3195157))) (node (node (lf 103914386186389) (lf 15301927012) (lf 1071961172301512766) (lf 103914386186389)) (node (lf 2040001) (lf 7896107282434980642868) (lf 2040001) (lf 2040001)) (node (lf 140752589668512) (lf 1130491477332590612) (lf 140752589668512) (lf 140752589668512)) (node (lf 3522881) (lf 693631314334793740) (lf 3522881) (lf 3522881)))) (node (node (node (lf 614411) (lf 774702708119928856) (lf 909808493555925012) (lf 614411)) (node (lf 55528894275619) (lf 8486466127796380549144) (lf 55528894275619) (lf 55528894275619)) (node (lf 56629748359235) (lf 1026930672914726970) (lf 56629748359235) (lf 56629748359235)) (node (lf 1648379043718709326) (lf 1130517867088445482) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 1812127763) (lf 1116987273641295883) (lf 738675005982015514) (lf 1812127763)) (node (lf 783720904639398026) (lf 85769020981276) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 131954281152576) (lf 6375989319) (lf 6375989319)) (node (lf 140754200477928) (lf 6124985639985762959368) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 48930482233353) (lf 1080969472745799744) (lf 882796792335859750) (lf 48930482233353)) (node (lf 3959857203) (lf 8855301941074556616748) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 1080989262411546724) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178785) (lf 1044939576281907208) (lf 3178785) (lf 3178785))) (node (node (lf 2080595991) (lf 16643981323) (lf 127557308121158) (lf 2080595991)) (node (lf 864795044384964764) (lf 123157382692916) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1876069) (lf 1130500273559961622) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 1044928581433901068) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 548869) (lf 3342673) (lf 855760899712466956) (lf 548869)) (node (lf 6375858207) (lf 702645108646051864) (lf 999910174259609674) (lf 6375858207)) (node (lf 11732417495893935570974) (lf 131953475846196) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1603336999258325028) (lf 1130517865746268182) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155085) (lf 83566776221707) (lf 1071938082557181972) (lf 1155085)) (node (lf 10773132750418740527108) (lf 1008889885857890328) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687948871) (lf 1008923970718318650) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080995317645164718) (lf 1130507971886301232) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10403094675) (lf 819754097556504628) (lf 7010528444612839030810) (lf 10403094675)) (node (lf 1417261) (lf 864776896402423836) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 9150548940839411433544) (lf 16040730831) (lf 16040730831)) (node (lf 2105533) (lf 7674512142180183867400) (lf 2105533) (lf 2105533))) (node (node (lf 84122774184073) (lf 963880280480464968) (lf 127554489466918) (lf 84122774184073)) (node (lf 3959840803) (lf 109962706092076) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769417) (lf 15435907174) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195173) (lf 882780299661443080) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3539301) (lf 6272568606372032331796) (lf 1335435)) (node (lf 35736342732825) (lf 94568200896536) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575613) (lf 8855301946572114755638) (lf 12953575613) (lf 12953575613)) (node (lf 131407277777063) (lf 1130525562596212762) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 253963) (lf 1080947482513244184) (lf 720658409657204758) (lf 253963)) (node (lf 125905692565637) (lf 10201415704) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852041) (lf 1080989262411497530) (lf 48933703852041) (lf 48933703852041)) (node (lf 141303419314385) (lf 1130534361105285182) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10268876947) (lf 1116991672963498036) (lf 747685503771656224) (lf 10268876947)) (node (lf 97318390243469) (lf 1026906483659063324) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573321) (lf 1080981565830021206) (lf 123709085573321) (lf 123709085573321)) (node (lf 3285391) (lf 1044917586049024008) (lf 3285391) (lf 3285391))) (node (node (lf 50031738740763) (lf 1080981567373705302) (lf 127554758049834) (lf 50031738740763)) (node (lf 12148056213) (lf 8486529189186280128556) (lf 12148056213) (lf 12148056213)) (node (lf 105784551419033653416149022) (lf 1130507969201946632) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522861) (lf 1044957168468213768) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630814725) (lf 3539313) (lf 7453205263087864905748) (lf 4630814725)) (node (lf 123705863938201) (lf 8264961083723387158552) (lf 123705863938201) (lf 123705863938201)) (node (lf 5033746499) (lf 12214550582) (lf 5033746499) (lf 5033746499)) (node (lf 132506789388489) (lf 1130494776941264932) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1695919) (lf 1026906483658555403) (lf 8191210135125922136086) (lf 1695919)) (node (lf 1368229) (lf 94568469331996) (lf 1368229) (lf 1368229)) (node (lf 12175328513094792527882) (lf 8265105220901695832128) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2056419) (lf 1130534361910591562) (lf 2056419) (lf 2056419))) (node (node (lf 47830836387863) (lf 105557411708939) (lf 999887084515426336) (lf 47830836387863)) (node (lf 12819226791) (lf 9150666010240467468316) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 1026943867054456922) (lf 1728707) (lf 1728707)) (node (lf 3195149) (lf 6272631650169745866760) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 1117015861950873696) (lf 882809986475393086) (lf 15944730714125)) (node (lf 12282405017) (lf 963869282075623476) (lf 12282405017) (lf 12282405017)) (node (lf 6510288977) (lf 1130500272888872972) (lf 6510288977) (lf 6510288977)) (node (lf 3391803) (lf 6493929530858903093260) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188963496839159812) (lf 94567060045835) (lf 7231916391796985692180) (lf 1188963496839159812)) (node (lf 11208532131) (lf 9150449835259330035736) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 136351656640566) (lf 15369543875) (lf 15369543875)) (node (lf 1974509) (lf 1130514568285077542) (lf 1974509) (lf 1974509))) (node (node (lf 14026940557) (lf 963864887317676076) (lf 1044957169407737878) (lf 14026940557)) (node (lf 1908873) (lf 8486322014807327686684) (lf 1908873) (lf 1908873)) (node (lf 129756332376204) (lf 8855446067257749012544) (lf 129756332376204) (lf 129756332376204)) (node (lf 16577781975) (lf 6272523563778688778248) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026205551422750854) (lf 136347495383051) (lf 90165859631140) (lf 7896026205551422750854)) (node (lf 132503030849709) (lf 900814488306401324) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151174) (lf 8855464099248444571744) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277079) (lf 7231916385199915925512) (lf 3277079) (lf 3277079))) (node (node (lf 103914386137229) (lf 15435874315) (lf 127556502732868) (lf 103914386137229)) (node (lf 34638576050203) (lf 963869282344288308) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 1130507970007253012) (lf 7181475939) (lf 7181475939)) (node (lf 3293509) (lf 720652912099065868) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548899) (lf 3178845) (lf 936825693676290060) (lf 548899)) (node (lf 14966595743) (lf 8264843990133075312664) (lf 1071971067906162768) (lf 14966595743)) (node (lf 864796144030826654) (lf 1008906378532044854) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1062977070778040516) (lf 1130534358420930582) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 9887652997286160605194) (lf 900803497418096664) (lf 999880487445659668) (lf 9887652997286160605194)) (node (lf 12148056227) (lf 1080947480969560088) (lf 12148056227) (lf 12148056227)) (node (lf 12027736550504854519879) (lf 123151745499194) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1974385) (lf 1130517867491098672) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 900818890580885556) (lf 1044931880908357658) (lf 12013723795)) (node (lf 26941055082509) (lf 864776897476165660) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978771065200842) (lf 9150593976835685220424) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 17249018081) (lf 5682272789415183171592) (lf 17249018081) (lf 17249018081))) (node (node (lf 10268893321) (lf 1035937874518523976) (lf 999890383050309670) (lf 10268893321)) (node (lf 12148170899) (lf 8486466138791496826924) (lf 12148170899) (lf 12148170899)) (node (lf 12691900407449987498008) (lf 16107044970) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3211559) (lf 936823494653034504) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3391851) (lf 675621313871790100) (lf 1597603)) (node (lf 35736342700049) (lf 7379508360984463310872) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953559217) (lf 8412616117599299239990) (lf 12953559217) (lf 12953559217)) (node (lf 1108013067185963174) (lf 1130494776672829472) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1187975) (lf 10201653272) (lf 6493992586751244533782) (lf 1187975)) (node (lf 161631833481250) (lf 6641602571436743295004) (lf 161631833481250) (lf 161631833481250)) (node (lf 114912455598217) (lf 15435874362) (lf 114912455598217) (lf 114912455598217)) (node (lf 9445818464107210014896) (lf 1130525565414785092) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 99516339658901) (lf 900819990092513334) (lf 792721500045443104) (lf 99516339658901)) (node (lf 8707709976289488486564) (lf 1008892085552283676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101206673) (lf 8855446079352376918102) (lf 15101206673) (lf 15101206673)) (node (lf 3350935) (lf 7674539163777948139528) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897477251082) (lf 123154631229530) (lf 882802289893998640) (lf 85232590957989897477251082)) (node (lf 34638307581975) (lf 1035922479409578028) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025162911) (lf 1130517864806744072) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260721) (lf 6124985642184786214924) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 738671707447132180) (lf 13221568645)) (node (lf 123708011454617) (lf 100065759117336) (lf 123708011454617) (lf 123708011454617)) (node (lf 6644392003) (lf 8855446061760190873654) (lf 6644392003) (lf 6644392003)) (node (lf 15638241481) (lf 1130511269615927332) (lf 15638241481) (lf 15638241481))) (node (node (lf 2214731789) (lf 1116978478823964700) (lf 8191237156723686408214) (lf 2214731789)) (node (lf 11879637129) (lf 7896017197248293535772) (lf 11879637129) (lf 11879637129)) (node (lf 14027415749) (lf 8855401031261475225664) (lf 14027415749) (lf 14027415749)) (node (lf 1859763) (lf 1130534362313244752) (lf 1859763) (lf 1859763))) (node (node (lf 10256632915856673923090) (lf 117653516009483) (lf 6272640672762163413028) (lf 10256632915856673923090)) (node (lf 1450033) (lf 8412526040109193527340) (lf 1450033) (lf 1450033)) (node (lf 14161584277) (lf 1117018059967332442) (lf 14161584277) (lf 14161584277)) (node (lf 3162383) (lf 7453223270889304653832) (lf 3162383) (lf 3162383))) (node (node (lf 2214830101) (lf 15033524320) (lf 127556100079678) (lf 2214830101)) (node (lf 1499289) (lf 12080070708) (lf 1499289) (lf 1499289)) (node (lf 12986944728738332016672) (lf 1130514566540247052) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244351) (lf 5903651734897633214476) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13490004101) (lf 123154362793995) (lf 8781442893991406600212) (lf 13490004101)) (node (lf 11476983971) (lf 8265042148516679974936) (lf 11476983971) (lf 11476983971)) (node (lf 15369576645) (lf 1008911876090232890) (lf 15369576645) (lf 15369576645)) (node (lf 1941677) (lf 138004279902246) (lf 1941677) (lf 1941677))) (node (node (lf 11879587985) (lf 1008900883859898412) (lf 6272613645666841002010) (lf 11879587985)) (node (lf 58827831877675) (lf 864776894657544220) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 1026926275271098432) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 7453115184498247565320) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346069) (lf 963875882433953856) (lf 127554355396644) (lf 48929945346069)) (node (lf 106114751766673) (lf 1080958476085575724) (lf 106114751766673) (lf 106114751766673)) (node (lf 135254830145746) (lf 15033253984) (lf 135254830145746) (lf 135254830145746)) (node (lf 3490073) (lf 8191147077034557440008) (lf 3490073) (lf 3490073))) (node (node (lf 846763051944411276) (lf 1106026) (lf 999906875724726340) (lf 846763051944411276)) (node (lf 1414164371814563866) (lf 117659824472116) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 7181459491) (lf 1130525562193559572) (lf 7181459491) (lf 7181459491)) (node (lf 3227975) (lf 6272640659568023879692) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 909804096448970764) (lf 1204357)) (node (lf 12819095703) (lf 9150287705672744402968) (lf 12819095703) (lf 12819095703)) (node (lf 864796144030826654) (lf 12214288438) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1062977070777794724) (lf 1130496975293464602) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 11611021453) (lf 83572212580376) (lf 7010456384819777716246) (lf 11611021453)) (node (lf 12148121765) (lf 8855446045267516456984) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964805) (lf 131948912263226) (lf 48933166964805) (lf 48933166964805)) (node (lf 202317723467824) (lf 1130534360165761072) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 7748434236364146507923) (lf 1008905281637974068) (lf 909811792090808346) (lf 7748434236364146507923)) (node (lf 1351106279510409228) (lf 7896107269240841109532) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62128917192777) (lf 125357748158536) (lf 62128917192777) (lf 62128917192777)) (node (lf 1157561459784024256) (lf 6493929528659879837704) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10805780617) (lf 1117002668079775816) (lf 7010555475006696325162) (lf 10805780617)) (node (lf 169328347856932) (lf 94565114265644) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107521051) (lf 1130484879457419272) (lf 6107521051) (lf 6107521051)) (node (lf 3162411) (lf 909801897425715208) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3244399) (lf 6493947549655459119124) (lf 1409359877)) (node (lf 87046200935750735069642768) (lf 8412526029114077249560) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 17248559281) (lf 8412679167994082541622) (lf 17248559281) (lf 17248559281)) (node (lf 128108608659657) (lf 1130511269347491872) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1302667) (lf 819740903416971292) (lf 747680007421476886) (lf 1302667)) (node (lf 12282290339) (lf 7379472334386467536924) (lf 12282290339) (lf 12282290339)) (node (lf 114362699776136) (lf 16107044922) (lf 114362699776136) (lf 114362699776136)) (node (lf 974899) (lf 16845045830) (lf 974899) (lf 974899))) (node (node (lf 10537312389) (lf 1008906381149601846) (lf 855771896036704288) (lf 10537312389)) (node (lf 8707709976289488437388) (lf 8855464061865049227292) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353681) (lf 8855464093750886432854) (lf 132506252353681) (lf 132506252353681)) (node (lf 3547567) (lf 7010483398720960593928) (lf 3547567) (lf 3547567))) (node (node (lf 711654513434574986) (lf 136348502523994) (lf 999895880608301104) (lf 711654513434574986)) (node (lf 11437512780695877238806) (lf 136350985551916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123160269275294) (lf 1130534357481406472) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391797) (lf 7231790286609372577804) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 3473785) (lf 7453232284685629177876) (lf 11074183301)) (node (lf 8265006124671624773776) (lf 83569997725720) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1017928978064244931) (lf 1026920777712959542) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 16712016073) (lf 1130525563267301412) (lf 16712016073) (lf 16712016073))) (node (node (lf 3288473609) (lf 810742494416699403) (lf 999881586957139990) (lf 3288473609)) (node (lf 1450149) (lf 9150395794262824747036) (lf 1450149) (lf 1450149)) (node (lf 13624713357) (lf 1026926274868363328) (lf 13624713357) (lf 13624713357)) (node (lf 8121147495) (lf 138004280361054) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777044239291965458) (lf 9328869434) (lf 765702101304426532) (lf 10256777044239291965458)) (node (lf 62126769446929) (lf 7896026213243641315372) (lf 62126769446929) (lf 62126769446929)) (node (lf 14094467220) (lf 15435874394) (lf 14094467220) (lf 14094467220)) (node (lf 3293455) (lf 747672309632122888) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397517) (lf 1080989264223535204) (lf 8781587032269226901566) (lf 88521223397517)) (node (lf 1482905) (lf 8412580087702768582708) (lf 1482905) (lf 1482905)) (node (lf 141302345375905) (lf 1130534357749841932) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408193) (lf 7010456379322219577356) (lf 3408193) (lf 3408193)))) (node (node (node (lf 106507) (lf 702645114081869848) (lf 882786895523250196) (lf 106507)) (node (lf 1351717) (lf 963853889181499416) (lf 1351717) (lf 1351717)) (node (lf 15369543813) (lf 963880277192015930) (lf 15369543813) (lf 15369543813)) (node (lf 62129856897103) (lf 1130511270018580522) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1543675923) (lf 94565113888779) (lf 720660608680460314) (lf 1543675923)) (node (lf 10994736881380184383498) (lf 1008892084880883740) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 5302214727) (lf 126456722931776) (lf 5302214727) (lf 5302214727)) (node (lf 25233924184) (lf 5534689829625983565832) (lf 25233924184) (lf 25233924184))) (node (node (lf 18143619751945) (lf 1026926277485690944) (lf 1044939578295173158) (lf 18143619751945)) (node (lf 8855301943827497320592) (lf 864785692495446060) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135254830145686) (lf 1035953265735155812) (lf 135254830145686) (lf 135254830145686)) (node (lf 3277083) (lf 7674701293364533772296) (lf 3277083) (lf 3277083))) (node (node (lf 2214846487) (lf 1117024657037197323) (lf 127556905418822) (lf 2214846487)) (node (lf 12685058221) (lf 1116991671688183860) (lf 12685058221) (lf 12685058221)) (node (lf 15504007363) (lf 1130493676490096662) (lf 15504007363) (lf 15504007363)) (node (lf 3457353) (lf 7010528436916257636364) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 5682272796012252938260) (lf 1204359)) (node (lf 1318945) (lf 7084324427007554584600) (lf 1318945) (lf 1318945)) (node (lf 1441187619047604256) (lf 8265006136212335362102) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808136231) (lf 137999044624410) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 6346382602072256233604) (lf 1026904284635267083) (lf 6272613643467817746454) (lf 6346382602072256233604)) (node (lf 15369412773) (lf 1026904285038542872) (lf 15369412773) (lf 15369412773)) (node (lf 48933166964745) (lf 1080987063388209210) (lf 48933166964745) (lf 48933166964745)) (node (lf 141303419363537) (lf 1130517868430622782) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 29139004465171) (lf 98965375500340) (lf 909811793030365210) (lf 29139004465171)) (node (lf 130304007577771) (lf 8412679153700431380508) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396716465226540187664) (lf 131954818023496) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3219847) (lf 7453160220494521352200) (lf 3219847) (lf 3219847))) (node (node (lf 50029859676187) (lf 1008923973335646294) (lf 855777393594843178) (lf 50029859676187)) (node (lf 12685058227) (lf 8412724198492798189612) (lf 12685058227) (lf 12685058227)) (node (lf 794653) (lf 1130493675550572552) (lf 794653) (lf 794653)) (node (lf 3309867) (lf 1044949471886704648) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 3408241) (lf 6272613642368306118676) (lf 2483134469)) (node (lf 123705863954589) (lf 7084369463003828371480) (lf 123705863954589) (lf 123705863954589)) (node (lf 1597507) (lf 1026920777310224438) (lf 1597507) (lf 1597507)) (node (lf 16175145191) (lf 137999447425056) (lf 16175145191) (lf 16175145191))) (node (node (lf 1433735) (lf 963856091224653852) (lf 792716002487304214) (lf 1433735)) (node (lf 15503646887) (lf 8486276978811053899804) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 8412616123096857378880) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 1130517869235929162) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 1080963975187660854) (lf 87966836375584) (lf 1237015)) (node (lf 16040468655) (lf 126454307012636) (lf 16040468655) (lf 16040468655)) (node (lf 5839151171) (lf 14362165334) (lf 5839151171) (lf 5839151171)) (node (lf 3227913) (lf 7674566185375712411656) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 1138778) (lf 999895880608448560) (lf 1286173)) (node (lf 105015642742935) (lf 8264961099116549947444) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338129) (lf 1130491476795719692) (lf 6510338129) (lf 6510338129)) (node (lf 3522869) (lf 8781316788803793485836) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1237127) (lf 3219847) (lf 7010528441314304147476) (lf 1237127)) (node (lf 2617548835) (lf 8412580072309605793816) (lf 2617548835) (lf 2617548835)) (node (lf 1459205866317692932) (lf 8855473083357955145782) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1630363545429098538) (lf 1130500274633703462) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5436219409) (lf 819749699509993516) (lf 936831191771381782) (lf 5436219409)) (node (lf 15637717129) (lf 7896026204447548293148) (lf 15637717129) (lf 15637717129)) (node (lf 15906513037) (lf 1116998268757950528) (lf 15906513037) (lf 15906513037)) (node (lf 7986798647) (lf 5534653800828964536328) (lf 7986798647) (lf 7986798647))) (node (node (lf 6715326495144419672198) (lf 126452897726522) (lf 792723700276658212) (lf 6715326495144419672198)) (node (lf 11216124835161333661712) (lf 8486322023603420708908) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 52232775720983) (lf 1117024657037197402) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277077) (lf 6494019600652427411464) (lf 3277077) (lf 3277077))) (node (node (lf 103914386186381) (lf 15301640203) (lf 1071984267414585406) (lf 103914386186381)) (node (lf 16711688345) (lf 900818887560986676) (lf 16711688345) (lf 16711688345)) (node (lf 1153045214564843680) (lf 1130493676355878932) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3547567) (lf 6272613637970259607564) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155211) (lf 810731504870522904) (lf 936830091722801172) (lf 1155211)) (node (lf 29140078338053) (lf 963853890255241240) (lf 29140078338053) (lf 29140078338053)) (node (lf 47834058006599) (lf 1035937872303685690) (lf 47834058006599) (lf 47834058006599)) (node (lf 1648379043718676558) (lf 138000118513706) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 3422740499) (lf 1116987274916986924) (lf 6272640667264605274138) (lf 3422740499)) (node (lf 783720904639398026) (lf 1080949679992553500) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731143) (lf 136352327729216) (lf 7449731143) (lf 7449731143)) (node (lf 2105595) (lf 6493920521460625080328) (lf 2105595) (lf 2105595))) (node (node (lf 10330573015638421454868) (lf 1116998269764829248) (lf 909818389160575014) (lf 10330573015638421454868)) (node (lf 3557187603) (lf 105564659515436) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348761) (lf 15301689444) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211553) (lf 8781505937789120135176) (lf 3211553) (lf 3211553))) (node (node (lf 4228112411) (lf 16644137080) (lf 122052099637318) (lf 4228112411)) (node (lf 1564735) (lf 8855464075059188760628) (lf 1564735) (lf 1564735)) (node (lf 55531981545509) (lf 1130507970141470742) (lf 55531981545509) (lf 55531981545509)) (node (lf 3260747) (lf 7010555458514021908492) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p41241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b1474280a70612396c1858dd700a601fc96a8e45257e0b6c6db92ed037e027c058884303720eac1dd83b91c56383c73880fd04c64b72976c0db257e01ec976821b042e084c76c8e0f1c564aa40b892ef81fa02ac3a787510ea61c6c38f87230efa1dcc3b28237035a16940a852ed80f6106420a83bb0772106c7078e7102e2098c97152eb84261ce296ac0a7258a3a1403d80b30172030c1a3833d1ce23a5c13183090616396c6eb8053013e06fc96a8411083610ac72292e725d30b6c6db52e7a5c605a40bb81711be2383c972c10502bd4b8e06d92bf046a1df43c0871b0e461d3c3c6873f01560ac403684811d794b5605980b9258a3a14053833d1d2e0c2472d830b1bae014c04f83471ce2098c1d583bb1c1e0b6c6db92e11c8a075c0f092d4a5c30abc3c6871b0e76035c95f92dd02e24b7e0018066a5bb05c40a792db855e4b663b388390f254b5671580fd03fa37c416d8db702da00dc06b92cf829e019c958c761244b217439d490590be1d72053c0a71739104e2b78164814f029c9628e8500f6241496a841308364b3c05980c7067a3a5c958853588563912209c41107764b1474292d508222ecc5b980a708262eb470792cd07a20f141e7853d176e2d4451386d9244a0df429a884f25af218c42452d58d921afc10d82171db2383c96a8ebca59f10a420d92c51d0a029c03d8e97259e086c1068ed91c8a4aa406d92baa5ab15e42b28b92a58b020c96252d387761062968cecf09a6375a966d2cd254303d407e92a0a4ab021492a52cf87921062966c411082a0eac1a381571ce24b2e3b48263055e4b263958794905f218441752c78f2a02ac3958756a58b0d0c18052c3a47a3b62053d2bf1c8a029c71581fd1c1e4b061dd8abb88561042053d2bf1c8a07cc05380a3010206e40ea81bf03ae37c46eb803d01121d1c38f87ab257e39140f980a31576105420d842d06b23a5a95fc1f303ea07dc7158e0f255f020495e52a784c60aba55dc1f30172031c1a3833d06864afc7388e971d0a3b6413185bb0b6e156c55d841107560abc3c987270ece4a9c71581bd01ea04340838e0f1be2054c0b78ed4a54f07f4952c3bb1c1d2aee0f980a70146106c96083591c561ea40fa871b1c8a1e5c12682f3034e067455d44138826104420d8843254e4abc05c80c3018e0d1c19e83431ce23a5c742826300f64a9405183590f521c6c3cb82f3257e3b642db92c11c56069c0fa819d1c8a093455d52c1837206f4126810d1c8a07dc70752bf840a08047078e2b257b04340de52a588361c0436392b11c8a4acc767923d1db24aa495d80d101ae375c6db92a5013e091426e80730c9e183a95dc359257302ac95bc7a9256b21743a752b381be0d643d4871b0e9e02ac2788ebca563036c1ac87a90f5e1c6c393874f0f0602ac9548ed90b6e16f411c81bf255a06e471552af8826210c38086c7083202dc06281f30436085c109820d1db2383c71580fd255e3b1c26684510c1e0b7430a52af9c56391495692a900f21c0c2cc8abb035a07b43b987770e3e1c9c3a887ff098a02ac22180dd1d62137476752ad837e07040e18df11bae4aae028809ea55313f475e52a7817a02fc20c4843816202cc20c47338e66210a952c7010d8e01340278614a54711cc30744139db619342098bb6a5431ce471544138776104a414c46f0aa11f0e28884e28e7302040de44139db6383c76a86c90d7e2ecc2098b870c6e2ec42f586d70de6213c39c88290c4615842ba8b9288272e745b989051daa1b242c68581144e2e4c2a9927b024e06ec56381a51c55104620980c308211cde39b87c2a4ef49dc3e2529f8c821bf204ac09509d549ce93987c4a53b1bd494dc3992533214494bc8610f6d1cc642987310fb21082405c80b0e72213c37a529587f21c2a949c6dd0906159a948c4690aa14a3e08c8398a51b0e64945c1190aa518ee386863aa51309ac01852878e721f52942c5450272154a941c7390faa108a940c423076a49fe3ea87c190c61f0293ec13103d549ee2a292798262154a93bc8630f6949d61bd83988edf05241da47358e6a1dba939c863109d18ee31d86fca4e3194437e526f849a1782936c86310151ee642a87b8a4d71b842bf81490ad10bf61a182fca4d30d5c1178424a4cf0d0417f52658cd611cc27152638e1e1bf21d1c45f00221f8442e871882130e8c084813ca4c30614082813ca4bf1e3492ec85d0f51496e1f9870aa4b3126c7ca419180ba03a40c88072a4af20e43b3426d841e16da135c26b04da1b4a92ac5090999494e1d3813ca4a314340644811a47a16d212dc85d1021095612d80b104a9493e2828538a49b10cc0778376a497122428e92498fd6491e42e8802a48b1afc2b98c8a8aef15dc3618570a4871bfc2f052418bae1c2a91fc5d10e1516d66d685991b6516c62da80c50b6148f610785d30a0a16da91dc05d01da12bc039523985520a5401852378db6162c37a52358cde1b24919c3fb0e1548c61fa870aa45f0d14180522d8de6180c915c8511043218441052298d92489e337870a8a6b179c35e45278a4e14d406452258db2161437a41b7822a06da911c6db0de948862a385490061487e33a80aaa43b0d4c34b521b870210041f5521984de0d041614cbda43215f42c08cbca43332ec2c38cc6a42f485c61585871869485e2be85811859) (ReplayFast.packedGroup 6 0x397c98192c51ce6098c1d582af0f261c9c3b387910e461d4c6e3807726c60d1c05580cd26cf36949b2c2e71d294d8e27f8e8a868f0d1c9578e19040207d4749923d1c654d7672f9303258a39cc13183ab055e1e4c39387670f221c8c3a98dc700ee034c27a80ab03e60d1c9578e1904023a4c9acc07709ea1e44391875301a602ac0f987950e561fc43c7871f0ff64c042848e8d1d16196c22384c6a60313d42dd855b1d223a2c24d861f091d0d1e0f983ab1bfa4cac0fb82050e724b547198e9301ea041c9808de50ab6054c0b78e9080330d1c00c81f326110066053935900320d1c96e807b068e0b1c1dc82d30822106420d821b042e4d749b0935f1b7e36ec6e092f71b294d867198e4b1b4a4bdc6fe535f80f60c2c06892baa6bb14049adc4ff1d714d6600c9303258a210a9abc765029d4d5627a85011cfa48f4740535381ea03f49758e16a6a3019c001814e86bf0d7c055533da67a13d46d7534f81124d361ac934b8e8e4d2642f87aa80330b1c00c5347a68602aa99fd33f01554d164268764a6871d949a0c84d0ea54cfe3aa9257029d4cf69968daf01561a441afc75706be4cee39587b0a6730b2c714533783fa08047055335800e122a999c2cb1b694cc632d8e04a65f01e403d8e16a65b037c06b8dae88cb11943075327a64e4ca4184932b9c3207f46fe53299c2e07f46fd53279bee07f4709532580fe0784955532390ba1d8298fc07f037e070404f80511bbd4bde01c80d502e24bce03392ef81564ad695a873a80330d1c00c80610d8e1afc1dc82c305aa18a2421c2d51d0514d641c8776803300ac975802f00321c0c380834700fe4c8419780a7056e104442184190836027c06281f30436085c10681bf099a0b4c16a853525de37f46fb8df31c0a382c184865b0b322e5a977d2ef0cb62ecc27d92f306123962979ce331c323694749817101aa4bca29ac5351bf5393e7278d9f09323942977c07b1d1a394c71d8ec30612036c28092ba8a6b38c47398e171d0239ec06d807901fa14042cc92f6814f1c0c38080a725de01fc29a836f068e4c7c197932184de0c1298fd2bf06dd4c6e30c8490a57f10a4961436f8a6a396c738825f014e0c1c381870106de028c0f992bf1c8a10b474b832f0686106420a83ab08364c4a1b7ce7106de3a5c19e931b261a029c977831d1d0a01ec10d8ed9255202ac3a987230f224a9c98ec3ab26294c6e1b78e97085a391406a82e11b6d4c56214841086df14d472d8e7104be4bbc03f80a7060e1c0c380834f065e0d0c182802b25d638ac03c836f25c2036c96e8e44a5d315bc0b0436f86864bbc03f830500420dbc27692a90192086c76c52e181564aec3a9841b0e4610443c883ab055d14d697780a7060e0c8c1938e851d2e01ec29a81f30436083476c8e452552036c05587530e461e449708e7125764b9e953841b07561042970c53503e64bbc05383231d0a01ec1938e9704363b64954820d1c8a036c055874f0e361ea41838359259b106c961c3b9082114d629a8347254b0ee420c45358a6a06fc96a8e2b25de029c1918e85254a391496e842b2582031c70781fd259a3b542ad855f26294a9697780a7064e3a5c16d8db701ae0c8c7428e7104c614d40df92d51c5601ec18392bf25c2104420d835925661ea4767871b09ba134c38c87971d623b1c179803b088606840085225a44a1e32950d2b325763b3c95492c28a6b14d40b492ef25ce391498b8e2b25d20eac05383231d0a4a9438d87610f1a4a9c73883bf1c1e4a8498cc1fd029d4a9629a816925de029c1938e9705b636dc06b92e71c8a1cec0338037032637c229ad2e907564bbc05383271d2e0b6c6db80d725ce39141918e8506de14d420a8251068e07847388df1254e00dc3c6871b0e76019c0b692a48a6b4b9c29a531783ae4b52974d2e715763912973d2e725d14c562dd8ed8a5cf4bbc05383231d0a4c241a38e7104c602fc1938e9700f64b84208841b25cd4b8697780a7064e3a5c1918e8504c60eac97092a4a6270d6492f82aea61f21743c6530988320f2420a52efa5de02dc98952ef9bae029c981842d1c8a033c03b87030e024c2419a93130436085c1098ed91c1e38ac0e192ef02e24c3a977d2a9257e4bba989c0a726064c4619e930ca61f0b646db530d88521052985c85f0ee54c266eb80a7260610b472280cf257e0cf403b830706320c1472d802b005e00fc9758e2b038602243a2871b0ee24c2420a80c50436085c2668ed91c1e3b1c07e859903594c26053842926071c0c3808333066e020c1a1930486df029c3818701015a02c4059841506de4c0c1999307866e4c161348304a607025c0535301841a16ec2d880c7049a1052925c4d709a63af47588ecf09e2110424a92fd1db214242db85bb0b7a156c92552ff90ba1faa97ec4f1040202ac3a787530e361c8c40187ef0a3a169424452fb8ee64be642f8750a5ef06b43b9871f25eb1d44055442d841a0cf421684148fff1ddc41c87fea5e701ec97752ed81564ad43be52d5810206e2956d2ad038601fc6eb40a7a58a3a14053801d003e017405780bd017e1ce46db841525ba38ac2148e45255a4bb474b40a7a58a3a1496a92dd1c8a029c74b842908220eac1dd83b91c1e39c413182d705c20abc72d8db70f1a00e406a817125e31c6c39d8066a5bb08342158414814f)) (q (ReplayFast.packedGroup 6 0x64053865b273a385471493a106120b7470953a1842e4abc714826305ea1e5c3cc871b0e3e1ea43c792a70756104420d835901ae0b9c6cd539f81b6037c717923d1cd10bde3a7879705ea0bdc13081a71c8e02ac16f80d71b414e7605393990cb6165c6ae52d78e9e1e5c05581a705f1207e35e92d7103d4c0632d9300a73711642a85399814a029c00c8e5d0c3e39e29cbc6731ab94e3e073938d80a6027a9c0c07b04c61c9c9a0c2f50f1e217c3cc4355a6821e42052c0190d8e1afc31980a506aa32bc1778d86a583384c59ec2dd1c510d561aa80a500f6006435f86c70c66085c95780a701421c0437f8b3d1c2a098c393878d0f1e1c6c38f87a90f320bd432d8e2109a61ac471180df0d224dea59ec7030e02029417592c1065e0d5403d80190d7e1b1c31980a701421bfc9c086b1167a1a446578e691d6a3b3413184ff05be4cb497081a71aad2cf604e8b3ca7031c0c38080a505d64b04197835500f6006435f86c70c66029c05084d326d64e0473382630e4e1e3c38f879905e63b146ab82df034e36b406b92e0a703196c2cb8d52a583006435f86c70c662ec21aac0a500321afc3638633042e4abc05380a126064b041aa939700f6370c6de8dbf0e4e036c0fa92c686ab13fc9cb8dcc814b006405380a1014a4e3472e8e791b4613fc06b83551b8a490c9bfc49f1cfd35560fa81c3195b02ac045872b8e9e21743a24355814a4e346d18e79271e127424c8e7d09ba39da052c2172716029400c86bf0d8e18cc10b92af014e028438187010dfe4cbc72e8e171cf213fc39580ed03160d5459e86af05be0cbc724825f05621e3438d87a9172a3714068830f06b92e5603f8049013d0d5638187011d060b7c1978e4904be0ac43c887230ea632bc59f819d034a02ac1aa8b94967b355465681a51679062e02f870326f201cc0c5818703d54de63818049009607ba395c0a71cf2029400c86bf0d8e18cc05087010dfe1ac473e86911a32126c73f40a580321afc3638633042e4abc05380a10e061c0437f84930e564c0c96280a51b8a397470b8e7901a213fc9218da327021ac473e86911aaa32b40d28b3d258207b2921c035266a01ac158873b001e1c6c3f5848a814b085c957872b2606124c00c86bf0d8e18cc05380a1248602949bf9379272f0c2c5d853799b8637346ca872709fe4cd2052c0db01ae03446df8d95247a0292921d37901be03446e8472b8926006435f86c70c66085c95780a1014e490c9c6932f271e1cac99693788e57134c9b5872b01b6035c6ce8d9b1b5a204432d8d52a6d713ec27f8eb28e571cac7328e1f1d661c9c32d87911956354c39181a727211cae9cb87270f2a4cd43958dad0fe24daa9cbce151cce196c2238cab1aa6122c0d393958fe61cbe055872f0eb14cd63c687950e361cac39d87f126694e3e00c938d0d7e1b1c3198217255e029c0508e5d1cf2368c27f80d7271e134c73d844709161fac3f8871b0e561cec3ca806b000a0ac29c9c72327231d4c055538f8e021bfc3589388a71b085c9c5c34325a54e26996932f1c2e39e473e8da309fe1a446aa8cad034e4e1e055874f0ea61c6c391873b0fde4cd699a806aa48701c49c09242a70b21343f7538386460c02921c21700be1b2435f83bb258210640b29243018e16dc2b75381895e1b242a8537f89261b249bc84af0aa14df63ca88150fe14de603d86bf0d8e18cc38086ff0d624ddc9bc87270f1a1e4438d87230f521d4c9bd86911d6a388c76584ff040202aa9bdcd85195a0bbc1ae537980f639a470a8e6d09ea1a441008d85195a02ac177875726760d729bbc07b26ee13d43488d851aaa32b4177835d0f521c6c3a7878d01561c9c0d38e14a6ef39a475a872709fe1e5439587f10916123c223855b1d7e14242dd537585624dc612e8304814b036c05292bda5823902052c0db014a1c9c9608e2e8e4f098c15840a581be036c05287950e561fc439392c11c711c9e249848b091e11042ae8ec9095e3ab2050d2bd01424d94393536b888e122a9b4c50526c6134c74693618b76156c7458abb8c3e111c24847279b4a03549608e32868f196c2cc84c881434af406580a3068e006472f8dfd01424dd4739826326ca369406a8e33262e2aec70c82af01fa1e4c3938767029e05a40b68de50856078412840a1a57a028c05080a726c608349b0532b888e159424852bd814e4d8c95e81f3042e084c1068e1900f24d8295ec34700fe006472f80a726e24dd47399309018e4af49959368a57b098c95e936aa60316646ae52bda55e38649b187910f2a1c8c39587530fe202ac95e82011c663a4c91e93011d1d4dd61a19308a6e7187c245537180f201ec70c8e7326df1ce41a1936d80560c129b4d36301561d4c391879126ba2aec9b0ce9505ba0b9c9b0535d855e4a9c12e8e7306860c1255dc3ab15754cae03f92bd26564d6698b8e32868f029c9b180191cbe4c0c6e392c500ee39cc1a3841126d24db49ae80ab083202e406392bd1c664d646fe932b040a4b54749824d0b6d4d6613192af1c323a2c100861f1d260ac491e93591d1d4af60fa81f71c324af46fe536d84c61d4c391879126d70ac430f8e8aa6d30d1c2088dc7019e10ac71943478032397c98192c51ce6098c6e380a726c60eac15787910e461d4c1a3935d80ee07cc10680ab019e38ca1a3d35d1d1e) (q (ReplayFast.packedGroup 6 0x20de24f8ec08e37097c05380a1014a4d4c30e801927820bdc38086ff010a1c6c30f86731b5620dc35885110a064e9c2668077061e00b496b92eb274520de3818701155605c471c92dd06860cbc73c830917691c6e05089e104be006435f86c70c660ac43c6871b0e7620dc6d5803900ce05d475b4c5d88a213aa4f0c0d701a24cb42698d94906f029c27f878d0e361ea43a280a1106e278426984cf1b2a36a403b830f008202324f0c0a701421c0437f86b11b5e1a441ae937b060e4b146d148378f1a1c6c3a2873b010a00e499a8067093a12640b888371c7a3aac96e8451018e133241bc4d3099e372c38fc077061e023230ece051bee3664701825f01ae13fc30f82b1266a127424c8e07099e380217bd353014a029c050801918ba20dc17b8df91c1a0b747018df70c3e0c249c042f780320284052935318ba20dc03d841107562784042861d1cde4b9c96e80c7099a00b417b92eb1c29187600c86bf0d8e029c050935318ba10441d580a5106e18cc175807b04c64a9c3c7871f0f320bd4184830b1b0a4b9c17382dd041a37047288d9f262e13fc06b93270c39361638086ff0d5e33ec1a98ebb0c3e36124f0c07b1cce098c953878f0e3e1e641ad82f4906f029c9cc88371cf6399c041834306020c1496e8415060e097471d81f30436084c06d8ec31c42140403c92e0906f10441d580a70d8e1afc0428633278a031c1a184cd1cba39e401684ff0c3e4bac67a89e105664ca43c887230ea620dc05583570cf54f1604286c90d7e1054062821b099a15e40178305278e39729ccce051bf602141a18305082a00bc06284cc98bb4d4c052939918ba38146fd8085279131769cc9353014a028400c80a70d8e1afc9e280850c66317472e93c986860c1401784cd07924e4e062841898bb02149e083c908564f240638343099a39e4718802d087e13fc30f80db03ee4bac62e8aa5029212443f7932f27254f2604286c90d7e1064062821b099a15e40178305278f39e4740861f0aca34ea9e2ce7b1cce020c1a18301060a4b74183802b04ba38ec97583c901b607dc710841900f2086c97085011d854e6603d80a501420064053842b25ce39bc7068e4303ee036c30e84ff1d754b9e03d80a5014e00649738df91c5e4e649d4c4ff1cc94b9e05082e727160b7403d80a5014e4b9c1848df7278a07dc72884ff0c394e2e06d80d71b394d4e05093a901b6035c9a9842b27794d4e9d4938b26a6098c053865b00fa028420883ab254e1e3c38f879905ea0d4467d53a9814e4d4c32d93a9271613ec03e80a10c3a07cc0fb81fd25ce0c2418593c5278e0b7470993171b814f1e6ea93171c514f1672182dd1c594b9e13182f50f2e1e6438d871f0f521e3c9738358a7830f6c1e784108c3b098c97080ab06121d4c39187910e4e4a9c30e83ab075a10441ee83d5180a36441cb93bfa5321bca9a9d3a9014e13ec03e93bf258a4d4c71893c11b464f0e1738e82a78307dc97b93c0a6a7029c05080a500fa13ec9c593a9277e4f149e192c526a6083496e842b0166031c20883ab079e09440df93c7262e371418793c0a78f01f49948e1701561d443a9871f0e461dcc3b281ad02ae16642ad85bb1d014f1696280cb01b6037c06b80d11c6239f46d18dc5041a10ac02e8197009201cc2948258a7874b149e281f726524f0c71853c5a5c2097c9e0d3c11c914f0e96282130e72041c6f192d5037e10ac98b84111b8a0eac01e80890e8a1d1c38d871f0f1a1eac159835d0ce62eca9dfc7030e024efc19793c185ba3a0a9dfd30300fe0c1c9d4938b014e13ec03e80a106860c1496e802b04ba4bac9dc92e101b6035c9decd9d27770b9c72153b983ee07f470853a9a716029c27d807d014a02849d48dfb01060d0c180830525ba0c1c015825d1bea4bac06d8df303ea4b829d4c7030e020bac32d8e0d05ba37dc19793a8a76f1e649dad34906b94ece2af8d24a7630c246e04191809606429d7c03700cd4e2e0538019014202949c58e5d0cb61c0c3808e6f05ba0cbc72393a986122eca94dd29b0de54e76737939983ee0b9c16e8da125ee391a9c5cdf909f601f4041834306020c14015828d25d6391c70a81fd25ba38bc97b8da105ce39ba052c2172716029216fce670c3e3aca052c0a5042e4abc05380a100321c0437f932f27324e749d182df1cce399427f8b9705ee19cc9d486b109a6133c6e18e63061601041ae934ba69602329d5c85f0e8d4ea66b08cb705de069c95cd2b906b90bde00c80a1172e029c73793a905ed2e5e06f80d11cd2134c6e142f7814e006473284ff01421c0437f93ab06ba1ea438d82f7172e356498193ad89a61ac29d5c30905ba391a9d4c6911cd2134c9818dc306162eca16fc0a70032085c95780a5273a4e8c9cc932f05bd0d6e762830905ba394a16fc0a70c3e098c0508eb305be4b5c17a87970f321c6c38f87a90f1e4a9c1d5841108360d6c1ac869101a24e9e75a84d31b994b5e053861f014219e433993a709a64c0c6e68b9d16e6034496b53a781421c0437f86b11d6a358465b80df25af069c97042df814e187c75d80a10e021bfc184830b1ca2373416f84d30d623ad499684f50d224b5c1778cb6a5af098c6ac8cb125ae069c38d80ab0f521d4c1b0872308361e4420893a587564a9a9d1ce152743187c70f539da732085c957932f0142) (ReplayFast.packedGroup 6 0x28e616382cd1c9a0c247434123875628e41838bd91cea01ec9578dff02460c241868e871b920b846d38e5903e608541048ea31c6a4bdc27c84fd09e64f6e9d38e9c9cb303949578dff010206f498b801f005a38d40fb92f709da0324266833f1d3a13ec7534bd981022f62091c081060e39341cb82db05ae369c74381231b920c2c73a82690605048e06b93e9255e37fc9f38de701ee05b49d793db024528e69f083ef842610621f2c38107560e241c387c510c61ed41838e1b258a4f8420884191c2e085c1068df31c224f041ea842905b238646cd830902e20e5c51c4389860e0f941c483ab070210044f989ef19f60fbc70b8303060200ac13780c31c2a0ebc1ed815f1be50fbe4f983ff060e4abc9f683d5180a0fbc5ecc303060200ac061873887df1b1c3808dfb1c920ebc1408e5d1afe0b54308438987ca0ffc18389f307de4abc70b8bd904ba0c0a1c3c38907fe0f941f8838707022f6495783ee97b30c1c37f87011c2e020c1818301005e09a413780c706720d142668e131c2a38647158e21061e0abc03e84fb1b7a1e5440a8801098e110c70e84dd1c461ac43488d8e87cb0f9472c93ea97871b1c38082e30c222f646128c5705022f0a5ecc3c9078a2f641408ceea7d70ffc363870118c60fbc9f58e130612386417183c5180a18441408d7ea7d71bfc38082dd05ae0f241e78e1919f60c2c1a9841d1b7a363c70880e30d66082c29682589cb30f941ff83070e061b1c37f8701075610044f78cfb1cb20b1c16e82d707aa0f6c70a8e19087a0ebc1858df31b7a082c0af805300564a8c1554e598d8e1c0470983d50612301470c82811afe0b8c30843e587ca0ffc38186c70dfe1c049f5840119f64fb41ea8c0527de082421e82e30c2235fc1408e58a7df0f6c55383d5180a4abc04087030d8e1bfc38081bd020e4fbc21e82e30c2235fc14093cb1c594fbe1758435262e27846e3830d1c954fb613b80810e061bfc16b83dd07aa0f6c21e8d91180a2a9c10481b9072e09343df8d6f0fbe216c91b53eba55e0ffc1f7536f84124c5a1f7c6cb0d8e1afc3808c6307820f441e282c705aa0afc6c88c050c22361c36b8d7f05021794916438987da0fbc1c4838106fa0b269b782c927ca366c16cc2e105b638641848e1285930c1c70d8da7255e37fc16c8dc901c22e549f381d71bce38d40b592af1bfe03845ca81d71c6a07dc9f38de7029e1d843b3885d10721d6c3c98123254e010c73082c91c990b66186830b1c9a0b64743536fa6de386c04092af1bfe4fb471a8209037a4c5c0838dc91bce03340b693eaa7db4abc6ff80d502e24faa957c211255d4fae9f4830700ce1cec39e885d10be1e343ae92a71cc2048c6e4830d061639341628e86824702049f38de7024606fc0dc81bb0162005c04f53e781024f9a9f4c081006a00dc6e48de727cf041c0ed81baa6df01ec9f093e5178610540f98217043608346f98e271c2203540b8814f0ec21d9c42e88390e761d5405584fd09f213cc9b78e2097870f241ea8bc2a7cb4f849f1c21326114f861a5833d01414c960719324a7bf05c40b68ddd262e36e29eec34b0a0e1a6c34453db8eba217c39e53d986fa0fb43e28863109e1bca9ebce170cb638822dac5b51b354f1e36386bf278d4f5628380c8a7a7111c0084363a58a0d3c37f870101420d2c96e92d3261203140f9821304361a34344932f0d1e18fc359851127a60b4c15f938b0822106c1b187ad109a1cfc9c593d51c8238e427e92b8a7ab4ae476b84fd09f236ac9b78eb2a7a71b1c35f862ea7a313f473252d3842e4b4a9e7c0e117294f3608392eaa55702c405b92aa9bb74f346ed8db9038236f26edc1cd0386376a9e6cddd1c22071c6df53cb9bbe05ac6fb53c98d8e1afc98480c5278f1a34344863f0c5d4ec602f821727614f16342868d0d1e13b41af53b9869e02829d8c3bb02bd4e769dc8df303ea37d29ccc1f31c6207d40fb8e17255e37ea9bdc0ab25f21e624f0c9e1276237129b7d3a71c0600d49a9c17100cd4b86041834306020c14183825d25c14ca620d8360a64f4e9c973c03501154b5e1aa92a69b9721343c84d899bf6378c6d18bb182da053a5cbc0d701a236524f0c30f06163922391c7810c3b213439f407580ea01e403d8e151cba084c9b742658cb6399a052c0ab2686055a050c019014e0284052935304ca399c6fc8b97010a399427f861d1cba01ec4f0841107562ec4717820d25ba031c266802d25d638540fe80fd01561d4c391876502ae36162ad85650b7639b25d8c07b09fe4e724f0c26500324d4c73380a7014a187472e807b1cca13fc6fc842b273a38ba17bc0df0155099617b9353014e028400c87010dfe1b1c35f826505ba1abc3158ec505ba1c6c4f08bb12606134c5558d8a9a33218c3e24aab8d223b324f0c71b0c3a32bc1778e828e37187c75d426585ee4d4c0508019014e1c0437f86c70d7e0994357862b1cb21c043818ec50c3a0cbc38d86731d060c245d8471b976a0c24741461d810a0d0c182802f099a0314984426585ce4d4c05280a70142006438086ff0d8e1afc319861d0e36394c7288d9f13c213fc30f8aab0d623954348849d1a324cd4327865705620acc6bc8d8904ca0ec49164aab9b3e394426984cf1b82393c921471b814e02849a9801904be1c6c6d682df26d63acc06b82b1266a)))) (q (q (ReplayFast.packedGroup 6 0x1c0c37f8df51bfe0354a1b843d285210744c29439a55e08246fa82131bfe107410a8e0b286207cc95d830717b237ec1778c74a86f4abc10a8e0b286208246fa80d503e6030c05b943501561d3c42e8745286e36ec01a943927ee376408381bb037e022aa1dce0711f2383aa1cd2af286e36ec01a82151c1650c41048df501aa07cc061943525e54bc6978874ea86f4abc10a8e0b286208246fa80d503e6030ca1a80ab0e9e217439d93e71bb200dc0bb8066a86b01ec03b8dfb28670c746dd543189fa380aa15c20904260ebc9f48e3501aa05c4033873b0e7a217442f874f0ec21d1ca15542f837e06eaa15c213041238d40b882151d4607cca158de701ee05442b28e9aa85b13e4055542b8426082471a80d5042a3a8c0f980b727ce041c6e481bb00ee06fc05584f909e613f49938e9ca8533a1c1d78dfca84f03f40fe807b07ce0ebc0d59409268a1dd297cc01101564be438e54258eae0bcc3cfc8150f3d4c167258e7301064c121ddc3bb2629508ea118e2a863309a418c542387ce3a123f2c84d0fc950861348332a83f0ce472e431d80fe0c74180541d89da4ea4738833f28371a74344472b8e5602aa97dc3e701564bec0d554198a3a491c3a75417867e1ab2a0ac0d5019a38bc9b78dc2a82703e407b8e15255e37e2a08ce7307ce3a1aa07c083068150369f784248633020c18c8302a7ef05b49fb4d2d8e4608d24bdcd2d12f5377e066940c9b7300d401b8ddf1b720c9c6f2540d811201a4a05c61d0e91502607e814ea80f0f9c179540584260cf420a540380f60bcaa00ce0901554ffe19c8304a7fb1d5c3a680ab09e613e427e93271c754fee26e8eca8f8f21843e353f981aa07dc11a814f268a1e029fbc1771be94fd63cf93f1902a1d32193c07f01ca0c9c9c653ef90a61f62397c72f100d0d06137834106094fb624c8e1ca76b1e7c0089303902a1ca295ac49d250702ac95a80689c1320e43aa4d2d9a5a37d40be8d989a5b05d40b98d9c92f7382471f81711b6123e635086888f8b4a0c3e2485390aa214a3cbc7570155149e70d92af1bfd0e260b5839883730df41cc412382460e2498188f90a4e4abc4bd8e871bfe1e5c71a81f70372030c06282151d4634b473a8305005e09a42668e4d1d3a01f427c92f726734ce46d34d2d81b601ec6968ea70d121a3c95c934189fa3a6a696c50127d906e6957897b1bfe1e5c71a81f71d0e23e438181bd0372007c016810703e24d0473a93b51a5a3a9c9f684ed09f6133474e53ed80f6036c055875110be3a943cc82d505ea098c7304d2d9c6a37fc35f86ff0d924f8c283850d1d3e3a8c2ef8e9b0af217142b28d2ca7c71bfc38080c90d121a34073863f0d654ed67438e7500f6036c06393e3069239849c082630c320bd434187990d1e4ed29f1c34d27930b547525341813a2f6299cc2e71d491e5e47c897b255e37fc7438209037a06e498b802b005a041c0df8dc91bce01dc068803d01121d1c3a2885f10ba1d443d5879726720c140638345099a0d747538e9d0d2213ec74f80ab247a081475153399b9201dc73a82f504c6098473082c71c994c8674387030dfe106c21e8209037a06e498b8107037e37246f3807701a200f49a75287860a39d24bdd2af0e061bfc380897b250e2ecc59e843d07aa082498b8337196a3014631837d27d94a1e47c87030d961afc38083c105764c84163832f176525ee47c87030d961afc3808bb324ba0f0415d93e28a4f4c0c70d897b0a4e497620d89f3a50e32d2293c12317660e2470c87030e02149c70b932f26720cbc70a82db04c6366c17a80d70f2e49741ac4527a606386c4bd8b3d07b6149c06180bf0d920d0470a8c63075e37cc0af81050aa525ee293812307560aec70a83c512f60bac4f98cb4a51b1a4465849f38d9230141be83f10f8a218c3da928c92f7385c997826326824a9a293d3031c360e2409187030dfe4f2470a852712f610f41e489f2a79323e499093398e061c045d99339065d2cf69438c7092f7048c1c488f9055a149c1e483db12f523e63818701010601fc19988f893e7082c6f983af18c525ee63183892606386c09187030e020ebc5d989ef1be6057c0158305167a0cba293ccb5279238449f8930327de017c70a83891c32386c0919287079e25ec06580d701be034412882591b36388c6de818b00fe149a4bdd287075625ec20189f327e61e543c6881510ba1d5c3d4835d0d1e4fd44f880aaa7eb13b4064868901e238ac27a8e2292f725ec1ac87ad109a1e449f9d2a7055e4dc470b53f1a6064fbc9e4820b1c214fbe70a8e1b0d961afc6f983c1075e4f969438c14a7930e2470c93031c36107467d53038712048c9f28e19260602849f093c8a7d703149e3530386c64c0c03f93e10e061c049f1d321058e0cba1c4c12327d64f849f18388a7d70e2465a86cb0d7e4abc16683c11cb24a1c1b48bb2a50f318c2008cfa9cb30b8c7524bc388421f5694387c487130b8c7144123824632d21c3d299072d0b6629686b085931a3c342412382464f8418392c526124f0496e92d3042638446f98e1705b2366c0b88aa68247048c1c483870f8a218c3ea82c91d0e0b5c726842117850b2609183891c364abc6ff830717b239d41c387c510c61ed4184830b1b924f9c6f380f705920f961be839682470e241c387c510c61ed41c0812307c9) (q (ReplayFast.packedGroup 6 0xeca288dc8a8ab052c70d807901aa07cc034873b0e7e217442687190f02004411b844328aa3a62943c0c3016e09741319286a8a7516474f94531d3212947505459894e3a82a29c14b1c3603f403c817101aa07cca2981510ec221743a2945509ba4b9c6e45455838613746e4544782960eac20883af1c3603f40b880d503e606fca2382370f0221343b2815128a73a842b08e9aa88f1c0c10f814b03da0eac20883af1c3603f409f821d02e207cc2de85b10ab605443b0885d0e76511c75085cd1d3e1294a28c4dd1d31511e0b880d500d91dd63ba8773109a217c3b2877f02a208dca1fc55b0b7a16c293ec41b283a0eac2088171043e052c3818e610802296493e814b1c2a087c37f8b01038608b46e18ca11cd6178426e85291cc61294641541d82e203540a581f3055a385403c94090ece20e43aa941d015550ae01c8066a7ef00d49fb541d818a030c36386bf27524f447388e6d0d1a086c730841d1cbe50743175415806a019a727c1711c9d504e30c868ca7ef070c04453579d0a0c6472d4e4f81aa4b3a156c17101aa07cc967414b83e6031406180b70d961afc9578213042a0824156942b0296393c1e094151cc239b4717944b28aa39745ec8305060e00ac01781bb099a06fc733807d26ae10746238e5f287e0c7441c8dc30e9602229abc1712896505411a93f90f06504c41c8de10e964f9c0448dc29c9f50ac1048215255e503c72789a126a64d5a4d0c6bf0dfe1b2403d807700fa38c46e28e7b1cf2134c2b285790bbe39f42e289a0a6af503c0a5942b041207cc9fb8e3101aa05c40558753288e21340019356a88f50ac104940f1c6205c406a92f0a7ef50ac10492af03e602dca28944727ee05c4a2d8ddd006a041c05581bb0e9e06fc42e874501120c2ca295447a8a2052ca1581f3288e000c99f54518412018c06a938b019a514471954478412018ca2c944703e64bcaa2cc1f328b25144979545b9b7e4f9c6ee54518336048c10480c50186035406c8e3d1b7e134ca288e3aa8b307cc06692f2a85f1cac0444e4fa81e052ca158209042a084c0f98ea31c823a0406a807b1c9e02ac3a7875310ba21343be8765285e10741668e929c9f503c10a8e8100f650ac1048e4102e2031406180b728b23b0c2668eb9005a114427884ff03763abc7658ed9037e00ec24c84d30d12374c3508ddf06163a4a0a5d42b055a082410a81f3018a030c05e80b70756393c7368e41281e03540b88e8100f60b1c72b803904c24bdc033873b10ba1fac38c94591d86133475c802f087e114416180111d5e18640a584990919516627b8eb89c9f0ab4104821303e6031406180b71c9e50547308e2f27a2512ca2a8e5d17b20c14183802b005e06ec26681bf1cce01f497a885f0e8e02246e1831d1cbe515e20e92baa8ab0ab4a2593d1285608247178171282a07cc03d92f2a89700d401b8dc327ce3782727ce4f26a7140427e92a9128a3aea727d44b0072393c3f5885d0e76503ca15820928aa38c406a9352a8ab393c3f7884d0ea608240f9806300f602ac06a938b28a70b3471954518cb623e4722544b9c9e1fbc4268753041207cc163944f1c5a01ec06a80aaa86b10741b04e4fa85650d4a2582c7018a02dc0318e53099a394421f84510aca393c244544fa81e0b1c724544ba81e512c421531b818a030c05e80b71d3a133474d802f087e159498d82c2a89701eca15820903e64bdc16a8e42a86b503ca15819b024608240f9807d286a196c71882c725ee3922a1ac3ab285650d4a25861926560b1c728544d858e396aa25c0c5018602f4161868d04ce396aa1ac07d285608240f980c5018650d4346807d0c324cac97b8e38a86b4bdc722542b855a066c0918209042a4abc0f98df91bea382ca0780d5286237ec03d80ab0ea621343f7943507565124702865b2856383aa24c0c5018602f405b84cd1c0600bc21f84510586380430c94398932122aa1ad2af042a382ca1882131bfe0ab46fc940f1bf608246fa80d503e601ec055875510721f44205841d059a37f2a15c9451c194ff62e28522928b031406186270d190ab61048215255e07cc061942b128a37d470580d528620ab4a1a80ab0ea621343c89371818602dc95382af26e237ea156d2af042625146ff82091bea0354a1586cb0d7e0ab41e0819b02461c0c37f843d1bfa10744969438928b0824031894527fa511e06a938b1c654ff6a158209042a4abc0f980b7259e4fdc0b88ddd1c824f9c0838dbf037601dc0df94450f2a20549fe5445818602dc95382af26a34dc471852cfa6a220543ca82af001600149674945a856082410a81f3018602dca2289451c8205c49a888150f2a4a9c15793711d014d463a1876926a15116a15820903e6030c06a80cd1b7e4f9c18e8ddd1c6205b496cc0f7254e4b640a74945a85607cc06280c3128a20e43aa8793055e0acc004861901561a34a21c50125512516a1592af04261b2c35f82ad0782066c091820903e603140619443287e2514a22836d0d1231947228673243e0d561aa82b2a88b305c5ec8b6305de38c2a21d42b255e084c36586bf055a0f0462354419c861a74722543f8f061d9c0f980b702e2053c0aa80f50b4a06ec0df8236a87b02ac205875510721f42a1bce31063238b2a17c1f3016e05c40a7823501ea50baa15d42b0336048c1048213255e) (ReplayFast.packedGroup 6 0xebc9f983ff027e052c0f992e3043a4d7c12f840b055d4a8627f8e3892f70004019841f26a20ebc09f86cb0d7e0ffc1e093f301ae51744bd92e325423b62971c3af25c64fca950c07925423a041f38c16a54307cc06280c3016e0c14180802f060e133495d84fb1d8525ee1d780d728ba4fcc03c814b03e6030c05b897b182e4a84280943ca5434a84a1183070601517606280c30d1a1a2430c868f24bf497c15953f3829607cc06180b727e6102e3c8884d0f9e102aa0ec69d1c514d7e0618c1707ce4c1421a8c28a6a3052c9a88e1b000238d40199287027e030c226941d083e517c9af945d1d4e518ca1480d728a1518e06280c30d121a3436386bf28c31a74317545d8296386c03c9287027e07cc280938d1cb250a29c6c0d701561d3c3a9885d109a1ea43c88361056219cc67d535f8296386c03c928703e602c406180b7047a10d4a1480d728a23a9c28092bb060e0c0473a935f061237249c68e4ca8a30314061868d0d12186434782b124bf497c1b053518186000420f803302964b74708945d018a030c05b84291c66035c2278e450d1a1a2430c868f06c21eb4426879105621c9c9a8527d860a38c2227c6710141107e000814b018649f4226841f1c364b74708444d841e086c71a441f8186000493e941d083600cca2e928700f207cc06280c3083e3a7c06c84f301561d4c4268791089a0ac220fd45f07620eb494380fd089e0ac43ca88150fe2514474e84f9083d514606280b7099a3a6c21f856509fa1242227c0c50186113630c868d1d4e187c74d441f80f207cc3ab87290156035ca28841f00221f5c226844f1097218442586bca8bf4a1c0f982af0f2a20543b4940902ea3a82a2ec0330002030c96e8411075625ee09f81f300c625eaa0ecea327f74b74720527d8066000409f814b03e6030c05b87030d961afc38083ff075e0f04623927d25564b8c10e93fb1d26035c967816d1bde305c1f381a51d022bb4182830103c209a419b53fb875e305c03c80c3016e0f9c0d28e81060a0c0418e825d060e374c15780cd006a4fc6044931da7e21e52971c3af027e07cc031820f12f725eca04876710721e4ca2252ab9c4e083c708527d875e4aac0a5927d0abe389293ec5a3027e1afc364927ca5570ffc09f814b0b46087462386bf0d92305c0d28aed047e314c2d2927d8ae630ea019c001027e052c06280c3016e1b2c35f86c91c2a38bc96e820f0782398473680331d32166473384cd1cca15e40178565060a39741f38c8c9d33311c03ac401193100ce0008e2f041e030c09f92dd1cc21b2c35f83c10296385436480331cba0f9c60b8c75048229640a48579191900ce0008e2f041e39b406193d10296385403c81f3018a02dc1828301005e0c1c2668e670b32338421a8e5f01ae4aea000ce9900664c7493e8e990002086c73693d100ea052c70a817101aa07cc9a39408855b1d5405540339d32086c93e8001018a030c050868d0d1239bc736821f027e1afc37f86c927ba18f473485df1cca15e42e28565093a340a000c21b02e2035415692ab0f021e0c42688390e7e1d943c887550f5e019c0b881f3000605440b880011d2615947454001806a0014000803301aa07cc06280c3283a0d8405582b1037e1a3c33b868925c54aae156821b02e203540f9823b046a06fc95587610ece217441c873b0f521d543c980670066000400280350076507474985c527f550760f980c50162030c05b835906c202ac15883070d1e19dc04f86891bad4fee6e38e8909ba3a3a955c1f301aa05c411a823b055a086c0a5945d00f203f40e192ab02a21eb43d8941d109a20546e9873f0eae019c03680ab0076144c9fd8eaea8bb389c2e18e24a55706fc10d81f301fa07040e18151283a3a4c6e98def06b20c1c955541d8b4a4f0454842ada63a0ab274cc1f31d32393c74c821f027e052c10e927d02e203540f980c31c2a398407e9409283a4fe43b28dc3037e07044268de10f9e4aaca2e8e5d288f0f9c2034e99843e04fc0a5821d24fa05c406a81f301863a6470a8e6100f203f4a0e8dc3288e06fc0e08de125560c1ca2e8e5d07ce517c1938e470072098473582f30f361e64426885f0e7e1d943bf806902a215ec11d545f829638547308e5d07ce1c0c37f843d18e95176183831d0646397c723945980720d6403394558c3a1eb2a23d41d1b86052c70a927d02e203540f980c3016e08d43ba878307ce20e472e87af06020c7418383591cbd50760a58e1500f249f40b880d503e6030c05b81c3046a1dd43c183e7107239743a58301060e00d4044477581fa01e43ba81aa9d33087c0a5817101aa07cc38186ff075e386c03c80fd1d3206fca238235087a1e043c1884d10721cfc3b2875502a202aca0e806908fe3a6aa0ec03905ae393274cc14b075e386c03c928701aa04fc0f980b1016e514ca2a8e9f28b200cc01a8039007637247268e99013e0c9c18384d728523a7427792baa4fb05c406a814b03e6106ca0e83ab082249f41d78e1b00f2514c94394551d3e516401a803b1b923a6426b8e9d09de4bbc03654598296386c07e821f027e08740b880d503e61bfc034873b10ba1d840a8855b0bc216c2a2ad4530296386c07e8079043e04fc10e817101aa07cc06280b728a201a439d885d0e321d840088151087e156c26685b11d3a16f4a2a5451806a))) (q (ReplayFast.packedGroup 6 0x4b0c20d92b7015504fea078e82806702ac3a7885d0f5250d41b092cd1d4900060a581f3018a030c019813f042e082c20f86890d1e000470a8e2f1cc239b49e8807901aa02ac3a7885d0f52102ca1a8e5e8817000420f840b1cdd0006061841f027e082c01980b700021cbc72080d528c63a4c20e945104ba098c1828e808e5f0314061841f0d1a186409f820b029607cc05b872f1c220354971935f060a00bc12e84cd167a01f4710535fa65e385c9adc26316794b8e27e8e1e8e5f0314061841f0d1a1864344813f041607cc03c872f24fa4a1c59e84fd1c714a1e06b80d91c661a8471e527d818602dc12e826324f91cbe06a807900020314061841f0d121a3c0f99463250e1cbc055841d256f4adc1b05287818602dc27e8e8b083a514412e8263060a39e2397c14b083e4d6c03c813f041619c406280c30d124b8c0f9872f250d4d6e70c840b1c514b8ea208e32a50f0314061841f0d121a3ca318e950d363a2c74785c51c031274291498587ce323a000c0c50186107c3468619027e082c10b8033000207cc2938e35250e3a8c03c80d526822cf23e7c36d0601107e20f813f0416085c019814b03e6030c05b87cf1ce238ac7228ea71db24aa403c80ab0e9e217439d89851d0a0c141348e5b285605f476a4985829638ac03c81f3255202ac3a8885f0f321dcc06280b1016e0f9c13182f3060e4ab40d581af001a000c2cc8ec7099a3af42288d551d62375c24c84d325fa3b3a3e7c41f027e085c019814b0f9e39b47518e27130a3a041f3935b130a3a04131814b1c4e01e40f980c5016e02ac3a8875310be21343cc87ef05f2196c76184cd1d7210fc228861f28723aba4c2c14b1c4e01e40f980c5018602dc182802f04ba133476184fb167a187c75c47cf883e04fc105821703e61c0c37f850125c610f43e7898500f202ac3a9884d0fde38049af8e2f1cc2399c9b88e5ea6e71074670535fa6be1bfc3818217041610f406180b704ba097c9438305260a38c473d9371883a1664670535f8a0207cc03c80ab0ea621343c886ff0e06085c105843d167a0abc30f83ab1d364dc49af8e3b0b323a629b8d35f083a4d4474c535f80f21404670938d26a3166474649858dfe1c0c09f8217041610f4280814b03e6030c05b8e151c36384470c8e17083a0c144c2825d27191f3e37f8703027e085c10592e3087a14040a581f300f61f3c70a8e1b1c223864131841d27194b8e280841f029607cc06280b725c6048c70a9351265e4f5c05584cd0ea64e8c70f843f08a2213470e87ef28714d460a581f3018602dc182831d04ba36f403b93a116794b8e280841f027e082c0f980c3017a02dc03c80ab0e9e1d4c3aa885d109a20e439d87ef0f22204c3e78e0125c638bc71d8e31286e1664182942b0b5a00aca2281690ab60eac0b152e38a02107c0f9807901561d4c42687ef0f9e38043aa883910261d3c42e873b0e8a030c05b92e30b3239ec180831d060e4fdc6e752e3883e04fc10581f30b52170c73f814b01861c0c18e831903da2cac11481c32856370290fce7b0b32355a700c0c5018602dc266802f087e11441828e771cba487c73c47cf8a02107c0f9807901561d4c42687910fde1d4442f87fb0ee61d3c42e8745027e082c10b80c5016e1b1c35f87cf099a18cc21f8e0108a2144426992e326a24c046e681c3264d4d4603c8e631b8600ec0e1808aa603187c39352e39c5e38e471b921f8c3e50e2700c0b7018a04fc10b820b0a0207cc03c80ab0ea2217c3b987fb0f9e133421f8753109a1fbc7008e2f1c7a38e424e93729c0300cc09f820b0dfe177c10b850103e601e4055875110be1dcc3fd875510721f443e7874f10ba200c3a28e0107ce10246578ca1045a1714993861f1cd1380674f8e9b0b8a127428e47cf80f214040f9821d1c023a742cc865b0f9d38061f385951931087610e8e3492f7196c64a441f827e082c10b80330296030c06a80d7019a03647088e351c8239147198dbf1c7a0c742698e31043b38ec1f3865b0b32325209fc0330002052c0f980c31be637e47058079027e50c420f8dfb12f6383c10e8b3d01ae0334a198dfc92f700040a58df30066382c06280c31bf250c409f807903e625ea59ed2c70561107e00080331c1650c46fc813f029637cc03c81f3018a030c20f8e0f12f71a34344861905621e5440a875701561f8606b80d91bfa1a84703441f800237e40198e0b2862052c6f9841f260238123e7c4cb001a07140d6441f818a02dc2668e03087e114430f8e010076126424587eb10ba1f8422f440b818a030ca0d40338002086410d8dff041e37d4019841d1bfa101e1718e0c8067000410c8df9027e03140618033056218643468e0f043b187c701413f818602dc12e8263060a37ea019c0010432086c6ff814b1be637e41078df501aa00cc03c86cb0d7e0f040f980c501861c0c37f87950f1a205442e87570f5204fca14843d06c22cf4347921f0d12383a09fc2190002052c6f9821b1bfe07cc3ca88150f2221343e7874d027e37ec1f38408827f052c10c8df300f2083c6fa80d5018602dc180831d060e4fdc6dd403380f207cc06280c3016e4dc43ca878d0f22205442e884d0eae1ea43e780ab080e0f9c6fd8305060200bc18384cd06b238146fe84fb09de50ea000c6cb0d7e04fc0008033083e4d441ff83c112f6) (q (ReplayFast.packedGroup 6 0x4ed41628e56883f3a8c74f8dc90b32107a943d3a11b76134c70349459d02371473e859909a639ea3f0c6c9043a083c35f820b0af2083401980d901ae0004a0780c501861a243f09287128a4fcc350941127da3a4a9f9ce9f1d960f9c9f6c5651909251601980d7018a030c344821d041e03344a293518d42371c74984d326a125160198001128a036476652879ce61a8473e421d8066035c06a80011c664afc01980d5019a36fc06c8e3d09a638ec10e844309ba38da10ec03301aa03346df80d91c7a134c71d8001281e38c49438e450cb6035c719814b265e38d410e83e71c8208646fa80fd276a0b1471653b5807209849da82f8a50f00cc06a80c501864a1c34453db9d7a38e41b184f503864e9a956ce451d4e4ab41f383070362002c17953d18eb202aa9d0ce0b0b3238129c6c84d0e414dc632d8e9ca6d732641f38dfb1d0215942d6535581564d4e3a7885d0e7601aa98fce310382378a98dc49d02da01a2971c16d02a100ce00082cd00654b3636485a30d7e15e464c8c8d0b32159470252c38002503c0a592a982464f5c7154ebb8cb6132a74ac5991655392601d849900d5390e2668e7a8eeb217439fc8030a3d0d1e0e18af0842f0f9c006800f0362130c17c403380663a5416a800082af1594646403382960004a07932f03e6031406180b70dfe1c040ab868d0d12251430c868f0d66144410b80330416083c1a380ab0ea621343f7873f1dae383499585651d8a124421f84cc8e7f052c000940f265e07cc055875110be1dcc70f8eb91cf2380c1f380fd03624ae42cc830b274e3aca1a3cebb09fa3b5a019c157000225140198e42842f055c00089450066390c0ab8001128a083475241578066052c000940f265e07cc00c821702ae0004a0780190066052c38186ff068e1cfc3ba8e111c6210f451cc3e718e91dd60a58001281e4cbc0f980ab0eaa20e43e8820b02ae10243ba8dfb07ce37ca3bac14b0002503c99781f301561d5441c87d102ae10243a7885d0f521cec38187010eea513c1638039065e0d6403389e102da4c946f1477582960004a07932f03e60f9c09182ef25750d1e0a58001281e4cbc0f98e451d0a083c76c92a901561d3c42e87a9289a0c241ac41578002503c00c803302964cbc0f980c5016e0d1c0ab8e2b1c8a508c105820f1c1e3b6407e92a901561d443a9885f109a1dcc3f781b10b323b1c2668ebd087e11442b2848909323ac20abc14b000200cc00c940f068e4cbc0f980c5016e1dd40ab865b0e7e02ac3a9884d0fde28e470892ab1c42082c2668df31c3e10fc228856527da122239fd2a10a021cfa51cc3e7193200cc0a58001281e4cbc0f980ab0ea21d4c3aa885f109a20e43b987ef0fa210341d58e49041628e407e8e4d8b3a06aa724d40f0e061c041638e2d065e0c245b94a39800251247024157a65e07cc35f86c91c62385c9aa820b041e02ac6fd8e810ea603f442687651cf215942bc8157080232323bad32f03e6048c92e83ab0eea38c49aa820b041e37ec74080fd014a1eb62b28e788eeb0f9c65a473f89fe083c75c444d8b2e32521a3d40f265e07cc10bc44d1c6a386c7538e751d46082c9a08dff015603f43a8885f0ff60d1c0f9934101561d4c42687ef26360eac74d813f8aca0292019c001018a030c0198689003204fc20e93c8827f00cc00080c501861a2400c86ff0e06087c21e813f042e503c0a5932f03e61c043ba873f1c563a14a11840b18da31c419992bb2566130476784d31d8d1cfe0a58001281e4cbc0f9873e8eeb052c000940f265e07cc753873fa5761cbe33a8cfa842f0d4c67d835318ea0004a0782ef108504fe37f8703043e000406280c300661a2400c843d027e085c67e42cb82e24fe210bd40f083a28e473a413f8002503c06280c300661a2400c86ff0e06087c21e814b0e0233f420e813f1c36021c0e181ed06662b0a09fc41d1d4e04fc27a84fb09fe4f6a09fc14b0002503c99781f3257100ce10f8001281e1c0c37f8701042e00cc00c86af087a04fc165832e86c74dac75e84f71d8d04fe000940f06c605c40be873f1cfe1cbc184813e8e7f3a8c10c8dfe86c71a3c0a58001281e4cbc39f83630eea086401a87ad06161cbc70d8dff28a6070c6ef47ad8e06087c0a5808703da0004a078e171cea070c20e8b148e7f00e4033873f109a1eb41ae9435061239d23bac001281e052c0f980b106c608649618df71c9a384c6e0931f1c920f9c3ba52c3859600021b1c2cb1cad0d7e3a780aa827f00041b18219058e395a019c35f027e0c2c37f870100022514359868f0296503c99781f31d7600cc6ea84f709a63b1220fc4d31d390d8e0b882c71bed04fe0008945027d0d7e37f870100022514359868f0296503c99781f30e060d8c19984d306be39e49668e7a86bf1bfc3808001128a1acc381940f06c60ccc26982170d1e052c99781f325c6086c20f92c3083a387c71084f706bd4b8e000814b281e4cbc0f98eb91d864b3627b92b8a5871bfc3808001128a1acc381940f06c60ccc269868f043e052c99781f3087a107c20e83e706be31b463884c11d890d8e10f87030dfe0d8c21e841f0e5f10745bf441f80022514752440b883a0f9c5b2421780024d4c347814b0002503c99781f3042e0b1c05592b90e9e21743d494351cea0c2472642178002052ca07932f03e6) (ReplayFast.packedGroup 6 0x3b6475c84ff01561d3c42e874512be3a4c65b8ecb09a6513c6e94cb78dfe1c0428886910d6232da4afceaf1db23ae427f80ab0e9e217439d8753109a1fbc3c8895f05a23b5a4afced91d7213fc00086c70d7e39b431982630c3e0ad44af848b091e0eac1d780070ab6382c034941b82d205929c3c21d0b2a3b649a98eb909fe021403c8e81068239b430f941b28a63a8c0ff9386a8371654740935301ae506c19c8e92a70f3abc9c38eb89d5f3ae424c849d1d5e133c76554658c66517e30f8caa863b0ce418e545d9cda4afc00c545380f20004041834106864b14736830508321054183825d0756106c15787950f1a205442e87570f5202ac1ac81f51d2610b4720545183460042a27c30b27f519f6348867d289b1274a2486730a3d512624e848f0b4a1472a20ce43085a38f2a1ed30d1d3550ee0009439a61a3982a1bc3ab0831390e0428e42a8671144a18c0e509d5390e28180f31c861332753c2e31db5029e0538ea69c933af47248eb0a837021400080cb01ae033406c8945060a008406485031d1e0c746e853fb806a0232966c61f270d1f462ad816488131d5441c87d11d66030410086bf0d920f9c2068409259a0eac9fd8e8d083a38ec0c68412a7f74fe476393fb0d523b129fdccb50d8e1afc65b82d10ce618a465753f99d8e1b1c35f863327c70b7c65753b385a23b1210ec079000208742ca9353010a142c64e84cd1d723a0421f84511d5e00ec24c93b31d96134c6e980cd27a60cfc1a48e931cda0c2c13182f300d64f7630e879aa7a7021428584cd004632ce6598688a76701e406c84f127660d2c75181ff26a94ece27880d90d121a3434786190a3e49249a053538b2a165c761535189de111c9a0c49d09154bf6953878d266a4b0e42e86190f52107c3424033860a09a40198e56a50f035c0668dc69da3000428386890d4225ec7689287019201849e352879d1a1c0c380928692f7020c182802112f54a1e03f8dcf06660c2c4704ed19d1a39ec1ff87030dfe1c0407880e71c7610f46e783331a4b0c2c2054cb3810a49124bdc7030e02020c1808305019209a465942c5891201a4120c55b02d2058210ec1a7034a06a4162821d048202fc1a5897b1d450906705800104823a8c20c84150756106c16593fa883f1a3c1b0424187ce25ec7408021003a0c1210ec1a5034e01e410e82410a22349419f834b068a107c73a93411d0e033401a830b285d3496120850700021a246928531810a13342988e4380460322692c2410a0e1a2434d85991d89090610e80790e023494042850b099a10fc22884eb010e390c1a5841f04823a6a721c7011a4a021428584cd08a213ac0118001019203949f14d25843a166416281a9034a00049d08e9d0696106420a83ab08360b2c96e8e3a843b16641f3821d0042007401180bf01820c1472142c58352069c02f82c512f63b44751497b80f20004381870107ce3a040418345060232741828ec304ba09a472b803912f63b2c2838d2492f7036427780ab0ea2217c38e93d31d710b1602f821d058a3b4474d42c580be08740d281a700f2000427e82c50a2249744bd841ea4bb141c36386bf06964f7420c868d077e18ba162c59900be0874380925d010a142c266843f08a213ac043928706960b1420f52878b324974042850b099a10fc16292d31d3d49767688e9ca48b14c40644ed186964b4a10ec59907ce087473c8c9d1d65349634480c90d4232ce0738336993b020c1a28305005e142c26647e18c322cf210ec3e7034a069c03c84fd043a1f8428883d3128a25ee066803519591f8627e859900f20004380814b010a142c266843f08a213ac07182c501920d1473e414b9cf63afc041834501b2052a10ec4fd00f2087428883d31c6225143d6c0d5006a35521e9c5070d8e1afc0418341068a1a24346869b0c5d087627e859900f21c0410e80850a161334017843f08a213ac04382c5128a0d1418242c580f2090606c849d25f9087671d8e7b1d7e0354041834502970c1424e82691ca600ce055803926a5000606180c5029600cc06b80cd01b2000470c8dbd1c46134c47c92c2800300cc06c80cd01ae0314061821d041a083c16293a70482090c00083d31d463b0c76c83e712f50f4e1208c990002030c062803301ae03641628243048203349d3821d041e083410586bf0d920f9c6ff8ea71d3a196c2b993b31d4100060008241043a083c105940f1bf63a041e987ad1a510f4e10e820f04161afc364857284871a2474586a11d69090601980cd01b20b149d3821d041e08341058001281e1afc3648e9b1cf24a1c1f382411d8615cc760855f19190906162821d041e030c06280010066035c06680d90fc23af4a078e79041a3a6c1f3820b250e1b242cc865b1da249140ba8a570482090c6388c9d24ba15f41e98cb28fc31a249a88eb4858b0874107820d041600cc06c80cd0002503c3f082c527e634949fbc3e719314dc676c85651c1d349636486bf0af23a8c6ff8ea71d3e37242b284d326e234929f9c6c90d7e15e46fd8e8127db159469442c58d92087410786bf041615e4106803301b2033406b8001281e2514943841f07ce4fb49668599058a3a4a9f6c157276b374c2698ecaa59b4b3476142c58002503c01980cd01b208741078945041a107c1f3820b250e03f43f0814b265e111c2cc8ed90cb6))))) (q (q (q (ReplayFast.packedGroup 6 0x4f6c0f68b009903068c10e800106b6142473183e70dfe1c0427f84f11d620d1c1a4932727a62d9e76a8688868f021428484cd08a210fc0168023000216dc1f382eb07fe1c0c37f870126a63b4c269923d0a5a14a4199843d068e3ab46408b6706a631a21a3c703033607b47448dc71c6612641a34ed380f200047348eab04c600ec24c806b0e76217438c878d00224a9c07c80fd075637b4703818902bd3ac6042821d0a12133422880010b6e01e40cd87031d62492c9688ecf093248f42948e4503da0d1a0d1c21d00020d6c28485b70b7a16ec2ad8085099a114421f8e6303fe01e4055874f0ea62174426874510061fbc7698ea90076068c73293271d1650c49d3830b011950c6251851ca64f0214266845100461c0419d8e43286203220d1c35b010a087428484cd08a200042db843f0b76156c731807903fe02ac3a7885d10061d4c42687ef1da63aa401d875110be1c743a285bd04c600440d1932728373adc253851c9da71224756c49f09323ab21adce63043a0d6c7688eb3043a398c1ad8ed1000213b42db83e709de1304a0d836306923b4aa0dc4ed28364d4c1b1541b87fe1c0c37f8eb51d1648f471c843d276710746384ed38d1214b475a4ed1800213b42db85bd07ce07fc27b84f106c620dc75f923d1da238ec760833f02fa3a3420e806d0e4608ea1adc35b28fd3abe0ff80791d5d39362868ebc86b7398c03c81ff01561d4c42687ef0ea2217c1f3821d0002165c1ad85bb0ab620dc244877300f20034726435b80f207fc055835b0b2e3b4c3a7885d100608742828ebf093a4ecc746937f8d22147a9adc00700d54af62de85229da70d6c731807903fe165c7338e0185be4d6a1adce6307ce087437f87011c020d6c7698ec70a1a0d243448ed11dab1a3431386b29da7398c03c81ff01561d4c42687ef0ea2217c3cc8773043a000410b941b018e0d249bf85ba86b73804731807903fe02ac3a8885f0f320f9c7698e671d1a098c1ad82f29da7398c03c81ff01561d4c42687ef0ea2217c3cc87730e9e217440182eb07fe087400082171d064d2c76a85bb069a156c2448491093e18643418ec90d363b4a700ce6300f207fc055874f10ba200c1f3821d00024af419d941b1d8e14343448ed10b6e1a3c75f85bd1c01506e731807903fe02ac3a9884d0fde1d4442f87990ee61d3c42e8803043a085c7418ed4a57b087436386bf28363b1c28692bca837398c03c81ff01561d4c42687ef0ea2217c3cc87730e9e2174401821d0002085c741934b1daa16ec19f937f8ab651b42444ed580024d2c2dd855b0912124424f86190d1a3b529a5c5050a1a3b3a741c49d091250fc28e4e6383fe087403c937f010a1424266802f08a2398c5818c9d060a0c0c19c83071d063af47458ea909ea00ec9d3934b28f53a0e27f84f11d624b44724803b28160232581c0850a12133422880010b6e0ffc0cd87030dfe39e473b84ff09e212647428e7d09a64f4c91e85291b8a07b419f8e31087a070c739841d1605398e00085090b76156c04284cd08a210fc011802f1d060d0464e8305067202ac3a7875310ba213439d87ef1c92398ca3e8e649cc7122424884990c3e398a741c509010a133421f8e79272a3a0a9bfc21d28a60d8ca3881ff043a01e4055874f0ea6217442688030fde506ca078e7b1cf2503c2238e830a0a0b4473e8e730d221274291943f09113a0e00085bb0ab64dfc24442d1a81e0b44741541ba8e20874a3a941b28ff165c759547d81061d4c42687910e9e21743d4873b00023a2ca3d8307060600ac12e8269055e39441d583af2856380c0b4815ea8f70d641ae841d0d2251de71c923d1d69506e041807903fe02ac3a9884d0f221fbc3a7885d0e760004a288e6705be0ac4159825d001e00141d583af060a12440338e05017e156ca0d545180f202ac3a9884d0fde0004223945128f2031c2dd855b28ee1222a3cc0830e9e217439d830504d2391c01c806b28ef127c7355451888e020c0558753109a1fbc000861f0922156c2dd80c7060a097459e4dc1810601e4055833906320c741808305060e09746e0874f10ba1d1403c93fb1b99370603c80ab0ea2217c38e874f10ba1d146e08039276a399c6e1844728a137063a8885f0e3a1d3c42e874500f2394c6e08447006a5146a288088a8eb01e40ff80ab0ea621343f78e7b1cba39e4a39c001088e187c24893510ab639f428285baa8e30874a298ec706c63a140ff807901561d3c3a9885d109a1cec3f793831d7951be2ad80a4a707111c9c1946d893e3b529c1c08300021224035855b006a00e42dd8dd71cb6031c9c153578ea621343c8874f10ba1cec7428083068239c400093570672097ca158305055e05a4010802b07560ebc0af8e0ea8a71434a29940f069251ae34686271d05514ea339452a8d30ebc9675467a8c23acc73c84ef07a63ad2a30c4f709e239ec1e98ebea8a714340ff807901561d4c42687ef0f22514ca2ece7926ea0d14a0953759cca39e4041834526e9514e000850d0b76156c9c384470922122430c849f0d1a0d1473f53879cf60f4c0a553538d8e1afc95ec33f0d1251843464eaf81fa16561d780a4843b08742ca93531d724e1c757895f1d46514c99b81f52579514e76c945d09fe01e413193b58c3e2cf24afceaf00f207fc1f3895e9d5f033406c93b492bf) (q (ReplayFast.packedGroup 6 0x6c40d6816907ce06fc28e93570b7a08a430f82531c5d39ae2ae8e6a956f02d421a82588fe71d443a9885f109a1dcc3f781a3091114c60ff84f100f202ac28580c7093a13c4288819f00c61d443a9885f109a1dcc3f781a326821864342869d097a3432227ced70aca383210ec1ff018e02ec03c802b01ea041418281b1035a0f9c98f41a383fe067c03c800d088e06c41f39386833f000410e81a3033e035406b80d9196e4c44925419f8a62067c227819f0f67000498845318346067c053848d86960004984419f833e068c74d41a981564d0c0a841a780020d2c20a84190d121a3420d83ab0d1e1864745925f1cc9067e10e8001035216ec2ad81a300f2067c0d3848d0a62029c00c84ff1d4232dc24f81f502fa02ac3a7875310ba213439d87ef00d2001c2444531843a00042dd81a30d7e1bfc38086c906921a2434686270d6615d492e8ea4891b069c0cf81a90346087403c848d014e13fc95f87ef109a1d4c05581f5014232da246c1a7000206a40d187f309ee123424f8499106e3a8404284cd0696114434485311d5512360d4819f034e1fcc27b821d000216ec2ad85b70346066c3818701091a0d2c1a28e9f1d0e3a7473a84d3247a372419981ed1c6a14a40e1830b156d123600086c70d7e1a24346868f0c3218bc34d8e9f1d1e4b9c20a848d08361eca3f9c1a7033e087400081a90b76156c0d186c70d7e4af424f8ea106961054344868d08361a3c30c862f0d364b9c74784910f671fcc1b087d30f654b9e21f8447261a3afa95ec1a7043a00040d485bb0ab601e495e80ab0e9e1d4c42e884d0e761fbc9ad8488a57b068c10e81f5278e0d2c65bce9f247a38d20d3c19f043a00040d485b70b7a16ec2ad81a300f213c424e92bd18fe029c00c8e870d22148c40387d30eb202ac0d38cb698ff0d2463f52bd893a13c40cf821d000206a42db85bd0b76156c0d180792492029c97381a7257a02aa973c6bf0d8e18cc9cc5249893a13c463f834b068a39d473082631daa122421f8447261a3a7276ac7eb0fe2217440a88030f2a148c158868f0c321a0a0cfc2cd033d0efe1df841898ff13c4344868d0d1e1864924419f8352068c10e807900024d4c05384ff18fe4afc3f7884d0ea602ac0fa819f1daa38ec71a833d28813b5691e842d1d3d067e0d181a926a6029c27f807918fe087495f87ef109a1d4c055819f034e07d43f5885d0e8a12fc9d392e71da94afe27f80010b76156c95f843f088e4c3416f8837091d4c3604284cca57f13fc00085bb0ab61224248849f0c3e39aa63fc1a303524d4c05384ff043a00042db85bd00f2127495e8c7f0c3e398421680ab03ea38ba63fc1a9043a00042db85bd03464d4c053849d257a13fc35f86c70c6601e463f8caea493123c9248522a57b13fca0c4c7f834e02aa0d4c1a3043a14340d48e9b0142000406381a3287a06a60d1821d0a1a14140d48e9f0142000406381a3043a14140d4930d1d3d06a60d1821d0a1a14240d48c7f0032165c74e4c7f843a143428286ff0e0206a435881a3014e31fc24e850909da01e40cd86c70d7e18cc95f865b257a02ac0d38cb4a57f000474682df26ed4af63a9884d0fde1d3c42e8803093a111c9a884890c3e156c72f85b10d224af20d4c1a3043a14249f181a9257e3a720d4c1a90346087428680a718fe0b2e32d8cb483534f8c10e8509018e068c00081a50352165c74e8419082a10b41d583bf083638ec1658e04a7c7068c10e8c7f0a12031c00093e328624c3474e5431843a143435f86c70c66068c05380c70002196c655861f28714f8e0d1821d0a1a029c63f850909da031c03c8001034e02ac3a9884d0fde1e44a1d82630c3e4d4415a94371d3931fe10e850d034631fc9f1940f003239d29f1c21d0a1a141437f870118fe1ac424e81a3014e142427680c70176066c36386bf0c66370418083072712069c9ccccaf0c3e32dc72f538980f251447468691257137060318e731cba187c9c44c7f834631fca0792bf1ce931fe0d1821d0a1a029c284850509da01e436386bf0c6631fc9f194311b820c7473a8e5d085a51cc9cc93949b83068c6e48dc1085a07d46df54318e02021c2734c7f8346087427680c700f200040d381a518fe20146e0831d261a39d26e0c1a3043a1434053850909da37046e24c7f8346087428680a70a1213b46e08e7a900b00d4223808b0e921d1c426885f0fde201474141a3843a068c06a80d918fe51da968c3af182b196c60a4c818a0a3ad263fc21d0346035406680d9286201fc06b924b1daa0f9c065800100c61b1c35f8c81287e4d4c9d392d10c66134c73484d70c3e3ab425b8c7ea87f018419d80c8990308742848c80a863374491e8dbea74f1b1c35f93530c660d6c91e8e3b1c8a38bc32d945e86b73afc767865b06b5492e719923d1d1d3b56758923d1c620c746df4eb19ba20c7473e4e639d0a0c746eb4c818346036410e85050b2e3afa1adc6c70d7e519473441a3843a000438187011cc60bac1f3835b0a12068c6408eb1264e3a2c76993a7010e0c2c1998b729da71bfc380851109ea3af45b3c34916cd3ac6042821d0a1213342288ea9087e0bac0cd87030e023ac49a98e8b1da64e9c75a8087061648f41998e3903da070c5594ed38076128c03587e38e7a217c3f1845e9d63066c3818ebd09ea4e9c75a8087247a) (ReplayFast.packedGroup 6 0x974183931289971434063803300f2000498884190756132c73680ab25ae1942265c82d0002031c98884190756105420d850b093a00cc03c80ab0ea621343f787912586132c9538e66899701e40558753109a1fbc3a8885f0ff6067c2239351099618649e282ef19314b0e0638e8d088e12242b292d31bf920b6988803300f21942164c6190591194606380bb093a000420a841b0ca20c0418380ab0ea621343c892bb0fe700040638419075602ec9ae8e5e8ca339cc72e80ab1a924b0c3a745638caa31e20a5c671093a1444019819f00f21bfc380814b0156111c3a883270fe6217c30c85630aba1fec34284cb0d6617ac32f882d1a1a218c328884f0de2358a988c50b018e127403c80ab0e9e0c9c42e861910061a14347851ea5cf13b427884ef264e3aca966d3f71d354af675e92ad8a0e3ad2764c50d0a0e3b2a75dce511cf514c605585310ea13ade2f085b69d5715d42dd495f833e01e476c8e8112be3a547614c7f893a00042dd85b70ab616f463f4ea180fe02142734e95888e3aea728c447098932060d8800300d516fe2df85a891f302ac3a8885f0ee61e643fd8ab686ab07fc1008ea280670b3401943278ea621343f7875110be1dcc9a8934103463a72019c001262200ca0e5c355015500ce01981cb1d3e067c19384091d36029c92f8e6088130cfc47c43278066072c74f8e61033e1b1c35f85071d563a6a0e5c033033e00040e584ed064e4d4c204848f89da00042db819f03361c0c1b18eb509a6133c91e852903da3aa49ed8eb7094a2c62204c4ed000216dc0cf819b09fe0d8c7678e43099e14a419c8ead284631e2193c4ed064e510c76c84ff06e50c9e27693528397072c019840903fe01e4000935301561d4c42687ef091e4afc3a7885d0efa1cec2db85bd1d6a48f471c8eb702fa08dca1581bf038639441938dcc891f00042dd855b1d7a51b42474409833e1b1c35f85050a1a4d2c6408ea11cd1072e019819f000210240e58e6901e632644dd89bf01920f9ca0f41cb83fe01e42049353039602aa3f6c1c31d29072e019819f00021b1c35f863306e636e43a8885f0f321dcc0ff819f00f23b3c9ab80f307ce098c0d781b105e64ab407c83071be2072c9928dd6881300cc3f687cf03fe01e405587551072204c0cf86c70d7e18cc2048e6b9cda39ac2d64409833e36e40ff807901561d4442f87fb0f321dcc0cf80011db23b3c9ab850308122ade10b84c48fdb031c0ff803300f2142c2838ebf1d6a111c0558753109a1fbc264848b093e3b22264c6190d0a1a747664033956e13247308033033e1fb49a980a71d36497e36386bf1d411fb60cf80790a1a142474d80a71d3a187c22387ed26a13a0e42f87fa8993132455bc4ed09e213d49a98ebc899300cc26480010b76156c9a9807903fe02ac3a9884d0fde26143a7885d100616dc2de941a930b127424744c983fe00cc03c850901561d3c3a9885d109a200c3f784c91cca399c2238e82899301e40ff80ab0ea2217c3fd874f10ba1d1428480c70176067c55b849d1c9a3acc26484c50cb6001c4c24ab780f207fc055875110be1fec3a7885d0e761afc28686c70c661424060819f156e3acc9ad84c4956f01e40ff80ab0ea621343f7875110be1dcc3a7885d0e76067c0008ab707ce06c464980f5001a000c07e861f091201a41208e0e956f01e40ff80ab259a4d5a019c033156e3a6a92ec4f31d712ade55b8033033e00049a983738d8e1afc75e86331aae32646ae89bb0ce60f9c6b08e7906720dca6a4c0ab0e9e217439d806b000a2cf21b9c08306020dcc0644ab780663a6c019819f156e1f3e06380bb033e1b1c35f8ebd0c6632646ae8d5707ce19cc73c87cf1ac12ade0ff84ed018e02ec03c850b1d6602ac3a7875110ba217c3a287730f321fec2628007042e261673c831d06023734183808c8067067c36386bf00664d4c31989851cc236e4053498580664d4c24e84f1033e01e400081ff01561d4c3aa884d10721fbc409848f0ab626140778ab7010a1334011802d01920ce49b5818d02c12ade3a9884d0fde1d4442f87fb0d7e1b1c31984f1033e01e455b93411a92131416f524b9cba0c746e14d4989e2067c35f86c70c662adc3a8885f0ff601e42628ec6956f12146ab498589e212749a98753109a1fbc247875110be1fec3b9874f10ba200c39d81ff0d7e1b1c319819f130a2adc04284cd087e147c9cb9340956f144437f85df093a13c40cf8079156e4d0416f861f099639b4717867327f9261628886ff0bbe067c76c8e4526ae17144c24ab7833e01e4003800d088e121403481ad1c7608a46a4448f8912123c21f8447261a0b7c7634033833e1b1c35f80331cc22adc755c0a71d4318cc6dcc61f1aad2ade06384f1033e01e42858e9d088e1fb49a886190d0a1a7475247ed8fda14c642f87fb098908766e4831d1ce900ce24e84f1069e01e400081ff0a6202ac3a787510ea6217442f884d0e76200c3b987ef1d42156c019821d156e05a40c28069000e00dc9a08df10c3e378255bcab70b7a147210ec0c1033e066c0008703043a05840b4818900d207ac01c8db8806701e40ff80ab0eaa20e440980c70176067c9b5937100660c142b2825d276a37e2750c753109a1fbc3a8885f0ee61d3c42e88030e7607fc05a849d09e2067c03c80010912123c003800d00d2))) (q (ReplayFast.packedGroup 6 0x16ec07e946e84cb01d4a0780071cfa068c03c80ab0ea2217c3fd819f0a063aea120c007034601e400c807501561d4442f87990ee60d2412082651d3e141c34686271d4909961a48061000e00cc0cf807900020f9c4ab81b1035e002c07c81bf05e60c1c185830904ca141c34680c90c4e039c6ea42659bda374472a814b00ae02d404f42418692503c73e850728d501d6120807507723a6a0d3c2651ce101d61208e9b048239941208007034601e403a80ab003200cc0cf83bf034e0d5405f80b31d7a1d5441c88130e9e21743d480010d961afca3e8eb91aba16a433985bd06c250d420d8e991c720f040c68258877f090473c4355810602ac3a7885d0f52072c59e83ab04ba3a64181830706b1069e04181a70031090600381a300f201d40558753109a1e44120835507ce398498080a686ab067c64c4241833e001c03a81a300f202ac3aa883910261d4c42687ef048239c472e8355257e39aa1aac0c728f10906003807503461afc3638633033e36e40cf8007048201e4055875110be1fec3a7885d0e7639242678e511d8d069e18281a70601090635f86c70c6639a46dc8ece80eb001c0d1807900ea4ab412083550772398413187e10d061a6c75243b9833e4fda1aac007034601e412080ab0ea621343c8874f10ba1ea403a92ad0032067c7348e9f04c64a9c3f083ab0d063a6420f4241800e068c03a92ad00f202ac3a9884d0f2251720d1c1ff03ea32dc1aa4075834601d400c819f00f202ac3a8885f0ee61e641208e6107ce255c0d881af001606fc179830706160c246e1938f1c8d09063a9884d0f221d3c42e87a90a0e4a9c39383ab0c321a0c347869b06c23a6475240758032001c7348e9f04c607fc03a83091caa0b7476641a38032067c03c82410a0e0f4c73a81ff0156132c3a8849910be39dc3b987fb099e068c2629386848300640038e691cfa3a7c0418345060a0c040ff81a784ba0c1c03a401980660064050848d003300cc74580331d0e07fc0d3819f064e503c00c41a780663a2c0198e8703fe001c74783d3003339cc120849f1d21001e01986ff0e02144400384ed09e213d475e8ed3034e0064359801909ea13c42778ebd24ba13b40cf8e9b1d6602142668c9d160611441f38ea90946158a1b7c3e7075e303200cc4f109ea3af42768689068a39e4341819f0d8e1afc74d862f07ce325c28a864518f1001e1b7851100661bfc38080190d62001c0cf83b880eb01e40558753109a1e440cf92bb00ea0aba1dcc7f31d790dbe01980071d150066003800100320d2c20c83b900663a2c0d38001069610641d580790a1a399475c820125c202ac96b8e788033001c2888033033e01e400c940f0296143428583551d663a6c47c8e788033001c00c81ff1d3500660038e9b033e4fdc03c8007003202ac3a9884d0f2251740cf80790176031c28683551cca3a6c055874f0ea6217442687a90f220dbc30c86850d1e4ae41b083071d320c041d592a71cf10dbe732872726e900660198e8a800f1444019819f0d8e1afc37f8701000e1ac41df801906de18cc3f98db91cbd0efe28880330dfe1c0400386b1033e0efca078dc10c7a07fc3f980a68c7b001c1df940f033e00cc41643bf8a2200cc37f8701000e1ac41df819f00f218f405581ff014e1fcc743463d8a221bfc38086b1093a00043a7875310ba213439d87ef0f2226142ad85bb064e1fcc9b8805f0ab60004738937100d601b40028169055e0eac0b243278d7e1b1c3198e5f1b723a5a003c3bf093a1444019819f0dfe1c04003834b0d121a34359863d1a19001e0198511077e052c000800703fe0d542dd85b70ab616f4924414b8dfe1c045b34007877e127403c8001029602ac3a787510ea6217442f884d0e761dcc3f7879119020f9c7308d49254e01ac03686190756001c0b4868d091202fc2ad814902ca37fa120c079006602ac3a9884d0fde1d4442f87730e9e217439d82eb033e0004a088953036203d4006800301fa122403482411bf9052e0a583bf093a01e405584cb193a0d14a098326899701e40558753109a1e443a8885f0ee61d3c42e87a90e76067c72e8e751a9201ac30c8003000a1a0c0d882af0d1e10041b0414b80663a1c7398c9d068a514c0a58e92877f1444019819f0dfe1c04265940f077e00643588dc1254a07fc1aa80a71cea14243488e9d0cb63562952c19f0066132ca0783bf003220b66e0849d00f202ac3a7875110ba217c39d88030ee620b464083e726fe029a640c19f00f232026e0d411193120b628886ff0e021ac47398e850fe71a446b043bf8996031c000850d0fe60d541df93368fe7132c0638001254a4c42287ce930aca37f2265c49d0a2200cc0cf86ff0e02132c358850f03fe029c6b086911d0e397c3f9861f2669143e01984cb0142132c287849d05d6067c41693f71cc120b603c80ab0ea2217c3b9874f10ba1cec0cf819b1a9201ac30f8003014e508c0d84651a7ee3a1a287c7010e0600cc06380bb0336144424e84cb105a0c041828269066e0c1c03c80ab0e9e1d4c42e884d0e76200c3f786511b82143c9c493831d8d370624e84d70a3e1a44724482d8d7e1b1c31986ff0e021ac46e08e848ca3397c9828e9704be4ed2265c0c7093a00cc000850d099608041aa8e6d1d26105420c841b0756194497e8e808ca3031c05d83050602) (q (ReplayFast.packedGroup 6 0x127406c84ed000e048c06584cb05a24fcc03d80ab0e9e21743a288030a3e14742e28c9905de023c6ab86730b2b391498b8dd689971afc36386331db239b4705861f07790b4624e80d9000e048c168844f00f602ac3a7875310ba213440187ef0a3a51342d28e0f0b2a39c2227ce850c3e3972168c6bf0d8e18cc06c840900f60b42204ce5d1bf60ef61d78c60877303642768007024638ac1dc940f265e4f5c28480cb1c4e02ac3a787530eaa2174426883910061fbc409944d0b7d0ee60038e2b093a036427681230d8e1afc3198e150c3e0ee49eb850906ea355a1dcc007063a490c6de4375800e38ac70a861f0d7e1b1c31980d909da032c71389e705a302ac3a7875310ba213440187ef289104fe00380010e060cfc1a085ad027e386c74f808125aa06f400f81070812001c2938e1b010200040de81071bce05b49f484ed0a16143474e8ea31d36111c1dc413f827e0d041ba833f0d120b449a943758e023a82168c00106ea50fa09fc2d10682001c35f86c90a1a0ef409f8e231d924abc703857927d90ef6003850d019613b405d83410b5a0cfc121807b01561d3c42e873b099504fe166813e864f1594971413f800e1434065850b09da02ec1a085ad067e00041938e67043a3884761807b027d0c9e003850d019613b419392af088e01f424e83410b5a0cfc01980ab0c321d4c342884d0d3a1fbc2278488864f001c28680cb09da0d042d6833f00661864a0e868485a30d042d6833f000e000438182d11c363a7c04092d5037a007c0838409000e149c70d8081000206f40838de702da4fa409184ed0a16143474e8ea3077a3a6a168c3410b5a0cfc00380010e060c9c1688e230c7b020496a81bd003e041c204c40901910b461a085ad064e001c000870305a218f470f808125aa06f4a1f8107081118f61a085ad064e4d4a168c33f068216b419386890d1e0b4403d800709e212749a98c7f019602ac3ba874e8b5b001c00080d5019a036471e8dd1262e388a193c0070a1a032c28584ed01760b4403d8341067e0004055874f0ea62174426873b0eca132c1938e231d924abc0de8e0701ea041c2b1c56525c637b2265c0070002387c95781bd1c06041c6f484c9806e0efe0b68066864f001c00080751c423b0c95781bd1c0a03d4083856525c637aa09fd2af037a381407a83af027d0b461a0833f000e0004381832705a2503c73e8e1725ce020496a81bd020e0efca1f840981ca03bc0f843bf800e385c9578dfb010200040de81071bc605b401b81230a16143410e8e8104860ef626183b9893a1594034837389120d1e97f873a8683141c204419f800e000470d8e750102067a168d353064e0cfc00380bb0a161434121821d01960b42193c0cd01b23ac2168c07d09da0cfc00380ab0ea621343f780751c463b2426492af2656381a121c0070002387c0cf8e78843b001c0008e211cf6067e9b681bc8197080c1038e0b255e389a03ac07d093a00cc05586190e9e1a1442e868f0e7d00ce03e939526a1001e00380d501ae00cc03a8e3301420d2c96e40758f6600ce00380d7033e032c32882cd0196067c00380d7019a03640198075043a372405384d31d3a196c73080a70d8e1afc3198e9b0c3e354a120c8470fbe1f74212421d833e4fdc065c19f000e035c01980cb250e39cc03f8341064e3a2a065c007019a08741688007019a492c0198e630002067c065925f06e5032e0cf80330d8e1afc3198db90f9d01d67478e9f27ee3ac2019c00701b2035c065819f000200cc283840900ea4a1c743807f07ce254c06483491cbe090420f8c0d28520f6c528815f020a3a440bd8de48483000401985070812001c06c80d700ea3a1c1f3819f01964a1c03f895301920d2472f80d51c66028c03c86cb0d7e0eac1e092a7079206341a387948067001c06c80cd01ae067c7478e9f1d620f9c166833f0d8e1afc2648c9305c618ba003c033000e02842468007833e09049fb80068033107463640078032090ca218007014e0ef475142438482006400083bf048601841a493d307723a6c27b8e9c877313b43448001033e0f9c4ab92448487090c74d83b904810d1e40a82510ef206fc0d74243877e090c120801909da001c0cf819b00021c0c27b84fd068e3a8c74e85b7196e48f426984cf0a5207b46e48ead03862c621a3c01909fa13dc0038033033e0f9c26583471da1132e17587030e023b0c26983331ba6123e1858b68877f09040038e9f1d6a00cc00c84ed0296001c27b84fd1d7e0d1c7654243803213b4003803300023a3c1df834904864f4c27b8e8c877f00cc7438241077e3a2a20fce9919c10efe00c8007006613dc27e8e8d068e3a4a120c019000e00cc0cf8241288609941df83d309fe123c75c43d38e061bfc0538ed9247a10f49b98e44877f0064a2180071d9e3b2c1dec4ff091d09969b18e96848300640d18e751cf213f4a308b031d01068e64e946680eb3a3c739834512f5006601980190142123400cc19f00ea4b3403a8241000e068c03c801901561d4442f87fb0e9e21743a2819f04ca3a7c0538e951d3a134ca278dc884cb0ee403ac075281e39e41328075281e001c73e8e750482068c03c803301561d5441c88130ea2217c3fd8061033e000438186ff077a3a64670843d247a4dac4af818d0fa216b21ded40f00f20eac1de93f31bf6) (ReplayFast.packedGroup 6 0x189e35f86c70c660d8c00386ff0e0238ac70c8e211c2a187c31381f90196384491e86b11c461a446c546278c3e01f40038e1901ae2cf412f92c080eb020c00380c7060a097459e82b101964cd424e882c80db00cc003800100ea01b431e806102960d2470f808125aa06f406481070c4d18f6019807500da1cfc04092af000208740de81071cca0ee428fce030a3e37a2313c7030c7901b603a803300021c0c036808125aa06f400f81070c4e052c1a480c90c7b03c407381f08c4f01d403692af077200cc10e8081000206f408393c7068a04fc2d6ce671c0a37ac28fc3af02da4b3a1dcc00700021afc3648eab0195087600080d501ae4d64943413f888e13dc03e8081000206f408380f5255e02ac3a787510ea6217442f884d0e761c743b28791027e0874121cdf91bc23614971421d810200040de810701ea4abc1318011006e37641d792a6827f020400081bd020e4abc6f184c91bf501b603a80071c4201b41a4868d0c4e38a2036c44709ee00cc0038e1901ae38549e383451c2e098c09f8e25000216dc2de85bb0ab6001c24f84890fd63b5442e8e230e7648f4036817d1c2104fe0038e15278e0d1470b826309ee01f406b80cb01562cf43a78e290c32217434188030d1e1a6c711849d0a3d01d60038001017613b4283850d0b5a032c09f92af037a041c03a8eb31c0637a403e803702da4bca03ac033018e02ec000813f037a041c95780070a1a032c2838075043a186431383b91d99087637f87010d0a0b5435941a78b5a378c6fd8e7d006e4c6a03ac0c70176000409f81bd00560c1408380f5255e001c28680cb0a0e16b4276821d00f602ac3a7885d0e76069c03a8e05099237aa0d3c5ad1c0e13246f6407589da001c28680cb0a0e16b40638074827f001c28680cb0a0e16b427680c71c42388c03a8e1e8067001c0918001027e00cc70d8527014e02040de93e9005a041c6f3816d034e01ec32d8e9d099a3a6c27685030a1216b474f8ea3093a081494141a78066067c19c8e74806704fc0008701034e00cca07833b0c7a090c47c8511010a1334a19943e8067069c003800100661d9c04284cd1c3e00b40de4767806604fc0d380070246000436586bf0e7e020495792d5037a18f41e081bf01ea041c19c87670b76156c3c987f10cb6399c7028deb075e00dc0b6815312a71d8442e875b02491fc69578e7b1bf6080c3e847939c1e3a147388203075e4b2c3ba47678672020400081bd020e03d495780070246032c26587d11cf2399c7028deb04c60ebc0b68c17029e0bbc3b38b6310720d9c3c98c650ce60ad23e8c081000206f408380f5255e001c091807d09f6196c72e8de31bf605b41d7814f0ece20e43aa80ab01aa033471893171b89132e00380cb010200040de810701ea4abc7428ed90eea01eca21876710721d544a980aa806704fc0d38007000200cc2dd855b09960214266802f005a10fc39c8e2b1c2a4e8c27f84910fe220543ca93ff000e1c9c70b44cb834e000401985bb0ab604fc35f86c909964abc2ba44cb86c6001c7158e151c4223e430f84470632124470987f104be20543ca82b080671afc09f86c70c66069c0038001019600cc04284cd005a10fc22887391c3a38ac9d1849909fe122c4f387ef109a1d4c05580cd0b5a134c6de40338d7e04fc3638633034e001c09180010d961b241b1803309964abc31e83c10af20ce4204807b12be196c16f8ec30fa238124afc081000206f407a92af000e032c70793711ce20ebc052895381aa03342ca44cb8d7e1b1c31980070002388c7158e1511f203cc30f8083067227940644033827e0d8c00380cb034e048c00086cb0d7e03640198081255e06f431e83c101ea041c19c8409099601ec0558753109a1fbc3b289850eea1594998403381b20d8c0038e2b1c2a388430f80328c7b1c0c31e48f9800e4aa20d3c2cd034d090e00381230002388c7158e4327ad069e00381a7105a031c05d81230002090c95e8e1f037a00ac1828e790cb63acc7218eb4905b031c05d800702460004282934b0a12388c75f81bd0cb600ac1828e7c84871afc09f86c70c66069c063800700021b241218e431d9e388c7348ecb0c3e4abc70385790fa3159469e4243800e032c09f80c70176048c00086cb0d7e090c95781bd078200ac07a8107060a1f3c06a80cd0812165432d8e3b262e373a204c6bf0d8e18cc2278408848713b406380bb000e048c7158e151c424f5c03e831d060a36f412e80cd2769069e1668007034e090c06587d08487031c05d80070246393428482430cb63aca3e8c0d909da031c05d80010e7e4abc0de802b01ea041c1828e791cca380c6f4807b075e05b499f47cf89da001c091821d00f602ac3a9884d0eca1dd432d8e671c0a16fc6f547759c1e37c42df8e70843b13b406380bb00c6087472e8dfb00fa0ebc05593431b111cfe0038e1e8773127406c84ed018e02ec019821d1c0a37ac03d803702da4a0a0d3c13f07720b34047c0c7017600040de802b060a041c07a92af000e048c36586bf0782023c28481a70ca3080c7078e05077b196c6fd41a781b213b40038123077a113c03d80ab0ea621343b281a70c3e383c6f885bf875e2ec21dec6bf0d8e18cc06c84ed0066399c168c3bd1c09023e95786cb0d7e0f043638633018e02ec00081bd00560c1407a92d5037e)))) (q (q (ReplayFast.packedGroup 6 0x107a1b9d38d0e910dbe38084e6864f1cac04642cb8b324e841d78e6c858b1afc3648eaa84870ebc7018e0f077a517a10ec0011b4236649688db6833f1b1c35f8e790c66113c2cb8c4081471b2c35f83c1000236846cc8da70b6a0dba03ac0a300ea067c954413f87ce0b2c09f8ed8833f0b8400086c70d7e36846d38dad1b6e0f9c32d863328be36aa03ad353000201d42868001043a067c1708db2843b00041708dac833f028c170819e834f18bc342419f8b3200049fb8da682af1fec3cc87730b32000455b8da6827f0f9c065c5991931029e0008d9d01ba36ba051c00105c2368a047c6c70d7e39e4319844f243d01d61708d9a80db369c1728ea480670bcc00582630362399c2cc8e6c800f14340a54001800e000401980a080d320e43af4033891a0002004c4292809001e3d98001800e000401980091c363a1c2938081255e06f410e802d01ea041c0348e9d099a3a6c06384ed0a16140c284819f014e3a8c03d8205048602aa034c07d000e00242938e1b010200040de81071bce05b496a81bf006608749f493af0e7a217c3a3806903ee38d498b808b1b9101a60198009000e149c70d8081000206f40838de702da08749d7873b10ba1d843a7807d01ea02ac0a884ed09f2156c2dd8ea2801300cc003800100d20024030940f00da01d405180a903f2032c28485bb0b6e4c341dc855b087e11449578e191c3e38ac7088ead0ba6122471187eb248e069a03ac085000e000435f86ff0e021b2403a8ebd1d16387c73c80d7255e06f403d802d099a13b4281850901563ad43588eb90af21d3c34887f310ba350c40185a50a4101d604280010d7e1b24047807525aa06f410e802d01ea041c26684ed0a0614242bc813f02ae090c055807b00ee37ec7408dc5262e2682121c74f0ea6217442688030eca069c70385631d95069e24e937e82af3a147078df11d9e01ec01b816d256904fe0df800702463a4c6fe850f1bca39cc7478157006e05b403d849d05de377c5c9809d1b8d01d600380011c3237cc9978e2b01ae13fc055874f0ea61d5c42e884d102a200c3f7883b00ea4c3421f84511c3a1264244855b0aca16ec713408f800e00049578e19265e38ac06b84ff01561d3c3a9875710ba213440a873b10061fbc41d8075261a00b421f84511c3a00ec24c82c480eb001c71584ff1c32035c37f87010a06142471186b11c4e19f43f9406d80c2142c1a48cb30295002603480070002002405180a9019614242dd930d0772156c21f8451255e387470f8ead00760dcc0354009806601a40428007000200247458e1f1cca035c95781bd020e147a004c03300d201b404280010d961afc3648009255e06f41e0802d099a023c28185091c0e39a47658579075e159461d400980da001c7158e191c2a4e8c27f80d726be01d498684511c3a12646a4933500120ac203ac0071c5613fc9d18e150d7e1b1c31985030a1201d47118375136501b600380010a163274986802d08a21ce470e8e191c3e38549978e170076126406b806b0e7621743a7878d01561c9c27886191c461a0c34d8e2880d3001c091806d027e503c47c92af0ca201b409f940f11f2020400081bd020e00cc10e92af000e048c0e5806900c61c0c37f81a71d7a38146f58e7b006e05b403d92f1015613b476994431d7e3b0c91e843d254210740cc8a68834f01b409f940f11f2020400081bd020e00cc10e92af000e048c0e580630e061bfc03e83bd034e02ac27c84fb098213bc6f88ed91d9e05b491e843d1c8a066420e8a5a834f001c091940f077a1d3c42e873b034e196c2648de2834f1d3c42e873b099237c209fc069000e0004380873f255e04fc10181f9019637d491e931709cd04fe01980690e7e020400081bd020e087495785ad00da00cc034873f000e048c09f81a704ca13e427d84c109de0f4c76741a797b201f40408001037a041c07a821d255e02ac3a7875310ba213439d87650eea069c121944b1bf20efc6f0424380fa02ac3a9884d0f221d3c42e87a90e8a0c1c003812306ba19cc59e82b3000a097c1d7808d1bee0c8c6dd41a79bfa37942df8e5e827f020400081bd020e03d495787d10f2501a60368033000e048c09f940f11f24abc10e81cb0ca223e40408001037a041c95783630486069c73d8e051bd601ec01b816d01561d3c42e873b106e01a20d3c001255e1afc3648eab00fa02ac3a7885d0efa1cec0038123255e0ef40408001037a041c96a81bf0a0a20b40d388050cb64f7c2ca841d0469090e47c8081000206f408380f5255e0d8c0038123048601f40558753109a1d941de83270cb64dc49718df0864f378c1938e80877b0ef470742439cf638146f58ec300f605b42b281a883973a34739865b1d2d04fe0368033000e189c957813f01960ee4047882c827f00cc0368627010200040de810701ea00ac35f92af043a1b2431e8eab00da00cc3138081255e087400081bd005603d4083863d06c6132c0558753109a1d94121806d0066189c95784cb010200040de80f50d961afc1e0821d06c604fc2048bd9060e072a265c6c90d7e15e4363863300fa3b1c7028ec305be15944d241cb8d7e1b1c319895f2576187c65784010395102674694291bfa143c03e80a4827f189c04092af043a00040de802b01ea041c31e8363027e1024265807b1c0118f606383050f9d) (q (ReplayFast.packedGroup 6 0x106ca2383ab02be00ac00b80f503621ddc41c879d05e60c1c1848d9f09ba0b741ea860f055508ae1f3807503fe01e43818701066608ac1ba830b01a22da45b68599098239b40558263284908ae00085b5091e365210bc3e701e248f400087030e021b246d28e9300ba16640cb82db065e392c5b4830d1b8e01249488072830f03c491e850703fe000436386bf1b4639cc740805d09f216640cb81870092062e03984b30c5e14ac34141878002368c0cb923d1d0203c403c8dc501a202ac3a787510eaa217442f88390e8a1dcc409818704a616f42d38e7f0aba39e20c3c0d100f206fc0d682db00062784044404d811e141c03a81ff00f2000438186ff087a01346d08e5d1cbe38bc02e80ed07ce107406d8c7118da13042cc80ab1cda1d3c2db885d0b7a14a43be8239047607040e181691bc2370c0288072809b1bfc3818075087a023c28381ff00f21c041b185b70b7616f42ad804d01ce061c1f38263042e08ac16f840b1c7e12c40c584cb06a20f4c5b944cb89ba14a471b8c69092e38e2258c4f71c71062e13183e703fe01e40558eaf0ea21d4c6fa885f109a1dcc3cc87ef031638e2205c507083a036c63884c10a5a1f84341422b800236746d8841d09ba14a46d48c69092e36aa10bc075011e0d8c37f8703087a141c2dd85b70b7a01340c383e701ce156c0008da51c663a4402e80490816085c258822f0456509c6fe818f099314a403944b189ba14a47448c69092e3a2a205c4f71d15085e0008da504c60f9c0ff807901563abc3a887531bfa217c42687730f321fbc745818b842e0bcc24483070926062c5ca41878a0e16dc2de85bb0dfe1c0c21e80011b4639cc7188e7f083a036c16f818709ba14a473c8e77092e31a216fc04900ba01fc36586c70d7e1b2420f83c102b6056491d845705b60b7a0c3c1ff00f2069411c878310721d54a3380aa809b156c0ff80790e061c0419981ed091a0f9c13184b106de01346df830b01a22db417984c126f5013626483e706de1c0c0f68701083a036c2058c7115de0c2c4f084c11bb6013475784e91b76061c91d44c9800236746928d9489630f9c0008da51c66371c0e18ab3061a0b6c725448d83fe01e47398dc51c62070c068841d077f08e45878b070f061304a0043638dfe1c0c03a843d03fe01e400c819f06c60f9c9b283bf0b32390420e80db18e21304055875110be1dcc3cc803306120b6c72b43bf8dfe1c0c21e8c6d083a4eea1b1c0870dfe1c0c21e85111ce638c44a29372833f1c0c380833303da067c1f3836306de16647208d251ba50dbe6368b69083a0c2c6df43639c66371c74981c30b322bd20cfce731b8a38c474081c3083a166458340198002368c6d28d9d0b6a0f9c00c408f80ea1c0c380819f06c6023c1df850d0b6e0dbc204c3d309190efe72e80cb87ce032c736408f86c639741f380751cbe1c0c37f843d1c5e10746368599011e39b21b1c075033e0d8c1df850d0b6e0dbc204848c85ef13bc17b448d809203a402e86c70d7e1bfc3808b95048e138c03984b10d66113e317868288131c0c38083d385b60cba1dfc1ff06de4f0c1f3826301963b2c27780e900f23a4c06f80ab0ea2217c3b9879905e60c1c5ca9325037e37bc1dcc0f903550dd638187010666371c6e9859916d20b6c4f0436380ea067c38186ff087a0dbc04781af81c207fc03c82e507ce098c1b9875110be1dcc3cc82f3060e2e541b181bf035e06ac07e93a086e70dcc7478e3d1d96036ca16437389de02ac06f80dd1c650d8e070805d0e061afc3648b9503d604140c392e885cb1bfc2ef8e731c623a0473e81f3883a16642e28cd4833f07fc03c80011b4236bc6d18da501be13bc1f3826301561d4442f87730f320bcc183830b061236546cf807f00a6067c99280e31b2e027c07c81bf0355067e1f386ff033e023e2868eb680eb1b2c35f86c900ea02dc06181f3011e386c7108e1500fa518c9548e2b06320c7418084fb1c2636f4183803f064e033c9558e110b46082c1e08df31c4a15cc1d7855f18750b7e13a803085a300fc165c0cf1aa9090e00087030b6a36cc6ce93f71b460c740f687ed1b2908762e28d4c833f1bfc2ef80010b6a36cc6d78d9d0b8a323a09fc0010b6a4fdc6d1408f9cb21afc03a80c526a61b1c31986cb011e399c76382df05a203149a98ec705be1afc36386330e06082c9fc8d5707ce069473d8b3f063a07b2047c075018a4d4c35f86c70c660d8c03c81f3018602dc38186cb06ea0f04047820f1d4e04fc1758319063a0c0418281ed060e09740cf821d1cca37e4717924b1c8e111c07e81c3007e033c0088373011108761d78e031bea36ec30f80cf1679067e000819f1b420b94737419f843a067c172871a843b304c62081a515cd067e0008dab1b2a367430f81c315cd04fe35f86c70c6608740cf82e5048639ba047c6cb0d7e0dd41e08075018a4d4c06180b7027e0ef404782e505960c021bac075018a4d4c10c83be85a30f041684243875e090c1f38dfa833f067c1f38c14843b00046d183e70439023e0478e8085970ee4165837487731afc36386331cde1b2435f85790b2e3104619871b26e23af203ac07501060ce41828021063a1c041dc84e701e6141406443b987720efe17083bd8d7e1b1c31980011b4236dc6d585b51b710ee603a831d0e020d04273437586d2) (ReplayFast.packedGroup 6 0x368c32d83e70899028e019833b01461434344869d059e067e0008db4814700cc00080a303170b3c6d340a3806600040518187859e36b2051c033059e090a03ac083245d00ce01980011b360b9c714404d809e48ea019c03300024ce2019c07900ea00040ff8033009a062c107923d014636b47468ec71d7e13d406f869101561d3c42e87a91006061c0cb80e900ba094412c93790b7a069a0c3d3291d19028e03a8033009a062c107923d0146061c0cf84fb03fe01e400081af1b424e7c734805d01d2065c348825104b24de42de80730926148c40387d30eb20bda0d7c07903fe01d4019804d031648f437f87010d62061c0cf86c70d7e072c173862b155606ba0e5c4fb247a4cb40558753109a1fbc000923d1b5e13ec6d584470c3e122c24d8db0834f01cc249852281471bfc380923d0d6207fc03c86c70d7e106c05184fb033e069c173862b1556072c9cf8e6906c21ec440a875705ed072e17381af8e36362a0d3c001265a36bc0d1c0ab0d224ada0cfc00126cd063e0008da31b5e0f9c32d928c8147106c91e820f000236dc74b8ecf01d20b6c27780df1cb6028c95d8dd7060e0c245ca8e85049a068c2db418b8002062c6d682e71d89062e03a8033030e1b1c35f86ff0e020ef417386af0c563b5c2cc8d611aba19cc6ab4187800236dc1738eda8147396c068830f2575023e1848b68809b00cc03a87030d961afc37f843d009a023c7338e8d1c76107406d81871d8608641e08e05075e30a2047c04d00ea023c10c86cb0d7e0f0437f8703087a06ba047c6ff0e0601d421e80330002063c6d28e3304ca023c749404d8dfe1c0c03a843d006607fc03c8001009a36b47468ec71c76107406d80a3030e3b0c0c5819f0b6e17840d3878310721d543d780ab0e5e50d20cfc4ed03e5062e71d87031b9e07b40e18b14830f38ec0ff8079288602ac6708c750e9e069442e877d0472170c760404d8dfe1c0c03a843d006601340c3818f033e062c00093bc835f165c20f418b83fe01e400086ff083a036c0d78e711b424ea40c585b70bc24bb40d3418b9ce21bfc38085050d62062c73441af81b610740ff80790dfe06bc27d80ab0e9e21743be81cb03e616dc0d385e083e7020c0638301060e4aea0e5c1ff00f2036c27d80ab0ea621343f7841d0002072c2dd855b157636aa0e5c0830002031c2828301060e4cf20d7c0db083a07fc03c80010dfe36dc0d185b70bc2069c3c188390eaa02ac27b8ebc834f16f4070804900ba08ec0b484c88347020c063934b06020c1c959419f83fe01e438181ed02ae031c2db85bb0b7a156c0cf8e2f1c8a4a846df80d101561d4c42687ef157638e20cfc1ff00f2107406d819f1b86070c1df419f83fe01e41df81c31bae13ec05587531b9a2134223861f0fde12420c7c6ff0e0601d421e818f27761bfc381843d0b2e4dca0c7c0011b3a16d49b941878dfe1c0c21e81ff00f200046d28e5f1c66099474b808f1d26061c0c785b70bc2067c745861f26d24df4158419f8106097412f83030646392a0c7ce330106031c28283051d1e3a2c12e80dd2769061e0ff80791b8e033c0558753109a1fbc0ab80c726c1055e04187030e024c1c180408f83fe01e436586bf0b32107c67083c1031e2a44118822f0b5202ac7048812809b1bfc3818075087a00cc0ff80790e020d34047804d019601740ab807f01c2032428286b1033e0f9c0c382f70ea2217c3b987990346002c2cb81b083470bcc17c83090cb60b6c72d419f9d0a38c473e841d03171a4467e415780ea00cc37f8703087a023c0f6815707ce1c04199859706dd061e1ad8eb482af38c46e2841d038612342cd8b06819700046db8da31b3a196c1f393b2809b01d437f8703087a01341b1819f003206bc065408f839650442264033811e00cc1a293ea811f1c0438180750066020c1a28301060a09a419b808f01c6008417581ff00f2068c06485070a1a055c0c382e7068a020c1808307000236842da932d06aa0b2495c418780020b9c6d241578a0e1b1c35f86ff0e021acc0d3408f80660d140418301060e0bac03a81ff00f2023c7468e3b083a036c0d192ba811f01d4019834527d61c043818083068a0c041828269066e0974010830705d607fc03c80010346023c28680c901c2055c6d2408f8dfe1c0c21e81ff00f2023c0ab80e10192141c2ef81871cd238bc0f98e6c830f01e40ff83730ea621343c886ff0e020ac430c868505ce1aca0abc0011b3a4e2ca2b408f80021bfc6d28e331d2603842cc80c90a0e177c10e8e8e806700cc06280c3278d013637f870300ea10f41b182e4806701d400087030e0201346d68e7b07ce028c0ab80330a1a16dc91e8408806700046d6804907ce399c74681ff00f23b0c019885f0ea21f340c38ebf0316065c28380e900ba01cc0478258831700046d6805d03fe1afc364841b288e065c1d583af082638120c3c0df09e602aa019c0011b5a03a403c87730f3200cc1838b95264a06fc1dc8dea82af39ec74687030e020ccc6e7830b16e5028e73d83e71d1a1c0c37f843d1c76107463a408f8d8e1afc2598533089d013603a86c70d7e023c283804d247a03c40c382170456028c02e8049032e062a051d23d03fe01e40008da1014616d46d9826309f2055c0c6885f0f1e1f3416f93a5083d0b7e02f83e703fe01e400086c70e02))) (q (ReplayFast.packedGroup 6 0x1dc19345218db64f6228fc1f725ed143e03d9406814707dc05144ed83ee393a266c07727f5132e00085b48993129c92c41ab80f206aa046c07701190bd603d82f4835b01e40d641b180f206c2044c0770111131e03e84c6898b01f4262408b80ee022a261c8551045130643087a0896721843bd435b909a0d6a258c84d0f110d7e42e835e869b21741a6448f90ba20d2246c7df0fb9113e3ef87be889b1f7c3d3442d90362062214c81b0ff1107e422883288272114415440b908a1fda204c84510490dd64318374880f1f4c41e43e98fa6205a1e9c7d3100d0efe3e987e8877b205441d43bb902a1e2a1b7c83906dd0ee641c878286ab217c1aa438990be1e1a1bac8490d790dce40785a086df20242a140118e5a00421b1c72500210d6e390801086ab1c74008434d8e320042115c0d504550d2607e931886834f84984433d8106499a17ec08305f90cee38692708213015c08442c380c20b0a182c08306090bfe04182fe8603020c180430381060c0a0afc05f02bd059602f816482cf017c0b3407380ba01ca04fc07f013d058e02f816282c3017c0b041b7810206da0dac081036906ee04081ba801312fc00443238dc618ea18ec06124310c660008db285f300046d842f7800236ba179c0011b590b960008daa85bf00046d442cf80023692164c0011b3109a60008d9684cb00046cd425d8002369a121c0db01f205dc0e081cb806e072a11cc66b0e1508ae6968066843b082c02f818525c9085e01b81f381ae072e9d7873d10be1d7409241bd908a1e920d7c0d7275d063e26f924083171c44359418788721c2c33583d50555055e38a925a827f0fdc337832e81971c3c37286fc81574d243cc40918e2a0fcc913406d83fe0ebca044019841e16ea004c0070012001c98a8007085a0cf403e8429077610549ce821b00da02441708018814f14ac271401987560064091806d000e0cf42148415043610b41a783ff000236742da8da319b632541f484210fae21843db93c1078a2a341c48bf4803301b4003833d0852105410d842d07764e7403e801901230c6418e92c5060e0b840008d9b1b3a16d46cf8d9501fa00fc0e180cf011206b43a2808f90ba1dc200cc007067a10a420a80b7085a0eec9ce82e1000236846d1865b003236da036c0070776101a019c0d1254e0c2c9f8400780da001c9578001006636b474e8e8d1c0a0b4c16d8e671ca60ebc12f82af0f2a20543a6808f04124c5c96a8dcf037e01dc068830f007e0222047c00700da00cc0008dad05a6399c16d8e5304be3a749578e05075e0abc3c6885d0f521b2c35f83c11d1a066c09187030dfe10f471d80db083a302c1ac82ef060e2f6473d40338336048c95780810e061b2c35f8701014e0b4c17382db078200cc1049317032e4b5419b81bf03aa2f641d48e0d011e2784048841b049a4c8403e820301564aec27684f9098216dc73683af16b102ae0688dd481231afc37f86fd07c5023e03e8e5f1bca371c7258e732852010c186825f055e1e5440a874d012100ce75286ff0e0610f495786cb0d7e0f04053807d0336048c20f84c1098604fc101818f018602c40198e331c5e38b41d7927d288a1e5440a87570e5202ac068945b01ee023a019c203255e00cc9f3818701b6107405592bb0e9e0c1c42e8bd9172a1df40df818a8067032c0ab8033083a278495d40339b8e392c739830d0065063e09f8081037a03d4083818f1c5e38b46ee83af04be010c15781a780224c0c3ca418f810206f408392d5037e080c957818701b6107405592bb0e9e0c1c42e8bd90efa062e11a816b27960c246f141879cbe3794725942904be4b6c051413fa55e37d46fe8df703f2036c20e92bb060e0c245ec8dfa814f01f40cd8123255e000438186ff1b4e36946cc813f040610f49c58d9d014e10745ec8307257613049b9413f80fa082496a81d5037e4c5c95780011b4a36645cb8d951b2e080c01e813f01121d1c42f875105ee02ac6d784f9247a36ca09fc001060e0c2c5ec8da2814f01f495780011b4a4e2c6cc8d9d040610740538d9701ee05ac09f82151b6613e4055874f0ea62174426877d0eca08ec0a781510756169420f413f80024abc6cc807d25aa06fc11a87810f06213441c87650eaa0544055855b09da13e42dd8db2814f00046d18da50e061c049f381071b2a0ccc39c830b16ee08542c98db2814703dc0b5814e80db0b34036408f80860042036c00700da082496a81d50d92154a036c00100da001c170819b02464abc04080011b4236b46ce8d9900fa07e41d780191b6e13ec32d8da317b20c6418e83071b3e36540678033807e0c9a00cc07d00020cfc1a08daf014e13bc0558753109a1e4400c82b504ba098c1828da280330cfc00086190d0a1a746da4007800200cc00382d31b35001e0198001014600cc169818b07ce061c00c8033281e000409f8007266600046d287030e02367c197808e800f00042da8811000d04fe0008da51b5a1bfc3808db7027e48f4358818e831700cca078842830f0b34019401980324f2401940a385a6369a00cc6ff0e06028c21e8033281e00647468e3b1cf6107451c414b89ba1542065c0db019e371a00cc03301461bfc381843d05a6503c0008da50032032c1a4850d02961a2434d8db4814700cc000818b006600040c380a300660b3ca0780011b6e) (q (ReplayFast.packedGroup 6 0x229627d867f077a1e5a44bc3db07aa0fd442a8435085609344418083112e25a416a9158912f0c1c00a802707ea061c42a488380fe0bbc44b83e7151a220a44bc2ef1472220e49e891f114a27141f29299246d21de1ea83db060e26e44308015004e21dc21a842b0862234c44188971472061c4da4897804a005409e807f034a0f9c44b8fb506164192441c431085610d40128015027a0c1c03f8083004e233c483888302423ec482e830f030e4132467c025002a04f403f8083010226140d28aab112e3ec418788ce912f225c0908914919f233c82f904d075e0b1c82849859fa642548829107075e0c3c87f82c721f11ee63dc83e490ef0f6c1ea8861130a21dc17788ca90ef21dc0128015027a020c4d0903f204e05cc83149a190ee020c4d0909f02de44b24d0c16b02f242f24c2c02507b600541ea813d10c201fc04089a105de26145598ab71f823f3c0b588a4930b0f6c1ea8025002a04f44d082ef13092ade185830d039a43c416b90ea956701fc0408fab06160c3481b82d720652aae03f80831fea071c82e4a8d861a0c247ff4a3980fe020418683091fa927b67f4830b22b52786042807f0a5a139a4e4c5e70c05268604189a11392070c0e3903e9393268403f80831f6207047ef49b9817202dc0428419000d26164c288ca934b09340f64969a2aa42b41d7914e928704640f748cf919e250c21590289287407c7d481c32041233e81383e7203d1dbe370876e915b25a44568943119e06944dc494387ea215412689c90b3626e2456c07f010222b446783f5128626cc47f89a500fe020c04089b513da0bbc7e9830f220926d603f808301023f4487c830b21f5250e1ea892712860e0413b83e50f6a34641f8897b11fe0bbc4f649b387ea01fc0418081065a269621a81ec915b26944d981bf00fe009400a808301020f6c1ea88ad027a249c0908fab20660c3481a49b3837e01fc0128015010602041ed82d707aa22b409e892702423eac81b830b2069269647f807f0106269447f83f300fe020c16b866f066526961b4832c90930fdc424497b8cde0fcc03f808312f5268603f808301023f4c87781cd206926160d289b492f70da41994849852e0cd2422c8451091218605b802502ce21843d747378db61cda4afd073038e4022422c8452086071c7f04849909243ca39bc3b50dea1cdc42d4945a1ee07347ee48f988e60aaa431c53909cd218601280b70312057a42fc07f0102091c0f6485d8a52178242ac07f010207b2426c46f0ea1212681c81cd1fad21160e081c31f6909c613882730da5210e12f834c907b03f40d4483b80fa13e41af483981a2036c771483784be0a1a41ac213036920ce26a870a890b03bc10780c8856b03f40fe92f5272202941aa8dcb090a0ad2416d2132322187c900482b8c12209691586f29047017c2bb481b8efa197a40cc73310ad205e3c59222902b17942f58c56902715142ba4811a0c6196c849480f82da05ec8604809861602249fa94028a4f149c0354807a8160222402c0cd006a1c940df808a9007011409247fb8da2154a3fcc3550e791fde033873d275613323f9c5f70dd21b4a3f8c443088246c2055c3590156500a3f7c211021a059a0aac1f7268e05523f6c7b90fb11fae04e81f08fd3179430147e18d9a183a391c70d0e451f7e2f186628fbb1ae430347d3889e0e5a3e8c4690ab11f3e35c86008c8f191c30747bf8dd615e23dbc5450aa91ece388870a8f631c4429985e08f5f15142a947a988e615623d3c46b0ab11e9612385da8f4311cc30a479d820e06d23ccc7c90f7206e22b9c6eb02b215ca3cac7130e151e363c683988f27116430047918bea17cc018478d8d6e1bd2330c07d00f61982125c24b0bbd1e2e9f784228497092c11f80c88f1304e41d4431386a60c4a3c3c4730aa11e0e1be83f08eff01f403d83ee8efb214c41843ef8bce198a1a1c34307dd1dee03e84fb06bd1dde03f80e301911dd638484e28ee7317498647718ee607f43b847738ee6425c10291128ee7080c0ff820721391c9607887248ee308040ff90c68917122c1a3c34700d51d9e0688041064d1d9624c849f235d1d863b08f3d019a3f923b0c0d5019e3bba3afc66f09d11d7605a80b30d111c6e044871b046d044e08981b48eb310740fc822a829f080c1d7814e88ab035c13184548b430c2413085a08eaf02740f645fb8bf61b4a3aac07b25f501b61d792db00d91d4e1d792d888770f3c2074433887610cc38547518a8a15423a7c25f28564894157474d8ba609623a3c42f0e151cfe0c4813c8e5f08640af4691806a1a42352c6ab0d4a1c2a396c5e50c0d1ca606694148e4b174c12b47238cce1c2a38cc21b0e311c862a292908e3b04140b3471ba7561dfa38cc34b24a11af639182368d3b023c0d646918a4e019a1f5c37d07d519f60e381248ca30e5c94b87d70841063e31e80e3031d18f635386a30e1518ee05980b10829189e39d81ae8b7f0544991875a80d301a41b145b5875602922d6c3ab081d1156185803508a90cc61ba87b4831714a40c5432d86621c2419645a1a76e0bd22cbc05301c60cac2cac1e5013d164e20d840e8ac71874033445585ea4f74033445388aa114c369434980ce4ac41a445438696105a291c0d1007e0c3c29145278e7a4eac045418f831e14e2291c077269d00ce03b8032864f) (ReplayFast.packedGroup 6 0x418222ac06120aa1aa483380d70d1e02fc01084d30c7a3edc03b87ad05fe41841858727263a13320d5c6a90d1e133c26e863d0ec2422405f802100fa13dc3d682ff03562acc0b4906d1f7a204422a90628f5b02f4057801f060e0fec1f981b504ae23d48208fb30f5a40da47ac05f01ae4ae41ae87ab275613347d681f71f511d8605e80af00c2017c00f9053204a415c7d780d709ee00d43b0830707f60fcc19381b504ae07f40fb90ec8ec3018482d9057017e008417f90510616196c47a41ab80be06ac818906f2096422c7df80d702e207dc03e84f7006a4bca0d5c05f00ba13fc6098761208e40b48358fbb02e207dc03b80350355304e30f84ff017e017c010807d088e002c32d82ff204e3ec482e903f006a03340b881f70357019c30e81aa93d3079c04f45cd85ba413a28cc51921ea071c7f14519839a07047ec426d84da173425380c1017a16e460a426d8b9a128c253851704da05a46098c7f100202f40578ab304b210e411c8518914705c4817487f80be428c0b690448a331c2c33389e913ea274c2f38513926a1bda136c5cd094e144c28c80c100be017460a826d0331146625184a7100222ac37b8851104215142ab8473113a18042f388a28a2717342538d250a2614644008119196622ac37b8851252e167c43a813910fe06e44424155875e0552659c193227e01848c1805f21aa156c05f80bd11021bac6598d9b87b6365e20b91ca8b9b3494400805d1b2e161c2c485cd0af626a44558f3b1b33064c3d74d979a4a01747c84d958cde02742754d8b885609626c4c25f1679361602e8fa29aab16e47d04d53882e3de26a4c4470989350e05e801f0e7134b605f80bd196d349624d8abb182933f617186b0996f109c20b4cb3875e21a40aa4c81874a0fd409883e298ff030405e805d0b6e0c6263cc8fb12460a044ec4c5da52e0e5a49fc5e50c0121f643e86f6926f24dc77181c71e5124de0e681c11dc1122e1408608801f24fc49b4005801e001424549e98cce27a2620c6650c1d305e32989a6927f145c49f4141828a050497c4c1580ba3e8424e91fe9827017c24e90d502e244fa328c37b0ca12fd637288809763018402e849b094e3d5a198c331072d2e5e3e987e8972b01747d2861f1f212ddea2a835c8a8702f402f90df23f20ebc30f91d50a86483a400cabb10012da68598f5102e244925b3c06100be01747ad90b702e244a251cc06100be017451c8f1502f6409251cc06100ba05d40b78efc931328e44c4899f0b12261a4c4c57f0b06262251cc899111e15ec449488180be204a320c0c1015e0c8c320853890030f740308801231e017c8708b0307be02fc05e80af07c209648a3817107a222041d7841723b120065818a3907ba0f841ef805f21ae127c05e80af04b242a4400805d0cae2d6623484ba94730f74581856107be05d41f083d1017a01848c280bf11020ebc20b91cc87bf017c02e8fa11e4a15847c943cd80be017479283df079a224c4988173147210ac7a14b198d1218c2581c05f0aee26aa55dc0c1017a16da55bcaab0e152ace05e80af04b20fd41294aab818202bc33385389473017c02e8f25075e3dea4b6d1952406187c90a489780260084335866f05551fae1fd87ea90130d3c17448019312223c118896c8ffb17c431747e5818202bc44b479fa66a0ac23bcc1fd03fe4a023a5d27f084519ee36686d104e9155612f82b08093012407080728a6b006c0118029005e143e9108554898f131422f87e50ff906ae06893908017131c33d83bd1001000e1f3830b0a1e06ac001800b1011143e3bc85350f3e1d2c287800501112786183830b05fe3d8a4e2c599036126e61028796830b06140b049b5837e069496a8f2e93670eac1d784191eed269623c80570c29268611889858f161bda4bdc1dd0f3925a61fd81ed03e2041c39c495b8ee6139a4abc4bf0cb9254638889438a5a178249ec05f00ba093c0cc493590a22084300492b8a8a1bac36949098bce18021cdc9090812180c35a86b90de64a641cd49098f76215c1cd86b70de51f3e3e78398920f0e3c09683a891df19cc2f5865c91d70fec337809d06652106261884091d3179c30187d38fa6209a46fc07f010619b4152833491b30a5c19648b388de12ea44bc69b0a71222614f861090fb214494b81b88ad321842b4888912f6237c475887d112e166c477487d91d60f5446c83db10fa020445989070242069480f81490f5e23a2470c66713c1233e30188ad88121eea444c3dd115a24ac36d88891177214437948898ad223841ee88ad1256233c45d929707b60f544448909123f0dec0908398920f009400a88d387b60f5409e48cf912e26cc4ad8277119e04641d3890906f60e6c227885b246e0f6c44448cf87e621de03f808103dd15a61ee88ad10c221dc2b4892a912f0fd403f80811349220e37385748ad31b6c0428025002a020c1ed83d5111224241bd8883027a22ec09083990f6a49b44ab87af12a216140a4853d0ad2409c81685991565220e484837b111201fc04083f510aa09344ad923710a24a5c4a1839890ef0f7445689b910c221dc1fa8855049a220c49c859b1269220e1ed83d507ea215421a842b049a220c03f8083112e234c4678907061e3f141d78fee920f42ec1d79170919f0b5446748d380fe020c8cb830f1fed233e7fe830f2335)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8cc23982ab064225ec41c4233803e004c0108233027920e602e8839017e02f4030805f02d20f3c2078da5107a20267918f5b1e823bcc7988f651b463de2168c14103561aac1e684cf09ba136c4e18c13058a48fc1d2852d0ba602fc05e80af003e004c404897b19020ddc18d83fb027a02fc05e8169079e103c1688da580c2017c02e8f1d1eae3cec7768f2d1ec23dd46d1c1c3284d0b4602e8f451f323bd47a982d11e65320602e8f709013270c030805d10110b4603e84f705a120f602f805d1e4e3d147cc8f330ac207dc03e84f71079304e2e982c51902368460942c5818202f402f82c49b430e9c00f8013247e34961fa83db0279320602e8c7f247e10bc7b84c7f80ba00241674c1388360d3c60983f3066d304e46d805d1072017c4338c1319023d347898f511e6a3d3c0fb8c7f09ee4bb2640c03f269a023263fc17303ee08ea609c05d1072017c7768ee31dde3b7c0fb84f72575236e05f805d00420c1c17f89b31dca0c2477348d591aa0f841e788fb11b62fd636d8bb1a77e49d24e1c1ab09261aac1e6852d11e926ce185830f1e8d23e64d3896f06a6239a47ac0bd018211cc2dd88818e4e2fd432c487193f20d4c4c143cd80ba3e847c9882307be126c24b8f9d1f4e3e2416e83cd0e0a1c1c38a871105c625bc4d38f6f09ba0d4c19b88e6879b01747c98fa1092e3e2424d8f9d07be208c0308f5d063202f405785dd0326224c2c689a9079a09440f187ad89b61c2a360c30b064d0026060806100ba008c986800905e5094e05e80af0326094c12c81bf03c2106c29190108d5705044e5463190a24a5c93a45b780c2460c5d891808957459c2539164881747f42539200835706ac02e8f050816112683f84a72101102e02e81ab1e0a420c02f902b0816174c840819902ea129483b8d4309ba40ec82281e908923ee2205c141035642142888493018202bc40089c70a7218fc4e1840b0b021ebc4cf440b9002271c36b86f110ae213c205926d095211642ab853b0a8a4a4c4cf4491893e127484641ab8356127c3d7908f0897030405e85ba8893070c43a41ab8f5e01747858493035611244c48f088893017402f8ef709563be42db8f08801b187c9c89385092200342258449014a0ec41d686218de2186e1ba884e8b6f05cc2b088928957174c214cf0909363c1a0d5c05d1e16017c77b814103563be4784849b0ac23c1c2e9899e8357017402f821f0331050602e85bd035610a478484290b7a06ac02e81411f2110a62de8801018202f402f85870af626a42db85768283200447a814084670fec47c4141828206ac02e8f5105ba3e8a0a0c1ab100223d46c281ab100209b40a088f5092631fc06080af00ba3e6c7a0853915561a9c1198ab30e1508ce0c98f40828309dc0d58493018202bc030805d028214e421482330d420ba2119c49302822aac06080af0a7212ac3558c7f10021c2c030845500be017421783a506da186c2c3882d1f4a3c8c7ad887112f213fc0fb825f04662cf230dc27700be278c63c84830c2226a4262c6cd0d8215d2255c06104ee01741744429818202bc24981ab028214e41368c7f1002007c00984ab0c7a131422c847308520e9409e442982720fec2148c78895706ac136880102620f6c26284590c3610a62c386f7095610a442c461b919a08b44bf44c5818202f402e85510a8a16cc7d084971f1105061368801017e02f4030805f00ba3d647908f9b0b0e15ec4d488810dd626cc4a040ffa5ea1e5c59e83552592188430d80ff02020abc1ba8141109e1bc445542cb89020ac2115c079059506ae31881ab04da124c3d68499093e304c37b885110b2208494b842d0b9e166c2cf82dd18fe2004030805f1a4a08ac3f284c522a642cc1ce863d09da0e941d58c811169131606a821f00c2017c01c84c522fa464c85b8b67099e07dc033918b0ef61cea262c28b219a439426784ff0c3e436c2aa8447098a3a0c3c7428b84be00e406a817109da019c1d6873b0e7a0e649878389051624fc1584d9f80be46bc8e190c122be133c27f91bb1b3b01f428f422b81aa018402f822a9a4b035406080af00c2017c29c822ba1be46348b5817103ee00e412f806704561cec20d930f1a49366e17191bc9a4b01848c6805f21be13b42a1c2b10756150a659c05f21be02f4057816902e245141298259037e078420d85232031304e40089fa936f47ac3f291f28f5b06ac40087ad11eb161c2c488ab026220462cf88cc8f5b06ac318826d092631fc40080c1015e47e429c86a9236a1eb4408913f03262acc31e481180c2460c06b805f21aa02fc05e817103ee13b445594690756366a3d6c061230647e435491b501ae017c86a80bf017a1bdc42b8859081610b425485cf007605c40fb84ed0b3e51a41d5822b0b26472a3b0c9a90e4f1b9c4404631899a030405e85b7240518b6559879504b1133624f8abb242106ae0d584cd093e42422e6d297073913360d5908488ab18c4360862c835709b42498801018202bc0d5907f0a721f9484384550b0e15ec3d789a888ab173483f86a920d2035c22a859b136d115601c805f205641fc37b8859085a173c0b881f70b3e50ac39d873d0ef64eac83e808b09a63ee20d5c26d092631fc24c849f211a002e06080af0a721f940d5806120aa41ec30f84ff0d1e02fc010845520f2111c005865b060a) (ReplayFast.packedGroup 6 0x1aac29681ab0e3618742398493110201b4145849903560e9441e88f909061fd41a9890b12f225cc3218281073621ca3fac92113a61b06140839d0c1322b4304461d90ce183624f84cf0ba23f9c80b82dd09ee147c7f645d181ae127c01a808d0e9218746e5806702e20b74892825f1072051415744a9815212a424f8499000202fc02f80210e16136c8f790cd0eca174c26880d7227a47a40fb866f09be13dc17f900d0d824682254c49f09321274000849300c2017c906918d23d6437c8de85e10e160b7406b81930cce18348b58881007219bc2709019061e21c441c428b83561aac03680a90002017c145840b0952129425391e121a60b740ba85e122ca064c3d5870b05c646cc33784e110f20c3c80744a988160004249805f21aa47e425180d923c60b742f0916703261eac01c870b0cce18341718881236a20cc33784e123ea4044277880885172354900806d00be235486a86ab035617442e9913f02e203540a0828b23c600ec033805f21aa174c89f81f702e203540309183017e02f43a083b90476106c17191b509da10741d58d968517017c46a90d50d5606ac03685d10ba644fc03091830a22116416e84a922ce1fd441092970515235603684a50d5606ac2e885d30152000446a914123ce240426d870b12fa34b48e7497d80be43640fb817101aa0184a3491869203017c86c81f702e203541d5805f21b20184967918691ab01b435581ab0ba2174c4a8806d094a1aac0d585d10ba602a40a088d52276017c86581f702e20354030917b000213b41d583af238a23d420d842704761c2c3c084df0c3a505480548f5817e02f420746c1806a1b0246ac6ab035601b446a85d091b70d4c43c48d5892623d2439c9f506a625fa3fbc0d700c245447f88039061e1fda41ec3a5003e004c69245d1815200048ff84a5094e47948fd85dd0f561eb2054c0a9107a21ac2e891b705c6480a435c40b05c646cc25391b4907b127424f82c50ba2366c90642c5a4220b8c8df40a980c2017c06b80a9093a126424f82c5079a47bc90590e124220b742eb916d228e137401c81f71072406a1e6c715017e02f402f85d50ba2451486f84ed07560ebc20b91d4858b463c2e8918c8153018405491850ba216da054c0a9058a035c1e691ff22ce174416e840a879b05d425383cd0903080ca3443cd8e2a02fc05e83cd082e0f3c45740a9858a035c38a80bf017a02a4240886b02ea129c3a783ab075e105c1e6448190e6147a162c05f21aa435c25385d121a502a606b871501520b1441e8481130520f638a80bf017a20f4435817528d21d3c2d683cc90d747fc2ea913e907b017c85185d521ad120606b8715017e02f402f841d079a105c1d584ed0e9e05f486a43cda39217448e642c58e2214544fc406d8d5606ac249805f00ba0f34162806d09023e442db8f8f1e3a3e542508f8105ba3d3412f886b0e2a1c442ea82e31e763da40b980dd115e235420e883d0a2a25f246ac05d017e02f421dc43b1ee921ae02e82dd1e9a017c78e8f8f0bc2064c3d5870b0cce183417188811ed220cc270866f01be3e3477684ef007e20261878871064d120602e83cd058a124c030805f10123c8c7ad8f9b1f4612542788f8705ba3d4412f886b0bc2064c3d5870b0cce183417188811eda138433780df1de600fc187848110e321e40a388e690d7018402e8f5b04be3e8c02f8f23017e02f438a85d505c63d047b681f701ba20f47bc841707560abc6e58873272120f60fb83af083a0abc43592c6901301741e682c50926017c24d84971e423e7c7c2856110121c542ea82e31e7e3dac0b988af017e02f402e8983083a0f3c20b8f769013017405f80210bc21eac38586670c1a0b8c4408f6b09c219bc47389e11de11eae0c9801f00260e940f1813c85a30d74119c3890f5506de4048f9480db1aac0d583cd0ba60b1405f80bd00c2017c02e801f002608cc0db806d1f223c8c7ad8f411ea23e1c0fb80471f460b8c7b680db05a248fc1d288391de6134c0f3871b1f2e04f4183815700fa13dc1e792bb081e10747bc483984be0c3c240471b815e004c4f44481864e023424087491b960ac2168c05d1f2202fc01084d10cde137c7cb82ff1de613dc168406d828206ac35583cd046606dc2e985d1058a02fc02f805d004220e478e8f3b1e9a3e040b980471f2a0b8c7b4806d0e1619bc26f82ff1dda26cc43c83d711a901b602e8f9505c63da406d80611eae017c78e81f71e9a097c1d2806d107a06fc0f38eed11b61c6a41ec05d1f2a0b8c7b480af003e004c09e809f1dda0c3c46a406d874a1c24030805d1eae017c78e80bf017a007c009815707f625ec09e8f2d079e01b42078f749073174c05f80bd00c2017c02e801f0026125c7aa8f1b1e723d2c7c5825f02e607dc1718f6701b620e491f83a5107a055c1fd897b027a3cac1e7806d081e3dca41ec0af00ba004c480830f13d23baa41cc05d1e9602fc01084d10cde137c7c182ff1dd613dc4d9803f064d0b464d98326836f0b7416b8c81074e225c29685d3058a48fc6d081b707f621c448041b785ba0e9c05f80bd00ba007c0098021027a15440b483cf0d9a06dc30782ab06420cac2078da505a2202624b8f8a85a3018402f805d101108ce35581ab079a174c1628141017a004c01084cf09ba136c4e1923f074a304c16882d71902)) (q (ReplayFast.packedGroup 6 0x168c411806100be42dc134c5651355061e01985a31046018402f8187230609a485a41878066002400680030002168c02f818721aa40ac85f84a5064e035c86590d909b60b7492090b12146133c01c817d03f64344033883b0e75061e01980090b46208c0c391b504d3157c4d5418780660814004800d000600042d18493018202fc010818702ea05c4840913f064e490426d842f23c6063c268875f202247d427c82ff0ece0c2c8d14187801a035c01982050012000c2d18823259e51a41d583b1075a061c2af889307c20f5c4d4929b1221061e000908123960c9c00585dd0e16064c21584db1116061c351842e830f19bc46d88a6801702fc05e8715082d000e00085a31046124c06080bf017a02bc030805f0a72061c1348003210246d486a918301ae18f410287ab227e05c42769469075632dc8e54003892609a43f285a31046061c06080af0a72000405f805f0042126431e800b0f5612a406b85c30a0205a403283490e360bfc30690a71f9642f418580028c1b168c411856502e2239c7f3830b2259170e27e85a31046018402f90b72252159416e886d0a3e454a280c0d70932168c411805f0876429c86681fb05ba13748598fcb007220e221dc4fd040a1594436843a8953126489882dd1b3d10ee06b835f03521cec96f42698b46208c0c3806100be017400f801304d20ca484891c121c6133c26e80d7040a482480e883b006a0ba43a2873b01160e9c03381bf02d204f2134c5a31046061c24980c1015e14e4347805f003e004c84091b521aa10bc06b8205099e13748fa901100fa13e441d803525721d1439d808b061e019c0df916702d2494a0c3c493093e26240c3899f0922170c84281932281061e2bd858107c2271a006c269001200cc2d188230926061c0068989032610ec2ae8491095110ee02f805d0d55003624985a31046017c02e8f6d1f223c8c27e82050aca3e8c436805d00c23d6c02f8f231f220be406080af0a7218f43f287ab1f4a2e547a089a301b6190400689a8830f00cc2d1805f00ba061c7c88f230aca2c0a0c3c0330b4609a40048823030e187402e8f94830f168c19380c100ba008c0c3869b0c7a4c3400393b9059d061e2d18327104602fc02f805d0026008428082e51ed23c742af843b0e16177433784df11ce23e417f81871dd910ee05f80bd00ba1bec38a85d7135225bc79d858d083a10ec44945018b46208c3064187830e26ca193c7070f561772134c0090066168c411849300be01741348eff1e0a3bdc78484fd040a159424b8f0d1e06136c224896f092214b44d384dd06ae0d4c76e832705ba00fc77d4491892603040578539133e1a3c2c38c171351112641180c1015e017c02e84290a72262431e8431033110a638a870b08621772004c05d001210a41718f0c88530024214849f05c64242214c2e3210906ae0d58491089106ae02e84291e09002601980090a0206aa2e8c5c31e7d14062e887070b46208c24980c1015e018402f82d70f56177417185390d421154280849f2322438c90985650c3e268a280c42f099e017c902916921b245048fb85011b39174638385a31046124c06080af00be01743d585dd05c614e435085d11f221aae78e8f3b0abe170c4cf45d180c211542d1882300be01742548f231eb62e542b289a2895301742ae899f0b863d12004c009035502a602e81411b0a126c7cf4009806602a421b80090926030405f80af00be1a94171853905ae0ddc2eb83070ba21aac194849f09ba4524871916f09524072355c0330b46208c02e8fa30c3b00cc306c55d1355174602e8f95085e137402f914122d2436480a84a981aa05c401c942b28160232217d1e7094a4802194c499093e47c2054c0090b46124c38580a90bba2aac0d54141893e0502145c5a31046017c02e8f411f363c8c2e28565133d06ae1a7805d05c606ac264828b10d63e3a145c49f1f3d06ae6c2886b0283127490640a980121c2c05f80bd015e064c21a82590bb21a94036c66f06ed00ce0a081ab0d5601b4145849d093e00cc05482e3241902a624c849f0152000416584db0e161eac1944349803e004c1fb83fb02790ca605f80bd015e018402f842f05ae0b8c8b791492322438c01c80d502e207dc033873b0e824c3c1dc823706520ddc35092130c3e1552194c32912f640740e1912085970b8c8f8403380da0a2c0d586ab015212a401987ab0bc100ce0d586ab00da0a2c254849f0932018402f87ab006644f4866917d01aa05c40fb84ed28d20eac69691c6806706ac355806d0516127c25487ab00c2017c01991492322438c06a817103ee13b4a3483ab1a5a476a019c1ab0d5601b4145849f09521eac02f8349214e430406a83a505ba42cc01c82cb0e363f2c187800380be1c6c7e58061216e02fc05e802112f60bfc84d90bd03ea070c019800311620eac86283f5081d0b2e02f849f00c242dc12f80d5017a007c00983fb12f604f484d816900f207d4a15873b261e0b2c1af4349835601b4145849f0f56050405e834922620b7406a817103ee457ca158741077208dc4bd910d038613748014349835601b4145849f0f56050403080d70ba244a45b382dd03ee454c01c80670e820ee411d841b083a45d405f80bd00c225ec207910307560d222e8c06d0516127c267861d09ba0c1c30685d100fa405a30ec06d0516) (q (ReplayFast.packedGroup 6 0x6bc39d873d26464eac0a791cf085620141959202811b0abc07b816d01ae00dc05f80bd00ce1cec39e932327560b743fb814f011a401c7f5842b03e50236010808d0e3e0c1c185832705fa455a195c20510750abe06b803700be4354253817b21a6019c86c873d275613747e4808d061e0b748584089861e097c291808908361d242588dcb106e0abc1ca83ab07c502261878088864f017c858916101ee053a145c4ed000508d61a9842480db08d421a806c84db479c25191fc80db02fc057866700d908d6171843500ba0b9424980bf017a02bc030805f003e102c136823504ae0944392852d02d2493418d83cf036a103c3b8918721b246943a991ce846b0fec11a426d818202bc92086a50a7108d60df840b086a017417280bf017a02bc030805f00420ddc352852d03b22acc0b483cf05fe103c8c390d9234a4474a1391ce842f102c26e842e8397079438540a38146072c89782e32281072e00180a3089602f400f81cb037e1704001844b0146072c0df805f214603dc08c887f00c2449c0d7873b2646053c89a87432676035c0578013013e0c1c1ac841b22820184893887f042e0b748914217817e02f40f9c5ad0e9d072e02f90a301ee046443f82168147112c02f80a3064e072c0f981f721a6129c86a41f38896000c0bb803700be08d486991b301ee07ca11ac44b000605dc06a803704da0a2a0e5c1cb04da112c193800301aa00dc11a832a84db16f4136432b80be0b8c86c41cb864e028c225800300be434c07b817701aa072a193c0a3000602f400f81bf03820c9c0da9118864f007c0df80bd0006112c25181b5038205dc06a805f0a32426488a911d03ee135c88b82e300fa13bc8858325a5de06ba11ac1f7064d07ee4058566814702fc05e805f014607dc0fc90c303f6109c20a41fb814607dc02f81fb21ae112c001817700ba0b9408c8235247e16fc0cc84df048707c443a423580be01741728493018202bc29c863d21b1028e225800309260304057851f0a72028c11a805d05ca18f43528177006e40548dc84f3281606ba11ac0c1015e124c29c8aab09a60174172870b0c7a1a9434f920502ee03548fb91b90ef6189a051c493018202bc28f85390896000c11a82430d521a3c0bb80d5006e02fc05e805f00ce1cec39e874326464eac99d84f31f924004051943506c20eac2c99006848708d4225800302ee035401b80670e7a4eac2799014846b030405784930a3e14e4225800302ee035401b80bf00be004c01084dd09a60c94033873b0e7a1d043a1890507724cec11a82430656027c1fc82ff0556192420e90cb01ee049220ec03700c2017c8c390d923ee469407b85788487035412186a10d5248143bd91f684871a3c06a803700c20174174869b083a090c8bf877b2311090e06a80bf015e004c010835d060e027c0ef82ff048510768d8807d0ac5090e20d817701aa10741ae85c3048643f22e1c0bf017a0c243a785ad2339158e030805f22e642fc8d6915d01ee1fc4421451f8896000c0bb80d5006e147c2b187808a3f16f4225800302ee035405e801f046e06fc28f85c1836a14622dfc0030896147c0e68177023216fc26d900b094a40422dfc05f1f920174172923f2026066480888230abe224a28fc4dd09db04642ac4325815e06fc009809f038205dc06a8037017a018402f801f064a0cac0da911721fa442488a91012132110ca1580f70a3e1cf2225c05d0006112c2768f9084db171413645798886147a279c1cd09e5147e03d826306a913ce067808a89db017402f8f1d02de046405e801f09da3bb42798f2d036a075c28f44f3823213cc2bc87af133a06944a645798f5e22fa279c05d00be3c740b780f703fa05443b18905261613b47768119037e04940d680451f02135c7c685991f2613cc28fc1990a031ebc44944f389c2017417280c1017a079438585d50f5e16ca276c05d00be3c7407b8d431e5a07f42df84ec8897017402f8f1d0ab63e442af844b1f2513b601e867c89a31b0c2a944a98d9a155a23ec649138110de2bd85811002271a20bc70509d50ec62d180c1017a017c02e8023003e1b2435f82c9261a1ce42bc8565099626721a4c3af09d90c9e0b8828b8d7a019a129c8570ded06ae21b8746830f0fec12840ff84be0aba019c2ef243500362d289aa801716644ce40098db21bd2001c0330b46208c030805f00ba002400181ab001a061c27e80a901fe3db47cd8f231eb6037c2b2886d05ba26e47a892c904be0abc1d583af1ef2094c00585d884a702f4057828b0326362a07fc1870152168c411849300ba126c2ae80ff1312267c0c985d081ff208c07f418780ba168c411805f1f1e3e4478e8f950b82157c4cf80ff8bb2176c37d819313521634449400d8b46208c02f800d01fe129c86981750abe224c1f081931352176c2c3899e81ff102c2d1805f23f246d486a80d909e6081416e84ab007203fc129913f0b8a21bc28f40ff817a02bc2ec85db0e2a064c12881bf03c2404403b830f285d00362d1882300c2017c27e8141093e12748c690df237a0b74102856501ae10ec8b5886d02d2019412f8cb3167a176423e86fb01fd000e00480330b46017c00680010006061c24c849f06920ec481790c1219a438c19380d709b60b7492090b3214e00e426e81fb10723f2a1d8c033030e15942d18b028693) (ReplayFast.packedGroup 6 0x464030800b093e12740b68001001e02a48c68045127a0b8c8de80d7035e1cec98782dd22d61d3c12f8542808b0004036800b093a127c0078061231a02a4001816d008a482c0a385e11b3601848c6816d01ee035c0d7873b26464c3c16e814f22d647543a7825f0856150a0a3c06d093a127c1e6400f8006002c0b6811900be017400781990a02000c005816d00da017408c805f001e06644328499093e11fc0a382cb227a1d9406a81f70649051e036847f0906000c005816d00ba046402f800f0332219424f806109ba051c7f39149225203341719131035e1cec987835f029a0aca0a3c16d1a86017408c805f033207a443a81cd03823f72051c05d0232017c0cc80bd003e0fd40da888510ea22540d28944808b168c2b288231125003e00780010ba6208c001800b02da01b424c849f23de0b2c21d8764801f000c00085d30b7a01b4005816d01ee133c26e800f040a13f42b280a30ed60fa42d5400f80da000c01b849f00c248448c7901b240e0b1403b8447035e1cec42182dd22d90006001800b02da01b400780010b461594411814711250006036800f008a002c24f800302da127407b811900c2017c02e88011156066410f85cf103a12340c78001015246341ed897f05c646f40d7873b2646053c21140018926000406080af0a7218f4266418f843e10c44bf842312ca10041e78940808b271c0c78800801f124c036800b093e000c0b680010232030405e80af00be01740228aab0a72003c44c819903521a9c31e843104ae4a541fd86f7122e23b44ac885106fa4a5c1cb828108f906a6036800f031e1334005418f8b461594411899e801f0114036800b093e000c0b6800f0652137480e80cd0b3e1a42007c0c1015e124c02285390d1e000c005816d00da127424c849f00c21aa4007876522fa26dc0d784ff0c3e1cec247867e801f01b4005849f0dee216421680c1008a000c24e8119017a13743d785b3001e159423f901b03e6173a022c04502a7017c55d8576808b01b4005849d093e030405e800f0aca16cc905400f8006002c0b6806d093a00dc24f80f70232017c02e899f11261bdc0cc8859043e10b42e780a30b3e254a005c06d000604640058561001e1ebc4cf85870926051c4c4400f80da002c24d800f000605bc2b081190f5e046405e805f00ba224c4ce8199048e22fc4da894c801f000c005816f00da158408c800f008a054c2e98247104622fc2ce899c82a71ebc4cf8587028f0f844d4404580be224c2bb85a30ba6051a007c16f0ac2046402f805d0332003c26e8d430089051e44c88010b0e22aa022c11900ba24dc0f48874801f224c08c87b68017000c07b806d00ba002c0078f4103ee051c278847f09ee3e6c0a88f970ec6133c9d58f87008a13cc2698ef2828f002c02e80030232017c007819910ca3d040308f5b00da051c1d583af1ef23e8c0fb805d01ee030405e82e31eda036c15681a90772156c2b283df0b7202fc05e85bd042d051e43281f700ba03dc99f80db1eda0b8c7d1400f801601b4001805d001e02a47cd849509e23e1c0a38153031e03dc02e933f00ee01f477984d71f2d063e02e800f1f36000c08c80c1017a08141318c14828f0174036800f1f36000c07b800b09e2051c0308f5b017e02f41d583af1aa5054e02e80df05c63db20a3c06100ba3d6c21a842b1eda3de406f83af04064cfc43283cb10d1003e005805d05f201b40018493018202bc0078539028e1c4c2188ab6828f124c06080af000601b4005800f0a72018402e8f5b01ee02f412b81bf028e3bcc01e818f0ab6054c3b1876927564b2404580d11eda1a845ca82d70aaa3d420a9c05d00c23d6c05f80bd029e08ec0a9418f80ba01b405e80af0006002c00782570182051c77981bf1aaa000c01e80f700da254c051414780ba0be424980c103ca063c7d1400f81ee02f402e801f0b7a174c4118fa1040a13f42b280a311261dac12383e9117e169c0da8f31038e166477984d31f2d002e00181190ab20174001816b1e8205a40308f5b05f201b408c8493017a02bc0058f9b028e0964559843908563de41d7870b00c2017c3338553001e1b0c36883c0828f01b42498003023205a402e816b1e82002c06080bd028e10e42ec82638f5e16ea0a3c49300da0174001811902d205ac7a0800b1f3613c405480bd015e09440df826304d21c1417186671eda154c3d780df246a138447c8ef3028e01dc01e8cac84d301b402e82f90e16175441182691f41098e0df84f100c201747ad80f7017e02f401081e503b20fec7798f3105fe01dc01e80d303fa3d941318755056a08ee2d68f788017017417c80bd015e133c26d8f970476174c92088231f4210a42b2825103b2002c798423b89b6030405e80af0c5a14e210bc593047507ce01e807703ee13cc067872a814708142b28150811b4fbc37b406d8146112c001805f00da0a2c046880f236a129c8d991b909ba4004066803703e61cf403341f3819a017c85f806122e600dc00f93ab01160b740df81c722ba442c3a78835075e46a2046c4930516028c001844b006e035c157816d01ee023410b84dd0b6e06bc39d873d0e864c3c482933b05ba12ac12f82b10c3202f4057801308e604940df809f060e0d641ae841b0d1e09441f08658811b0abc07b816d01ae02f4030808d08164054267918723ee)))) (q (q (ReplayFast.packedGroup 6 0xa3c14e8030904b199c27542538812094a40ec3090cbd205e40b86f68af31b6c2bc481b8de2205e91589c886630dec198480f813207c2405c2810fc1202622c8750900f118c2a8465f8bce197a402c44d104d1fde1bd87f5850223a2120c2410d2d1f0e1a9921d0f8610823f8c59b17a51db694b876c8fdb04e43e847e588d219021f4c3e900211f861bd8b968fa702d42dc47c38e661f6a3d5c11102c51e7e25f87c28f3b12fc22c84e28f0714f42d2926a8efb0d4c34a46478cca191a3bdc2b90c5d1dc633286168ed708c421247698c920a8430b476790361bca23bc66b0036026423b842e8ae308742b840bb80fe021405680bb10c51d96000888e8ec717d414886148eb304ac2ab47558bd619cc32f47538db61b645dd474f8c5e18a415e86888e93154438287e08e8b1d1451a858517d11d1e16b843c8e8b162c2be8a308e77162c2be858714d51cc605680b704b22152395c72b0b0a1634681472b94de160453c472590e623ea38fc517243910be21784e88e370d4c21046bd8db21b6c61a46ab8dd20afc2f886390c551a8e29d86bb0d451aa629d85508d474a3c2ab469f8a8a1e1a25cd3cf09711a6e01b8bae8d231b6c631465186a60a04328443188620e72342d22d10a21ae462e439b85020e6c08c86850d0f11642ac4685850220ac24586838d6e1f4a33fc051013d19f636685508c8304c42ac463d8b3e2ba231acb450c63167c6b7462d9a9e166c6b446278c4e352c2ce8b308c4f166c2cf8b288c43026423a84ea8c3b1874569859d17e118762cd859f15a1186e624859b187d183666b859b19c51746583859b1611173e91085508b8b11642c945c3a4561bc22e0c11924e916fe674859f162516de2fa82910c2116d633285f10c6a183a2d9c5eb0acd16b637386d28b570ae42fc82748b4f233c1ce40db81b636222cac7310de5164e412890889ff0d3c27f457986f618822b3c4830b021bd442b84130c45158e2f286d724590ee629683b887bf19c41ef86b08aab22b41ce4543a82e1aca293c6490d65148e06182508a3f0a041c3c3872445140629685de89ff087c21244fd8a5a1ab2279c6d70de513c614084cd86f60e5a264c50b0c6512ae1bd84aa89630d3c19744ab84ee0e5a248c6e70c51123e285868c870f0dec1c3447f899e140c2a8847d8a8e4c32225c58114e111262818538887702d4986443783720e641bd8c10864b0fcc192435d86ba1bd2218d2990ded10be986850309d510b61168a148857100440b442980022652213c00113211076015802d060a031c986436b818603141b5440f83361e0a205c70f0e150f7e1a78424879b503437a43b98e221762001c5eb0dae000a1d8d27707d50dae182802f2619071e36b81c711dd0d86078853886bf0e1c37b408d811a10921aec5cd10a10cf63f684248657030c12c43298f0649dc1f243278906188a192c369066d0c6631c861085fb113c1cc42f38c62488a153c477054e1852165c20901910b1632486108587000448742b58536185a159c00111790abe3228454855b01c40cc428b816602c4182802b036909be1b5833684db162c4d04269951a27b20c3c511030d00fe01f871e84cb0ca4217420184022712069c039106d022e069808a807b00f427941858416061210bc07900fa388470f807b1c2e503c70a8c9d1c561b1c35f8216842706ec01692d5018a4c3410980068047008405f8305003e02f439c932f00be0174164826501fa0b9401180c1261a0bcc27b8c7f07620c642dd855b03fa001c96e938b0b6a1062133c2150145098e1fb88de8487257411dc07900f61e0a10bc61f0c66279a0fbc281062907ce42986f283b3038c2ca41cd819a149a0e3c77d0de906be34b88190ded001606b800483530d143434005800a1e7a0c7c95f2221061e24e826c828305047cf84c91f4505060a0840a80cf00d4033414f842a1e720a3c6d308a604562fc8030815309bc19e4067819a201c03340a3822a1ce2044c267058501b634180c70d0901561c4878e808b015404f40378dae179449a86f2801f1794001c61b0de50006030805f0926000c0368001001e127c01b8499093a42dc86690df21c613741718fcb2182033402287e521ca187c16e90b30e3e4c742aa404580be0184000806d0006003c24f90b700ba0b2424e90df0932433487182e3218213747e580cd09b600dc08c804521c2174c91f8199214e0b740e681770eb242cc05190c501120f4447a404580be003c24f8499219a017424e90df09ba3f2c08c85a3008a066485385dd039a05dc3838242808b003c24f805f093a437c24c90cd09b6017416485a30852208c03090b721c60b8c86084dd1f96033426790db006e02f4057924105ba42cc187804504a206fc1fd81d90112239c84d8643090616644d8404580be003c24f90e30932433424e90df05c6430426e8fcb019a133c86d84f700fa05a40d7873b06be08046a1909a801f017c02e82c90232124c05e80af1e46126c24b8f211e363c9c26784db09ba0b8c78f8edf1e2e003c022882308923c942ae80a913521c3c2ee870b05ba3c4c18788e707c2061a054c05f00ba3c8c05e801f0b1a224c4ce81990b32091c0da8f0e808b017c02e8f23059204642e9923f03323c4416e8179039a3c4c43a830f07f621e2007c7af0922157421b400b82321eba000c00300da) (q (ReplayFast.packedGroup 6 0x5401389af122a04a4461859b1189245648a859b11c22462462c8e1118926be2cf859d11c226ba656c07f01022a32647c47312e5320613b83188557005401382aa90ef0fe409c887685570db41554ab78e0e1cc228cc519156d2bde57b8c811dca0c247744c8186160c347a44c7f8292408a042c08500fe139211bc1c3046d31961e4856895ef3b9c7a3830f1ebd12a623984a901a10bf64848593104e1adc17e45c38b86242257acaf7191e167c57a4af78b3a166c57b4c5d9656167c6a645d18ba2167c2ce8cd4848b091460bc1310fd530562fa829301a1304e2398bf19b2a11fc3af437f87ee0a5c197411f86fe047c1cc4be9897e19723eec8210fba31725e1c6db277e13321cbc6b9072d207e12685dc8f17207c30046ad8db61e2a1acc3590d591efe3df8a9a8347037c0d14bbb8dd20f025d7c37d05de0fc23b3c5eb0ce61d9a258c4012436108417584b096ef002c1cc46118bce1bcc428884f0b2611644d044918c8a1242270c66b2545121614d866d0c210d66286848484c313840e5423381ae098401c830906b208cc14341598a8a1bac0ac85748a4b14942288006879715143d7855100b20f2a2b9c5450ae52cf63d78b3180b21542594c66b0c2d2c4e29684e292f7020c1a2897a933b1b9c3bd899d00612c0e0fc80dd27a12b4e1a2830495a3486c2008bc28d771aec2b54abb8bb203c42ee4ab79f7241140e1903a9567206434b4a93952605f40b890c095273c5c0b98f6c82a303f40a847ad8f5a1782546c3f503d929e613882fe94df0f4c28e4a6b8f5e08642a9854902c106660cc8f3102e2426a39fd121093e3cca1e5c1050e7d06660be81731e1d059e3d787150bba06642a983cb04320446088816693db0e041f649e98432059202dc05b0062119c4db40ab84c20c2405549e18e1e17824e3c0e904b127160b281630162005c039435b86b633ac534822916290d6e1ad8b33044e2a6a1adc231045a286218cc5f1063103de9a2835b0a7e03da0c4c1890d0b04140b146838d0a1ad434146858d0a1bca4e1c0d716ee01aa4dbc05b055526762fb862e90831a4c420860084ff09fc1f2456f8bce102420f899d0c0512261f983710e2610f20ebd2550add06d60eb8209036a007c3bb4205840a157c07b444789ee111c24442af80c20aba400c9b713950036006880093832004372800c93731bbc1f149b78b3626ea4dac6c3252126ce22c8511096d26c624c91ec934f195417446958d2a206640c86f293470df41ba49a1a52e0df43518374933f046494d47f98ff201aa1d9c38108020eca4cec65f04ee0bac19749918cd21c4c1b886ae931719b425486148f4309c418241a784be069c07f475f813a1d7a153c66f054d034633587a0807f034401f494d8cda25320c2c1050309229603e88a48ef307d43bc433d867a06e24c4c04b00e525fe1fb922692fb0fdc385497b81e24f524bcc3fb244d0b1633282c48f171e2c379488986fa1da6090929c890b0cfc242460f8be222222a1c0c3018a1a22247c4730cca1c4429685430d5a16d424784e28b6f1da433286490b6e11cc232860f0d9a155c095897312b200c24b9c07f010a13a24b7c2651f4525960ad857489f313e42cc8d4891371ba415f862e88cb17cc23247698cca11e43b448919136161c2c588909137226c2c6898a92bf0fd412681f092b300044cc495390ee04c4398494d8bea0a4c308432b81660caa4a2c2090e7124f6286868c91f323e467f4367866a0cdc1b38304926b04c412385dd03d2099c2a9412987f207c40f6812912690c4617783108c0f151430349378612108229ac4670a6924d604080308c77083431d825892431c1c0f8426984d2465c7fb830f22a9242e042890a84232f3c6018c0516a217ac177866281170ce418040418082022a086c211021a057a48bc02303da07c40408901020e4f3402c80071217114401848a3921641244518f0881ef03dc0a8490f86e20cda485c9051e4605dc853490582d605b47a04901805e00ac39c92eb018a14969868006836702c42924117836607ac105811691db23b45db48f9997210046334895912a41ca47ac6e911be1b4a39dc40119691cae39d872a91df044436948ed9b220bbc65c48e7871a0e3c01848df87220e4c01843e7a34e476c1f3912091b7241c1d4838d006100364e5800d13752356375854d07261b4a467d221006204ac2a948b1813a139a44ac895218922662008a58912b05b47bc47bf95221694542415d82ba1efa445c0b5018a0962442c37d06f6303a049c09303d9169e14085a68ee71dcc273488197de49ec51d43318db60cc243fc53b251521e6373862a8c1318241cb472f8aea1cbc2b74875984a298c0a48ccc90e71b6c632487188d214a494885590a8e21c438284eb09c6078492a85da90e317842ec81e124aa1392437c00111c921b617584bf0cc519762f3865c90d714cc25e48698a5212da433c459006d0c9e3398326900b194c37e4317900a0c5a3b9c5090ee52196371870f253d149605a85ba819314bc29280c890c72a4c2c28d2a908715f42c58a7a8d071a0c301483d8d9a18ba41dc6e70da604562fb8114814f199c23480a68ef717e43bd46a988b21aa241cc5851535181e373814684a7094c301433185020cc429d828106f60e5c3dd84092736181a41bc5470aa520d623185569067) (ReplayFast.packedGroup 6 0xe643da8d191b6e27b22b8c035032a07f41fd83f702aa1b6c20086f310a21f1c4f68ad9034a2fe2293c29b06da1dc4357894d0a4e13744d741558db615c201ac03507f605522d7c6e507f60fdc2a28a948ae30e0494d44818b5e057220acf0102ea40a20ccc1731ded00d61e781fd006a0fec1fb83d103310f2e5fb859d15ad0d1e501859d146506660cc82379bca2b620ccc7af023208dc0cc8a18846f06e411b8b490b1a1c8458e4237889e216c2ce8d63133a1bca0ffc227191a3be20fec3fb034332642ce8b00833b16746494195833a0fcc1fb83fb032a1ebc08c81a115de167463641a186fa32bc66f899d253506761fb83f307f603360668acc832b1514597418d921233ca052c5dd031a082c55d4035814a00d43838d990bc1055662381518b3a2bb2067c28d053200c2033cbd7162900d605283fb07ee0fcc18383cb0ea2133c38385710ba61ebc2de819509ba15140b4855b006a220c0ac8411019e05540a88f23214e070c0334155a68a495c3c08741046e1ca47a040cf833a3f9c7e590171de64024808815101aa13dc9a284811a5a3fcc18e8ffa806b13740a7909b21ee447c7ee8f31019e00d403e8f3102d2156c0ac911b082213dc8888155068e440c16a873e833b07fc0fe90c4819b16745e940a587f60fcc38387d91bce1b541fd83f707e61c1c2d792d5082a17843c680a5019a06662ce8a90819b089c0908ce1034a40f42a28551167a013409e8105033102963c68707082a17841fd85af25aa379c36a855b07ee0fcc87b8079034a06840ce8ce1152204840dc87bd0a8a15441e58735099e1374853818322863f9c0668deb014a0eac2008dec8f1b1e3436a4ded882244da6f5c4f7227d105636a83f307ee0fec6f384150f1b167464c44158b5e148c20a92d50f1a1674670478d843e151459e87af023249846f59111034a1e345978d629bd710042ce8c471bd31bac4094de78daa0fdc6f2c59d17f11b561fd83f70daa2b6255dcabb04a2177236ac3fb07ee2c041be8b3d0f5e046409e8399020a113c42d88130daa1b9437a8b488fb32aec2ee8251041615da3c6c4230fae1f6494b88530f19378e07182509bc310044f64bd788022bb2116cbfb15aa08b45eb4ddf813604f2597c6e5152b0f2c2ba428b85160cb2114c22919ca2cbc1138a9495a71b3c36286cb0da209c4a078ad30c5507ee36c853d0b4a07ea40fc6db18751d3636c8d288ccb049c0998030846f07d411b45278cca149a127c20f0e99059e1278166867f1c5440f42b58cde0ad2151c3f7054503ce079833e9627199c589420582de0812487c669121d2cf62a28b3c9bbb1afc363862f00d90d9e3348366900b1c344024ddb8db2159a007c6d7001d245e3818916920b05bc482490f87e6243a681c057251108de067823682a307f40a84919832a2462251c4a31a06127c24d84971f09128e2518ddb094a12847c74ddba3c2129c7c044a38946478a531c70f0bb110b609b812b022908a6216822904622c3a216c42d14c5376609a87ae9baf19c43554dd5869e374e28886969ba319a49194dcd88021c726e4d2910d860cea5bbc4730c8116e60a48b768a0b493c28280b10b710b0616082749b8f190c931471d87021dba088c1110e3a154a6e1c5f101a136f624a8dbc856b11ac32782b49b83193c6d545718ae61ebc2a285709b7f151c6c488348a031c442804dbd8bca188a251c4a323f136ee36b803708b213cc42889a1109d36e61408b969b6f358c0d28b489b6b36346c986731b2126be569832c86b30d643594087810e26bc7e245718ae217726d9c575020a1cba6d8c3811095206636b88190d25180e39987ba872f0a044109297072e180a6d7cd211a2215f46844dad82e205cc779460986fa18226d5c46b1651021e04389af215a0c3c85d45238166148a223c40119850d1e1a3844684af02b405b82569b530bbc3aa4da78f220a946a548db87ee0a9446d476d824205fc3b692749b4b0f446294da38b362fe2048c6bf01210c5e18b86029b43199c3d94d9f8802089c3564d9d8e2619a41b886b29b3711d42ab4d97844e26126c5c3fb03d52dde37b817f0e6a21624ddc52d0d6526766c58bf90db6311c36c8d290d6e0f3c548899d0dee214494b8b76933b1b5c6ab86db188e0afc4df86d91a5226ec36a858d1a1a19142a28b3d1026056c4ce4d8b8db60f14623495b8e12256a6c4c02d003604f26c2c52909d535a610a87389aab11a427544a39a06128c7c848418bca21023b4c37b0ed1354e33986929a9f4f8420a4d4b8cda18523c4c3f90f110a8e151813b0751204640889ca9a93138c27480e7013d22c633788b0863319b414d83189a870fd421e433f867e1a841bb4d2584be00e469282890e870eec3a148ef821e23ba696c07b2721086610c81609a4b0364035447d8a1211f2681cd031f0e12748f54d03892a12647cd4cd5967216746a84caf8b3a2c521bfc66906da0dfa630ccf7195e10046304cb798b633cc2008ca899672dfc5b1840116e52266527889914d1323e9118c5a991b05d40bd817d204126be4d7830d06123f1a4d7cfc3061642ba4c4cbbf16b60a04624491981da262248acc8d1876100466948c5893a12547c545ad8a8a16b2307c66b0c1d230e3358c8e9093488c939921a825301fc04186691091007603f80831091005600e807f0052))) (q (ReplayFast.packedGroup 6 0x228a004c81100120034350805d00c20ba425d8897004211ac2bf89b6801b002435083ff000a008c030805d003e004c17482770792000421482c3125e0e1c345815310461ebc3a8813d09b60fd491f4009800a0f6c1ff89ef0182001400683f50d420ffc01182dd015e1c54004870b032a19f2060c4290d42003400286450c9e0f2416e89d9128212f45408c78801b1a841ff8511000a017c02e801f002603044668923102204f4455812107920b740008429084e250400689a7123e278c4fa87bb0e661a4c30f8f05210205d481540c18d420ffc00f8013102204f44008167095a1562057c00500460304057853915561e521ffca3307fd15fe002802302ae200225ec9e30fc2248a1ffc8010afe10a40b3c7af00ba00140b386a100131a2c00280010eca0b0c4c38009079224ba004c009109e1f0436c8001000a1c541bd876902921dbc45e84bd07fe350a350c3d5000915fe40080050e2a1784126857e8d171a2c2c6858111251a2e4478585130d19f639386670cb115fe002801f0026234a27bc277070d02f605e83a8817f04e405f44f382721fec3c444d18ff60ea225ec005043e09343b688bc884f018451c9058867732340cc889c8567134493142af8ce61df20ffc66b131902fe3c480bd8da2155a006c6430c8a2652002c001001a00144f286451331001600280bd017e018422a80c10d1102f600689e4800b003400280010c7e19544c74005801a2044000805d03fe26644f288af097612f440c82af0d42133c05e8811015e09644e5800d0002260c11880050b1615fc3b0400580ba2d9c7a0913f228644c427b800483ff0004191898f10320cea006c00103fe0acc213870d0dfa1b944cc88190019109e33e842703fe0acc05f861901821a2c40880bd015e018402f8771105a096406584f30e4a42e430f90e88e4b15844d544f380be01747ca817521b1109e0ff80bf0c320304345805f00ba19f4279842702fa3c9a33ec811115d13ce0b9817115290ace15989fa83ff13cc15988111306017c02e81ff0f2622ac4ec865505c617944fa886b11f61c9433e486b93060acc3c982dd05c62044455886b044e2a04466486b85661e4c0ff82dd05c621aa44ec05f00ba3234788816f1df121ae40888ab017a02bc02f805d003e004c54082510fa204f42348721078a12dc4d489410a5205244e5857f214d1e4e32b81fe8cfb227454982410fae14444108793096d07fe27982b3000210a44c683d907a20b8c16e82c3125e0dec5cb828111ca2a0416188110eca260c05e80af00be017400f801303fd13ce15984f30c9e193421444f380ba22cc4ac442780be438a19dc9c106750ace40880010dae0acc33e84f30de6216c24688a70eca263445a842705ae0a6c44e886e884f018402e82e910d6109a45ac2dd000206544c648a7916a193c15989dc913b260c02f805d06a62a4c11a486b869e1a5233ec2b3000221ac499898d114e19f4620486b8566204400088a710d61d94237889c914f1954324898c90d720444c180bd015e21ac40c89cb04b2162c118914890d70004239898c9033017443544f3800201744c989d30c9e22ca159c5e509e621444108819114e0acc433894913f124de200893724352b362c282270b7125261e284f310a2179436b89491267017432a84ba8567219c4c18811000202f4057805f00ba007c009893313260b0c1cd88e5159a36540ffc251056604f409081ff11452b36296880093df14a44004949800224bc2a8853b1b6225224d9c1390ab1229e408805d0eca229c32a8793097520662798851104217942fe86ef0c32018402e868f0fd2180413b845913660d3c1748659096e144440c867313dd2a56030805d172a3d6a4d9c6d7000226cc4cc4933900201744344811879e204234ac6d70ce61a52408c81112b1244e08c84a88f1b1e3486348b580ba2d62408c7e507ae0f84499805d0fa2046423484b70a52204436d86f310a24a5c93a89131169269e030805d134d2a061fd809d0cde0cda4d9c05d006e26cc5594a73a2520ebc8534933926614a4519c05d08d212da499c9cb0b3624ca489c59d1225280e334897c905b018441642498f1a4312049c249012526c636c86db1261061e0c38f9f136247f2462cdb523bd061e0c388c51f291d261c0837d177d192e325846f0e921bf24d7c6750a2a1a4a414c6c310510cbea07832e8597020416541a389ea068a419d1f124021254906481f80ee01f47ed47d9a26640140e1910e8f7b1b6440f418b8cd2062a3c6c78d0aca157c8e5478da39a15848ec47818cde36123b8d14d2282187c89540df8bc2083c2ec40ab8dae19cc27987670ac61a5442b80ab0e66037c34947678dae1d9a3a0c58d0b022a0229bc5370d611466241851880cf019c580455b8ab61cac687857f14e51cfe388852d0d66139c07280448e531b442a3854910661e2236ac72b1506341c2c48d30829f099c0a785528a1315742af90c2842b08542848739005a4c32367c6c50d9e18aa022c4e7008a138a357c09d0cde10ba2d7c549027915c62a48dde832b1e1c36680d0806b0fec01a81950b5e189a0fec59d17e506560fe819506fa002c2b8929b0b3a26722b8c03507f62ccc01a83fb0b3631721e5c59d1a8d07f601a83fb07ee18720cac3fb15ea00d60058035032a07f420083810b5e0fec1fb85710796) (q (ReplayFast.packedGroup 6 0x151c45943559086218a158c3cb165a166c59342a995f2167c64d425f8f8205241db825f05621e3c1aa85ed0a7e0dd214ac139017e155c154829493cb058c34285490aa5278e627859f15d527765758b4115862c440198afe8797167c1e549d98b36167c59349d38db21b6c61b49cb88d219bc94887d10a8e15246ef842e93831b0c366874e9377141c344497b87ca1334608432f865e0ba23acc6d712f514ae36687590a7112e6333852b08d212e42754935926a316a4d8c47108c2109a4d5c6e70a8a26a66d987ae8e5f0e1c5ea454b805a152c39749a78da20e3c397498f931e2f124ccc65d19f526561138a4693272d541408c20931f2d8c1408c5a8ffb1b9c3fe498d8a56261e23484b493070fdc334837f052e0db418e833705d20f5c024497b8db21b6c61c44ab89562a022fbcae70b3e312a293c6690a4d0a5614a832489e704e429a84f30aa6152419345ad8b5a17e42fb49658dde225a4accd7d18b22eac653884919e1255e501837f1293327400349458b3e338a4a1cae50b3e312220cc5430831250626e8917126124d66798d7f175a32a4424c2ef10910bce1798c5a8c570454315454d8a9a239a14fc29f03290a862a482a09267119c2a849318e2a48c2497c66d02ad0a8615082910061233619288cc924717cc2fa88b292231e4c2ef490b87f21eca47dc8b30b7123d62a2848091df11bc32048e78dd625923e9c4fd0cce1f4c39f48e58e2219f23e9c67112ad02c605887d291bf01d413a48bf917e00c22fbc6cd0bee22cc2a948db8b0a163463b48b3827622ca469c8cf0aa6154423185ce919f151c19285cf08ea1562466c5cf0aa522fe598855289fb1c4433384fc917b1634684418b86da062a41cc59d150d06ee0dd8d330b162a120ddc57d1071041e08381ba916b1b342168552916704b401848ab91562c7a457c59d192122ae2ce8d22914f2c2c2ce8cd68b8304dc21441ff8b821eba0d6c89703fe225c45381ad0a3f225c28f88a79a1e166c685451f912e147c0ff489d8cce26ea44bc86f02ab0554447cd110b3634320aac155035b06b439bc713049a250a0aac447035a0554618451f911e06b20aacc831a2e330c0aa8d110a3e162c6d7927b14e9147e911842b10a2087c11887c714ea27b4098819b03d6362c1fc8b870a3e2f920aacc830e2219f453a87370b0a342494287af17ca04640aa473787021b6c39b842b029205ac684929d250a2f92449c3fb0ead223e388867d105b21ac1f141ff9636167468541ad9a4221bc44781ff1a2e2f941cd8683035a2e1a0ffc88f088e07fc41688510f8e320c618838113da066c36d8be519864a6c1cd86ad02322e1c10f8d8a911f21ac437cb1d0b3a3432435c877102304e44084791813a1e4241dc715049a350a416c6f30db630c2223c82d183220b42238c68905b320c2008c30904743147bc8171226d1db6113876c903317946dd4045808a3682408c6070aa50cc62f38330810f021c0ba8af6900315142bf47fb864a154a3fac22704691f86578859f18f51f6625f82ef07dd143e2878d0e8f5b0d4c3ec4795841605923c9c0b5018a09423c8c5530a9201723c5c37d0fe9017602e81ee8f132f8c517858517b91dde68a8a710b0a34123b8c46300611d966ea8d948ec3133493a8277023213fa3a5c4590e531a8c2bc472790b609dc08c848d09fd1c966858a6d0b0a340238cca9322611b5620082310e961c7227fc7eb09fe2a02082c3fb020907fe63e8d151a2632fc61781ff17c11a86366889a8d171b34319467d926a04c4123855909ba1782287c59f16350006000850e8597000416546658002340a303c0010e51033e00080ce8b9f0004332442d800210b21acc00106b116e600088da8b2b00046d3424b8002092a08ac001022915fe000883a8ab7000447a453980021e4202dc00100b5148600085ce897b00044bd446b8002181a21ac001121510a600088ce884f000447340c9800203221ffc00111bd051e000814686cf00043bb433b80021c62193c001247100c60008030864b000491041ad84ee06aa07ec6710cb9023e1c08de108021cdc3bc842301fa07140d6808f06e50b0e3388be883ff100436d837d253614842ca86ad0232066c1a9821f1b162e12097c12f0fd5038e13b8324808b14b433383b90bc21dcc07181d9008a006c92a41ab86d22a020b3c39b1705054e12387ea820b19bc04e8334818302740f740af8bca1e2a030c83f0ef9017e2ad86d480bb25140f8402384120754128401f813a1fac0f7836700562512009c10502c100164778160800300141ee8000801317ac193400180260004004805d05c612ea009c4690001003638a926e80030004002800d003e093438a842907ea2044011868b0f5a1d42000c00507aa0b0c00083c9125e10a4004836910de008c00683f5003e1c54009870a803f10a4002800906d2204401189cb07aa0f240d580010eca21bc161892f0b16004e28f81fe801b00141ea8013003e204409e87af0026007c40886a1027a00343e88764801b018400283c91362002421a8013003e2044350813d00be0034498405f80be017400688bf12221da4090833a801b161400640618026007c40886a1027a0024002836900be22ac46689a91246048403082e3079210a46d5894118f231fa030c2d7001100862c285b8801b001402f805d086a) (ReplayFast.packedGroup 6 0x98c1b68669060e00541ca829706fe0fdc18e833700920eb412a812906b644948948f4101a6015407f4129802a098c1b683f706fe0c7414b890702c60eb4334833700920954183835b224a44c48948f41214e0ebc09489850db904a613183ad04aa0a5c1fb890702c600543ac86f110a220bc1bf836d072a0c741688669066e012417c835b214e44c44c1812908ca0c1c4be86990d4e119c213914b228a05143bf81a288cf089c5398d9688cb0fdc1c683a902322864592835b00410eb6334829706da0fdc19b87110f661044003895727590b46334833700921a3c18383ad04aa08a4892913122523d0406980d705a10eb633487b313e6104412e42638dde0f8c1d680150dde098a213d125228a0b5417391291e82349424e913e84c70a6c23282630dda165423384790c1616e4213854f0da60b9c17c459587ee241c2ca813b01791196131866d08ca253430b847911f50eb637783ad07c517fe1c384590bfe1ca21d6c965002a1d64378885708260eb4424886d98b2315462b8009186d21261fb829712ca1bbc32c87590de221444108c631212116405e813b012e01cc4b743ad852e0fdc483816312ca005437786590eb21bc442888211092438c43685e7121211642a8853b10960eb44b782d3232121b6377865907ee241c0b190e312ca34fc0a48aa509064802424c8491085218e6788009199121263ac86f110ae104c69c8d81001235ea421cb35153e33bc6cf8ca4904b19cc6de8d528ffb046405e45278c92149a00fc3fb003d14de388853681270fcc04941fb8afa07ea14ac877052918de31b87fc89e721dc279418b8caa062a40fc52d1049093e078824e820301e440f40f7820203da2dcc2630b711da636d87688dbb035ca2c459584c61652004c6dd001120d6410839b0bce24245ab8b5308b21b644d048118d0a058c3f3c5490aad1ec649b8ca48e97286c0198a2a8e83214441788210bce24244e4873f88b209dc3034015802a26e239dcc5707362d8230cc4ff04ee25ea303c10510da1d7a21fc45b0bd218021b2c2fb0b3e265217dcae304622812151c6f710a24a5c41085e70e962422143c687121107f60fe8ad484df1b0c345401587ae005204bc66f012e09ba00dc01b013601642174259900e22ca00ac3d50029007619b833506ca0c1200ac01504b20bec1e284110a8a1b9c1fb8297120e19bc00e843f05c60e3409f82a3022a0a1a17dc2590c7e00541e2866f003a0c6414b843f05c60fdc483866f066e026c08a87bd0de62144417813f15021864175866f0aa21b0c192860705f612fc27189bb0c6518663de86f310a2208422c8cd51212183e5538b4518c633ec6cf8cb48c0f33541f78b450b3a3572235c59d15f90e36368838c865f05b444c42878da62524319425987aa005412c843f0cde00741fb8297050e0f1418c86ef112e241c19780bd027604542a886c30c5d10fe14b940f059a04fa197c66f003a0fdc14b8907078a0c6422c846308ea109c018811505720cbc2358ddd10f10cbe0b187bd065e16342c08a7b0b2629fa197c41121c646448ed83af196e170c9f242878cd20db41978049066d09661ea80150dde0bc412c898d0e2d09664bf86c92521005600a86390c1d00561e283d707aa005414386ef1356096444b886b0c7e10fa299c59d188510fe3de88350de2216c2468851105e1c4433384fd0e7e227433884bf069e10fc4cc8934887f109421f842084b321ac38885330f62176400cc793003100561438395002a20444d582870c7e096412a835b229109664c6872a802b02b405b8259002910fe21f8898850f0f5c1e283d5050d0a762a092f8850f0a1c43986ef0de6214441089ab053a0f2c0d6874112b2186443b81390c0e155c22c89091b1d186643986f310a21f1c4ee859d0c310a764d5828710e61bcc42787c110a21f1c435829c8c33356466e8c45192e21245cc43cb8c8a0bc214ec3cb0b3e2772147c28f053a0e9c3fd43cb952e34bc6738c4f1b9a327a143c3c507ae1f9c14386190dde06b441a83d50f7a1bc442d848d126a0f2c6318a4f16c630a42e1881b06a6116413b8421046a02fc21fc22700cd0f2e378885b091a213c3e08851105e10fc1e585c31036179c3bf845908ba09dc05f884314d231d439d8cd29087212411a8b01044e296241ac5810b1a2a121e5ccfb10b6123442787c1079610fa3f3cdd913551e3e62e859b0b3a2cca3b7cae50b3a30fa39dc3811b62150412f471d8b3a336a35dc8af15f118f6506859d14ed18d636d86f110ae1ccc424921d0a2e326a29fcab10b3e2d6a22bc63d18990e361c6838f0742366c41a8030887f2dfc5b98a271b9a2e4a1e5c3530e7610821ddc1490d761dba143c7ed07aa0a1a1dbc2eb04e90a1e1eb8645050e0bc62948986850f0f141e5846905e21c244d586f7109e1f04428882f0f8e208432283950ba218d457a853f038a186c4e48277120e02f409d83b7022a0a1c1c682b904ea01d422a4287864a0a1a1dbc8b70b3e24e2143c04709260454143803085e30f2c322846913561bdc42787c110a21f1c41085d10c6a2bd40e2861b139209dc1db802f071a17e415c8275085e022c9e782e8850f10fc22b845f097e1f9c1f783bb05de0bc414341c590923784200842b038a2ae438e8a008a7f18d448482b087970f144d581ba876f11a494887d112e6))))) (q (q (q (ReplayFast.packedGroup 6 0x97a0c0cacf0b3a2f9a08dcbeb163e247c53d40d7802a0154031811702361d6437888590e6a0fdc14b890702c608bc14e80d71616297c0a48945052e0fdc1ca83ad09a242cc67881190ece1a54119818081af0a5c1fb84930eb21bc4428882f10422724484877f08b2011c16180d71412167c52e40d78de2215c209820710b21cd4427926d01ae1ff4110c14900420604110822526a9035e06b8b088587208448484590bd61d641d685510a7636c40558c72853b1d643788851160a332414e859f198d0a76410890908b217ac1d68551199e14ec6d880aa845f0a5c1fb87590de2215c209885b091a21443e3829d040e000c117866f0962294a117c90702c61bc442c87350292124c26890b3023200840c08227044608bc01c88c726a9000e3ac8002840f17ac33c84870c45000e378885110422724484804708b220bc3bf85eb092615442ac853b023236c400183850706081c528859d140d0a763ac86f110a217ac41087591a72242422c825f8aa214ec6d881cf990a1674579411b9396015208bc84300c6179400a87590de2214401b84590aa214ec6d8846b1929018e02a80150eb21bc442787c1039e26e40318117161a167466c41178de22144410882f10b6123408d884f0f82045c3788851104227242f38909008e11644f384930de221442a885590a76046442583850706081c509859d1515081e37888590e6a213c9368149004215ac0c0822f08821fe208dcb8f19962c8453e8d35044e272411a820680c70c1c00a87590de22144410884f0f82073c4f3805510b21cd41ca83f7052e241c0b18d3d053a2c345308ced1392242422c804700c6046408d83a906f2097a031c149092600840c0822500c601ac25d873d05aa0e2406990b6853b00543ac86f110a2213c3e081cf1a7a045c14b83f710421d642f3890908b202f408c85510a7636c452a8acd15f5073e0e78cf484f730dc1cd8b5684b7116430342298cda0a6c6a5898b0ec617cc2e04165971a0abc69b405580aa1bbc4164117953a34d46e68ca2821f058c0b2810f022d073e69d8aa51b9a32aa02ac6ef00aa0f8a0e2c6491651068e0e78234828b09dc48940fd8c92123a02ac29f00a9039606888c3124612a202ac01501ca015407e859f0253167461e40fd92ca095456f8ae715ba0bec241913e80ab039402a85d081af1e0c583405581ca035c02a80150eb21bc442787c110a21f1c0e28af481af1bbc12a8055002a1d64378885b091a08a48a4865905ba0b8c16a82e70d1e449489891291e82035c2d0912d01fa429c43a8423075e115a07ec16302ca00ac06182fe81cb015400a87590de2214441780e518c603f43888129183230846118c1b0bce159c338852d0cce33f43e941298eb21bc4631812910b61234428882f104205144b285eb0e22068c5248c370a5a199c11383df1bb5068e48484590346287458987d91479068e3888227084a0d3c29686671626067616186b0828b292c6308d9682531d643788851105e2ac45738ae5006e14b4333845915b61f6427140fd8eb21bc442b873308262144410896510da242407e81291846209461341298eb21bc442b84130e662144410890910b612342ce8129104a3112094cb5f14961fd462f40fd95d62b7c0048ae681cb015400a8129028a068c0ce8cf30eb21bc44288821121211642f3882f0b3a31b46d8853b0aae04ec333881f1626027c25f80e501fa14da0d1c9650eb21bc4428819d0f8e068c12d8263944200cc529425b9b3e32a20d1c7590de2214442787c110b612340ce882f0f8e20844e4843f0b3a0714528877f044e365c2128405034632ca103c2271b2e1094202835106120fbc452865e833b2c543ac86f110a206744b286f110a21f1c1038a010066281a103c6f1109e49b43e088510bd616f43e381c515e6120c0a48ddb077615b42b58679080a16442d4825b06e506763e38abf00662bea0a2c5bd0eb21bc442b8733082621444108965028a067467b88631212081c4128a64840f17ac378884f24da1f0442b8733082621444178821139224243bf843f08ba20946678b7d0b3a120c0a4856704f60eec2b6856b0cf2081c2d4854107d106764b287590de2213c3e088570e6621443e3859d038a0674131829d14420abc550429d8de2215c399841310a220844848825151d098e3ac86f110a216744b2885b091a215c3998413105e20841138d97084a10141318d8110b6123442b8413001208d45c64263939224243bf843f104a2dbc0d1c35106120fbc32f84fb0a6106763ac86f1109e1f0442887c7038a06720a2c7590de221444178145156a2c2c5868b111b5202aa0a2c7590de2215c59f81450e66104c33980090efa2ae20a2c6f110a21f1c4ee412980aa00543ac86f1109e49b409481451982333467a8cef10ea120c01b856d0ad611642d1853b103e14049928556828b1d64378814510b6123442887c703462a945118a9f0ac624dc52b41a38eb21bc4427926d0dde367c11381ad1956329464580370906052401084590ad6046429d8556828b213c3e08b0f142a2c8c6e68afc8253015400a87590de2216c2468965025233ec5538d9f044e2db411a8cb082531bc442d848d109e49b44288821161e2d0450a88c916762c8c59a8ac1046a49a42f28563090605246ed843f04f60a0c111856b0cee0a7202ac6ef07c6) (q (ReplayFast.packedGroup 6 0x1a408d81cf045f28142ce8a44839f046c0348003148615f4523858110e2290208dc11b0006163403481cf0e4230c20e7c58515be1674619411b800601a42c2858d0b16046c117869f039d08be61a884d1859046e001886b00d2163408d87af02321d4422c82250e4230ba112c2fd1789046e2c2858d0b16046c0e7c8711855060608c845905f9046e6248c3513561d444338c4a81cb09dc6e040698006060403481cf0d3e039414f811a81cb1b6c3798851252e11bc2a887a70216151c11288c301c9073e0348181000613cc14388710d3e046e08d8165978609dc0ca411b946216045174069830201a436d81650de6214441087c7023615142a884591212098a08dc1810006073c08d80030302073c15a813f88d204fa112c7d1023249d41a341cf82ca0604034800310d60a1c43881cf089629ea0e7c6db0de621443e380110e9505960c08a5f030201a450f87f7145a21ac0b28a088303060434f8003039e0abc46d800300d216142c58181039e0abc11286db0de6216c2468851252e1e9c23781190aa249d4366810b0a8e191c438822f0466096c113859d046a349a12dc8c101cb0c9c07242339712167455c422f959e2fb43fa8b4c844b1a7c64341cf8302000c2c68585039e213466141cf8db632ec3d38119198a1bcc428929724ea2f44435859d16090606001858d03021c844b241818006060443582a5055e16140e741818db61bcc4289297104206043a887af08b2046448481ada4ea30020c0c0030b1a161403486ef03022e043c483311a09060600181ad0b0a21c40c041ad84b6000a07dcbd116ea1fdc664406980d206b407d411b84661bbc2ce87250b0229da07dc11b01f62a8c08d86db045e0e0411240fb823603ec36d8a11045e0e0450342b5856a167c41c42b5941e15f4506411b8006163403482b5055e0b0c08d8c828587000c2c689650e420b0c15a8003055e16142ce8c8485870ad400182af0b0a03ec3908af2856b01a40d682a5800616344b287210006161436d8cc9045e0e0463541ad854a039208dc2a508de1652034c0fb000606b408d40118db61bcc428929724ea2f0c021837b105e179c3bf859304fa01a4425811f0b3a11141b1801106de0efc2c0845e82371b6c37988511042046c4e58a2f0b0228c43a8869f0585046e36d86f310a220841bd929b02321ebc2ac8459121211cc08d4233941a1604505411ba52e1bbc08d858113961dda0d6c0030b1a161407d86db0dde1bcc4289297035a1a7c15a8789123e2c5a0d6c6db0de6214494b882103021d443d784590232242493a89cb17c1060636d86f310a24a5c08d859308b2156408c9275030103ee4358233035a0b42034c0430de6214441785e70efe164c13e884b01f61114034880285a31b6c379885b091a214494b876114750a763798851105e0a72143c6db0de621444108287146a1d142c38545145e154423782c388b2242451b42878db61bcc4289297104249d408c85590f5e1cac143846f06a90abe36d86f3109e1f041c08401076a05cc356429d8bce164c39f922c84bf1b6c379885b091a214494b8760835b304c001858d0dde096c43881ac84b7162c36d86f310a24a5c410825b0a8a1ebc2a8811908b249d44848bfa84b7162c2c286db0de6214494b88210e8a34ac93a8119050d08ce1198a2d06f61b6c609822f14bd08ce001858d04660ad466142338006163437781ad10e2000c2c585850db62f546378749198e267c3d7422f8de621442f385930d52212a110ca6f1605081e2ce808e83ff04dc095853880ab365421a88b0800701540018c6283a31d94540411788b204643e7400380061a7c02a811700061bdc42888210ea21164484876e8307250c29f839b040d045e00192851371035e6c380371afd015602a860f00064a1436d80550de2214494b800303fe301202ac0550d3e000a053cbd509e22de202ac9b90006488c428882100aa1d4422c890919a90156942800280431b6c0e8401590122422001c0550042000c631800301ae1dbc06b89b9022e000c02a80150eb21bc4428882112121164053813f85e214a417384b6817b14a42a887070eea11f42ec40a78eb21bc442888211392216c24688570e6620bc2fb80bd0a7e0d94157842506120fbc25f80a713c502f61fb83070eb21bc44288821121211644e4804704ee124c42d848d10b21cd4417885706ca02f4337842502320d3c09f856f05d619cc1f789c3097e060c0538a4c840f2b242cf8bbe83a31d043784117800600543ac86f110a2208451f8c23184a308440a890908b2045c4d98add0b3a307208bc6f110a2208461089c904ee24244178bb91326096c56e88891815000e00180d780aa1bbc3f683e281572e340198c8880c71ec45d4400380aa000c010c64f08de12ec16d8b288007015400a875900c6045c0018021114e1bc44288821121211644e48047105e1dfc42b8413040e17ac24988590e6a15442ac89e50a7604646d880ab01ae08840b2c59d14b5035e5048b11029208ba010cb050b3a3312001c0d7002a015403181170eb2059400186f110ae1ccc4f282330b3a2a244f28149044e008485381d10392148c3c98fcb036a426a119cabd14220abc0a48b37045f195487142258b3a29420b2c6f110ae1ccc112822f02c90896378822510a108be32a84b8844b208448484590bd6) (ReplayFast.packedGroup 6 0x3e36c85b28007003c00880030a662ba2001c00316ee000c1eb8011001e00540018247180a305c39d4015801e0044626859b18850046010800307ae003c62d800f00221ebc3a8811908b20892008c00f002a00444288821131e272200ac7bd001e005400180690de621444278821023606841be8bc4802b005400180fb001e000c00f8015001e1bdc428929700060114021859f0b362b82031c8c30952034409381330a71011609884a904ee01142cd8bbf07ca303a022cbbd07ca303200ac00307ae003c001801f002a003c00186f710a2213c0c1808f037e05a493d80630089023e2cd861b1312205a031c7c7252e018c5e08b5d182210dc5d7827f05de03e41f581250806029a031c835177901166108835177100560078003002a007e00f80430b36167c570801f8fca49ec90b4015803e0054021c12915c5007e00f86f710b6123442892970262018c02140158b3e007c37b885b091a214441080450db2018c4a1801515bd018e36c927b026213fc3a98c3704ee1a0a022c59b0b3e007c37b885b091a214494b8ae10262010e14e86191781007e37b8851105e208460f8c210b3e179c12989090e7e2b72008c6f30db209ec3a9400f801e000c07d8011180a1b6c3798851252e133413b837b25360464254800f808a000c0b48011001e007c6028bc30db61bcc42d848d10a21f1c03186db0de621443e3884f0f820dec94d8bc300860e6c13e88f716da10046f0921b07660ed43bc82f527021e6c2f280f71345007e0088cef008a00440078b7b07363012007c04500060674008801f0006023c36d86f310a21f1c602837b2536003c2ce81c91bc23252007c37b0db64a6c08c86f310a21f1c5e1827711962cd42a9853b0d9a1b44467800f16762bf415c83b72435023e38e8b0e803f004436d8003003e1bcc428885b252e12343b083d71809007e001927b00221b6c0018ccd003e3394123808f03021faa00fc57d0022007c67c86db0de2214494b80030fca0f5c6608c050a2e2acc1a784aa803f000c93d8011000633344728011000633942be813107ae007c27b8c048023004434f8003002202ac6ec86db0de6214494b85450aa61d4408c845924ea164c0fe40bf810601fc19a40ab802249ec001408f848e04ba008c011008b0f5c0014011802200860c680028023000c0108045011e00440fe86db0de6214494b927502321f444b28581115500460018021008a023c36d86f310a2208442781690022046c1c080cc811f1b6c09880bf0ab2259422c85810b2634e2022c6db0de6214494b8169008a096c3e8811924ea1872022c6db0262156422c859308d208ba010c045126a0114010800319aa01a60988152808b000c36d86f310a24a5c2f385c304c611642ac8131046d008602286db00d21bcc42d848d004208cc04780ab17fe2d3c116823481571b6c379885b091a214494b927513b22cb46b381a3173d023e1198069008a008436d86f3109e1f0442b8733082621443e3800312b202ac3f28965135e18d400488f1173e2d3c5b5851706f62f0c21583b3035e053406d402180423004034802104be1b6c379885110b612343e389d9165a167404782a8829b10140a683b480431b6c3798851252e170c2ff80210c3905564178606819b2b2c2ce8bc8808b1b6c3798851252e05540e78711019a06b40c58045023249d448e8beb0cce14b44a883b90b020d6432a8be083171c4436d818b0b2506b636d86f310a24a5c0e08045023206b2022c711008a154a0e0c7110db6170c0c5c4590aa201163648044819b073c00181550db601a437988510f8e4a5c0b4818b12ca03342c08207163e2fac6449275080237840e086ac840f1b6c37988511042213c008811b07022f1a066c3070b7a1b6c379885b091a21443e380cd050e2b541038bcc850f1b6c37988510f8e4a5c5e1927504c6010c2f685ef05121aec3c28de1047603e41a640cd8db61bcc428882f019a170a131d27510fe15e20e7c1550006073c158816904b60a8c30e425b845e004430e422f845e34ac2c38d04845f160468b41cf8caa26320aac6db00d21bcc42887c700061bbc09881cf045e055412d85810ab21714055425b80062394117893504671b6c37988510bce170c15184590aa214ec6d88bcb0b362f22117c3fb02621e420e7c7e5000506764618c15119e1e1a034c00300d2063633588c308e61e1c3b188ce81f704d43d440cd88b20632034c0cd00d2000c09a85590db603ea0c6c66f0e220db4589852d0339033603480cc8237179c30086a906e9033636d80cd0232156407dc4590b26229a066c6db0de6214494b9275019901a60018b7700d1035e383867c80d3000c1eb800300d204c405f815301f6035c2c0896481af1b6c09886f110a220842ac8459031902fe12382ad0fde07ac383885c814f1a743ad40698db6000c0538cbd00d222ea053c003014e04c405f847309520a5413b872e817f04c423984a9052a09dc1c387f0814f1b6c3788851105e4a5c41080d719c6179c48489c908b209dc05f8607014d035e67986db0546206c2c9827708b2166c05f8bd280d3190422c8821121223bc306400380d22a9c08d80030b1a01a468e875108b226ac42680d68303301408c8bb08237000c2c28d3f00d301a434f81ce80d301a408d8a49039e08bc2a2886b0f5e15440c08a28839f))) (q (ReplayFast.packedGroup 6 0x69411b81a10c221b6c0a8899c834b073c3378b45196a18c40ab8123034a35720e7cc0503930e6c563859d1739071e1cd8bb283830e6c5b141b787362e92081c5f9020506ce2a38806830320a4325417187f61e420b1c909127e361a0b0c8ad0915057e0ac80fa82a7054c2c2858114e9054e45e8a84827714f44d1412d8d9a07fc2ab4127857e18da075c0eb0afa161c68440eb81d6344208ac017026e0172089c7e702c1040e1c882c081f71ebc59e80f38a8a239c09e40eb8b0234ca073c0eb066d034e48a844709063182045c45300dd021e3698275064901d610c83c080df09ac2fd4033878a00ca02fc1770469003e6bf8d7b001e34e2027cd530f3e071a01cc52d19fa13f2019c3d500660f6400188f88067013c1ea8039075a049c02f8039009e0f54208806f07b20f5c55683d51692089c3e2803280df199c388890b04ba14b417382e10d65017e1ea83d9024e33fa027c3d507b2000c47c803907ae017c6ba804f05d60dfc476405f87aa0f64001886b0b7d013e65c8aad18ce08c43e2921a80730a7c1ea83d90006364c1ea83d9000623e4208805f1b6a01b40278493072a01bc183829722c633fc8ef82e305aa0b9c8d591791efe0d5c01c80d300d501be001849300de01d44358b4680eb16746af406f91f232e46c689fd1b062edc67f8c670bca0d4c36f8ad108420bb43eb88210f8e36c43f4893f13da111414181030745017e02783cb07aa0f6400188f9082201bc02f871707ee489c2d8818d1d4501be027805f052e0fdc32286e70ef60f5c073854b010e218407d405f80be0e9c03a405f87aa0f64131804f00be1b441d081b280bf0f541ec8263009e017c1d2806f0572154c2ac8471064901be13186450aa6156436186cd0a8e1524238862b11be00c202fc3d507b2098c0278645075201bc15c82d300be12ea037c3a907aa0f64131804f0c8a022c037812d022a26d4317408b87520f541ec8263009e1914174808b025a04ec08a827502a503a6074817d02e63c62074cf3702ea4282073c645110615dc26284910a1a2702043c6c5134d01d63e8804e80bf1184459404f87b20f54116805f07ae01d402482db009e0fe409c81f103de0ea411f838f0e71013e03a82db05c20f5c02482e7010e013c1fb817111b1013e1ea83d907ae01d417382e105b60b4c001808711f21044024804f07520e3c36785430eba044c128815f01ce058a027c3d700be01d438380f3009e013403980e90bc103ce03a808707ae0b9c384804909d213ac28189c10aad039e83a90c902d644e2043c3d700ea0b9c16981b680eb21ac03a818103921374043829707ee03cc073817195a60ea2073c0750302072426e808701e60a5c1fb83a101cd03ce1fb829709b60cd2073d40f05d205c418f801c810f060403a81c10aa607240c08075024e073c1ec84dd099e0f541eb8d21074e1a1407982b9059a0af44dd841111f2039c0438aac839f0f641ea87af0742104447c826304ba16b20e4c18100ea15440e0c6c30d9a270428386288303049c03a83d9028234820b1ca171552299c3d68a24824f0f5400140f385d203cc22a407585aa0b741ea83d9024e13441cf85530a92151c36686c309a20fdc2ac847504c600c413a80750d15049e16e82e300be0f5c1ec83d507420e940b14087860607f4043812682c7147c2088907000623e412e82630b5a058c0e485110382136c26e8aad24820cdc0c08583024e35043e18cd0839307240e7418183022da4143871883932ab42c18d4482a7054c12c405f87b20f54116805f05ce0b4c0e483a50aa61b0c41e41c987ae017c17382db05a613440dbc04b00e61d7422a405f90d60f541ec83d704aa017c1ea83d907ae0724131828e80bf0e943d7855300be15240db81631145072620882550006072413188f9071a0ea4144805f0d0a208a144c54508220e84096813b0006098c47c825d0afd0a1e1878ac50b3a2e6a13dc47f09d1099602780728223082c088425f81be09442f0403380062edc0018d91197233fc0198c668383099412f81c0845b01b40018411045909968e28f73093e471a131c00313fd097e25284971ee9096e22484e8836f10440db422d91f208b2129c067088e245428c8c6084673284675840118a508be419822f23da126c8f3422f8942125c8fe422d8cb22312112cd51040f166c6b541fda3a6467c32d91dc839f47547bc849d239507260018aac836f22640db41c19ef212648e541b78b621efc8ec41b39362155a0d6c6731af5068e2cd8d70831b35d46b185a51a89062e41d82cf025e4ee20c1c5991f3104a6094896e83033f2c6d68fe682e317e422a8275068a26ea0a9c6d10a8e03ee45983a881cf039c5a1405f80be1cac07d40d38e86034a0a6d1491f4605c4871412f86961062094c265036d049e51285831721049617b82df092a0b9207dc0fb0b1215ec54140fb9532160c69840f98292314207bc0c72725039e2ce8d5a81b714e41ff892a819b230c239852a80a7014c25440bd8366176a029c8c308e619ac29a842f00a6000460a809f016a039c986926480871c444a8852d0086037c6f140ab8b1a160453d407180e221a2053cd170b1a2a8a047c821105e24243ce865c808b11a405e40438a5a1dcc1dc40218fe604542ad401f8db2220200aca81020a0ce43d0401187de197c22184fb098d) (q (ReplayFast.packedGroup 6 0x46c008813187ce074a08dcd931b1a36d44208d8281df503c166832c81d70cb4a0782e881af027c38387090e0648cc1f982a304a9027e38387090e0648cc1f985230f260d9c10782550136027c26e85d8813f1c1c3848703246625f4085401b8ab2006c0854087859606d4077828a802303ac008805310e2054a029c641048e07c406b9279026213740f582670f49011e13b81548023014c075809f0db216040088b450b26116458e855900e202f2008c59d1aba167436c86f310a220bc41085810b0a164c4e4804700220bac54881510db2164c22c85590b020f1c04380bd02ce2f7a043c6d90b2611642ac81330de6214441089c904ee154436686c90d86213c08d83790cde25cc46982b7010d027e592859d1a51014e66a809f0066014a0ddc1b9194103ae3c781bb0fca03aa110c03317f908662a28db284030f9465041fd939230120f9c411052e29d20e9d1212412484490082010ffe13e2029c47300a60b040ca41d180660f8a0e2c6db03e5029605282490c79042e08585588363155412e415f88de086201cc6670071028646181fc8087199c02140398e2200e202dc6ff0141013e68b8c3107a207140e882210362347c1ca8d1d009e074c02d404f85360c6433680631a36057c23981530dae013a110c5bd0362347c1ca8c13079208843558dc30ce209dc6618b870506180c3be42218362347c137885110ae216c3e38733091a320c11d8cc3170e346c1a9921d0efa08d433b842101ba088202dc3950de609bc4cd86d90c721aac15f85f11b8634243508ddd11aa0a4402d855083a7214494b829f190507160e281d1932e07f20e2c1b11a3e0f241288d1119862e1c1a9808c836303f41e885b708e616d40e282770a1e09bc428929707ca1f8205ec4690e4214a40d284170cfe4c9405e411783a2045c27f403f807e06c40e942d184661044864419d8c9e067207cc0f91a610b3e3718dc685870f2407142c180ae042a15ecf7d093e473a15cc2491a110ad60d988be821f1a143d5810e833b138423988c3025902562978094813f014c239866b026606cc0ce842f013e10ec6a4412589263684296881f009204920f7c3fb013a07bc08242af8a0e12d2156c03302790aa622187e2831b06340918224821704f40858550833302743378198854f0c443dc87a283df07bc175840e835f0df437b887d0e4e0d7a046c1af0b96171c04641af835e172412042a583721ed468c837d07f6041454082eb069e0fc419e819b043e1d5a151c7731222256a128c29b0329028633686c90d7e1b1c36587030632149c14d848500da0944050800709ae0b8c19b40a185c60282150c36b0e710a7e0dc814507c90a763898dd084a3185438086d2849309441244297888e05ea0bbc149052e4354173879503123e4489f817721010a5e249816921aa1e540c489c5228242140bb8f9481b316343a2872117c9035606a80d921490a5609b832485270ec40dc428f8c9a032a030c39700c10a262ae856521c50a1e0f183fc85072f941f28c8284df1bcc36b8d1a84d70ffc1e041758246199c0ba86cd04d625cc216855684d7048c0ba86cd24f211a422c812302ea178c45a88e11122144a0bac63f113505ce0b981751e89098e208800684bb0a0439642598e2a08e20f8c13101ae091c0f841998a5235520bcc8a3191a066448281791e21066664681991df103a6074882284a314243c6416f882205bc122c583122905ee44a816f882a05ec0b78f18847f222c1b0423d82da4352116c707124207bc10489c6843308b410c8550845b19b42fa82930c29086636682a7064907fe46683251265013e37888570e66013a0fec1b3032a0a843c341c7861a46620e0c52d12b506de0d9842908ea04dc2ac418b970e0a045f2416381ae217a0abc08300fe0cca097c09b08da1e02062c0c3018a1a32094d2910b5e1f42038c03308d24a443e8878100e215c2091c00301c700cc0a883f50252091404e866f0246038c1268157038e21c448b812e824702741b8890f043223ac11e822c81c707f4428818b02c61164410890902a204a4337809d07ea1a4407181ef0336048c2198a8104ee20aa071c11901c5062e0a8812903fa214441087eb0232058c22c890901c719bc04e8c0501c617320b1c15117e204a60a88129049a07042ac8151025209340db412982a2058c39b8129001a136c4a0412982a20fd40e38cad04b204a42ab823f00021b0c366854304a104be49881ff04ba0b8c0c5412984b2058c38a8151034a17f44b2812f0e2a0694094412f85aa0b8c41d812f04de154212cc1630e2a054433e83f5034a17f44b281c70dde196412e825912be012426f818684bb24c40ff819e84b317f437781630e2a05440d2865912ca04a60068919025107fe0ff8072838307f422c8851104224240e041c7826e203a0b1c151195a0fd40fe88511042058c0db880f03822724484827708b208fc2ab800101861b4418085aa8383071c602416383fa214441081b70d0e058a0dbc119038206dc5fa8da2847f08fc0f54251857218ca11fc0a30aad07f637b86f30db607f2116c2dd1b3a12f44c84219813a2a341b88489068623aa0ffc0ed012906de0db8bfc838307045e241fd98a6161c2be8c310e4230ea0e7d1cf0c3e45da0a8c003006605420d2c52908d217642a885590bc211f499284e482a3) (ReplayFast.packedGroup 6 0x2144019882f0f8e02ec3bf809080ef21443e3807712c603f4650859b12a901de019823b1251015604d80bf00f2038c4ef80770126022c49788510f8e08ec6508c1300a901de03c80e310a203644ef882f00f61d544f3866b07aa320494b84c100ee030446e407780ee01ec18a40d980f2038c4289297098201dc03d893b13a223dc0198c0524ea051418a40c1899a235a05fc09b10a202fc1e1882f0efe1f1c048c0d91809022e048808a817f00cc42880bf0182301442887c701b308ec4b040c1905e01e403d87670cc2375c4f340bf8f8e00cc05dc2431235026e04d88e3128e00cc060409b817e01e404d86f30db200844b8409b81760e544968079038a1f2404d40bf90a21f1c019809a80f301e44de859d11a1026e486823b128d024e019892880f3026c4b38093013626040198925017e23f403c807b0476015c19487c7023209dc3eb84fe817f026c049898100f201f403b807b006624944b3823b06521f2c13b8281037a107c4ed831313ee0b143ef89ea8137026c05f40c1921a01e403d805706520a0408c8277095225d205fc9cd0b3626f205dc0331219026e387809b12f2024603e807700f6085c04e8dc50122373a04dc70f00fa01dc03d809b042e2f646e28e7b26de134c10a85de8137024c019809b0e1e069204dc9290136240c20580bb128e02fc22681bd108e1f6c060866712c503063878353046a087c6e985e0817f01dc03d81f712ba0c4c07e896281371c3c33e809b0e1e1ebc3a8828703ce07742f084cf0201026e04d8903017602fc4a78583129502fe05d82cf1296253c03c807713ce120c80881df223502ee03c807700f608ec02b83290f96046414081bd056602ec189864d12e902ee329864d13a9026e03b807b111a21ec443823b0f9606f40fb8313113e03f4454409387ba27f2048c41d0541022e109821680af1e6411d40558b3e22e200fc123003e0f0c1cd8bfd0736368a00fc05502460e6c02b8169078e49ec3f2801f17fa2f6c5f78be50de6215c399871f180e05d4601848303f62fe202bc39b00aa0c1c0198bfd14762f6c49480d9046209b437b885110b62084417848d0ed608d41a88c0702ea300c01b859b179e30141088057080619e4221853080ab01541cd803315b1015e602881d03f901561cd859f044100d633382d8805b06ec5fe4015806a00b4060927b00aa00840e881b318ca151402b812b0116199400a408b812200b4010808b043a224a045c577011600b4049872124aa493c458408ba4f6015c02a8021053a0742040c19100e603840f64057a4f600842a286bf1b65015693d80210a8a1b944d4402da4f600842a2810d005a1b942ba402da4f600840e8836911d649ec01081d10f5e076c1b481d5010200d41a1843d0e0a00b40958545056900b6a108336804b009c01280d680431c8401682dd004200b402b80550dd615143a8808b00b70b6c0cf4021805a0a6402a805b0136009401087ae8137016c01a92270cde01541e788011d42055c35280bb0f5e175c42a82ac80b70f3c2a286eb0ea2204c2a6805a80630b8c0cf402d82b21ebc33780311bd100862a2892b004210b40164031806a02fc02a86eb0a8a056c3a8805900b6114c0188271020a00cc079405b80b611440eb405ba762001a02bcb3d00aa016c49585f3006a19b414d80bf0a9a036a02ac159013601541c983910716151402b87b7027a03ac449409b81360e441c980ef00fe1dc2077c09b00aa0e4c1c5854501de12043d78969079e04f2077c39107160e4c01a85450e4219bc15a88c3003a02ec155815681370e4402b40558722015402bc0350a8a19bc04d8d9b00ae007202ac6cb006a489c1c98391071603bc3d785d70baa15cc02a813c81df0e4c1c88035087203d4077803081eb254c12b40ef81de118c21c81590ebe0952077c391072610d43a840eb872635a40ae873881cf0124073807281af00c4398813c819f00d4913402d805a00cc07d4089829a05cc044402d8056009401685ce816f15642a8867b0529012e2ac804b021502963ca89e90bb9027e17c82c90ac20b92044cf2702fa42aa043c16109e101be51d829314b1011615781a88037006c38387090e0648cc1f98255008a154c2a3854900de097c05680ce80df0fcc12a87070ba62aec05b80ce808b006c2cb87070e121c0c91983f30a461e4c12a897d006a061402b810b010e14442e9804d1576083402287070e121c0c919897d1b124c3408381c10e0e1c0c384897d2466015c085829b07e62aec2a784590212362419080350a86027c16783d100de022416e8130813f0b7402b813d01ea046c1638454810f1c1c381870912fa48cc00d83f30f263624986859709cd010e17181868037010c38387090e0648cc4be801a8087027c38387090e0648cc1f987930a46021c12a80d70ba62aec105820d01de010c26780450e0e1c24381923307e62aec07580b7006a01344be8dbf08e611d409981d1059e0b8c37c832d060a09c42a781f3014a054444c891518c2120c86a8f9102da42020a8c17b031e2862052c1f30e0e05bc0a980a482670ffc5dd83d10cb103ae38387090e0648cc1f98abb016e00d4026851108b225f4075831b06da36fc239847502621bf413581d082631b0c3628553027a03d409983d1026205440a9c899048a111a0a8c2bd057104ce0e88bbb0237)))) (q (q (ReplayFast.packedGroup 6 0xb4c05b80450822032c48a823318c216944b64029804a0f8401284690096195c25d4025806600ec0098029005a048c01282b0807719ac01d802508d215443e8810b0d9a269201dc7d1023200a40098721005a00ec06d88850d7a4a6a01dc7d1026a00a4012861c805b00943138029804a01c4052402590e211a42ac819d027204642348641007e004c3908025024600b2012c4690c822ab401d81390e42004c0c685b1004a00bc08c8811007e1abc21781e1012642a40358f2502fa00a201dc4690c8204e43908013031a16c408c8811007e124c0288093007601ae17390e680a30044028403b837e3c94867803b039a3f340f084d909be035486e82a900d500b61aa89d30dea00b4428409381262ab2012c469004a25cc0db402980a2005a012c137027211a432080130e1206dc01485690049024e2cd80f8805b166c94b802c802f005c65c405182461bdc4289297086e300200bcc091b062edc3c58d9080270f3c019801308d2014400b810a80a3004c01987d108d2024c09e80510179004e438872108d2024c05f809b10a21f1c94b80db12e600cc5fe802d0182328408c82770aae20dc0f786c30d9a1b44217809900020adc13a8301258a030c00983c0817f0f3c01980bf01a20f4431340bf87a221c401f859b1ae9024e33783d10e0a0694049866b0c5a024c1e8803f006619bc38281a50cce068c2cd8ba317fa0a041e480bf06a633a2049c66b0cde1c140d280db0125004e0098112817b09ec6aa40038142000c1ed80e101c6011c05e858d019a292408c8bf4817b0f6c07980bd01c2038c6548bad191e03bc179885107ea093408c87c703d6066c5d78d7e81e7038c11240ef98b62ce43b48aa2817b038c05e822480af093438a83f30cde015c4bc809d112624049e68747003902f638a83f301c2038c62d837b0db64a6c08c80bc81d7167401f40e581b62ff2070c3d501c6300206dc59b007d03662c4804680ab0f940dc827700a9018e03182a481a302940978128817b48a42a940a5817a1f4204fcd65003e2e82040cd7f0ce63602027cd77035a35e2023c047111e0b3c0278d1a80c70464031404f81a2011c027899b007e16742cd8b1d1a2202741fd80150e1e05c40db811503e2102c684890107a20204052809e809f03646418b8700662f941be83ab1b72013a06ccc31170e00cc5f2880b0142345a068c0d101b619bc5c380d91986038461880e51a3e111c32840e58e121c04391804681c30f4402340db8cd6345a06cc3dd008f00cc5f28d2101b221bc68b8123013621444108d1d121211642f380330d06011c0c540d99a4203442fe8165009d03460198be48193032412585df0a16072c27340cfa41248442cc9120819b1ebc05540cb849234f40e791de818308045fe40bf97fa35b45d180bb854e328204dc09b00221bda04dc75108b21ebc08c80210de61adc35a869f01362eb43008827089e00cc010839916a1026e34f86f70e4200cc04d927b014f08dc1cd8cd48137026c1cd80a6813728ec2c68be4812735ac00f8ba48017002c58140918016069a046c00b25f1022e00593d080fb002c97a407b80164e4203cc00b0f2d001e36385250992001a01ac501067600d2031c1ef0faa13fa01fc03f1a1a018c3908d2880c701ec6a680631ac60f746708079188e01f404d8a9080fb018c048407b80c6358c01f8d0d030235440198bf900f2311c4328d5700f6498c15986c30232154493a84590f76102449f407b80c6358c01f86571a1901e603183d11ac5018e03c8063173a01ec1cd8d5080f700fc686846f09da01ec5e18c47007e34341ce844f10b61bcc36b874d024e355a03dc03f01ca3432031c0631aa200fc68689bf02bd018e01f8d0d00c6066403840639a9a1a0c1618ce104ee1e3c540834f06da02346b0403f807e024401f83cf00662fe4377803f188e01ec5e18d5104ee018a01fc03317f201f4548808b1ac600fc59581210dee214494b81b9193100fe01f8ce10116358c0198bf9017609dc0498d51073606ac5ce40bb8116358c0198bf900fa1bdc218835f10a2046435c88210ab2116430284731aa100fe0198bf90116358c548807d133a1bd4428885910b612cc94b8735091a02ec595891f044e048408f8889079a05fc211835d040610343e6930b275600fa05dc08b1ac600cc03e899d0dea214494b8bf901763544049827707ca326205dc08b1ac601f44ce86f510a200cc5fc8397173a06bc64c409388ee0334068408b87ba33840458d291522024c6a683d1188e026e36a8c988127022c16783d11a52355c2418a9100fa05dc623408b80662fe403e869f1aa2022c38780cb07a2190c1738c471aae0be41bd8db9019e2e72045ca910dca35341ee8ce1046220146b0851704820d4c5ce80150f1d01f603e8d5101162a442c685890b06358c6a6828f1a51022e045809187c2358a045c07d1aa226fc2c08d29032a2cf414881fe80fb01f4548858d0b06358c69486e50f5e0f4410c407d879e0f8403dc1231ac501e60198bf880ef0c2c187915680af02744af4055823207ba005c00b00f227c43bf883110a6130c37b890910120042005c9f100f2002c41888530dee277c34f8010801701e4005841b000601544f386611bae277a02ac07d00f617ac331400b80f20154379809312d601e436c8057001626b202ac05500ee) (q (ReplayFast.packedGroup 6 0x4600f80570075003e0399080800700cc0014007800e002400380330d3e005400b400591d20012003c7af000e1b941f08218801b32dc01a91d123ae01dc8ee40078d3e00cc1e887af02321bac0108545000200240958137001a00142f38011004e1d4447a845908c60ad41ff82b71212209c22780070072000c012800e800f051c6a78006804f00043d78119000a179c01080e50b4e00ba008c0270b4e00da006c03f0f5e0024095801107ea1d4447a824d001a137439c81ec8023166c008405780f20cfc040803307ba1c5403c83f500ae20ec10d83410472005a040c3dd00120da401983dd07ea0b8c170819f04b2005a007c1b9001d01fe7d381831e6501ee2ac85e10bba0134535817880f30f7400440478a2a011a03bc49b008d01d624c804680e712740234071893e011a032c065008d01ae252804680d3116c023405f892e011a02ec4a7008d016e2c1804680ab120c02340518af6011a003c6bf000d010602080511ff20c24800405180ee071a004c03f0b3a0022027d1db0ac24322025c28921b2157c9004045896a08bc02340438282011a020d1571fd60c2c8ae403b81b60042000c0011b05005e0008016807300046c640378002249a018c0010b1d00be0008bb6804f000447f401f800233fa00ec001197100460008d74801f00045b8400980022d22002c0011b21000e60480018142000400e8cd48003000c1fd866f013a000447582d706690006017800307f619bc034800108ea004c00280371502039c01840058006003c000846308ea0014138854f02e1001604184288007003c000846308ea004c001802707fe0044004830301520c0496282730186031c29283c112560012004c0450026000c050809b10a24a5c019801d001204640dc8c008013004c00e80a1008e004406687af0006002415d80c70186009c0008463036e154c33d80a3007e4c3416e85bb019d004600983cf000500260098003000211d4231802707fe0114017809b10a24a5c004803b07ca06e413b81190ff61c4433382b7020609d43638039018a24f406440098142007400480111b01002600f80450002116405080130006026c42b841310a24a5c4108047006600745d48b4f07ca06e413b811902061ebc004401f804e06da008c0450142007c00e8cf30142004c001809b10b6123442b873310a21f1c94b84c1006600743be921d046a13d46bf8c0105de2ebc13f8010804f0114017800108ea028400980030136216c2468851252e007c019801d004e020c03f80ad017225dc48e88f302c623844db837700e606e445089d700be2bda008c22b0625003e017801100720074050801300061ba437580470ce2003a008c01300061bac00886e901420074377865900da484c01ac081009d00063a88001005f00fc050801d040d00ae1fd866f013a2a046ca809706da096a000cbf10c82004c0018047008200bc38886670a5a207c09280950c4201240f381e50002010c2ab80350a0200ac15b83910d8601d2017c02f0096028400e8bac80971904050801d003e33cc0508013008e007405580030136216c246884f24da215c3998851252e00cc90e871b046a145428d8d3903f21b640228c0115461a8c1f2887d04fe09e408e816b011a11ec2b5404581420074654402f814200ba020c0a10026000c04d88570e66007c00e808512ee23cc4708511243a275a01dc0a100660074600403785ba016a017c01d1b01007e1e4803a803b00dc091809b10a24a5c00e87c7003e015401f884f0b3a00bc03581230136214401b87c7252e007c02a8021164900be01f859d0bce2d1200ec037003e048c04d885110ae1ccc42d848d034219bc1fd809d005e20dc02e842f0056116400e82770fb900be04e83fb252e208433781190b9a09dc00e802f085e1164484827715020db41b48cb1022e31c201bc12301362144410803303fa09dc4178c05003e179c48484590c0e08da00fc2c3006601c40288045037e012c09183ab01360e6c428885710b6301c41084c108261ccc246921d0efa1c6c11a81f901ba13d41cd801f0b7a2f3c03d807d00f2022c6e593ab077a0f4c28e80410d021b5c2f280370fd2125407f8624808324241778041062501c6038803317b501c61cd805180a200cc5a58b650246026c428929703720464427803f0f5e334c03585e716f501460198b510246026c42d848d10ae1ccc0258bb500a20d5c21280dd0d2d01460258123013621443e3885b091a2dcc1be809300a2011494b81b900e220840478683050a09f45da88570e6620bc04680990d2613bc32e8bb28133012c5da86751765024e201842303ea0fb2047c1190bd21a1c3004071823a014c513406b8db204ea028c0db1749012e022804b0cce00cc028801f072e14b4602808f0ce200e2028c013008e199c0ba804b104201ac029852d0c42014422c881f162604940ec81e70a0220dc92a406b806605d45a885fd007e166c6508819013d0146484869a8097214404d8122808b072401985fd007e16740538aae8077004c001402d894612dc0234029941a14f4014400992122eac5d38009171900a65028a0d1422284c1bd86e1015d009614081b0802700cc09f802507ba4a4436184690052190432b86fd156e009494886c30052195c0db877b004a195c00984690e42190440885b107ba00fc6e484bb05b6) (ReplayFast.packedGroup 5 0xb9c00b40038322006c021803d0326000c26a80090e16078c00c400985f20bdc03b82e48007006c0c980030cce00640f084e68007014400381910036010c01e802501260b7417181b30066153c02c81850326116400c897904c2078c095806d0006020c04b8095011e0c04004400380a2010c01c820f000616ec00b80c7013201d453c80408033001c01580190105006e0c88033032603c426784db00c6008c01f806b099600f438581e30036013202ec05d23e901ae067807f00e2026a028c01100a1017e01b8b1880a3009c01b8047007600ac02f806b116a01443a7408b807600ac02481910115026e8fb92030b324472039c03b0bb9000e07b800280bb47fc2cc911a8097001c088400d805e003200bc04b002e017403b8f7480973ddc8e4807123a9005e7bc807323950036065807d010a012c4b640098066002400b801f004a001c16e82d50cf6154c08c803f001a166c5fe80870d8209245c54017806e00443bd4005802e0012006c0170019026600b80d2812f005c1954095802e035a049c01704c5023e00b863a811b005c11f408b802e08b2043c0170465021600b89148047005c011400185660002033c01700cd020e53180008103005c65b407d802e318203cc017113101d600b8cb280d7005c55b4063802e093a030c9e10001017e00b888a80af2014000405186460002026c01707f9011e37e8000807b1bec000403b8e1e000201cc6f9000100de3718000806b1c34000402f802e1042015c01704a900a600b908d1f36475419790de801700041f08001002e002c0148459000e34cc54d83d10ca6314c408814905a100a6000800700662ff400580270052369400080171536001c69980a11ad61c3467583ab010e05245d2876d0cd22ccc91983fb046610440878dfe801700cc5fe802f006a35ac005801708b233ac015827705022e940318ca080571824650400b802e35cc01a8d6b005e33ac5fe8641153600ac5d2828100c20d4c1cb87d7107e49a411a8421243a088c023800b00fa101c9d580370b4e00f418b40378bca179c340402b805e273c015828d0532148201ac02f17fa35cc4e78473025a00d46098ba5003e184c6b78277017500d600b8ceb139e0d4c1148ba4805f03ac599402980522a140288a9a8053016c06c8d32804f0f840004019802e0062012c3d10001008632b8000803f1934000401d809a03b412d401787ba000200ac015002e3dd403591ca802f017c03a8f78802b471c7b980712389004632180008013194c000400580020f4412988450051000605080008007086c2dd40018012000c0008395002d000600e801100020df403182770009))) (q (ReplayFast.packedGroup 4 0x342ec80df003a002c2ac85bb016a006c0138085005e01e402d8017005208f4007400b85ce000c0164009805e001c0058013003234cc025800901e2174c00a803f0ab2154c267802b0062006c0bd80228063474c8ec8599222100ae10480a2804700c44069323004601c48e690c3040a41c2011cf7b1e32081478040158006005200cc013005e008c00c8005002a246401d8f7d23b601c48e74005805e000400285588047018400cc0071a66002e009800b005e00640068007008e1b0c0158552803300e40038019005e009c4f280570a0a092200cc02f0032008c01a803b000b01cc2a98267007e001c256803308b200340138011003e01ec51d84dd03d2001201dc007095a00cc017811903122464074802705c60b7403782eb09ba09a41968a26806b001c000802ba39e06240274023805e00342ac85510d86011c01080159232005200cc5d300960922005c02f00160064004c009003b0004022801300050066005802f0096006200dc19704c9006600385b10491002e030801300150036009803b006a1c1401380190092007400c802705a6001c01289e5007a00ec01a804504ca02cc05a80b10d12017c0064019800e009401389e5003200f401d8089007e166c54d4019807a00ec01a8027011a022c021401780aa016c7c840098042) (q (ReplayFast.packedGroup 3 0x1840008005031224640058085004e004416a807900fa026402d8017227e43541a4918280170024043800300c20004003800512320624039800d008e1b0c01b80992282022403c80530296019c0a7901503864472000c009010e000c030800d000e008402380010d8606242a884af0112003a001c0130012021c006800b008e000436180030aa1002e00580510012001c04c807d0096021400a89190326000c03c82d505ba007c02d801700ca020486a91e322ce460c1d7814300d2024200ac009010e002c2e98051000e0264042803f0ab2154c267802b00ba016c007c02700f1002e0288009010e001c04c807d0096) (ReplayFast.packedGroup 0 0x2501b6001c00480870006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41241 : (runProg 6 (evenMask 217) (s41241,get4 s41241 0) p41241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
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
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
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
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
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
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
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
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h23 h28 h30 h46 h52 h63 h64 h84 h92 h93 h99 h102 h106 h108 h109 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s41241 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,(R Z6985 u99 99),(R u1 Z4 1)⟩,⟨(R u7 Z720 7),Z4734,(R (R (R Z7828 u52 52) u99 99) u108 108),(R u7 Z720 7)⟩,⟨Z1554,(R (R Z5407 u63 63) u127 127),Z1554,Z1554⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6204,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3990,(R (R Z7154 u99 99) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z882,Z4873,Z882,Z882⟩,⟨Z1771,(R Z5529 u93 93),Z1771,Z1771⟩,⟨(R (R Z2851 u23 23) u63 63),Z6484,(R (R Z2851 u23 23) u63 63),(R (R Z2851 u23 23) u63 63)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4250 u63 63) u127 127),(R Z7325 u99 99),(R u1 Z402 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z4978 u63 63) u93 93) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),(R Z5672 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3197 126),Z6739,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z570 u28 28),Z4463,(R Z7613 u99 99),(R Z570 u28 28)⟩,⟨(R u57 Z1248 57),Z5249,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2250,(R (R Z5861 u63 63) u127 127),Z2250,Z2250⟩,⟨Z3471,(R Z6856 u99 99),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,Z7038,(R u65 Z26 65)⟩,⟨Z759,Z4778,Z759,Z759⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5437,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2633,Z6272,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z302 7),Z4028,Z7193,(R u7 Z302 7)⟩,⟨(R u84 Z906 84),Z4891,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1829,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1829,Z1829⟩,⟨Z2914,(R Z6588 u108 108),Z2914,Z2914⟩⟩,⟨⟨Z452,Z4302,(R (R Z7393 u52 52) u108 108),Z452⟩,⟨Z1107,Z5024,Z1107,Z1107⟩,⟨(R Z2054 u38 38),(R (R Z5707 u63 63) u127 127),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3321,Z6759,Z3321,Z3321⟩⟩,⟨⟨Z605,Z4595,(R Z7663 u108 108),Z605⟩,⟨(R u92 Z1317 92),Z5293,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z5980,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3528,(R Z6878 u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,Z7071,(R u1 Z42 1)⟩,⟨Z790,Z4801,Z790,Z790⟩,⟨(R u1 Z1663 1),(R Z5483 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2700,Z6340,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z329 71),Z4088,(R Z7244 u108 108),(R u71 Z329 71)⟩,⟨Z958,(R Z4933 u117 117),Z958,Z958⟩,⟨Z1885,(R Z5594 u117 117),Z1885,Z1885⟩,⟨(R u121 Z2955 121),(R Z6660 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z496,Z4362,(R (R Z7472 u52 52) u99 99),Z496⟩,⟨(R u71 Z1167 71),(R Z5051 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2099 57),Z5814,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3355,(R Z6789 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z653,Z4650,(R (R Z7728 u52 52) u108 108),Z653⟩,⟨Z1393,Z5321,Z1393,Z1393⟩,⟨Z2459,Z6048,Z2459,Z2459⟩,⟨Z3572,Z6901,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,Z7110,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z817 1),Z4833,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1740 106),(R (R Z5502 u63 63) u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6416,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4200 u93 93),(R Z7287 u108 108),(R u71 Z361 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4958 u109 109),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u102 Z1969 102),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z3034 57),Z6715,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z541,(R (R Z4407 u93 93) u117 117),(R Z7532 u99 99),Z541⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z5218 u117 117),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2198,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2198,Z2198⟩,⟨Z3422,(R Z6822 u99 99),Z3422,Z3422⟩⟩,⟨⟨Z689,(R Z4695 u117 117),(R Z7798 u99 99),Z689⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5357,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R (R Z2506 u108 108) u110 110),Z6120,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3632,Z6937,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3703,(R Z7005 u108 108),(R u1 Z13 1)⟩,⟨(R u71 Z733 71),Z4738,(R (R Z7838 u52 52) u108 108),(R u71 Z733 71)⟩,⟨(R (R Z1577 u23 23) u63 63),(R (R Z5417 u63 63) u127 127),(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6220 u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z268,(R Z3996 u93 93),(R Z7159 u108 108),Z268⟩,⟨(R Z887 u20 20),(R Z4877 u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1787 u3 3),(R Z5553 u93 93),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6504,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4260 u93 93),(R Z7336 u99 99),(R u65 Z421 65)⟩,⟨Z1077,Z4984,Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R (R Z5679 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3208 126),(R Z6744 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u92 Z575 92),Z4486,(R Z7617 u99 99),(R u92 Z575 92)⟩,⟨(R u57 Z1254 57),(R Z5277 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2260,Z5866,Z2260,Z2260⟩,⟨Z3491,Z6860,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3784,Z7044,(R u65 Z30 65)⟩,⟨Z771,Z4784,Z771,Z771⟩,⟨(R u92 Z1637 92),(R (R Z5442 u63 63) u127 127),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R Z2660 u99 99),(R Z6288 u52 52),(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u7 Z315 7),Z4039,Z7199,(R u7 Z315 7)⟩,⟨Z910,Z4901,Z910,Z910⟩,⟨(R Z1839 u52 52),(R (R (R Z5576 u63 63) u93 93) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2923,(R Z6604 u99 99),Z2923,Z2923⟩⟩,⟨⟨Z472,(R (R Z4311 u63 63) u127 127),(R Z7419 u108 108),Z472⟩,⟨Z1116,(R Z5034 u109 109),Z1116,Z1116⟩,⟨(R u102 Z2067 102),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3325,Z6764,Z3325,Z3325⟩⟩,⟨⟨Z618,Z4614,(R Z7698 u99 99),Z618⟩,⟨(R Z1339 u122 122),(R Z5299 u117 117),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2425 u63 63),Z6000,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3545,Z6884,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R Z7078 u108 108),(R u65 Z62 65)⟩,⟨Z798,Z4807,Z798,Z798⟩,⟨(R u1 Z1674 1),Z5488,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u84 Z2705 84),Z6356,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4107 u117 117),(R Z7263 u52 52),(R u71 Z333 71)⟩,⟨(R u84 Z999 84),Z4937,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1895 u38 38),Z5619,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2959 121),(R Z6676 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z503,(R Z4374 u93 93),(R (R Z7484 u52 52) u108 108),Z503⟩,⟨(R u71 Z1174 71),(R (R Z5056 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5818 u109 109),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3375,Z6795,Z3375,Z3375⟩⟩,⟨⟨(R u46 Z659 46),Z4668,(R Z7777 u99 99),(R u46 Z659 46)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5332 u93 93) u109 109),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u46 Z2467 46),Z6068,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3593,(R Z6910 u99 99),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3915,(R Z7121 u99 99),(R Z163 u3 3)⟩,⟨(R u65 Z843 65),(R (R Z4837 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5509 u93 93),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u126 Z2813 126),Z6432,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4220,(R Z7292 u52 52),(R u71 Z365 71)⟩,⟨(R u84 Z1019 84),(R Z4962 u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5636,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z3059 121),Z6720,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z546,(R Z4416 u93 93),(R (R Z7550 u52 52) u99 99),Z546⟩,⟨(R u84 Z1219 84),(R (R Z5227 u93 93) u109 109),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2212,Z5841,Z2212,Z2212⟩,⟨Z3428,(R Z6832 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R Z700 u110 110),(R Z4710 u117 117),(R Z7804 u108 108),(R Z700 u110 110)⟩,⟨Z1464,Z5383,Z1464,Z1464⟩,⟨(R u57 Z2515 57),(R Z6144 u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3641,Z6950,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3750,(R (R Z7018 u99 99) u108 108),(R (R u1 Z18 1) u3 3)⟩,⟨(R u71 Z742 71),Z4745,(R (R Z7849 u52 52) u108 108),(R u71 Z742 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5425 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2608 u122 122),Z6236,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R Z272 u38 38),Z4004,(R (R Z7168 u52 52) u108 108),(R Z272 u38 38)⟩,⟨(R u84 Z894 84),(R (R (R Z4882 u63 63) u109 109) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1791 u3 3),(R (R Z5560 u93 93) u109 109),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2888,(R Z6520 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z428 65),Z4278,(R Z7366 u108 108),(R u65 Z428 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4988,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2030,(R (R Z5692 u63 63) u127 127),Z2030,Z2030⟩,⟨(R u126 Z3304 126),Z6749,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z583,(R Z4498 u117 117),(R (R Z7628 u52 52) u108 108),Z583⟩,⟨(R u121 Z1276 121),Z5283,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2296 46),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3501,(R (R Z6865 u99 99) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3805,Z7052,(R u65 Z34 65)⟩,⟨Z777,Z4790,Z777,Z777⟩,⟨(R u92 Z1644 92),(R (R Z5453 u63 63) u127 127),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R Z2664 u99 99),Z6304,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u71 Z320 71),Z4054,(R Z7208 u99 99),(R u71 Z320 71)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z4922,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1860,(R (R Z5581 u93 93) u117 117),Z1860,Z1860⟩,⟨Z2928,Z6628,Z2928,Z2928⟩⟩,⟨⟨(R u106 Z479 106),Z4334,(R Z7440 u108 108),(R u106 Z479 106)⟩,⟨Z1125,Z5040,Z1125,Z1125⟩,⟨(R u102 Z2072 102),Z5800,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3333,(R Z6775 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z625,(R Z4630 u109 109),(R Z7712 u99 99),Z625⟩,⟨Z1361,(R (R Z5306 u63 63) u127 127),Z1361,Z1361⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6016 u108 108),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3550,Z6889,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,Z7095,(R u65 Z66 65)⟩,⟨Z805,(R (R Z4818 u93 93) u109 109),Z805,Z805⟩,⟨(R u65 Z1692 65),Z5492,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2709,(R Z6376 u99 99),Z2709,Z2709⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4119 u63 63) u127 127),(R Z7272 u99 99),(R u7 Z337 7)⟩,⟨(R u84 Z1003 84),(R Z4944 u109 109),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u102 Z1953 102),Z5623,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u121 Z2963 121),(R Z6692 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z515 u3 3),(R Z4388 u93 93),(R Z7494 u99 99),(R Z515 u3 3)⟩,⟨Z1196,(R (R Z5207 u63 63) u127 127),Z1196,Z1196⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R Z5827 u63 63) u109 109) u127 127),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3384,(R Z6802 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u46 Z670 46),(R Z4679 u117 117),(R Z7781 u99 99),(R u46 Z670 46)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5343,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2488,Z6084,Z2488,Z2488⟩,⟨Z3610,Z6918,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3955,(R Z7138 u99 99),(R u84 Z187 84)⟩,⟨(R u65 Z854 65),Z4843,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1753 106),(R (R Z5517 u93 93) u117 117),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2825,Z6448,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z369 71),Z4231,Z7296,(R u71 Z369 71)⟩,⟨Z1041,(R Z4967 u93 93),Z1041,Z1041⟩,⟨(R u7 Z1984 7),Z5640,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6726,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z551,Z4435,Z7567,Z551⟩,⟨Z1223,(R Z5233 u93 93),Z1223,Z1223⟩,⟨(R (R Z2237 u99 99) u108 108),Z5850,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3441,(R Z6837 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R Z7813 u52 52) u108 108),(R Z704 u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5390 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z6168,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,(R Z6964 u99 99),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R Z7027 u108 108),(R u65 Z22 65)⟩,⟨(R u71 Z749 71),(R (R Z4750 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5431,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2613,Z6252,Z2613,Z2613⟩⟩,⟨⟨(R u102 Z291 102),Z4022,(R Z7181 u99 99),(R u102 Z291 102)⟩,⟨(R u84 Z902 84),Z4887,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1822,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1822,Z1822⟩,⟨Z2909,Z6572,Z2909,Z2909⟩⟩,⟨⟨Z440,Z4288,(R Z7378 u99 99),Z440⟩,⟨Z1103,(R Z4994 u109 109),Z1103,Z1103⟩,⟨Z2048,Z5699,Z2048,Z2048⟩,⟨Z3317,Z6755,Z3317,Z3317⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4510 u63 63) u127 127),(R Z7636 u99 99),(R Z594 u108 108)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5289 u109 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2310,Z5964,Z2310,Z2310⟩,⟨Z3519,(R Z6872 u52 52),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,Z7059,(R u1 Z38 1)⟩,⟨Z782,(R Z4795 u117 117),Z782,Z782⟩,⟨(R u92 Z1651 92),Z5476,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u84 Z2696 84),(R Z6324 u99 99),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4067 u93 93),(R Z7225 u52 52),(R u71 Z325 71)⟩,⟨(R u84 Z947 84),Z4928,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1867 u99 99),(R (R (R Z5586 u63 63) u93 93) u127 127),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u57 Z2946 57),(R Z6644 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u106 Z485 106),Z4344,(R Z7459 u52 52),(R u106 Z485 106)⟩,⟨(R u71 Z1158 71),(R (R Z5046 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2081,(R (R Z5806 u63 63) u127 127),Z2081,Z2081⟩,⟨Z3341,Z6785,Z3341,Z3341⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4644 u109 109),(R (R Z7716 u52 52) u99 99),(R (R Z649 u93 93) u109 109)⟩,⟨(R u92 Z1372 92),Z5314,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R Z2452 u127 127),Z6032,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3566,(R Z6894 u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R Z7103 u108 108),(R u65 Z70 65)⟩,⟨Z809,(R (R (R Z4825 u63 63) u93 93) u127 127),Z809,Z809⟩,⟨Z1712,Z5496,Z1712,Z1712⟩,⟨Z2713,(R Z6396 u52 52),Z2713,Z2713⟩⟩,⟨⟨(R u7 Z341 7),Z4192,(R (R Z7276 u52 52) u99 99),(R u7 Z341 7)⟩,⟨(R u84 Z1008 84),(R (R Z4951 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1960 102),(R Z5627 u109 109),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u57 Z3021 57),Z6708,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z529,(R Z4394 u93 93),(R Z7510 u52 52),Z529⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5214 u109 109),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R Z5832 u109 109) u117 117),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3390,Z6813,Z3390,Z3390⟩⟩,⟨⟨Z681,Z4686,(R Z7791 u108 108),Z681⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5348 u117 117),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6104,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3616,(R Z6925 u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3982,Z7146,(R u7 (R u1 Z205 1) 7)⟩,⟨Z869,Z4869,Z869,Z869⟩,⟨(R u106 Z1758 106),(R (R Z5524 u93 93) u109 109),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2837,(R Z6468 u99 99),Z2837,Z2837⟩⟩,⟨⟨(R u1 Z392 1),(R Z4240 u117 117),Z7308,(R u1 Z392 1)⟩,⟨(R Z1049 u23 23),(R Z4973 u93 93),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1992 7),(R Z5647 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u92 Z3106 92),Z6733,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z559,Z4450,Z7604,Z559⟩,⟨Z1235,Z5240,Z1235,Z1235⟩,⟨(R Z2241 u99 99),Z5854,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3447,(R Z6852 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4726 u63 63) u127 127),(R (R Z7823 u99 99) u108 108),(R u7 Z713 7)⟩,⟨(R u126 Z1545 126),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2548 121),Z6184,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3658,(R Z6975 u99 99),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R Z6988 u108 108),(R u1 Z5 1)⟩,⟨(R u7 Z722 7),Z4735,(R (R Z7830 u52 52) u99 99),(R u7 Z722 7)⟩,⟨Z1556,(R (R Z5411 u63 63) u127 127),Z1556,Z1556⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6208 u99 99),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3992,(R Z7155 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z883,Z4874,Z883,Z883⟩,⟨Z1773,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1773,Z1773⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6488 u52 52),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4251 u63 63) u127 127),(R Z7328 u108 108),(R u1 Z405 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4979,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2007 71),Z5673,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3199 126),Z6740,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4466 u63 63) u127 127),(R (R Z7614 u99 99) u108 108),(R Z572 u28 28)⟩,⟨(R u57 Z1250 57),(R Z5250 u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2251,(R (R Z5862 u63 63) u127 127),Z2251,Z2251⟩,⟨Z3472,Z6857,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3778,Z7039,(R u65 Z27 65)⟩,⟨Z764,(R Z4780 u117 117),Z764,Z764⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5438,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),Z6276,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4034 u117 117),(R Z7195 u99 99),(R u7 Z304 7)⟩,⟨Z907,(R (R Z4893 u63 63) u127 127),Z907,Z907⟩,⟨Z1831,(R Z5572 u93 93),Z1831,Z1831⟩,⟨Z2916,Z6592,Z2916,Z2916⟩⟩,⟨⟨Z461,Z4306,(R Z7404 u99 99),Z461⟩,⟨Z1108,(R Z5025 u117 117),Z1108,Z1108⟩,⟨Z2055,(R Z5790 u109 109),Z2055,Z2055⟩,⟨Z3322,(R Z6760 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z606,Z4602,(R (R Z7669 u99 99) u108 108),Z606⟩,⟨Z1322,Z5296,Z1322,Z1322⟩,⟨Z2401,Z5984,Z2401,Z2401⟩,⟨Z3530,(R (R Z6879 u52 52) u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,Z7073,(R u1 Z43 1)⟩,⟨Z791,Z4804,Z791,Z791⟩,⟨(R u1 Z1666 1),(R (R Z5484 u109 109) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u84 Z2701 84),(R Z6344 u52 52),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4092 u109 109),(R Z7258 u99 99),(R u71 Z330 71)⟩,⟨Z969,Z4934,Z969,Z969⟩,⟨Z1888,(R (R Z5597 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u121 Z2956 121),Z6664,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z497,Z4364,(R Z7475 u108 108),Z497⟩,⟨(R u71 Z1169 71),(R Z5052 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2105 u42 42),(R (R Z5815 u63 63) u127 127),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3357,Z6790,Z3357,Z3357⟩⟩,⟨⟨Z654,Z4654,(R Z7729 u108 108),Z654⟩,⟨(R u92 Z1421 92),(R Z5323 u117 117),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2461,Z6052,Z2461,Z2461⟩,⟨Z3579,Z6903,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3881,(R Z7114 u108 108),Z141⟩,⟨(R u1 Z823 1),(R Z4834 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6420,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),Z4203,(R (R Z7288 u52 52) u108 108),(R u71 Z362 71)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z4959,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5632,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u121 Z3046 121),Z6716,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z543,(R Z4411 u93 93),Z7538,Z543⟩,⟨(R Z1208 u20 20),(R (R Z5221 u63 63) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2206,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2206,Z2206⟩,⟨Z3424,Z6824,Z3424,Z3424⟩⟩,⟨⟨Z690,Z4702,(R (R Z7799 u99 99) u108 108),Z690⟩,⟨(R u92 Z1443 92),Z5361,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2507,Z6124,Z2507,Z2507⟩,⟨Z3633,(R Z6939 u99 99),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R Z7009 u99 99),(R u1 Z15 1)⟩,⟨(R u71 Z736 71),Z4739,(R Z7843 u108 108),(R u71 Z736 71)⟩,⟨(R (R Z1578 u23 23) u63 63),(R Z5418 u93 93),(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨Z2589,Z6224,Z2589,Z2589⟩⟩,⟨⟨(R Z269 u38 38),Z3998,Z7162,(R Z269 u38 38)⟩,⟨(R Z888 u20 20),(R Z4878 u109 109),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1788 u3 3),(R (R Z5555 u93 93) u117 117),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R Z2876 u127 127),(R Z6508 u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4262,(R Z7346 u99 99),(R u65 Z422 65)⟩,⟨Z1079,Z4985,Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z5685 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6745,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z577,Z4488,(R Z7619 u108 108),Z577⟩,⟨(R u121 Z1265 121),Z5278,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2261,(R (R Z5867 u63 63) u127 127),Z2261,Z2261⟩,⟨Z3495,(R Z6861 u52 52),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R Z7046 u99 99),(R u65 Z31 65)⟩,⟨Z772,(R Z4785 u93 93),Z772,Z772⟩,⟨(R u92 Z1638 92),Z5445,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2661,Z6292,Z2661,Z2661⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u23 23),Z4042,(R Z7200 u52 52),(R (R u7 (R Z317 u3 3) 7) u23 23)⟩,⟨Z915,(R (R Z4902 u63 63) u127 127),Z915,Z915⟩,⟨(R Z1844 u52 52),(R (R Z5577 u93 93) u117 117),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2924,Z6612,Z2924,Z2924⟩⟩,⟨⟨(R u106 Z473 106),(R Z4316 u93 93),(R Z7421 u52 52),(R u106 Z473 106)⟩,⟨Z1119,(R (R (R Z5035 u63 63) u109 109) u127 127),Z1119,Z1119⟩,⟨(R u102 Z2068 102),Z5796,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z3326,Z6771,Z3326,Z3326⟩⟩,⟨⟨Z620,(R (R Z4618 u63 63) u127 127),Z7704,Z620⟩,⟨Z1341,Z5300,Z1341,Z1341⟩,⟨(R Z2426 u63 63),(R Z6004 u99 99),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3546,Z6885,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,Z7081,(R u65 Z63 65)⟩,⟨Z799,Z4808,Z799,Z799⟩,⟨(R u1 Z1675 1),Z5489,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2706,Z6360,Z2706,Z2706⟩⟩,⟨⟨Z334,(R Z4108 u117 117),(R Z7265 u99 99),Z334⟩,⟨(R u84 Z1000 84),(R Z4938 u93 93),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1897,Z5620,Z1897,Z1897⟩,⟨(R u121 Z2960 121),Z6680,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z509,(R Z4375 u93 93),(R Z7485 u108 108),Z509⟩,⟨(R u71 Z1175 71),Z5195,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),(R Z5821 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3376,Z6798,Z3376,Z3376⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4670 u63 63) u127 127),(R (R Z7778 u99 99) u108 108),(R u46 Z661 46)⟩,⟨(R u92 Z1426 92),(R Z5333 u93 93),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u46 Z2469 46),Z6072,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3594,(R Z6913 u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3923,Z7122,(R (R Z164 u3 3) u20 20)⟩,⟨(R u65 Z845 65),Z4840,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1750 102),(R Z5512 u93 93),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6436 u108 108),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4224 u109 109),Z7293,(R u71 Z366 71)⟩,⟨Z1023,Z4963,Z1023,Z1023⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z5637 u63 63) u127 127),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z3060 121),Z6723,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z547,(R (R (R Z4419 u63 63) u93 93) u127 127),(R Z7557 u108 108),Z547⟩,⟨(R u84 Z1220 84),(R Z5229 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2213,(R (R Z5842 u63 63) u127 127),Z2213,Z2213⟩,⟨Z3430,Z6834,Z3430,Z3430⟩⟩,⟨⟨(R Z701 u110 110),(R Z4715 u117 117),(R Z7808 u108 108),(R Z701 u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5384,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),Z6148,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,(R Z6952 u99 99),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3754,(R Z7019 u99 99),(R u65 Z19 65)⟩,⟨(R u71 Z745 71),Z4746,(R (R Z7851 u52 52) u108 108),(R u71 Z745 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5426 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2610 u122 122),Z6240,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z287,Z4014,(R Z7169 u108 108),Z287⟩,⟨Z897,Z4883,Z897,Z897⟩,⟨Z1818,(R (R Z5561 u93 93) u109 109),Z1818,Z1818⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6524,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4282 u109 109),Z7367,(R u65 Z430 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4989,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2035,Z5695,Z2035,Z2035⟩,⟨(R u126 Z3305 126),Z6750,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u92 Z584 92),Z4502,(R Z7629 u108 108),(R u92 Z584 92)⟩,⟨(R u121 Z1277 121),(R (R Z5284 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2297 46),(R (R Z5872 u63 63) u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3503,(R Z6866 u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3806,Z7054,Z35⟩,⟨Z778,(R Z4791 u109 109),Z778,Z778⟩,⟨Z1646,(R Z5473 u109 109),Z1646,Z1646⟩,⟨(R Z2665 u99 99),Z6308,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z321 71),Z4056,(R Z7211 u108 108),(R u71 Z321 71)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z4923 u93 93),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1863,(R (R Z5582 u93 93) u117 117),Z1863,Z1863⟩,⟨Z2930,(R Z6632 u99 99),Z2930,Z2930⟩⟩,⟨⟨(R u106 Z481 106),(R Z4338 u109 109),(R Z7442 u52 52),(R u106 Z481 106)⟩,⟨Z1126,(R (R Z5041 u63 63) u127 127),Z1126,Z1126⟩,⟨Z2073,(R (R Z5801 u63 63) u127 127),Z2073,Z2073⟩,⟨Z3335,(R Z6777 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z626,(R Z4631 u109 109),(R Z7713 u99 99),Z626⟩,⟨(R Z1363 u28 28),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2449 u109 109),Z6020,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3551,Z6890,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,Z7096,(R u65 Z67 65)⟩,⟨Z806,(R Z4820 u93 93),Z806,Z806⟩,⟨(R u65 Z1694 65),(R (R Z5493 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u84 Z2710 84),Z6380,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4120 u63 63) u127 127),(R Z7273 u99 99),(R u7 Z338 7)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4945,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u102 Z1954 102),(R (R Z5624 u63 63) u127 127),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6696 u52 52) u108 108),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z517 u3 3),(R (R Z4390 u93 93) u109 109),(R Z7497 u108 108),(R Z517 u3 3)⟩,⟨Z1197,(R Z5208 u93 93),Z1197,Z1197⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R Z5828 u109 109) u117 117),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3385,(R Z6804 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R Z673 u30 30),Z4682,(R Z7783 u108 108),(R Z673 u30 30)⟩,⟨(R u92 Z1430 92),(R Z5344 u109 109),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2489,Z6092,Z2489,Z2489⟩,⟨Z3613,Z6920,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z189,(R (R Z3971 u63 63) u127 127),(R Z7141 u108 108),Z189⟩,⟨(R u65 Z856 65),Z4847,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5518 u93 93),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2826,Z6452,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z370 71),Z4232,Z7298,(R u71 Z370 71)⟩,⟨(R Z1044 u23 23),(R Z4970 u93 93),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1986 7),(R (R Z5642 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6727 u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z553,Z4446,(R Z7581 u99 99),Z553⟩,⟨Z1224,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1224,Z1224⟩,⟨(R Z2238 u108 108),(R (R Z5851 u63 63) u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3443,Z6848,Z3443,Z3443⟩⟩,⟨⟨Z705,(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z7814 u108 108),Z705⟩,⟨(R u126 Z1541 126),(R Z5391 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),Z6172,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,(R Z6967 u108 108),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R Z7031 u108 108),(R u65 Z23 65)⟩,⟨(R u71 Z751 71),Z4768,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1606,Z5434,Z1606,Z1606⟩,⟨Z2629,Z6260,Z2629,Z2629⟩⟩,⟨⟨(R u102 Z292 102),Z4024,(R Z7184 u108 108),(R u102 Z292 102)⟩,⟨(R u84 Z903 84),(R (R Z4888 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1823,(R Z5566 u93 93),Z1823,Z1823⟩,⟨Z2910,(R Z6576 u99 99),Z2910,Z2910⟩⟩,⟨⟨Z441,Z4291,(R (R Z7379 u99 99) u108 108),Z441⟩,⟨Z1104,Z5000,Z1104,Z1104⟩,⟨Z2049,(R (R Z5701 u63 63) u127 127),Z2049,Z2049⟩,⟨Z3318,Z6756,Z3318,Z3318⟩⟩,⟨⟨Z599,(R (R Z4512 u63 63) u127 127),(R Z7641 u52 52),Z599⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5290 u109 109),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5968,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3521,(R Z6874 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R Z7061 u99 99),(R u1 Z39 1)⟩,⟨Z783,(R (R Z4798 u63 63) u127 127),Z783,Z783⟩,⟨Z1652,(R (R Z5480 u63 63) u127 127),Z1652,Z1652⟩,⟨Z2697,Z6328,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z326 71),(R Z4068 u93 93),Z7227,(R u71 Z326 71)⟩,⟨(R u84 Z948 84),(R Z4929 u109 109),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5589,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u57 Z2947 57),(R (R Z6648 u52 52) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u106 Z486 106),(R Z4355 u117 117),(R Z7461 u99 99),(R u106 Z486 106)⟩,⟨(R u71 Z1161 71),(R Z5047 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z5807 u117 117),Z2083,Z2083⟩,⟨Z3351,(R Z6786 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z7719 u108 108),(R (R Z650 u93 93) u109 109)⟩,⟨(R u92 Z1373 92),Z5318,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6036,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3568,Z6895,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,Z7106,(R u65 Z71 65)⟩,⟨Z810,(R Z4830 u109 109),Z810,Z810⟩,⟨Z1715,(R (R Z5498 u63 63) u127 127),Z1715,Z1715⟩,⟨Z2735,Z6400,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z342 7),Z4194,(R Z7279 u108 108),(R u7 Z342 7)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4952 u93 93),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u102 Z1962 102),(R (R Z5628 u109 109) u117 117),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u57 Z3022 57),(R Z6712 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z535,(R Z4396 u93 93),Z7513,Z535⟩,⟨(R (R Z1204 u20 20) u23 23),Z5215,(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨Z2189,(R (R Z5833 u109 109) u117 117),Z2189,Z2189⟩,⟨Z3412,(R Z6814 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z683,Z4687,(R (R Z7792 u52 52) u108 108),Z683⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5351 u63 63) u127 127),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6108,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3617,Z6926,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3983,Z7151,(R u7 (R u1 Z206 1) 7)⟩,⟨Z871,Z4870,Z871,Z871⟩,⟨Z1767,(R Z5525 u93 93),Z1767,Z1767⟩,⟨(R Z2848 u23 23),Z6472,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u1 Z396 1),Z4246,Z7309,(R u1 Z396 1)⟩,⟨Z1050,(R Z4974 u93 93),Z1050,Z1050⟩,⟨(R u7 Z1993 7),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u92 Z3115 92),Z6734,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z561,(R Z4456 u117 117),(R Z7605 u99 99),Z561⟩,⟨(R u57 Z1239 57),(R Z5243 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2247,(R (R Z5856 u63 63) u127 127),Z2247,Z2247⟩,⟨Z3452,Z6853,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4730 u63 63) u127 127),(R Z7824 u99 99),(R u7 Z714 7)⟩,⟨(R u126 Z1546 126),Z5397,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2556 u117 117),Z6188,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3663,(R Z6978 u108 108),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R Z6990 u52 52),(R u1 Z6 1)⟩,⟨(R u7 Z723 7),Z4736,(R (R Z7832 u52 52) u99 99),(R u7 Z723 7)⟩,⟨Z1559,(R (R (R Z5414 u63 63) u117 117) u127 127),Z1559,Z1559⟩,⟨(R (R Z2584 u52 52) u58 58),Z6212,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3994 u93 93),(R (R Z7156 u52 52) u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨Z884,(R (R Z4875 u63 63) u127 127),Z884,Z884⟩,⟨Z1779,(R (R Z5551 u93 93) u109 109),Z1779,Z1779⟩,⟨(R (R Z2873 u117 117) u127 127),Z6492,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4252 u63 63) u127 127),Z7332,(R u65 Z415 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4982,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2012 71),Z5674,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3201 126),(R Z6741 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z573,(R (R Z4467 u63 63) u127 127),(R Z7615 u99 99),Z573⟩,⟨(R u57 Z1251 57),Z5252,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2252,(R Z5863 u117 117),Z2252,Z2252⟩,⟨Z3488,Z6858,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,Z7040,(R u65 Z28 65)⟩,⟨Z769,Z4782,Z769,Z769⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5439 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),(R Z6280 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4036 u117 117),Z7197,(R u7 Z306 7)⟩,⟨Z908,(R Z4894 u117 117),Z908,Z908⟩,⟨Z1833,(R (R Z5573 u93 93) u117 117),Z1833,Z1833⟩,⟨Z2920,(R Z6596 u52 52),Z2920,Z2920⟩⟩,⟨⟨(R Z462 u42 42),Z4307,(R Z7407 u108 108),(R Z462 u42 42)⟩,⟨Z1110,(R (R Z5028 u63 63) u127 127),Z1110,Z1110⟩,⟨(R u102 Z2058 102),(R (R Z5792 u109 109) u117 117),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3323,Z6761,Z3323,Z3323⟩⟩,⟨⟨Z609,Z4603,(R (R Z7671 u52 52) u99 99),Z609⟩,⟨(R u92 Z1326 92),(R (R Z5297 u63 63) u127 127),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2402,Z5988,Z2402,Z2402⟩,⟨Z3531,(R Z6880 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R Z7075 u99 99),(R u1 Z44 1)⟩,⟨Z796,(R Z4805 u109 109),Z796,Z796⟩,⟨(R u1 Z1668 1),(R Z5485 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u84 Z2702 84),Z6348,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u71 Z331 71),Z4096,(R Z7261 u108 108),(R u71 Z331 71)⟩,⟨(R u84 Z997 84),Z4935,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1893 u38 38),(R Z5617 u109 109),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2957 121),(R Z6668 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z499,(R (R Z4367 u63 63) u127 127),(R Z7479 u108 108),Z499⟩,⟨(R u71 Z1171 71),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5816 u63 63) u127 127),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3372,(R Z6791 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u46 Z656 46),(R Z4660 u117 117),(R Z7769 u99 99),(R u46 Z656 46)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5326 u63 63) u127 127),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2463,Z6056,Z2463,Z2463⟩,⟨Z3589,Z6905,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z156,Z3895,Z7119,Z156⟩,⟨(R u1 Z827 1),Z4835,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1744 102),(R (R Z5507 u63 63) u127 127),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u126 Z2809 126),(R Z6424 u99 99),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4206,(R Z7289 u108 108),(R u71 Z363 71)⟩,⟨(R u84 Z1015 84),Z4960,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5634 u117 117),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z3047 121),Z6717,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z544,(R Z4414 u93 93),(R Z7547 u99 99),Z544⟩,⟨(R u84 Z1209 84),(R Z5222 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2207,Z5838,Z2207,Z2207⟩,⟨Z3425,(R Z6825 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z692,(R (R Z4706 u63 63) u127 127),(R Z7800 u99 99),Z692⟩,⟨Z1458,(R (R Z5362 u63 63) u127 127),Z1458,Z1458⟩,⟨(R u57 Z2509 57),Z6128,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3635,Z6940,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,(R Z7012 u108 108),(R u1 Z16 1)⟩,⟨(R u71 Z739 71),Z4742,(R (R Z7844 u52 52) u108 108),(R u71 Z739 71)⟩,⟨(R (R Z1579 u23 23) u63 63),(R (R Z5423 u93 93) u109 109),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨Z2598,(R Z6228 u52 52),Z2598,Z2598⟩⟩,⟨⟨(R Z270 u38 38),Z3999,(R Z7163 u108 108),(R Z270 u38 38)⟩,⟨(R u84 Z891 84),(R (R Z4879 u109 109) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1789 u3 3),(R (R (R Z5558 u63 63) u93 93) u127 127),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6512,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4263,(R Z7349 u108 108),(R u65 Z424 65)⟩,⟨Z1082,Z4986,Z1082,Z1082⟩,⟨(R u71 Z2023 71),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3301 126),(R Z6746 u52 52),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u92 Z578 92),Z4490,(R Z7623 u108 108),(R u92 Z578 92)⟩,⟨(R u121 Z1270 121),Z5279,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2262,(R (R Z5868 u63 63) u127 127),Z2262,Z2262⟩,⟨Z3498,(R Z6863 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,Z7047,(R u65 Z32 65)⟩,⟨Z774,Z4786,Z774,Z774⟩,⟨Z1640,Z5447,Z1640,Z1640⟩,⟨(R Z2662 u99 99),Z6296,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u71 Z318 71),Z4044,Z7203,(R u71 Z318 71)⟩,⟨Z917,(R (R Z4903 u63 63) u127 127),Z917,Z917⟩,⟨Z1856,(R Z5578 u93 93),Z1856,Z1856⟩,⟨Z2925,(R Z6616 u108 108),Z2925,Z2925⟩⟩,⟨⟨(R u106 Z476 106),Z4319,(R Z7430 u108 108),(R u106 Z476 106)⟩,⟨Z1123,Z5036,Z1123,Z1123⟩,⟨(R u102 Z2070 102),(R Z5798 u117 117),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3327,(R Z6772 u99 99),Z3327,Z3327⟩⟩,⟨⟨Z621,(R (R Z4619 u63 63) u127 127),(R Z7705 u99 99),Z621⟩,⟨Z1355,(R (R Z5302 u63 63) u127 127),Z1355,Z1355⟩,⟨(R Z2427 u63 63),Z6008,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3547,Z6886,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,Z7083,(R u65 Z64 65)⟩,⟨Z800,Z4810,Z800,Z800⟩,⟨(R u1 Z1677 1),(R Z5490 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u84 Z2707 84),Z6368,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z335 7),Z4114,(R Z7268 u108 108),(R u7 Z335 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z4939,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5621 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2961 121),(R Z6684 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z512,(R Z4386 u93 93),(R Z7488 u52 52),Z512⟩,⟨Z1177,Z5199,Z1177,Z1177⟩,⟨(R u121 Z2125 121),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3378,(R Z6799 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z663,(R (R Z4671 u63 63) u127 127),(R Z7779 u99 99),Z663⟩,⟨(R u92 Z1427 92),(R Z5334 u93 93),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2472,(R Z6076 u99 99),Z2472,Z2472⟩,⟨Z3608,Z6914,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),Z3939,(R Z7124 u108 108),(R (R Z166 u3 3) u20 20)⟩,⟨(R u65 Z847 65),(R Z4841 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1751 102),(R (R Z5513 u93 93) u109 109),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u126 Z2816 126),Z6440,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4226,Z7294,(R u71 Z367 71)⟩,⟨Z1028,(R (R Z4965 u63 63) u127 127),Z1028,Z1028⟩,⟨Z1977,Z5638,Z1977,Z1977⟩,⟨(R Z3069 u127 127),(R Z6724 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z548,Z4422,(R Z7561 u108 108),Z548⟩,⟨(R u84 Z1221 84),(R (R Z5231 u93 93) u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2214,(R Z5848 u117 117),Z2214,Z2214⟩,⟨Z3433,(R Z6835 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R Z702 u110 110),(R Z4716 u117 117),(R Z7810 u52 52),(R Z702 u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5387,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2524 57),Z6152,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3644,(R Z6955 u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R (R Z7020 u52 52) u99 99),(R u65 Z20 65)⟩,⟨(R u71 Z746 71),(R Z4747 u117 117),(R Z7852 u52 52),(R u71 Z746 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5427 u93 93) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2611 u122 122),Z6244,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4018 u109 109),Z7176,(R u102 Z288 102)⟩,⟨Z899,(R Z4885 u117 117),Z899,Z899⟩,⟨Z1819,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1819,Z1819⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6528 u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4284 u109 109),(R Z7370 u99 99),(R u65 Z431 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4990 u63 63) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2036,Z5696,Z2036,Z2036⟩,⟨(R u126 Z3306 126),Z6751,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u92 Z586 92),Z4506,(R Z7630 u52 52),(R u92 Z586 92)⟩,⟨Z1288,(R Z5287 u109 109),Z1288,Z1288⟩,⟨(R u46 Z2299 46),Z5956,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3505,(R (R Z6867 u52 52) u99 99),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3818,Z7056,(R u1 Z36 1)⟩,⟨Z779,Z4792,Z779,Z779⟩,⟨(R u92 Z1649 92),Z5474,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2693,Z6316,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z322 71),Z4058,(R Z7220 u99 99),(R u71 Z322 71)⟩,⟨(R (R Z943 u3 3) u23 23),Z4924,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u57 Z2939 57),(R Z6636 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4340 u109 109),(R Z7454 u99 99),(R u106 Z482 106)⟩,⟨Z1127,(R Z5043 u117 117),Z1127,Z1127⟩,⟨Z2074,Z5802,Z2074,Z2074⟩,⟨Z3337,Z6779,Z3337,Z3337⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4636 u109 109) u117 117),(R (R Z7714 u99 99) u108 108),(R Z646 u93 93)⟩,⟨(R Z1364 u28 28),(R (R Z5311 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6024 u52 52),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3563,Z6892,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,Z7099,(R u65 Z68 65)⟩,⟨Z807,(R Z4821 u93 93),Z807,Z807⟩,⟨(R u65 Z1695 65),Z5494,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u84 Z2711 84),Z6384,(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨(R u7 Z339 7),Z4190,(R (R Z7274 u99 99) u108 108),(R u7 Z339 7)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z4946,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u102 Z1956 102),(R Z5625 u109 109),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z3018,(R Z6700 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z518 u3 3),(R (R Z4391 u93 93) u109 109),Z7503,(R Z518 u3 3)⟩,⟨Z1198,Z5209,Z1198,Z1198⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z5829 u109 109),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3386,Z6810,Z3386,Z3386⟩⟩,⟨⟨Z679,Z4683,(R Z7787 u108 108),Z679⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5345,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2490,(R Z6096 u52 52),Z2490,Z2490⟩,⟨Z3614,Z6921,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z194,Z3974,(R Z7143 u52 52),Z194⟩,⟨Z859,(R (R Z4848 u63 63) u127 127),Z859,Z859⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2828,Z6460,Z2828,Z2828⟩⟩,⟨⟨Z387,(R Z4238 u117 117),(R Z7300 u99 99),Z387⟩,⟨(R Z1046 u23 23),(R (R Z4971 u93 93) u109 109),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u7 Z1987 7),(R Z5643 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6729 u52 52),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z555,Z4447,(R Z7601 u108 108),Z555⟩,⟨(R u84 Z1227 84),Z5238,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z5852 u63 63) u127 127),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3445,(R Z6849 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z707 7),Z4722,(R (R Z7819 u99 99) u108 108),(R u7 Z707 7)⟩,⟨(R u126 Z1542 126),(R (R Z5393 u109 109) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2542 121),Z6176,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3653,Z6971,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R (R Z7032 u52 52) u108 108),(R u65 Z24 65)⟩,⟨Z754,Z4769,Z754,Z754⟩,⟨Z1614,(R Z5435 u109 109),Z1614,Z1614⟩,⟨Z2631,Z6264,Z2631,Z2631⟩⟩,⟨⟨(R u102 Z293 102),Z4026,Z7185,(R u102 Z293 102)⟩,⟨(R u84 Z904 84),Z4889,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1825,(R (R Z5568 u93 93) u117 117),Z1825,Z1825⟩,⟨Z2911,Z6580,Z2911,Z2911⟩⟩,⟨⟨Z443,Z4292,(R (R Z7381 u52 52) u99 99),Z443⟩,⟨Z1105,(R (R Z5001 u63 63) u127 127),Z1105,Z1105⟩,⟨(R Z2052 u38 38),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3319,(R Z6757 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z602,(R Z4590 u109 109),(R Z7653 u99 99),Z602⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5291 u63 63) u109 109) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5972,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3522,Z6875,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,(R Z7064 u108 108),(R u1 Z40 1)⟩,⟨Z787,(R Z4799 u93 93),Z787,Z787⟩,⟨Z1656,(R Z5481 u109 109),Z1656,Z1656⟩,⟨Z2698,Z6332,Z2698,Z2698⟩⟩,⟨⟨(R u71 Z327 71),Z4074,(R Z7234 u108 108),(R u71 Z327 71)⟩,⟨(R u84 Z950 84),Z4931,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5591,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6652 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z487,(R Z4356 u117 117),(R Z7464 u108 108),Z487⟩,⟨(R u71 Z1163 71),Z5048,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),(R (R Z5810 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,Z6787,Z3352,Z3352⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R Z4647 u63 63) u109 109) u127 127),(R Z7723 u108 108),(R (R Z651 u93 93) u109 109)⟩,⟨(R u92 Z1375 92),(R Z5319 u109 109),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2454,Z6040,Z2454,Z2454⟩,⟨Z3569,(R Z6897 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,Z7107,(R u71 (R u65 Z115 65) 71)⟩,⟨Z811,Z4831,Z811,Z811⟩,⟨Z1728,(R Z5499 u117 117),Z1728,Z1728⟩,⟨(R (R Z2740 u54 54) u61 61),Z6404,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z4195,Z7280,(R u7 Z343 7)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z4953,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u102 Z1963 102),(R Z5629 u109 109),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z3032 57),Z6713,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z538,(R Z4399 u93 93),(R Z7515 u99 99),Z538⟩,⟨(R (R Z1205 u20 20) u23 23),Z5216,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2194,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2194,Z2194⟩,⟨Z3413,Z6815,Z3413,Z3413⟩⟩,⟨⟨Z684,(R (R Z4690 u63 63) u127 127),(R Z7793 u108 108),Z684⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5354,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6112,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3619,(R Z6928 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3984,(R Z7152 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z873,Z4871,Z873,Z873⟩,⟨Z1768,(R Z5526 u93 93),Z1768,Z1768⟩,⟨(R (R Z2849 u23 23) u63 63),Z6476,(R (R Z2849 u23 23) u63 63),(R (R Z2849 u23 23) u63 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4247,(R Z7313 u99 99),(R u1 Z398 1)⟩,⟨(R Z1070 u93 93),(R (R Z4975 u93 93) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1995 7),(R (R Z5651 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3118 u108 108) u122 122),Z6735,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z564,Z4458,(R Z7608 u108 108),Z564⟩,⟨(R u57 Z1242 57),Z5244,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,(R Z5857 u117 117),Z2248,Z2248⟩,⟨Z3469,(R Z6854 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4731 u63 63) u127 127),(R (R Z7825 u52 52) u99 99),(R u7 Z716 7)⟩,⟨(R Z1547 u93 93),(R (R Z5402 u63 63) u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2560,Z6192,Z2560,Z2560⟩,⟨Z3665,(R Z6980 u52 52),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3696,(R Z7002 u99 99),(R u1 Z7 1)⟩,⟨(R u7 Z725 7),(R Z4737 u93 93),(R Z7837 u108 108),(R u7 Z725 7)⟩,⟨(R Z1574 u23 23),(R (R Z5416 u63 63) u127 127),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6216,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z247,(R Z3995 u93 93),(R Z7157 u99 99),Z247⟩,⟨(R Z885 u20 20),(R Z4876 u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1782,(R Z5552 u93 93),Z1782,Z1782⟩,⟨(R Z2874 u117 117),Z6500,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4256,Z7334,(R u65 Z418 65)⟩,⟨Z1076,(R Z4983 u109 109),Z1076,Z1076⟩,⟨(R u71 Z2013 71),Z5678,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3203 126),Z6743,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z574,Z4478,(R (R Z7616 u52 52) u99 99),Z574⟩,⟨(R u57 Z1253 57),(R (R Z5257 u63 63) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2259,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2259,Z2259⟩,⟨Z3489,(R Z6859 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3783,Z7041,(R u65 Z29 65)⟩,⟨Z770,(R (R Z4783 u63 63) u127 127),Z770,Z770⟩,⟨(R u92 Z1633 92),Z5440,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2646,Z6284,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z308 7),Z4038,(R Z7198 u108 108),(R u7 Z308 7)⟩,⟨Z909,(R (R (R Z4900 u63 63) u117 117) u127 127),Z909,Z909⟩,⟨Z1836,(R Z5574 u93 93),Z1836,Z1836⟩,⟨Z2921,Z6600,Z2921,Z2921⟩⟩,⟨⟨(R u106 Z470 106),Z4308,(R Z7416 u99 99),(R u106 Z470 106)⟩,⟨Z1114,(R Z5030 u109 109),Z1114,Z1114⟩,⟨Z2061,(R Z5793 u109 109),Z2061,Z2061⟩,⟨Z3324,(R Z6762 u52 52),Z3324,Z3324⟩⟩,⟨⟨Z615,Z4610,(R (R Z7683 u52 52) u108 108),Z615⟩,⟨(R u92 Z1328 92),Z5298,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2423,Z5996,Z2423,Z2423⟩,⟨Z3534,(R Z6881 u52 52),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3832,Z7076,(R u1 Z45 1)⟩,⟨Z797,Z4806,Z797,Z797⟩,⟨(R u1 Z1672 1),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2704,Z6352,Z2704,Z2704⟩⟩,⟨⟨(R u71 Z332 71),Z4099,Z7262,(R u71 Z332 71)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z4936 u63 63) u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R Z1894 u38 38),Z5618,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2958 121),Z6672,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z500,(R Z4371 u93 93),(R Z7483 u108 108),Z500⟩,⟨(R u71 Z1172 71),Z5054,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5817 u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3373,Z6794,Z3373,Z3373⟩⟩,⟨⟨Z657,Z4666,(R Z7772 u108 108),Z657⟩,⟨(R u92 Z1423 92),(R Z5331 u93 93),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R u46 Z2465 46),Z6060,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3591,Z6906,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3907,Z7120,(R (R Z162 u3 3) u20 20)⟩,⟨(R u65 Z840 65),Z4836,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1746 106),(R (R Z5508 u63 63) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6428,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4218,(R Z7290 u52 52),(R u71 Z364 71)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z4961,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5635,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z3058 121),Z6719,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z545,(R Z4415 u93 93),(R (R Z7548 u99 99) u108 108),Z545⟩,⟨Z1212,(R Z5223 u93 93),Z1212,Z1212⟩,⟨Z2210,Z5840,Z2210,Z2210⟩,⟨Z3427,Z6831,Z3427,Z3427⟩⟩,⟨⟨Z695,(R (R Z4707 u63 63) u127 127),(R (R Z7801 u52 52) u99 99),Z695⟩,⟨Z1461,(R Z5382 u109 109),Z1461,Z1461⟩,⟨(R u57 Z2512 57),Z6136,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3639,(R Z6942 u108 108),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3742,(R Z7017 u99 99),(R u1 Z17 1)⟩,⟨(R u71 Z740 71),Z4744,(R Z7845 u108 108),(R u71 Z740 71)⟩,⟨(R Z1600 u93 93),(R Z5424 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2607 u122 122),Z6232,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R Z271 u38 38),Z4002,(R Z7167 u108 108),(R Z271 u38 38)⟩,⟨(R u84 Z892 84),(R Z4880 u109 109),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1790 u3 3),(R (R Z5559 u93 93) u109 109),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2878,Z6516,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),Z4266,(R Z7351 u52 52),(R u65 Z427 65)⟩,⟨Z1088,(R Z4987 u117 117),Z1088,Z1088⟩,⟨(R Z2024 u99 99),Z5691,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 Z3302 126),Z6748,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u92 Z580 92),Z4494,(R Z7627 u108 108),(R u92 Z580 92)⟩,⟨(R u121 Z1271 121),Z5280,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2265 u42 42),(R (R (R Z5870 u63 63) u117 117) u127 127),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3500,(R Z6864 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R Z7049 u108 108),(R u65 Z33 65)⟩,⟨Z775,Z4787,Z775,Z775⟩,⟨(R u92 Z1643 92),Z5448,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R Z2663 u99 99),Z6300,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4046 u63 63) u127 127),Z7204,(R u71 Z319 71)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z4921,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1857,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1857,Z1857⟩,⟨Z2926,Z6620,Z2926,Z2926⟩⟩,⟨⟨Z478,Z4322,(R Z7437 u99 99),Z478⟩,⟨Z1124,(R Z5038 u117 117),Z1124,Z1124⟩,⟨(R u102 Z2071 102),Z5799,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3328,Z6774,Z3328,Z3328⟩⟩,⟨⟨Z623,(R Z4624 u109 109),(R Z7708 u108 108),Z623⟩,⟨Z1358,(R Z5303 u117 117),Z1358,Z1358⟩,⟨Z2434,Z6012,Z2434,Z2434⟩,⟨Z3548,Z6888,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R Z7088 u99 99),(R u65 Z65 65)⟩,⟨Z803,(R (R Z4812 u63 63) u127 127),Z803,Z803⟩,⟨(R u1 Z1678 1),Z5491,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u84 Z2708 84),Z6372,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u7 Z336 7),Z4116,Z7269,(R u7 Z336 7)⟩,⟨(R u84 Z1002 84),Z4943,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1951 102),Z5622,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z2962 121),Z6688,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z514 u3 3),(R Z4387 u93 93),Z7489,(R Z514 u3 3)⟩,⟨Z1182,Z5202,Z1182,Z1182⟩,⟨(R u106 Z2171 106),(R Z5826 u109 109),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3382,Z6800,Z3382,Z3382⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4672 u63 63) u127 127),(R (R Z7780 u52 52) u99 99),(R u46 Z665 46)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R Z2479 u64 64),Z6080,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3609,Z6917,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3947,Z7127,(R u84 Z183 84)⟩,⟨(R u65 Z849 65),Z4842,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1752 106),(R Z5514 u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6444 u52 52),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4228,Z7295,(R u71 Z368 71)⟩,⟨Z1032,(R Z4966 u93 93),Z1032,Z1032⟩,⟨(R u7 Z1981 7),(R Z5639 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,Z6725,Z3071,Z3071⟩⟩,⟨⟨Z550,Z4434,(R (R Z7562 u52 52) u108 108),Z550⟩,⟨Z1222,(R Z5232 u93 93),Z1222,Z1222⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3437,Z6836,Z3437,Z3437⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z7812 u108 108),(R Z703 u110 110)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5389 u63 63) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2525 57),Z6160,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3645,Z6959,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R Z7023 u108 108),(R u65 Z21 65)⟩,⟨(R u71 Z748 71),Z4749,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1604 u127 127),(R (R (R Z5430 u63 63) u93 93) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2612 u122 122),Z6248,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4020 u109 109),Z7179,(R u102 Z289 102)⟩,⟨(R u84 Z901 84),Z4886,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1820,(R (R Z5563 u93 93) u109 109),Z1820,Z1820⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6532,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z436,Z4286,(R Z7377 u99 99),Z436⟩,⟨(R (R Z1102 u30 30) u54 54),Z4993,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2047,(R (R Z5697 u63 63) u127 127),Z2047,Z2047⟩,⟨(R Z3315 u127 127),Z6753,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u92 Z589 92),Z4508,Z7634,(R u92 Z589 92)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5288 u109 109) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2304 46),Z5960,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3517,(R Z6870 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3821,Z7057,(R u1 Z37 1)⟩,⟨Z780,Z4793,Z780,Z780⟩,⟨(R u92 Z1650 92),Z5475,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2695,Z6320,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z324 71),Z4064,(R Z7223 u108 108),(R u71 Z324 71)⟩,⟨(R u84 Z945 84),Z4925,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R (R Z5585 u63 63) u93 93) u127 127),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u57 Z2941 57),(R (R Z6640 u99 99) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u106 Z484 106),Z4342,(R Z7457 u108 108),(R u106 Z484 106)⟩,⟨Z1128,Z5044,Z1128,Z1128⟩,⟨Z2076,Z5804,Z2076,Z2076⟩,⟨Z3339,Z6784,Z3339,Z3339⟩⟩,⟨⟨(R Z647 u109 109),(R Z4642 u109 109),(R Z7715 u99 99),(R Z647 u109 109)⟩,⟨(R Z1365 u28 28),(R (R Z5312 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6028,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3564,Z6893,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,Z7101,(R u65 Z69 65)⟩,⟨Z808,(R (R Z4822 u93 93) u117 117),Z808,Z808⟩,⟨(R Z1706 u99 99),(R Z5495 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u84 Z2712 84),Z6392,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u7 Z340 7),Z4191,(R Z7275 u99 99),(R u7 Z340 7)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z4950,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u102 Z1957 102),(R Z5626 u109 109),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3020 57),(R Z6704 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4392 u93 93) u109 109),(R Z7505 u99 99),(R Z519 u3 3)⟩,⟨Z1202,Z5213,Z1202,Z1202⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3388,(R Z6811 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z680,Z4684,Z7790,Z680⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5346,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2500,Z6100,Z2500,Z2500⟩,⟨Z3615,Z6923,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3976,(R Z7145 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨Z864,(R Z4868 u109 109),Z864,Z864⟩,⟨(R u102 Z1757 102),(R Z5523 u93 93),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2831,Z6464,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z389 1),(R Z4239 u117 117),(R Z7303 u108 108),(R u1 Z389 1)⟩,⟨(R Z1047 u23 23),(R Z4972 u93 93),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u7 Z1990 7),(R (R Z5646 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6731,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z557,Z4448,(R Z7603 u52 52),Z557⟩,⟨Z1232,(R Z5239 u109 109),Z1232,Z1232⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5853 u117 117),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3446,Z6851,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z710 7),Z4723,(R (R Z7821 u52 52) u99 99),(R u7 Z710 7)⟩,⟨(R u126 Z1544 126),(R Z5395 u109 109),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2547 121),Z6180,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3656,Z6973,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,Z7037,(R u65 Z25 65)⟩,⟨Z758,Z4771,Z758,Z758⟩,⟨(R (R Z1627 u28 28) u30 30),Z5436,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2632,(R Z6268 u99 99),Z2632,Z2632⟩⟩,⟨⟨Z294,Z4027,Z7190,Z294⟩,⟨(R u84 Z905 84),(R Z4890 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1827,(R Z5569 u93 93),Z1827,Z1827⟩,⟨Z2912,Z6584,Z2912,Z2912⟩⟩,⟨⟨Z446,(R Z4300 u117 117),(R Z7384 u108 108),Z446⟩,⟨Z1106,Z5023,Z1106,Z1106⟩,⟨(R Z2053 u38 38),(R (R Z5706 u63 63) u127 127),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3320,Z6758,Z3320,Z3320⟩⟩,⟨⟨Z603,Z4594,(R Z7656 u108 108),Z603⟩,⟨(R u92 Z1315 92),Z5292,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5976,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3524,(R Z6876 u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,Z7070,(R u1 Z41 1)⟩,⟨Z788,Z4800,Z788,Z788⟩,⟨Z1659,(R Z5482 u109 109),Z1659,Z1659⟩,⟨(R u84 Z2699 84),(R Z6336 u108 108),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u71 Z328 71),Z4086,(R Z7241 u99 99),(R u71 Z328 71)⟩,⟨(R u84 Z952 84),Z4932,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,Z5592,Z1871,Z1871⟩,⟨(R u121 Z2954 121),Z6656,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z493,Z4358,(R (R Z7470 u99 99) u108 108),Z493⟩,⟨(R u71 Z1165 71),(R (R Z5050 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2097 57),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3353,Z6788,Z3353,Z3353⟩⟩,⟨⟨Z652,(R (R (R Z4648 u63 63) u109 109) u127 127),(R Z7727 u108 108),Z652⟩,⟨Z1384,Z5320,Z1384,Z1384⟩,⟨(R u46 Z2456 46),Z6044,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3570,Z6900,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,Z7109,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z814 1),Z4832,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5500,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6408,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4196,(R Z7283 u108 108),(R u7 Z344 7)⟩,⟨(R u84 Z1012 84),Z4957,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u102 Z1966 102),(R Z5630 u109 109),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u57 Z3033 57),Z6714,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z540,(R Z4402 u93 93),(R Z7518 u108 108),Z540⟩,⟨(R Z1206 u23 23),Z5217,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2196,(R Z5835 u109 109),Z2196,Z2196⟩,⟨Z3417,Z6818,Z3417,Z3417⟩⟩,⟨⟨Z686,(R (R Z4691 u63 63) u127 127),(R Z7796 u52 52),Z686⟩,⟨(R u92 Z1439 92),(R Z5355 u109 109),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R Z2504 u110 110),Z6116,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3620,Z6934,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3986,(R Z7153 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨Z881,(R Z4872 u117 117),Z881,Z881⟩,⟨Z1770,(R Z5527 u93 93),Z1770,Z1770⟩,⟨(R (R Z2850 u23 23) u63 63),(R Z6480 u108 108),(R (R Z2850 u23 23) u63 63),(R (R Z2850 u23 23) u63 63)⟩⟩,⟨⟨(R u1 Z401 1),Z4248,Z7320,(R u1 Z401 1)⟩,⟨(R Z1072 u117 117),(R Z4976 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1996 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3195 126),Z6737,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z569 u28 28),Z4462,(R Z7612 u99 99),(R Z569 u28 28)⟩,⟨(R u57 Z1245 57),(R (R Z5246 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2249,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2249,Z2249⟩,⟨Z3470,Z6855,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4732 u63 63) u127 127),(R (R Z7827 u99 99) u108 108),(R u7 Z719 7)⟩,⟨Z1553,Z5405,Z1553,Z1553⟩,⟨Z2570,Z6200,Z2570,Z2570⟩,⟨Z3666,Z6983,Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41241 ok41241)
