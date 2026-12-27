import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s28186 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 109960491499578) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 123151745237044) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 16845979722) (lf 6375989323) (lf 6375989323)) (node (lf 136905708339384) (lf 8781388850795878055956) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 614411) (lf 1116978477548240924) (lf 614411) (lf 614411)) (node (lf 11437512784544503578646) (lf 12214550582) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135254830104726) (lf 1130534361105285182) (lf 135254830104726) (lf 135254830104726)) (node (lf 3162407) (lf 828753601236353050) (lf 3162407) (lf 3162407))) (node (node (lf 5704491029) (lf 10469851164) (lf 5704491029) (lf 5704491029)) (node (lf 5570617411) (lf 136352327729216) (lf 5570617411) (lf 5570617411)) (node (lf 127558517031076) (lf 6125057697579801018376) (lf 127558517031076) (lf 127558517031076)) (node (lf 3391829) (lf 7010555471708161441828) (lf 3391829) (lf 3391829))) (node (node (lf 10671579287) (lf 123152416636968) (lf 10671579287) (lf 10671579287)) (node (lf 114912455614661) (lf 1130493675550572552) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960551) (lf 6272568601973985820684) (lf 7449960551) (lf 7449960551)) (node (lf 85771235967004) (lf 936856486981271620) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1204363) (lf 1116998270033264704) (lf 1204363) (lf 1204363)) (node (lf 103915728511117) (lf 1035937872303685684) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 1130534359360454692) (lf 1712209) (lf 1712209)) (node (lf 1153058959399813308) (lf 1044936278552674324) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 112711552966797) (lf 7379517370382741323804) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651826838) (lf 954873077803057210) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696389844703002698) (lf 1130525566220091472) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3424565) (lf 12349472816) (lf 3424565) (lf 3424565))) (node (node (lf 10671546515) (lf 116553870114856) (lf 10671546515) (lf 10671546515)) (node (lf 13758931139) (lf 13422641224) (lf 13758931139) (lf 13758931139)) (node (lf 128108608413863) (lf 747672310840082440) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359079) (lf 7305703377987562766374) (lf 3359079) (lf 3359079))) (node (node (lf 15235080355) (lf 7379517379178834346028) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 1130494775330652172) (lf 1663051) (lf 1663051)) (node (lf 1657385143260479536) (lf 111060070252556) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 136348502523944) (lf 7674737355146901635140) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 10000343173) (lf 1008922873824018516) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 1035951066443415604) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322158224) (lf 1130507971483648042) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3211529) (lf 12349259798) (lf 3211529) (lf 3211529))) (node (node (lf 1695879) (lf 10469457948) (lf 1695879) (lf 1695879)) (node (lf 12684992669) (lf 7114276922) (lf 12684992669) (lf 12684992669)) (node (lf 123160269275294) (lf 81372987424776) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375425) (lf 127556100358206) (lf 3375425) (lf 3375425))) (node (node (lf 50031738740763) (lf 112155286781992) (lf 50031738740763) (lf 50031738740763)) (node (lf 98531217785703672605851654) (lf 136353133035596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274569) (lf 909828288926007304) (lf 7047274569) (lf 7047274569)) (node (lf 3375481) (lf 891803991590617126) (lf 3375481) (lf 3375481))) (node (node (lf 88859811120685952352403462) (lf 8486403088396713525292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 1130493676490096662) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 8560081960708442816524) (lf 2023635) (lf 2023635)) (node (lf 1008900883859898412) (lf 1044949469739286608) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 1368199) (lf 15435874315) (lf 1368199) (lf 1368199)) (node (lf 3959857203) (lf 8265042165009354391606) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486509076) (lf 1130525564072607792) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3277079) (lf 936849887629803542) (lf 3277079) (lf 3277079))) (node (node (lf 1204243) (lf 918820093004709916) (lf 1204243) (lf 1204243)) (node (lf 106115691421881) (lf 109964048269376) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892579) (lf 7305586267904576503816) (lf 1892579) (lf 1892579)) (node (lf 3408201) (lf 15972810840) (lf 3408201) (lf 3408201))) (node (node (lf 86322065875085) (lf 112156226453544) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874311) (lf 868442) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076604459) (lf 8560181037701221892104) (lf 61030076604459) (lf 61030076604459)) (node (lf 3383707) (lf 1044928579018358826) (lf 3383707) (lf 3383707))) (node (node (lf 57727649128457) (lf 1116987273641803820) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323589) (lf 1130500273828397082) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712130791) (lf 6125012668180596998164) (lf 16712130791) (lf 16712130791)) (lf 9328869428)))) (node (node (node (node (lf 548883) (lf 6040272907) (lf 548883) (lf 548883)) (node (lf 59926403964965) (lf 900825483422728244) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449862223) (lf 16846225512) (lf 7449862223) (lf 7449862223)) (node (lf 1007675) (lf 7674593213570546450452) (lf 1007675) (lf 1007675))) (node (node (lf 1663115) (lf 7379472334386467536924) (lf 1663115) (lf 1663115)) (node (lf 101717107957911) (lf 1035927976967716918) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332425) (lf 1130534361507938372) (lf 53332287332425) (lf 53332287332425)) (node (lf 3408169) (lf 1044936278955327514) (lf 3408169) (lf 3408169))) (node (node (lf 117108525670547) (lf 918828887084204072) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235326147) (lf 112163608428616) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616135) (lf 7305649318299359805448) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539285) (lf 792723700276658212) (lf 3539285) (lf 3539285))) (node (node (lf 14966579351) (lf 15435874344) (lf 14966579351) (lf 14966579351)) (node (lf 114912455614601) (lf 138001058430984) (lf 114912455614601) (lf 114912455614601)) (node (lf 1958094) (lf 6272586616372495335436) (lf 1958094) (lf 1958094)) (node (lf 10469212171) (lf 108863999901766) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1597587) (lf 954873081225707592) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 1035940071326974004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223433) (lf 1130507971215212582) (lf 6510223433) (lf 6510223433)) (node (lf 141303889002688) (lf 7674728321559367811092) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 7527046286980976582794) (lf 8264961085922410414108) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 136352328261814) (lf 1117002666804314170) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 138004279394392) (lf 15101305037) (lf 15101305037)) (node (lf 3359031) (lf 114361021104176) (lf 3359031) (lf 3359031))) (node (node (lf 1543675913) (lf 136347495333928) (lf 1543675913) (lf 1543675913)) (node (lf 14295834821) (lf 9150539935839179931724) (lf 14295834821) (lf 14295834821)) (node (lf 135805726941383) (lf 7010528434717234380808) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391851) (lf 8781442903887011250214) (lf 3391851) (lf 3391851))) (node (node (lf 1351717) (lf 9150404810258172526636) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 1130512367516958732) (lf 58829979639883) (lf 58829979639883)) (node (lf 1007735) (lf 7305649320498383061004) (lf 1007735) (lf 1007735)) (node (lf 1138728) (lf 936856480538820676) (lf 1138728) (lf 1138728)))) (node (node (node (lf 11074117765) (lf 9329000538) (lf 11074117765) (lf 11074117765)) (node (lf 3288703017) (lf 868404) (lf 3288703017) (lf 3288703017)) (node (lf 1745107) (lf 1130517867088445482) (lf 1745107) (lf 1745107)) (node (lf 3244301) (lf 130851950936086) (lf 3244301) (lf 3244301))) (node (node (lf 1140957193) (lf 8265006121918684200988) (lf 1140957193) (lf 1140957193)) (node (lf 11732417495893935505438) (lf 123152416636986) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 193520556769360) (lf 828743704423596040) (lf 193520556769360) (lf 193520556769360)) (node (lf 3506497) (lf 130855037943876) (lf 3506497) (lf 3506497))) (node (node (lf 85232590957989897410068490) (lf 7114014760) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13893181639) (lf 8486511196778003169364) (lf 13893181639) (lf 13893181639)) (node (lf 8121032777) (lf 1044936277747367944) (lf 8121032777) (lf 8121032777)) (node (lf 3473785) (lf 1044926379995103270) (lf 3473785) (lf 3473785))) (node (node (lf 1035927981061849222) (lf 918828889097732140) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 138001058545686) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056371) (lf 936849886958714892) (lf 2056371) (lf 2056371)) (lf 94567328989228))) (node (node (node (lf 4899282953) (lf 16643981323) (lf 4899282953) (lf 4899282953)) (node (lf 100067571941522) (lf 8265060179407863906358) (lf 100067571941522) (lf 100067571941522)) (node (lf 120960574963908) (lf 138002266783818) (lf 120960574963908) (lf 120960574963908)) (node (lf 3490073) (lf 891795195497594902) (lf 3490073) (lf 3490073))) (node (node (lf 10403094675) (lf 8486457122796149047324) (lf 10403094675) (lf 10403094675)) (node (lf 106115557171377) (lf 8265096213702441074752) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007331) (lf 7305604282303086018568) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 7305658340891777351716) (lf 3244363) (lf 3244363))) (node (node (lf 990878240020267148) (lf 13690830888) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259986953) (lf 15033253984) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288167125515646877738) (lf 1044909887320686600) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 774704907143184412) (lf 101166881636400) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 58827831877675) (lf 918834384642424884) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132676) (lf 1130512368456482842) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577781943) (lf 93468420816916) (lf 16577781943) (lf 16577781943)) (lf 425995)))) (node (node (node (node (lf 1138821) (lf 136348502523962) (lf 1138821) (lf 1138821)) (node (lf 11068532859376786292772) (lf 1008911876090232884) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040730831) (lf 792723702625468452) (lf 16040730831) (lf 16040730831)) (node (lf 2056413) (lf 8781397857995132813332) (lf 2056413) (lf 2056413))) (node (node (lf 80999653353768227677749252) (lf 864776894657495068) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101717107859607) (lf 900825483422728250) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385289) (lf 1130531063107223622) (lf 5973385289) (lf 5973385289)) (node (lf 3244331) (lf 12349374500) (lf 3244331) (lf 3244331))) (node (node (lf 116558702747794) (lf 94565113888808) (lf 116558702747794) (lf 116558702747794)) (node (lf 14161633475) (lf 1008916274136957000) (lf 14161633475) (lf 14161633475)) (node (lf 65428391780423) (lf 6272640657369000624136) (lf 65428391780423) (lf 65428391780423)) (node (lf 3490139) (lf 1044936279626416164) (lf 3490139) (lf 3490139))) (node (node (lf 2885984291) (lf 819749693805723692) (lf 2885984291) (lf 2885984291)) (node (lf 128106595131529) (lf 1130517864806744072) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944145) (lf 8559982881516640485388) (lf 7449944145) (lf 7449944145)) (node (lf 94567328481320) (lf 1044946176573243466) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 872488965) (lf 1117002667811340360) (lf 872488965) (lf 872488965)) (node (lf 3288719403) (lf 1008922871206674484) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556937) (lf 1130517866820010022) (lf 123709085556937) (lf 123709085556937)) (node (lf 3252619) (lf 7674755343157132083220) (lf 3252619) (lf 3252619))) (node (node (lf 81605370723245044590002182) (lf 100066027552796) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16644571321) (lf 13690830906) (lf 16644571321) (lf 16644571321)) (node (lf 14832738461) (lf 1130534363923857512) (lf 14832738461) (lf 14832738461)) (node (lf 3391803) (lf 12752191550) (lf 3391803) (lf 3391803))) (node (node (lf 153937533648916) (lf 918834384642424872) (lf 153937533648916) (lf 153937533648916)) (node (lf 117111747289221) (lf 8486511192379956658252) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266394310) (lf 7305703361494888349704) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375473) (lf 855775194571587622) (lf 3375473) (lf 3375473))) (node (node (lf 11611185315) (lf 1116987273641410604) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385855918090) (lf 1130534357749841932) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1007715) (lf 7305658327697637818380) (lf 1007715) (lf 1007715)) (node (lf 819749699509993516) (lf 8781560015069509140550) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 13221798021) (lf 737291) (lf 13221798021) (lf 13221798021)) (node (lf 106114751766673) (lf 918834384642457654) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728659) (lf 1130534359763107882) (lf 1728659) (lf 1728659)) (node (lf 3211535) (lf 6494001593950499291158) (lf 3211535) (lf 3211535))) (node (node (lf 5435957257) (lf 7527172387765978988572) (lf 5435957257) (lf 5435957257)) (node (lf 12886466742) (lf 15435874362) (lf 12886466742) (lf 12886466742)) (node (lf 123709958095056) (lf 8559955857719852957704) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195205) (lf 114362765934666) (lf 3195205) (lf 3195205))) (node (node (lf 86871821664394) (lf 105559156588584) (lf 86871821664394) (lf 86871821664394)) (node (lf 15503843527) (lf 136353669906516) (lf 15503843527) (lf 15503843527)) (node (lf 16712016103) (lf 855758701897170952) (lf 16712016103) (lf 16712016103)) (node (lf 3219847) (lf 7305703380186586021930) (lf 3219847) (lf 3219847))) (node (node (lf 22542605918217) (lf 9150539918246993887276) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124497688531386436) (lf 1130517865746268182) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1126035161941164210) (lf 8781695091172493295628) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 11543085067))) (node (node (node (lf 900799099506311300) (lf 819740897712603164) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11363716796102272647188) (lf 112162400469046) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 120960574849172) (lf 138003608961118) (lf 120960574849172) (lf 120960574849172)) (node (lf 3277083) (lf 91269800181786) (lf 3277083) (lf 3277083))) (node (node (lf 12013723795) (lf 1008892084881145884) (lf 12013723795) (lf 12013723795)) (node (lf 1153027620231151792) (lf 1008911876090445888) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906660549) (lf 12349145096) (lf 15906660549) (lf 15906660549)) (node (lf 3375437) (lf 8781397866791225835556) (lf 3375437) (lf 3375437))) (node (node (lf 990895282651824268) (lf 116555346772008) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 48933166948361) (lf 16643981418) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742765) (lf 6051198665889813790732) (lf 7315742765) (lf 7315742765)) (node (lf 85770967138332) (lf 936845485422542896) (lf 85770967138332) (lf 85770967138332))) (node (node (lf 90068884478223274941366282) (lf 1035927976698888244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 16845668388) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1693419988264583272) (lf 111060607123476) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 954863185889493046)))) (node (node (node (node (lf 1138823) (lf 1138746) (lf 1138823) (lf 1138823)) (node (lf 103915460059301) (lf 918844280247222324) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972615) (lf 1130512369127571492) (lf 14966972615) (lf 14966972615)) (node (lf 2105533) (lf 792714904183635988) (lf 2105533) (lf 2105533))) (node (node (lf 95118293082253) (lf 85769020932124) (lf 95118293082253) (lf 95118293082253)) (node (lf 7010591510958326464662) (lf 1035933474257109050) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967257) (lf 1130525565817438282) (lf 8120967257) (lf 8120967257)) (node (lf 3178801) (lf 104464745218086) (lf 3178801) (lf 3178801))) (node (node (lf 1237015) (lf 3892740136) (lf 1237015) (lf 1237015)) (node (lf 97926090784102505085681668) (lf 1008916274808094792) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643271) (lf 7231871349203642138632) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440993) (lf 7305676356389798494246) (lf 3440993) (lf 3440993))) (node (node (lf 12013838499) (lf 1008900880973856812) (lf 12013838499) (lf 12013838499)) (node (lf 8560226109437932765320) (lf 1130534357481406472) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315726385) (lf 93467883945996) (lf 7315726385) (lf 7315726385)) (node (lf 109960223064104) (lf 127555697705048) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 2483134469) (lf 1035940073810214988) (lf 2483134469) (lf 2483134469)) (node (lf 3154468903) (lf 14227767348) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322191048) (lf 1130534359494672422) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3449251) (lf 1044916484390453268) (lf 3449251) (lf 3449251))) (node (node (lf 1695889) (lf 85767947239452) (lf 1695889) (lf 1695889)) (node (lf 11585104751532957909018) (lf 116555346772026) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913153249393756454942) (lf 6272523563778688778248) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522875) (lf 1507416) (lf 3522875) (lf 3522875))) (node (node (lf 50029859676187) (lf 1035927976698888232) (lf 50029859676187) (lf 50029859676187)) (node (lf 1630279) (lf 1035940071595622476) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 8781442887394336833544) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3482023) (lf 882796792335859750) (lf 3482023) (lf 3482023))) (node (node (lf 56628540153895) (lf 105564659515436) (lf 56628540153895) (lf 56628540153895)) (node (lf 927853687049044106) (lf 81372115566612) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 679987) (lf 8560054939110678544396) (lf 679987) (lf 679987)) (node (lf 954857688062918700) (lf 999907975236354118) (lf 954857688062918700) (lf 954857688062918700)))) (node (node (node (lf 319495) (lf 15033171979) (lf 319495) (lf 319495)) (node (lf 105564995944592) (lf 100062672142390) (lf 105564995944592) (lf 105564995944592)) (node (lf 12544308436063486623812) (lf 1130512369932877872) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3326223) (lf 828759098526138390) (lf 3326223) (lf 3326223))) (node (node (lf 14026940557) (lf 900805694495195164) (lf 14026940557) (lf 14026940557)) (node (lf 1581121) (lf 900825484630753344) (lf 1581121) (lf 1581121)) (node (lf 140752589652176) (lf 6124994647185017716744) (lf 140752589652176) (lf 140752589652176)) (node (lf 3227975) (lf 127557308317776) (lf 3227975) (lf 3227975))) (node (node (lf 156132597514260) (lf 918844280247222312) (lf 156132597514260) (lf 156132597514260)) (node (lf 48933166964805) (lf 15033172058) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355080093896) (lf 882780299661443080) (lf 136355080093896) (lf 136355080093896)) (node (lf 3441021) (lf 1044936280029069354) (lf 3441021) (lf 3441021))) (node (node (lf 57727112241161) (lf 11543461932) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082885) (lf 16845586458) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023543) (lf 6272568606372032331796) (lf 2023543) (lf 2023543)) (lf 105557411659787))) (node (node (node (lf 1138699) (lf 954848888546983964) (lf 1138699) (lf 1138699)) (node (lf 34638307581975) (lf 116560447045686) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716423) (lf 1130514569895690302) (lf 16577716423) (lf 16577716423)) (node (lf 3490077) (lf 114359544709146) (lf 3490077) (lf 3490077))) (node (node (lf 7748434236364146507923) (lf 1008892085552283676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4765294659) (lf 123158187999296) (lf 4765294659) (lf 4765294659)) (node (lf 15637979301) (lf 114358336749576) (lf 15637979301) (lf 15637979301)) (node (lf 3178833) (lf 7674611236765148987428) (lf 3178833) (lf 3178833))) (node (node (lf 6375596059) (lf 7114276904) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874249) (lf 1130484879457419272) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941709) (lf 7231790286609372577804) (lf 1941709) (lf 1941709)) (node (lf 954848891969896476) (lf 104465953390654) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 94569476931722) (lf 109955995090996) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436465223) (lf 2056376) (lf 5436465223) (lf 5436465223)) (node (lf 141303956185273) (lf 130851816718356) (lf 141303956185273) (lf 141303956185273)) (lf 1116992772475125814))))) (node (node (node (node (node (lf 548869) (lf 116557292929082) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 126450682773556) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 16846028880) (lf 7449731147) (lf 7449731147)) (node (lf 2056315) (lf 6494001592850987663380) (lf 2056315) (lf 2056315))) (node (node (lf 1155211) (lf 10469310492) (lf 1155211) (lf 1155211)) (node (lf 11437512780695877238806) (lf 8486511180285328752694) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135254024700054) (lf 1130512371275055172) (lf 135254024700054) (lf 135254024700054)) (node (lf 3227943) (lf 7305658335394219212826) (lf 3227943) (lf 3227943))) (node (node (lf 5704687637) (lf 136349911810076) (lf 5704687637) (lf 5704687637)) (node (lf 13356277955) (lf 8486421118188385828936) (lf 13356277955) (lf 13356277955)) (node (lf 129757540286628) (lf 6272631650169745866760) (lf 129757540286628) (lf 129757540286628)) (node (lf 3424597) (lf 7305703376888051138596) (lf 3424597) (lf 3424597))) (node (node (lf 12819095707) (lf 1117015860944044072) (lf 12819095707) (lf 12819095707)) (node (lf 128106595147973) (lf 1130494775062216712) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960527) (lf 6493929530858903093260) (lf 7449960527) (lf 7449960527)) (node (lf 1116978478555529244) (lf 107764488273988) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 1335435) (lf 12886007872) (lf 1335435) (lf 1335435)) (node (lf 130304007577741) (lf 1117002666804314164) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395977) (lf 1130496976098770982) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018081) (lf 1071957876316946452) (lf 17249018081) (lf 17249018081))) (node (node (lf 6346382602072256233604) (lf 7527091322972686172188) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9076653868811560468630) (lf 109957203165242) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696389844703002650) (lf 1044949470611832912) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3473717) (lf 104465416306736) (lf 3473717) (lf 3473717))) (node (node (lf 12282159251) (lf 6040223784) (lf 12282159251) (lf 12282159251)) (node (lf 14295802051) (lf 136352864600136) (lf 14295802051) (lf 14295802051)) (node (lf 131407143526599) (lf 8560036922513145774088) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424615) (lf 7453277330577507614758) (lf 3424615) (lf 3424615))) (node (node (lf 12013887651) (lf 7527091331768779194412) (lf 12013887651) (lf 12013887651)) (node (lf 58829174317131) (lf 1130496974353940492) (lf 58829174317131) (lf 58829174317131)) (node (lf 1657385142991847472) (lf 9395961868) (lf 1657385142991847472) (lf 1657385142991847472)) (node (lf 136348770959400) (lf 891820484265033796) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 11074084997) (lf 116557561544788) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 15033172020) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229187940496) (lf 1130511270018580522) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3227913) (lf 104463671476246) (lf 3227913) (lf 3227913))) (node (node (lf 1695903) (lf 7379562406379015110684) (lf 1695903) (lf 1695903)) (node (lf 1564735) (lf 136347495645242) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 6051198663690790535176) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 108864805060676) (lf 3408193) (lf 3408193))) (node (node (lf 85231410240267290920763402) (lf 116553870164008) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027736546106405347334) (lf 1008922871206723668) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7047274537) (lf 936849886690279432) (lf 7047274537) (lf 7047274537)) (node (lf 3408249) (lf 8781541983078813581350) (lf 3408249) (lf 3408249))) (node (node (lf 127005875298467) (lf 9150485875051465343020) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 1130496975025029142) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 882806691430170636) (lf 2023603) (lf 2023603)) (node (lf 1035922481355735084) (lf 1071971067906162768) (lf 1035922481355735084) (lf 1035922481355735084)))) (node (node (node (lf 1630343) (lf 15436177510) (lf 1630343) (lf 1630343)) (node (lf 3959873587) (lf 900819988146356278) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785989) (lf 1130534360165761072) (lf 121510330785989) (lf 121510330785989)) (node (lf 3293463) (lf 1044936278686892054) (lf 3293463) (lf 3293463))) (node (node (lf 1812111379) (lf 112160655638556) (lf 1812111379) (lf 1812111379)) (node (lf 106115691421873) (lf 8265060184905422045248) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859779) (lf 84671522357256) (lf 1859779) (lf 1859779)) (node (lf 3457353) (lf 130857453863016) (lf 3457353) (lf 3457353))) (node (node (lf 103914386186389) (lf 1008918473160097832) (lf 103914386186389) (lf 103914386186389)) (node (lf 44535120453641) (lf 16643981402) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261609034) (lf 8781541966586139164680) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 9328607239) (lf 8781695107665167712298) (lf 9328607239) (lf 9328607239))) (node (node (lf 10920940892388331929636) (lf 11543593004) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 114912724033677) (lf 101165405528090) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040055) (lf 828747003763834900) (lf 2040055) (lf 2040055)) (lf 126453166161972)))) (node (node (node (node (lf 548899) (lf 9328869434) (lf 548899) (lf 548899)) (node (lf 59926403964941) (lf 918839882200645684) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448523) (lf 15972868206) (lf 14027448523) (lf 14027448523)) (node (lf 208915397509228) (lf 747678907909849108) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1155085) (lf 7822194192156302082076) (lf 1155085) (lf 1155085)) (node (lf 105015777091751) (lf 126456051843126) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 1130514570432561222) (lf 66526963769429) (lf 66526963769429)) (node (lf 3457321) (lf 1044919782925336602) (lf 3457321) (lf 3457321))) (node (node (lf 117108525670533) (lf 954857684640038952) (lf 117108525670533) (lf 117108525670533)) (node (lf 13624729795) (lf 954873078205808712) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616103) (lf 738665111585325064) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359067) (lf 8560081973902582349860) (lf 3359067) (lf 3359067))) (node (node (lf 14966841503) (lf 136347495776296) (lf 14966841503) (lf 14966841503)) (node (lf 128106595147913) (lf 1130507969201946632) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040902862) (lf 828747003226963980) (lf 16040902862) (lf 16040902862)) (node (lf 10470121500) (lf 1044943977549987910) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1597603) (lf 1008916276754251848) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486540) (lf 112157300195380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553310987325458780586000) (lf 1130511269750145062) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3162371) (lf 882786896731209748) (lf 3162371) (lf 3162371))) (node (node (lf 7527046286980775231620) (lf 8486322014807327686684) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 136352328261814) (lf 13422362682) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 130850138996824) (lf 15101304989) (lf 15101304989)) (node (lf 3408183) (lf 11811881008) (lf 3408183) (lf 3408183))) (node (node (lf 5972877333) (lf 426024) (lf 5972877333) (lf 5972877333)) (node (lf 117111478853765) (lf 116561923440716) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805726941351) (lf 7305676339897124077576) (lf 135805726941351) (lf 135805726941351)) (node (lf 3441003) (lf 101166210547750) (lf 3441003) (lf 3441003))) (node (node (lf 29140078370853) (lf 100067101294636) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979607107) (lf 936825696159399948) (lf 58829979607107) (lf 58829979607107)) (node (lf 974947) (lf 7674584201973245181964) (lf 974947) (lf 974947)) (node (lf 94567060111404) (lf 8560226106682844512324) (lf 94567060111404) (lf 94567060111404)))) (node (node (node (lf 13221601413) (lf 136348770959450) (lf 13221601413) (lf 13221601413)) (node (lf 4362477613) (lf 16643981364) (lf 4362477613) (lf 4362477613)) (node (lf 14295916739) (lf 138000118513706) (lf 14295916739) (lf 14295916739)) (node (lf 3293453) (lf 6272631657866327261206) (lf 3293453) (lf 3293453))) (node (node (lf 3288473613) (lf 864776897476165660) (lf 3288473613) (lf 3288473613)) (node (lf 11732417495893667069982) (lf 1117015860944044090) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025212113) (lf 7010429355525432049672) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522881) (lf 13288276038) (lf 3522881) (lf 3522881))) (node (node (lf 711654513434574986) (lf 136347495383080) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 127007486189767) (lf 123159530176596) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121032745) (lf 1071957875511640072) (lf 8121032745) (lf 8121032745)) (node (lf 3506553) (lf 1071947978161979430) (lf 3506553) (lf 3506553))) (node (node (lf 126456052375686) (lf 9150503889449974857772) (lf 126456052375686) (lf 126456052375686)) (node (lf 59928551710733) (lf 1130507970141470742) (lf 59928551710733) (lf 59928551710733)) (node (lf 1859795) (lf 1044936278015803404) (lf 1859795) (lf 1859795)) (lf 1116987274648551468))) (node (node (node (lf 79791760605864921497911300) (lf 16644137080) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 29140480991253) (lf 8486421108292781178934) (lf 29140480991253) (lf 29140480991253)) (node (lf 120960574963860) (lf 114361558278224) (lf 120960574963860) (lf 120960574963860)) (node (lf 3522841) (lf 8191246163922941165590) (lf 3522841) (lf 3522841))) (node (node (lf 12013707411) (lf 954848890023739420) (lf 12013707411) (lf 12013707411)) (node (lf 141300197695665) (lf 954868681233039424) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906709731) (lf 90169080578056) (lf 15906709731) (lf 15906709731)) (node (lf 3260747) (lf 7674593222366639472676) (lf 3260747) (lf 3260747))) (node (node (lf 990895282651873428) (lf 116554273030184) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 48933703852101) (lf 136354475212896) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 1071931485487562760) (lf 1941613) (lf 1941613)) (node (lf 85770967089180) (lf 1044936280431722544) (lf 85770967089180) (lf 85770967089180))) (node (node (lf 58827831894059) (lf 954863182198259764) (lf 58827831894059) (lf 58827831894059)) (node (lf 8117504253868195217548) (lf 1130514567479771162) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023607) (lf 96766955749396) (lf 2023607) (lf 2023607)) (lf 1138740)))) (node (node (node (node (lf 1204357) (lf 136348770959418) (lf 1204357) (lf 1204357)) (node (lf 11068532859376786292748) (lf 1035933474257109044) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 13893198023) (lf 1130500274499485732) (lf 13893198023) (lf 13893198023)) (node (lf 2056381) (lf 6494019607249497178132) (lf 2056381) (lf 2056381))) (node (node (lf 81000833945388945089052676) (lf 900805692213329948) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802102669479) (lf 954868679756480570) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901717) (lf 1130534361642156102) (lf 8120901717) (lf 8120901717)) (node (lf 3260715) (lf 11006574628) (lf 3260715) (lf 3260715))) (node (node (lf 116558232961156) (lf 1116987273641295912) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235375299) (lf 1117002666804461640) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 6494001586253917896712) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277151) (lf 1044925280483475492) (lf 3277151) (lf 3277151))) (node (node (lf 2886000675) (lf 900814488306352172) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035209) (lf 137997836812296) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449944113) (lf 8781343810401557757964) (lf 7449944113) (lf 7449944113)) (node (lf 9328558120) (lf 114361558040656) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 2483101701) (lf 1117002668079775816) (lf 2483101701) (lf 2483101701)) (node (lf 3288719399) (lf 1035944469373550644) (lf 3288719399) (lf 3288719399)) (node (lf 114912724066449) (lf 137999850078246) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293443) (lf 8781559987581718446100) (lf 3293443) (lf 3293443))) (node (node (lf 1187979) (lf 864776894657544220) (lf 1187979) (lf 1187979)) (node (lf 34638576050203) (lf 116554273030202) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008927826794610844) (lf 76974940848136) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3440955) (lf 13154844740) (lf 3440955) (lf 3440955))) (node (node (lf 153937533632520) (lf 954863182198259752) (lf 153937533632520) (lf 153937533632520)) (node (lf 13758931077) (lf 1008918473831350348) (lf 13758931077) (lf 13758931077)) (node (lf 9076870068535266394278) (lf 7674638242969750470664) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408241) (lf 8560145025396877279270) (lf 3408241) (lf 3408241))) (node (node (lf 11611185285) (lf 11543199788) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385788735498) (lf 16845537300) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007699) (lf 828755799320117260) (lf 1007699) (lf 1007699)) (node (lf 94567328596012) (lf 936857580050448454) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 1105927) (lf 1138778) (lf 1105927) (lf 1105927)) (node (lf 105564995944592) (lf 954863182198292534) (lf 105564995944592) (lf 105564995944592)) (node (lf 1744981) (lf 138001058758704) (lf 1744981) (lf 1744981)) (node (lf 3244303) (lf 828753600967917590) (lf 3244303) (lf 3244303))) (node (node (lf 5436219409) (lf 7822320292945868685340) (lf 5436219409) (lf 5436219409)) (node (lf 12886466718) (lf 868410) (lf 12886466718) (lf 12886466718)) (node (lf 140752589668572) (lf 8781316786604770230280) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227973) (lf 13556711498) (lf 3227973) (lf 3227973))) (node (node (lf 1286173) (lf 105560230330408) (lf 1286173) (lf 1286173)) (node (lf 8486430125394151096454) (lf 1035951066443415642) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 8560145008904202862600) (lf 15638257865) (lf 15638257865)) (node (lf 3375485) (lf 792726998811541546) (lf 3375485) (lf 3375485))) (node (node (lf 57727112241189) (lf 116559775957036) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124497688531386380) (lf 1130525562327777302) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 991349) (lf 5682272796012252938260) (lf 991349) (lf 991349)) (lf 100064886702132))) (node (node (node (lf 109960357789828) (lf 85765799608348) (lf 109960357789828) (lf 109960357789828)) (node (lf 1387172460461588500) (lf 954863182601158710) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14967005383) (lf 138004280049768) (lf 14967005383) (lf 14967005383)) (node (lf 3375389) (lf 93468823470106) (lf 3375389) (lf 3375389))) (node (node (lf 14161207443) (lf 1116978477548650524) (lf 14161207443) (lf 14161207443)) (node (lf 1153027620231119024) (lf 1116998268757950528) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15235326117) (lf 104462731952136) (lf 15235326117) (lf 15235326117)) (node (lf 3391821) (lf 6494019616045590200356) (lf 3391821) (lf 3391821))) (node (node (lf 1302559) (lf 1117009263874179112) (lf 1302559) (lf 1302559)) (node (lf 57729259970569) (lf 138001460928574) (lf 57729259970569) (lf 57729259970569)) (node (lf 893005) (lf 6272559594774731063308) (lf 893005) (lf 893005)) (node (lf 85771235573788) (lf 1044931877553242160) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 90068884532267570048622602) (lf 1116992771199516724) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854109071898083468) (lf 16845684774) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1693419988264583256) (lf 9932832788) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 100064886997046)))) (node (node (node (node (lf 1204359) (lf 900825487650652224) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 954873077803057204) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 1130514568150859812) (lf 16040714439) (lf 16040714439)) (node (lf 1941725) (lf 8560081965106489327636) (lf 1941725) (lf 1941725))) (node (node (lf 112710479126669) (lf 1116978477548339228) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653869361651925158) (lf 1116998268757737530) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 1071967769841221706) (lf 8120901705) (lf 8120901705)) (node (lf 3309873) (lf 11140792358) (lf 3309873) (lf 3309873))) (node (node (lf 3691241495) (lf 105557411659816) (lf 3691241495) (lf 3691241495)) (node (lf 11953832472922519257092) (lf 9150593976835685220424) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777095) (lf 7305658325498614562824) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490145) (lf 8781415882289246978086) (lf 3490145) (lf 3490145))) (node (node (lf 15235063971) (lf 94565113954348) (lf 15235063971) (lf 15235063971)) (node (lf 1044945627757707400) (lf 1130485979237498892) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315529777) (lf 96766418878476) (lf 7315529777) (lf 7315529777)) (node (lf 109960491499560) (lf 1044957171689521246) (lf 109960491499560) (lf 109960491499560)))) (node (node (node (lf 4630618117) (lf 112159515033676) (lf 4630618117) (lf 4630618117)) (node (lf 4228243499) (lf 123151745499188) (lf 4228243499) (lf 4228243499)) (node (lf 8265082710607389065360) (lf 1130500274902138922) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3482023) (lf 8781695095570539806740) (lf 3482023) (lf 3482023))) (node (node (lf 1302667) (lf 1008892084880883740) (lf 1302667) (lf 1302667)) (node (lf 11585104749883086422042) (lf 1117009263874179130) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1576312102422429726) (lf 6493884492663606050824) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3244351) (lf 15570763880) (lf 3244351) (lf 3244351))) (node (node (lf 32437539397651) (lf 100062672109608) (lf 32437539397651) (lf 32437539397651)) (node (lf 56629748359235) (lf 126457528238156) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870067985174806694) (lf 855785093397463048) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359091) (lf 8781532975879558823974) (lf 3359091) (lf 3359091))) (node (node (lf 88858040197222780681601030) (lf 7527172396562072010796) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113263389532298) (lf 137998642118676) (lf 113263389532298) (lf 113263389532298)) (node (lf 111830139851395718072385586) (lf 828759097855049740) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 954857684640038923) (lf 1044943972181147718) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 581639) (lf 15033524320) (lf 581639) (lf 581639)) (node (lf 12886352016) (lf 1116992771199549494) (lf 12886352016) (lf 12886352016)) (node (lf 12544308436063486623764) (lf 1130514568956166192) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3162391) (lf 7305703369191469744150) (lf 3162391) (lf 3162391))) (node (node (lf 11879456905) (lf 9150485866255372320796) (lf 11879456905) (lf 11879456905)) (node (lf 175926223028272) (lf 8265042170506912530496) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859683) (lf 6493929528659879837704) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 130855843250256) (lf 3260743) (lf 3260743))) (node (node (lf 156132597514252) (lf 1117002666804314152) (lf 156132597514252) (lf 156132597514252)) (node (lf 57729259987013) (lf 126450951569498) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030211084331) (lf 8560172030501967134728) (lf 61030211084331) (lf 61030211084331)) (node (lf 3473789) (lf 1071957877793341482) (lf 3473789) (lf 3473789))) (node (node (lf 26940786647049) (lf 1008900881645305900) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082829) (lf 1130494776270176282) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147495) (lf 7010438369321756573716) (lf 8121147495) (lf 8121147495)) (lf 112159246352436))) (node (node (node (lf 106507) (lf 1008892084880736284) (lf 106507) (lf 106507)) (node (lf 65425170161703) (lf 1008906378532306998) (lf 65425170161703) (lf 65425170161703)) (node (lf 14966907031) (lf 1130517868430622782) (lf 14966907031) (lf 14966907031)) (node (lf 3522845) (lf 10335485978) (lf 3522845) (lf 3522845))) (node (node (lf 1220629) (lf 9150593952646429409308) (lf 1220629) (lf 1220629)) (node (lf 5033730115) (lf 9150620994035402981440) (lf 5033730115) (lf 5033730115)) (node (lf 15906414757) (lf 9127526408) (lf 15906414757) (lf 15906414757)) (node (lf 3211601) (lf 765702102512386084) (lf 3211601) (lf 3211601))) (node (node (lf 4228112407) (lf 136347495645224) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745161) (lf 1130485978969063432) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941677) (lf 7453151215494289850380) (lf 1941677) (lf 1941677)) (node (lf 954848892238331932) (lf 1044939579503476798) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 11544125578) (lf 112155286782004) (lf 11544125578) (lf 11544125578)) (node (lf 6376005711) (lf 16845881406) (lf 6376005711) (lf 6376005711)) (node (lf 140754200477928) (lf 6125057704176870785044) (lf 140754200477928) (lf 140754200477928)) (lf 12214919222))))) (node (node (node (node (node (lf 548871) (lf 116553870163979) (lf 548871) (lf 548871)) (node (lf 26941055131661) (lf 136347495383092) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 2056280) (lf 6375989319) (lf 6375989319)) (node (lf 1007723) (lf 7231871355800711905300) (lf 1007723) (lf 1007723))) (node (node (lf 1269899) (lf 774704901304713244) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503480342) (lf 1008906379203444790) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135254830006422) (lf 138001863344196) (lf 135254830006422) (lf 135254830006422)) (node (lf 3260711) (lf 828755800259641370) (lf 3260711) (lf 3260711))) (node (node (lf 46731190509573) (lf 819749693805658152) (lf 46731190509573) (lf 46731190509573)) (node (lf 13624713411) (lf 918844282260521032) (lf 13624713411) (lf 13624713411)) (node (lf 129757942939812) (lf 6493992579054663139336) (lf 129757942939812) (lf 129757942939812)) (node (lf 3473749) (lf 7453277329477995986980) (lf 3473749) (lf 3473749))) (node (node (lf 14966579355) (lf 15033172008) (lf 14966579355) (lf 14966579355)) (node (lf 110514274869385) (lf 1130496974085505032) (lf 110514274869385) (lf 110514274869385)) (node (lf 1958118) (lf 675616915825278988) (lf 1958118) (lf 1958118)) (node (lf 1116978478823964700) (lf 1044942878038360132) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1597579) (lf 12885426187) (lf 1597579) (lf 1597579)) (node (lf 6936768500368374268044) (lf 13422362676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448841) (lf 1130500274633703462) (lf 5436448841) (lf 5436448841)) (node (lf 17249018049) (lf 855765298966937620) (lf 17249018049) (lf 17249018049))) (node (node (lf 7526974222789667537028) (lf 7822239228152575868956) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 136902151184567) (lf 1008916274136809530) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765696388194831515674) (lf 1130534362313244752) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3506485) (lf 107763951239216) (lf 3506485) (lf 3506485))) (node (node (lf 12282224791) (lf 123151745187880) (lf 12282224791) (lf 12282224791)) (node (lf 117111747322053) (lf 8486457149184428113996) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143526567) (lf 8781397851398063046664) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457383) (lf 792724799788285990) (lf 3457383) (lf 3457383))) (node (node (lf 15235113123) (lf 8264961094718503436332) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 1130500272888872972) (lf 50032947060803) (lf 50032947060803)) (node (lf 1657384043480219696) (lf 127552744914956) (lf 1657384043480219696) (lf 1657384043480219696)) (node (lf 1105960) (lf 8191246189211708604484) (lf 1105960) (lf 1105960)))) (node (node (node (lf 13221568645) (lf 14227767307) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 15435874356) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1130512369530224682) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 10067050518) (lf 3178765) (lf 3178765))) (node (node (lf 927828394321723526) (lf 7822284264148849655836) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 35738356244535) (lf 737338) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018385) (lf 6124985639985762959368) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440961) (lf 114362363281476) (lf 3440961) (lf 3440961))) (node (node (lf 85232590831888008332066826) (lf 123151745237032) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027736546106338197510) (lf 116555346821204) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500754985) (lf 101164197281800) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424633) (lf 8781559997477323096102) (lf 3424633) (lf 3424633))) (node (node (lf 100066766635142) (lf 109962706092076) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535388921869) (lf 1130500273559961622) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056419) (lf 891813890684928012) (lf 2056419) (lf 2056419)) (node (lf 1035922481624170540) (lf 8781695128555888640080) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 1122313) (lf 136348770959466) (lf 1122313) (lf 1122313)) (node (lf 12282388643) (lf 109963377180726) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 138001461477438) (lf 117112149942421) (lf 117112149942421)) (node (lf 3408153) (lf 855766398478565398) (lf 3408153) (lf 3408153))) (node (node (lf 1812127763) (lf 954848888949997596) (lf 1812127763) (lf 1812127763)) (node (lf 106115691389105) (lf 918839884214009920) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859747) (lf 828747002958528520) (lf 1859747) (lf 1859747)) (node (lf 3162443) (lf 6494001601647080685604) (lf 3162443) (lf 3162443))) (node (node (lf 103914386137229) (lf 112157300195368) (lf 103914386137229) (lf 103914386137229)) (node (lf 57730333745223) (lf 9150621011627589025888) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288176133265261609002) (lf 936823495189987336) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 136348770959367) (lf 855785096081817648) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 10920940892388331913224) (lf 136350985551916) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 130306155323533) (lf 1130507970409906202) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712130743) (lf 90169885884436) (lf 16712130743) (lf 16712130743)) (lf 136348502523956)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126453166161978) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 954868679756480564) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 16846274670) (lf 14027448519) (lf 14027448519)) (node (lf 2105595) (lf 8191102047635353419796) (lf 2105595) (lf 2105595))) (node (node (lf 42333143932933) (lf 819740897712701468) (lf 42333143932933) (lf 42333143932933)) (node (lf 105015777091735) (lf 12214681654) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288981) (lf 1130517868967493702) (lf 6510288981) (lf 6510288981)) (node (lf 3162411) (lf 91270471270436) (lf 3162411) (lf 3162411))) (node (node (lf 85771907383428) (lf 94564040146984) (lf 85771907383428) (lf 85771907383428)) (node (lf 14161600707) (lf 954873079279550536) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 8560027915313891016712) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440987) (lf 8781442902787499622436) (lf 3440987) (lf 3440987))) (node (node (lf 1335331) (lf 868392) (lf 1335331) (lf 1335331)) (node (lf 128107132035269) (lf 1130512367248523272) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040902862) (lf 7305604284502109274124) (lf 16040902862) (lf 16040902862)) (node (lf 94567060045864) (lf 1071965575314260038) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 7158066364012550996100) (lf 1008916277022687304) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 1117004865827602484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573325) (lf 1130512369261789222) (lf 123709085573325) (lf 123709085573325)) (node (lf 3187075) (lf 8781532965983954173972) (lf 3187075) (lf 3187075))) (node (node (lf 385041) (lf 819740901202378780) (lf 385041) (lf 385041)) (node (lf 16644513974) (lf 112157300195386) (lf 16644513974) (lf 16644513974)) (node (lf 14832804045) (lf 138004682096728) (lf 14832804045) (lf 14832804045)) (node (lf 3473719) (lf 127555160834096) (lf 3473719) (lf 3473719))) (node (node (lf 5972877321) (lf 100059450884136) (lf 5972877321) (lf 5972877321)) (node (lf 13490495621) (lf 112157300310092) (lf 13490495621) (lf 13490495621)) (node (lf 131407143297191) (lf 828759097586614280) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457387) (lf 1044936279760633894) (lf 3457387) (lf 3457387))) (node (node (lf 88253503491431971867082756) (lf 94564040261676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99739700883462732043010058) (lf 1130517865075179532) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 738667310608580620) (lf 974931) (lf 974931)) (node (lf 94561490010123) (lf 999906875724726340) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 11074183301) (lf 737287) (lf 11074183301) (lf 11074183301)) (node (lf 4362477609) (lf 864791188308705334) (lf 4362477609) (lf 4362477609)) (node (lf 14295916691) (lf 1130525563669954602) (lf 14295916691) (lf 14295916691)) (node (lf 3326221) (lf 6493992586751244533782) (lf 3326221) (lf 3326221))) (node (node (lf 5435957261) (lf 9150449837458353291292) (lf 5435957261) (lf 5435957261)) (node (lf 11732412989545260630046) (lf 15033172026) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 141302345490641) (lf 7305577260705321746440) (lf 141302345490641) (lf 141302345490641)) (node (lf 3547567) (lf 127556637229126) (lf 3547567) (lf 3547567))) (node (node (lf 86871888846986) (lf 475176) (lf 86871888846986) (lf 86871888846986)) (node (lf 15503794375) (lf 126458065109076) (lf 15503794375) (lf 15503794375)) (node (lf 7047028777) (lf 7305766411889671651336) (lf 7047028777) (lf 7047028777)) (node (lf 3539321) (lf 8781695105466144456742) (lf 3539321) (lf 3539321))) (node (node (lf 1035927981061849222) (lf 8265096202707324796972) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 1130512368188047382) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 1044912086343942156) (lf 1859763) (lf 1859763)) (lf 1116987274916986924))) (node (node (node (lf 79174032212100) (lf 774704900767809564) (lf 79174032212100) (lf 79174032212100)) (node (lf 1387172460461703204) (lf 918834386655871030) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 117112082825364) (lf 114361558327376) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195163) (lf 1044917583902081046) (lf 3195163) (lf 3195163))) (node (node (lf 14161191059) (lf 9150539909450900865052) (lf 14161191059) (lf 14161191059)) (node (lf 869299194305118384) (lf 9150539929242110165056) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638225093) (lf 91268592222216) (lf 15638225093) (lf 15638225093)) (node (lf 3293515) (lf 747687704002871332) (lf 3293515) (lf 3293515))) (node (node (lf 990895282651873420) (lf 1008922871206674472) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57729796874309) (lf 15435907174) (lf 57729796874309) (lf 57729796874309)) (node (lf 893035) (lf 8781695088973470040072) (lf 893035) (lf 893035)) (node (lf 85771235524636) (lf 1071957878195994672) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 58827831861283) (lf 100061598367796) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707800064226900869260) (lf 1130525562596212762) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2039929) (lf 12349243412) (lf 2039929) (lf 2039929)) (lf 100064886734902)))) (node (node (node (node (lf 1335429) (lf 1105978) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 1116998268757737524) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 138001058660388) (lf 14966972619) (lf 14966972619)) (node (lf 2105581) (lf 828755799856988180) (lf 2105581) (lf 2105581))) (node (node (lf 81000834017446539126980612) (lf 1008892084880834588) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100617327796375) (lf 105559156588602) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769417) (lf 1130517869235929162) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309867) (lf 96768163708966) (lf 3309867) (lf 3309867))) (node (node (lf 954848892909928580) (lf 11543085096) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1613893) (lf 13422510152) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 828753600028393480) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3318163) (lf 8781695104366632828964) (lf 3318163) (lf 3318163))) (node (node (lf 11208532131) (lf 918828887084269612) (lf 11208532131) (lf 11208532131)) (node (lf 1044949476249747652) (lf 1130525561388253192) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449747505) (lf 90169349013516) (lf 7449747505) (lf 7449747505)) (node (lf 9328607272) (lf 999913478834339920) (lf 9328607272) (lf 9328607272)))) (node (node (node (lf 4630585349) (lf 13422878792) (lf 4630585349) (lf 4630585349)) (node (lf 4228259887) (lf 116555346772020) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 1130525563401519142) (lf 123709085556881) (lf 123709085556881)) (node (lf 3318163) (lf 936830092259754004) (lf 3318163) (lf 3318163))) (node (node (lf 1187975) (lf 918820090991296540) (lf 1187975) (lf 1187975)) (node (lf 32439015923739) (lf 1008922871206674490) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 6051162634893771505672) (lf 1826911) (lf 1826911)) (node (lf 3473723) (lf 13557497930) (lf 3473723) (lf 3473723))) (node (node (lf 1269787) (lf 100061598367784) (lf 1269787) (lf 1269787)) (node (lf 14295801989) (lf 9150593979034708475980) (lf 14295801989) (lf 14295801989)) (node (lf 8781695141208057757862) (lf 792708307113869320) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3441009) (lf 7305793449980110340134) (lf 3441009) (lf 3441009))) (node (node (lf 94569074278532) (lf 864785693569187884) (lf 94569074278532) (lf 94569074278532)) (node (lf 113263389532354) (lf 101165002874900) (lf 113263389532354) (lf 113263389532354)) (node (lf 1007667) (lf 7305676342096147333132) (lf 1007667) (lf 1007667)) (node (lf 900814492534374444) (lf 8191291226307494019142) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 73735) (lf 1035951068926492768) (lf 73735) (lf 73735)) (node (lf 12886352044) (lf 100061598400566) (lf 12886352044) (lf 12886352044)) (node (lf 48933972369429) (lf 1130507971886301232) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260687) (lf 747680007421476886) (lf 3260687) (lf 3260687))) (node (node (lf 9731940489) (lf 900805693421453340) (lf 9731940489) (lf 9731940489)) (node (lf 105565935550622) (lf 16643981370) (lf 105565935550622) (lf 105565935550622)) (node (lf 1153045214564942032) (lf 82472499068936) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162439) (lf 13959364688) (lf 3162439) (lf 3162439))) (node (node (lf 15944730714125) (lf 1116998268757737512) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646665) (lf 123152416637018) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 7305793433487435923464) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391869) (lf 8560081977201117233194) (lf 3391869) (lf 3391869))) (node (node (lf 26940786663433) (lf 1008900880974168108) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124496039062568972) (lf 1130531059885998102) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 958549) (lf 82473304375316) (lf 958549) (lf 958549)) (lf 9060171828))) (node (node (node (lf 109960827576454) (lf 864776894657396764) (lf 109960827576454) (lf 109960827576454)) (node (lf 1499191) (lf 8265096208204882935862) (lf 1499191) (lf 1499191)) (node (lf 14967005335) (lf 1130511271360757822) (lf 14967005335) (lf 14967005335)) (node (lf 3391773) (lf 12349292570) (lf 3391773) (lf 3391773))) (node (node (lf 12013756563) (lf 10469720092) (lf 12013756563) (lf 12013756563)) (node (lf 1153027620096901296) (lf 12885639232) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906709701) (lf 107761266884616) (lf 15906709701) (lf 15906709701)) (node (lf 3457357) (lf 7231889378995314442276) (lf 3457357) (lf 3457357))) (node (node (lf 2080595991) (lf 14227767336) (lf 2080595991) (lf 2080595991)) (node (lf 57730333810761) (lf 138002266234954) (lf 57730333810761) (lf 57730333810761)) (node (lf 892973) (lf 6493920523659648335884) (lf 892973) (lf 892973)) (node (lf 864776899690758172) (lf 1071953475720118320) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 90068884532267569981440010) (lf 12214255668) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 16845717546) (lf 1695823) (lf 1695823)) (node (lf 1693419988130267224) (lf 122055723565076) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 1035927979182309430)))) (node (node (node (node (lf 1335431) (lf 954868679756480523) (lf 1335431) (lf 1335431)) (node (lf 103915728511141) (lf 109957203165236) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 1130517866685792292) (lf 16040845519) (lf 16040845519)) (node (lf 1941693) (lf 8781442893991406600212) (lf 1941693) (lf 1941693))) (node (node (lf 112711552868493) (lf 10469408796) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076653869361651925142) (lf 12885426234) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905947) (lf 1130534361910591562) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375413) (lf 127554489745446) (lf 3375413) (lf 3375413))) (node (node (lf 10256632915856606773254) (lf 109955995041832) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11953868503918561476612) (lf 123158724870216) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407277777063) (lf 7453232278088559411208) (lf 131407277777063) (lf 131407277777063)) (node (lf 3514795) (lf 828759099599880230) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 1116987273641361452) (lf 11476983971) (lf 11476983971)) (node (lf 1044949476249747592) (lf 16845471756) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7047094321) (lf 12349177868) (lf 7047094321) (lf 7047094321)) (node (lf 126453166161960) (lf 1071984267011932264) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 4630814725) (lf 1117004866834595916) (lf 4630814725) (lf 4630814725)) (node (lf 7449468971) (lf 126450683035700) (lf 7449468971) (lf 7449468971)) (node (lf 941365585509941392) (lf 101166479269930) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3514795) (lf 828747003898052630) (lf 3514795) (lf 3514795))) (node (node (lf 1695883) (lf 85769020981276) (lf 1695883) (lf 1695883)) (node (lf 12953559213) (lf 14227767354) (lf 12953559213) (lf 12953559213)) (node (lf 15101321423) (lf 7010393326728413020168) (lf 15101321423) (lf 15101321423)) (node (lf 3277119) (lf 15973417070) (lf 3277119) (lf 3277119))) (node (node (lf 50029725442067) (lf 1116992771199516712) (lf 50029725442067) (lf 50029725442067)) (node (lf 56630151028807) (lf 1117004865827848268) (lf 56630151028807) (lf 56630151028807)) (node (lf 1908841) (lf 882806691161735176) (lf 1908841) (lf 1908841)) (node (lf 3391859) (lf 7453376409769309945894) (lf 3391859) (lf 3391859))) (node (node (lf 88859811084653856798556166) (lf 7822320301741961707564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112163810721930) (lf 1130488178931875862) (lf 112163810721930) (lf 112163810721930)) (node (lf 2056439) (lf 7305703363693911605260) (lf 2056439) (lf 2056439)) (node (lf 954857688331354156) (lf 8560226109981379395658) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 1122439) (lf 126453166194790) (lf 1122439) (lf 1122439)) (node (lf 1466419) (lf 12214288438) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 936845487771353136) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3211543) (lf 792716003695263766) (lf 3211543) (lf 3211543))) (node (node (lf 14026940553) (lf 109961632350236) (lf 14026940553) (lf 14026940553)) (node (lf 21475369022) (lf 900825485704495168) (lf 21475369022) (lf 21475369022)) (node (lf 7181492323) (lf 828744803935240200) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 14898937944) (lf 3293511) (lf 3293511))) (node (node (lf 1279038238836817932) (lf 13422362664) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 40136939708425) (lf 15435874394) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930564976683) (lf 7674737322161552801800) (lf 59930564976683) (lf 59930564976683)) (node (lf 3506557) (lf 8781541985277836836906) (lf 3506557) (lf 3506557))) (node (node (lf 57727649128485) (lf 9150593961442522431532) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713566560397) (lf 765696606900404250) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 7305586274501646270484) (lf 8121147447) (lf 8121147447)) (lf 116557292929076))) (node (node (node (lf 221195) (lf 1035913683047612444) (lf 221195) (lf 221195)) (node (lf 11437260579116744491030) (lf 1035927976699183158) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135254830104774) (lf 1130525565012131902) (lf 135254830104774) (lf 135254830104774)) (node (lf 3178789) (lf 127553684439066) (lf 3178789) (lf 3178789))) (node (node (lf 46731190509587) (lf 123155772080156) (lf 46731190509587) (lf 46731190509587)) (node (lf 6644342851) (lf 1116998268758081600) (lf 6644342851) (lf 6644342851)) (node (lf 129757943185604) (lf 127552476479496) (lf 129757943185604) (lf 129757943185604)) (node (lf 3244369) (lf 8560054952304818077732) (lf 3244369) (lf 3244369))) (node (node (lf 6375596055) (lf 737320) (lf 6375596055) (lf 6375596055)) (node (lf 99135754527527676485877828) (lf 1130488177992351752) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906480301) (lf 7674512144379207122956) (lf 15906480301) (lf 15906480301)) (node (lf 85771235835932) (lf 891820490707484740) (lf 85771235835932) (lf 85771235835932))) (node (node (lf 94569476931722) (lf 116553870164020) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449747535) (lf 16845930564) (lf 7449747535) (lf 7449747535)) (node (lf 1153058410315186360) (lf 6272631656766815633428) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 12214255627))))) (node (node (node (node (node (lf 286739) (lf 116557561364538) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 475188) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 16846143582) (lf 7449731143) (lf 7449731143)) (node (lf 1007707) (lf 7453232284685629177876) (lf 1007707) (lf 1007707))) (node (node (lf 1400971) (lf 6715389547731715719196) (lf 1400971) (lf 1400971)) (node (lf 105015777091763) (lf 123157516910646) (lf 105015777091763) (lf 105015777091763)) (node (lf 1108007568218308758) (lf 1130525565414785092) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3309863) (lf 936849887898239002) (lf 3309863) (lf 3309863))) (node (node (lf 46732801187861) (lf 900814488306286632) (lf 46732801187861) (lf 46732801187861)) (node (lf 14161584323) (lf 9150503904843137646664) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 828752500516749320) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 7674638258362913259556) (lf 3490133) (lf 3490133))) (node (node (lf 12819095703) (lf 126450951569448) (lf 12819095703) (lf 12819095703)) (node (lf 128107132035271) (lf 1130500272620437512) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040902862) (lf 6125012663782550487052) (lf 16040902862) (lf 16040902862)) (node (lf 10470088732) (lf 936857586492899398) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1335443) (lf 12886040640) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 1008918473160097844) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223437) (lf 138001058676774) (lf 6510223437) (lf 6510223437)) (node (lf 17248821441) (lf 7453367392674450538516) (lf 17248821441) (lf 17248821441))) (node (node (lf 7527046280383705464964) (lf 819740900128636956) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12886417590) (lf 1035937872303685690) (lf 12886417590) (lf 12886417590)) (node (lf 15101305045) (lf 138003608223832) (lf 15101305045) (lf 15101305045)) (node (lf 3522869) (lf 108863462883376) (lf 3522869) (lf 3522869))) (node (node (lf 819742003734659206) (lf 126450682724392) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13758963909) (lf 954875278302806092) (lf 13758963909) (lf 13758963909)) (node (lf 127008828350631) (lf 6494019600652427411464) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359083) (lf 8560081975002093977638) (lf 3359083) (lf 3359083))) (node (node (lf 8338730055520019054755) (lf 819749697295401004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 1130507969470382092) (lf 58829979623499) (lf 58829979623499)) (node (lf 958563) (lf 6493992581253686394892) (lf 958563) (lf 958563)) (node (lf 327691) (lf 8560181070686570725444) (lf 327691) (lf 327691)))) (node (node (node (lf 10000375941) (lf 123154631229530) (lf 10000375941) (lf 10000375941)) (node (lf 35737416605737) (lf 136347495776308) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 1130514568553513002) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 127553416003606) (lf 3195149) (lf 3195149))) (node (node (lf 1187857) (lf 864776896402423836) (lf 1187857) (lf 1187857)) (node (lf 96111964126363120197550110) (lf 1035951066443415610) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 193520556818520) (lf 6493920521460625080328) (lf 193520556818520) (lf 193520556818520)) (node (lf 3473729) (lf 13154058308) (lf 3473729) (lf 3473729))) (node (node (lf 85232590957989897477251082) (lf 126450682773544) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13490512067) (lf 14227816532) (lf 13490512067) (lf 13490512067)) (node (lf 57731273269289) (lf 999900281473581064) (lf 57731273269289) (lf 57731273269289)) (node (lf 3449251) (lf 936839987864404006) (lf 3449251) (lf 3449251))) (node (node (lf 126455045701766) (lf 8265060173910305767468) (lf 126455045701766) (lf 126455045701766)) (node (lf 59928551710789) (lf 101165137092630) (lf 59928551710789) (lf 59928551710789)) (node (lf 2056403) (lf 909828289194442764) (lf 2056403) (lf 2056403)) (node (lf 94567060553772) (lf 1071984262045827160) (lf 94567060553772) (lf 94567060553772)))) (node (node (node (lf 2751602697) (lf 868363) (lf 2751602697) (lf 2751602697)) (node (lf 12282388627) (lf 7822338321638029361206) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 138001998348358) (lf 121510330671253) (lf 121510330671253)) (node (lf 3424537) (lf 7674737329858134196246) (lf 3424537) (lf 3424537))) (node (node (lf 10134659219) (lf 8265096193911231774748) (lf 10134659219) (lf 10134659219)) (node (lf 141300197744817) (lf 954868680159297600) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007363) (lf 7010456377123196321800) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 828753601907441700) (lf 3195211) (lf 3195211))) (node (node (lf 846763051944411276) (lf 1117004865827602472) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 48933166964745) (lf 126458870415456) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261412394) (lf 8560226073697495678984) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 85771235426332) (lf 936849889374634032) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 1400875) (lf 900819985864507444) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 1130511268944838682) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023655) (lf 91269397528596) (lf 2023655) (lf 2023655)) (lf 136348770959412)))) (node (node (node (node (lf 1106053) (lf 9329000506) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 105559156588596) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966989007) (lf 1130494776941264932) (lf 14966989007) (lf 14966989007)) (node (lf 2056429) (lf 8560036929110215540756) (lf 2056429) (lf 2056429))) (node (node (lf 42334217805837) (lf 85765799706652) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802505339063) (lf 136351656640566) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426865737) (lf 1130525565549002822) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195179) (lf 96768029491236) (lf 3195179) (lf 3195179))) (node (node (lf 954848892909928580) (lf 1008900880973791272) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235342531) (lf 116561655005256) (lf 15235342531) (lf 15235342531)) (node (lf 61029808365639) (lf 8781388844198808289288) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473755) (lf 101166076330020) (lf 3473755) (lf 3473755))) (node (node (lf 2617548835) (lf 16643981352) (lf 2617548835) (lf 2617548835)) (node (lf 114912455598217) (lf 1130514566271811592) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976913) (lf 7453178237092054122508) (lf 7449976913) (lf 7449976913)) (node (lf 94560953106443) (lf 936859785516154954) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 1089541) (lf 1035937874518523976) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 13690830900) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085573321) (lf 1130514568285077542) (lf 123709085573321) (lf 123709085573321)) (node (lf 3195139) (lf 891794095985967124) (lf 3195139) (lf 3195139))) (node (node (lf 385055) (lf 9150404801462079504412) (lf 385055) (lf 385055)) (node (lf 136352328261814) (lf 1117004865827602490) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832803997) (lf 1130534363252768862) (lf 14832803997) (lf 14832803997)) (node (lf 3359035) (lf 130853695766576) (lf 3359035) (lf 3359035))) (node (node (lf 5972860937) (lf 900819985864507432) (lf 5972860937) (lf 5972860937)) (node (lf 14295867589) (lf 13690945612) (lf 14295867589) (lf 14295867589)) (node (lf 135805189808295) (lf 7010555456314998652936) (lf 135805189808295) (lf 135805189808295)) (node (lf 3285391) (lf 1071957877524906022) (lf 3285391) (lf 3285391))) (node (node (lf 10773096719422698307588) (lf 94565114003500) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99740291179273090748661770) (lf 1130525561656688652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 8560027917512914272268) (lf 974899) (lf 974899)) (node (lf 94567328546860) (lf 1044942872669519940) (lf 94567328546860) (lf 94567328546860)))) (node (node (node (lf 13221666949) (lf 1106010) (lf 13221666949) (lf 13221666949)) (node (lf 91880723694654925561987088) (lf 900819985864540214) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728707) (lf 1130531061228175402) (lf 1728707) (lf 1728707)) (node (lf 3162383) (lf 738672808166719510) (lf 3162383) (lf 3162383))) (node (node (lf 3288473609) (lf 105563585773596) (lf 3288473609) (lf 3288473609)) (node (lf 106115691372703) (lf 126450951569466) (lf 106115691372703) (lf 106115691372703)) (node (lf 1153045214564942032) (lf 666607517547266056) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178821) (lf 130855172161606) (lf 3178821) (lf 3178821))) (node (node (lf 85772310036618) (lf 954868679756480552) (lf 85772310036618) (lf 85772310036618)) (node (lf 15503777987) (lf 14227947604) (lf 15503777987) (lf 15503777987)) (node (lf 66527500509225) (lf 7453340364479616499720) (lf 66527500509225) (lf 66527500509225)) (node (lf 3187075) (lf 828759099868315690) (lf 3187075) (lf 3187075))) (node (node (lf 26940786663461) (lf 954857686116761644) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162573) (lf 1130514567211335702) (lf 59928820162573) (lf 59928820162573)) (node (lf 1728691) (lf 1071933684510818316) (lf 1728691) (lf 1728691)) (lf 11543830572))) (node (node (node (lf 900799099506311300) (lf 85765396955164) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1387172460461703188) (lf 9150503894947532996662) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 990909030104334484) (lf 138002669437008) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3244315) (lf 90170288537626) (lf 3244315) (lf 3244315))) (node (node (lf 10403111059) (lf 116558702215196) (lf 10403111059) (lf 10403111059)) (node (lf 1153027620231151800) (lf 116561118134336) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638225061) (lf 96766150443016) (lf 15638225061) (lf 15638225061)) (node (lf 3342667) (lf 8560036937906308562980) (lf 3342667) (lf 3342667))) (node (node (lf 8117414155484147122316) (lf 1035944469373550632) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120437257) (lf 136354877866086) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742797) (lf 81373255860236) (lf 7315742797) (lf 7315742797)) (node (lf 819740903416971292) (lf 8560145030894435418160) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 90067113590792198824411146) (lf 1008906378532012084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132620) (lf 1130534358689366042) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13872496543863466164312) (lf 104463537258516) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 900819990092513334)))) (node (node (node (node (lf 1597573) (lf 475147) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 12885426228) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 1130507971080994852) (lf 16040714443) (lf 16040714443)) (node (lf 2105565) (lf 8781415872393642328084) (lf 2105565) (lf 2105565))) (node (node (lf 81000834017453136398098442) (lf 1035913683047710748) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 105015642742935) (lf 1008911876090232890) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288969) (lf 138002265997386) (lf 6510288969) (lf 6510288969)) (node (lf 3457325) (lf 12349390886) (lf 3457325) (lf 3457325))) (node (node (lf 116558702747780) (lf 100059182432296) (lf 116558702747780) (lf 116558702747780)) (node (lf 46734412161093) (lf 8486511190180933402696) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214755541699262988326) (lf 7010510420318724866056) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408225) (lf 6494019617145101828134) (lf 3408225) (lf 3408225))) (node (node (lf 11476967587) (lf 954857684640104492) (lf 11476967587) (lf 11476967587)) (node (lf 936859236700815496) (lf 1130531058946473992) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315726417) (lf 91268860657676) (lf 7315726417) (lf 7315726417)) (node (lf 105562176487464) (lf 1044949475108126800) (lf 105562176487464) (lf 105562176487464)))) (node (node (node (lf 1409392645) (lf 954875280248963148) (lf 1409392645) (lf 1409392645)) (node (lf 7449485359) (lf 1117009263874179124) (lf 7449485359) (lf 7449485359)) (node (lf 123709085524113) (lf 1130531060959739942) (lf 123709085524113) (lf 123709085524113)) (node (lf 3350935) (lf 8781587009179482718228) (lf 3350935) (lf 3350935))) (node (node (lf 1302673) (lf 954848888547131420) (lf 1302673) (lf 1302673)) (node (lf 11585104751532957909034) (lf 1035944469373550650) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690034767) (lf 6124949611188743929864) (lf 53332690034767) (lf 53332690034767)) (node (lf 3506491) (lf 13960151120) (lf 3506491) (lf 3506491))) (node (node (lf 32437673631771) (lf 1008906378532012072) (lf 32437673631771) (lf 32437673631771)) (node (lf 7822338331541218279556) (lf 123158993305676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076843046387410583718) (lf 8560081958509419560968) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457393) (lf 7674728331454972461094) (lf 3457393) (lf 3457393))) (node (node (lf 30239724216359) (lf 9150449846254446313516) (lf 30239724216359) (lf 30239724216359)) (node (lf 927853687049044106) (lf 1130517865612050452) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811059) (lf 765688908372852748) (lf 811059) (lf 811059)) (node (lf 900814492802809900) (lf 8560226107782356140102) (lf 900814492802809900) (lf 900814492802809900)))) (node (node (node (lf 188423) (lf 15033491552) (lf 188423) (lf 188423)) (node (lf 11879678096) (lf 1035927976698921014) (lf 11879678096) (lf 11879678096)) (node (lf 48933972254741) (lf 1130511270421233712) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293455) (lf 6494019608349008805910) (lf 3293455) (lf 3293455))) (node (node (lf 11879456909) (lf 8265042150715703230492) (lf 11879456909) (lf 11879456909)) (node (lf 12819284126) (lf 7822320312737077985344) (lf 12819284126) (lf 12819284126)) (node (lf 140752589668560) (lf 6051207670890045292552) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211591) (lf 122059750096976) (lf 3211591) (lf 3211591))) (node (node (lf 1279038238836817932) (lf 12885426216) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120453701) (lf 1117015860944044122) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016073) (lf 7674728314962298044424) (lf 16712016073) (lf 16712016073)) (node (lf 3416479) (lf 909828291207708714) (lf 3416479) (lf 3416479))) (node (node (lf 57727649128487) (lf 94565114265644) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124497688531337228) (lf 1130534358420930582) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 958517) (lf 6124994653782087483412) (lf 958517) (lf 958517)) (lf 9328607284))) (node (node (node (lf 109960827576452) (lf 918820090991149084) (lf 109960827576452) (lf 109960827576452)) (node (lf 34638307680295) (lf 954863183674900534) (lf 34638307680295) (lf 34638307680295)) (node (lf 14161600663) (lf 1130512370872401982) (lf 14161600663) (lf 14161600663)) (node (lf 3440925) (lf 111061009776666) (lf 3440925) (lf 3440925))) (node (node (lf 14161240211) (lf 8486511165991677591580) (lf 14161240211) (lf 14161240211)) (node (lf 1597507) (lf 9150593972437638709312) (lf 1597507) (lf 1597507)) (node (lf 15906709669) (lf 108860778528776) (lf 15906709669) (lf 15906709669)) (node (lf 3490125) (lf 7305676355290286866468) (lf 3490125) (lf 3490125))) (node (node (lf 4228112411) (lf 123151745499176) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852041) (lf 1130480481410842632) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315497005) (lf 828743704692031500) (lf 7315497005) (lf 7315497005)) (node (lf 918820095219302428) (lf 8781695110963702595632) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 94569476931722) (lf 105557411708980) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436465227) (lf 16845766704) (lf 5436465227) (lf 5436465227)) (node (lf 141303956300009) (lf 127553281785876) (lf 141303956300009) (lf 141303956300009)) (lf 100064887128118)))) (node (node (node (node (lf 1597575) (lf 1035933476740448320) (lf 1597575) (lf 1597575)) (node (lf 97318390243469) (lf 1008916274136809524) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297862) (lf 1130525563267301412) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1810621) (lf 855785094202769428) (lf 1810621) (lf 1810621))) (node (node (lf 95118293049477) (lf 7084369465202851627036) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076626847213796245654) (lf 918844280247222330) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 114357464399952) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391797) (lf 130853024677926) (lf 3391797) (lf 3391797))) (node (node (lf 100615985488019) (lf 112155286732840) (lf 100615985488019) (lf 100615985488019)) (node (lf 13490495683) (lf 126457259802696) (lf 13490495683) (lf 13490495683)) (node (lf 135805324288199) (lf 7674593206973476683784) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539297) (lf 7010555472807673069606) (lf 3539297) (lf 3539297))) (node (node (lf 12013854883) (lf 11543150636) (lf 12013854883) (lf 12013854883)) (node (lf 1044949476249731208) (lf 1130493675819008012) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1657385143260479568) (lf 107761535320076) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 9329000488) (lf 1044939574134636606) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 9463472261) (lf 13690830859) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 737332) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322190992) (lf 138001058709546) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178761) (lf 96767089967126) (lf 3178761) (lf 3178761))) (node (node (lf 1302663) (lf 1116978477548388380) (lf 1302663) (lf 1302663)) (node (lf 12953559197) (lf 123151745499194) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 7305541231908302716936) (lf 15101321375) (lf 15101321375)) (node (lf 3350935) (lf 12751405118) (lf 3350935) (lf 3350935))) (node (node (lf 50031738724379) (lf 12214255656) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027628456416746422278) (lf 13691076684) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 8121032807) (lf 891813890416492552) (lf 8121032807) (lf 8121032807)) (node (lf 3252619) (lf 7674737338654227218470) (lf 3252619) (lf 3252619))) (node (node (lf 88859811120685952419553286) (lf 8265042159511796252716) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 113263322349706) (lf 16845553686) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023651) (lf 792710506137124876) (lf 2023651) (lf 2023651)) (node (lf 94567328858156) (lf 1044946171204403274) (lf 94567328858156) (lf 94567328858156)))) (node (node (node (lf 1237127) (lf 1117019160754192486) (lf 1237127) (lf 1237127)) (node (lf 3691421747) (lf 7527172402059630149686) (lf 3691421747) (lf 3691421747)) (node (lf 12544308434414017740820) (lf 1130517867491098672) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227927) (lf 855785094336987158) (lf 3227927) (lf 3227927))) (node (node (lf 14027202705) (lf 8486421093999130017820) (lf 14027202705) (lf 14027202705)) (node (lf 21475369008) (lf 9150485886046581620800) (lf 21475369008) (lf 21475369008)) (node (lf 6913024035) (lf 7010438362724686807048) (lf 6913024035) (lf 6913024035)) (node (lf 3342663) (lf 15570108504) (lf 3342663) (lf 3342663))) (node (node (lf 156132597465100) (lf 954875276826345512) (lf 156132597465100) (lf 156132597465100)) (node (lf 48933703852103) (lf 136347495776346) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076801067) (lf 891787498916200456) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539325) (lf 8560226092389193351210) (lf 3539325) (lf 3539325))) (node (node (lf 57727112224777) (lf 123156845821996) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510062301381) (lf 1130496975293464602) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986798647) (lf 84672327663636) (lf 7986798647) (lf 7986798647)) (lf 116557561364532))) (node (node (node (lf 352267) (lf 85769020833820) (lf 352267) (lf 352267)) (node (lf 11437512784544503578662) (lf 100062672404534) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122059885166742) (lf 1130531062570352702) (lf 122059885166742) (lf 122059885166742)) (node (lf 3195173) (lf 6493992588950267789338) (lf 3195173) (lf 3195173))) (node (node (lf 3557007381) (lf 126454307012636) (lf 3557007381) (lf 3557007381)) (node (lf 5033746499) (lf 12885770304) (lf 5033746499) (lf 5033746499)) (node (lf 129757943185572) (lf 130851011411976) (lf 129757943185572) (lf 129757943185572)) (node (lf 3342673) (lf 828759099465662500) (lf 3342673) (lf 3342673))) (node (node (lf 6375858207) (lf 1035951066443415592) (lf 6375858207) (lf 6375858207)) (node (lf 99135754527527676485861384) (lf 16845438984) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1957999) (lf 6051207673089068548108) (lf 1957999) (lf 1957999)) (node (lf 1008892087766876188) (lf 909834889216999492) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 11476942986) (lf 6040272948) (lf 11476942986) (lf 11476942986)) (node (lf 5302214727) (lf 16845946950) (lf 5302214727) (lf 5302214727)) (node (lf 140754200477880) (lf 6493992585651732906004) (lf 140754200477880) (lf 140754200477880)) (lf 109955995090955))))))
set_option maxRecDepth 524288 in
private def p28186 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4c82450dd80ba21b403680dd0b2a300a436c6130c22004c01f8043008241ec8468b9d02da2fc45d98bd902aa08340e7886c8c871cfc32150db971e407c5c650d9830e0a3416b50d78dd62fca86ac403080e30bc80f8c2ca14b015c85250d381a602c2357c7610d5d4346285851319210f6e044901f07762ea41ed8c8ca19f033c5bf50cd8bae09b481e85f0a19705d45ec50c9985e144c64546478ea2191a7f1c5bb0c163f8c39d50c78b022d82862c0490145429e3a8868ea143429c34150738c9e1d3c32246dd8c26184401f804102dd1a0620590728c6f100c2038c8a8c6b1b7c05886370cb118b634086870c5a18d431f86dd214118c631890c38ca602c2860c595189142fe058864f0ca618b4318863f0db24286850806aa17b1cfc36c50bb80b2016c61650b9846e16546188c8d216a101c34386350dba0d0a85bc18d03fd42d60c981bca163144c8585073810641ca859c6130c1a17242de829f05ea0b42858c2ff068942be02c81bb20ce06340ff8c3aa15b407c6474bc181c2039483d8bde8dd730343758bc117f13fee0218ffaa15716546374bc9808201b25e0d08d20ea018414582d7038a02ec061818b030600ac0ca83bf17ee2fd46008bc9040608145cf46eb80c21bac0ca8bc117f142a639f865ea14f1cfc32950a58162194c318865f02391a6e31a869aa14705d40bc8bd2a143000c1a0509b8ac22f3a629c07d00fe2f7a5dec04903691bae309860d0dd60b4c16b828b05e9196e3a7865a8dd72fc45fb8c0d0106425c3758bbd0306062c06186130c1e089c03082031782020c2ca8c6f179241cc6344be180c22f0614581c4977b01840e2828b187d1bae309860f0106425c1138c0d002a00ac84d8bc1016e030c0b9818b014e028c1df83c102a62fd4013907b002a184c3079097044e018403f8bbd17e2314c5f08c6118b60394204849f0ac20ec43758144a13f1cbc3384c5383b6080c5e4806d171d2f262b089d717b22f1624f8c069783018416b828b20aa01b460a8c5303b62e225dec6130c1e425c1138bbd05ae0a2c14b8bc8977b009c83d802b0186062c0c383bf178a2f045de8bcf17a6080c2b0849f13ad426e309860f0106425c1138c0d21360a2c48a898d213a30fa82ac6130c1a02dc82a509d83d2253284dc02b0106425c16b80c3077e2fd460090998ac2263284bc19d03fd4256172828b05a1424e119805901621a6432982d90c620b443418275037541de83b8680a037093c80d81baa1231d3c340508f8ea219b2846c6130c1e422e115822f210f021c8435089845e421e0cb81fe890b0f0480f83dd07b6324c6448ca500b60fe417c8357210a32bc20a84c109861212842c3f900b605e40588653210718c436c833ea1031d4432846eb8ce21cbc37550578c26183482b507f810a053282fc5c90b7a017c030829f20bd41f606a806ca0f7060c824507981ce049a83bc74f0c7d41d604381faa0e70f6c1dd50078112401a838c6350d0d41be80f8486a0db00fc03647298eae1ca2835c28d024d41a634380b10c6a195a832c08520c9419e0c981baa0cb03bc0a84699849e02c434c874f0c9d418e02380a2880b101420090619926407c64e505f817e0b5a82ec0b705ad416e0309059832a0712039c05d00e51cde2d0863b8c761cda82bc0db20ab0bd416950538c1e171402180450a05414600b802b0369413e0228fea8ea71d4c305504d8c22171c825c32908d141260428150a08f171c2de835308321202822c5c70b7a120a821c325206f12b423441a1a06e1aba0cfc19f03421742820c5550bf518f631e874a8137026c1f9503f827e056281ec7430d3f1d5c34f46398e8a18e436282daa077179431282a50bfd40e60cd802c85030b7414086c18d821aa63b086a8a06f1d8434e500b84de1a86305900b0d4117ce2e985f2a06b19dc381c7470e051c2e38587610ce519a631e8668a0671c4438e86b6a0631d84385502f8cee40b63a386a083f306940fc502b857e1882221c4ad0af20cbc1f44439887202e4221502989fa409e30d8468a04b004c01483368433021c0cb81f883ef065c10c81f6a047017406d806ca04303ac08643b786160eda80fc08908260c2c1df501d81ce043280ad0151aca0d846af5015a02a359c1b28d5ca0371a043a78698a03302dc05c84c08c03178c3005017857a188280ac37506be3582809c0630bce0d4a808c72f0cc1403e1a9851f8a32147c2e8500d817a0304016500b8e8e1d620cdc19903361742804c089172a401e20a83bea00b178c2fd5003883a0312800c5bf0b9612027ffc05d00d93ff625483f29ff701741c980709ff315f43104ff780ba036c0384ff580ba0e440384485867e10ac36a874f0df10ede0448413076d11fe24285c108fd3fce26684cb0c413fc65c7849f17293fa604483051fd13fbe206806307020c0c1a94fed80ba10341c483529fd7017406e838f00dd3fa61ec840b076d3f9e2ee84990be53f9625882c10c411286250860b0e163f8e3b087529fc306740fb4fdf8c0e15bc1d385669fbb182c34b87390eb53f6e2e3857d1fb312a43104fd78c0e0e9c2524437885e10dc0624fd58ba6153c24a85f49fa7174c2ee85f29fa3112c226802c9f9f15d412585a49f9b182413182c5056d07360ce81cc9f9715cc1e84fc98372078a2f7c5d30bdd2cd621284291669) (q (ReplayFast.packedGroup 6 0x454e2b08ad2875708ec1598009001605241d581f497cf2fdc061858917cd453e0f08369217f015485f513d8c6a0d0a5f3cc0d00aa444413b86eb223e41a45fd8c5302e6030c05d914f17ea158435d80b10ca61cfc36c913d17d6407c1df8be905ee0c145f3833ea27b0acc8888277223e314c0b980550162195439786bd059a09d488f86130c1e44f45f88227040626ca8a7cbd9229e2fd2871d0e31785453e1598ad2a29b407c64c513b8492092c4ab46378c6e324c1ff8c9ca267193c05850f38d0231e2834d141046a310213bc0c30b1241a40c382770abf157c12082431851157e61c823f190109de13b8c0c859700cc0d74277a1e641a40c382cb222209dc61a8c7d17da157c62682b32266100c20390ada15a3262899c55f189a064c8888bed00fa05cc06180bb00aa02c432886530ea21cfc34786d903ea158464c901f077e323c17b83050a2644ec643455fa2222fb403e8173018602fc05d805503fe00ac0c68197077e307c64c81d10066100c33080b10a0e144c3278c8f0e9e102213bc2772225102631f914e84ef1024879817300aa01f405886530caa1cfc39786d90e2609dc2af8c01093e12ea894cc47093e2d722afc0c3017601541d083bf00560bdc18281ff1886308c2af90dc84ef1024879817300aa01f405886550e5e1af4329873f0db241a40c380c3017609dc80f83bf05ee0c1402a8bf317fe2ff42afc513227509de0b9827718f2127c13dc56116c109de30182b3158a0b34569849f093a157c2ad8c2f16ea09ec13b8fe2a16f42dc5fd50f3a0d2061c1659111019e03240688bd917f6301c6068bf7173a300c893868117ea42de60082b30ac2127c5605069859643fa330d06903790b2e1658189177d0b2e2e485bd02322fcc330912905860a8c0b98279047e453416580e500aa42da35dc403080e44ca165c23f222205cc05d90f30d061cfc35d82caa29b44445ec81d103aa09e45fb912f05662972894d12917f5452e2b08c40a25345446038bf322222f64894914d22222f6403e817301862fe41728bf7019e42a45fb840921d242745fa5129816e07545fc912917ed1986330914b22a3062c5fd514f86a60d54035473d8eae1cf42dd514d97e6030c1688275229a0904854514d80aa03940b990b7a16e1a1c38a86630239198616c8bf322222f6413c823f0cc11a160c982b3040207ba330c0e502e602dc02a811d0cc21cbc34290b703aa096c5fb514b823243fa8a4ca81058a2b128a3c04d0219160e2c18a7ea28b314410a8c20a0df16f42e3807f010241bc6235143a23e2fd28a0c23b04623152296c52d0b1944fe1218c50a27b02fc82c513b86ba0d0289cc507038d44de165913585b2096a85bc0bb20ce06ec85b8bf4880b10242025133980244c680f8bfea25f2fd410a8bf0a15316246065087a15219ba840c00d0162420431746958e2a1a52609cc13210e30ea896d12d17dd08560cb8214a25b0acc62846d38e7e1b4a895c0e720d544a6172825aa24f020c10b81faa0e741cc05851258092086c0cb81b4a2471944058512198760acc62a511f810e425a88ec8eb05bd0856043821503f92f860ca8be0a2370acc0a1511983060b4a88bc07f03dd445682480e902e11ac63ab86b08d271cbc349511397b244460328ffb1809443e05b825aa1eb017487a46ff8dfe193635f864ca18b020c06b821f218928d6436890091d71d14362489991d628d4080889891d703fc08188ea97cf0d745f346338d2a003438a8632a21b17c4885c60b0e861d5c3aa51098d461a2e39c868aa20b004c01f8171029d30168828c04a20f1cbc32a5105977e04b45bf5103816e02fc5e451019572040445e463d8c7a1c1a87fc5bd0b8e120287ec55109fd43ee1c3843ca1f317742f8827f03ae0b6a3a2c7470e891c063ab8700a1ef175c130826ea1eb036c5e450f380b2419c0dd90b717bd42ce130826ca15702140fd506583060b5a7fdc18120c931ce2088588829b245412290b30dd630340a68c27039e07540eb8c15171231cc7fd9057816e415a7fdcffb215542ce0a690b3122a309c0e781d5182a2e2402190ce9fe33fc45be50b3a1660b5c14b85850b7a171c296848721db10742c450b3829a09142de85c70186061c0c5858d21da42ca5e0c2310466308a0bec057189a2f040be811c829b09140a690d721b216f42e38bf300c20a2c16b81cb031643b62968486a1c303a483d5063832a06d25d9c0b70176418a436cbb317b205545ce414d829a43b4122886d219f01740369093817216220a6c14d21da41d486790e1002641ec6299092a0d7017c0c3906aa1c341d4870907b18a643b4867814d21272fd484981d516fd424e0c990ef2125438687690e121e3030c2c450e1804e43b4867814d0466016416982d9036a43843c7869921df0fd42c450eda132053687690ef02e641240748013010a053402e86130c2241f40b850ef80ba05cc877801320d6432a877c05d21960a3482e806ca197432c5df50ed96fe075448a5099848a4262875c0b121021a3a346c74f0d194376623901f188942760c99093213a263284cd0d7181a1bac2e285bd21ba433c5bf81d52132300480f853b17fe144c4c450998102100c84c8bf521d3021c0fd81ff0402063484950e78326144c0e050a1a142419a872c73f0d05438e07290a4a1c3073c0ea8b80a1bf) (ReplayFast.packedGroup 6 0x1cbc35e82cd059209d416c80610c26183c12d80d720b208b412a4ba580aa02c4329873f0db245e2242d111015a121406780d1174a2ff66108c02890b05f48b78485181a08f4888901f011210140bc807d00aa02c4329873f0d06310c84e913717fa3fa420583bf05ee30ac8b3c51317e544de202807d02f2303411e80550162194c39f86d9226e144c8bc5137a1ae30a284ecc77185a427462c4c43a2de101403e817902fa1214606823d00aa02c4329873f0d06444480f80ad184244dc03e8179047a01540588c43191144e663b82d305ca319a89bcbfd1919310e6218bfe991302b432fcc290cbe0b4a621c6530e7e1b642899176984f09d416b4c21811218c25fec23d015a01546188c7b0326144c16b8275038112168b785bd2222407c2e2853b02fa05e403e82b3232e121406480d10c65121661c823b0b7a407c2e2853b080a015405886550e5e1af424246318816037c8b883be890b2b4416681b9129905f6888901f015a16f42e3848502fa447c620827785ae0a5c243417d82fa45bc6069111015a09dc318855f046e09041698c250cbf0b946134631811207fc01583bd07820efc205819703f608042de901f0b8a14ec202817900fa0154058864f0e9e19148ca8c2107ba2ff20bec485222245bc202817900fa01546288c231882090413b86310cbe02b416b827502fa2f0c86c8c3e8d9f1b3c18d4ba5974a1a0462f4bfd8c22183c1f980a1233246425d8c0551872324c6318c8903aa00d41ae806a890b4444044916f080a05e403e805504ee1214030911f22ce44fc0588bb11fd2102c6219139077d2ec688f913f011231245d880b917f944d688f913f226a0b225d8d11f1892101403e817900aa44fc05886550e5e1af4329873f0db231448bb85071762165461d4bb180c2072c13a913684ef022405680c7019e0324068827703fe0074062840b18be449c5d64485a2de0b0c2af85bd2222407c2e2853b011210140bc807d00aa02c4327874f0c8a12145d881fb03fe00ac0cb83bf077a102c8c99199827e465e569858115a146560188094a3270f0410080550162193c3a786450b7a171429d8097184202848c8c9010b0223fa610cbad17422ea45cf83630a26074485f4bb1a2de101403e81790586157c02a80b10ca61cfc36c864f0e9e19142de9111203e171429d808922ce308c2898ad1027e45dc6248277081600c48af8092890b022403e80ad18a207ec0ff82010056065c1de8c210782121401980951761463e206918d8b7a171c23e518b8172096a8c4cc9d0b8a16f48c4509d83aa42728c4c53b230f432456851858b2a316a204c055010e425c0ff8c2f003a00ac0c681970482306c05881d10066193c330874f0a0e1024864518380aa419c0ea8c6905ca316a8bfc3f700aa0bfc8bf518180aa45fe1b18340a2fb419c8bd862c98e30b94638517b8a0e16125dec055212e07fc61a8197047e2ef460f4ba5819e03245d24c2b80aa1b64341834106ba30ac62b819303aa06f25fec3bf05ee2ff2321c643016142de04381ff003a184c307808703f607fc0628197216d45e61fd917780aa45d61b18342a2e7002419f516fa2de301a8b8c01f018945be8799110a2db080c0a65111893e3002879c4170b11415606b9054a16f03641175085810e07fc0158417077d2ff603e80d106c642125dec0b103a200cc321c6530c8601aa056c0ad22252b065d78681194118ce5d8868119490b1e63e8c7b174e127c8794277989a2e8c624849f0d02311a056c2c7019e09dc5fb9161058e03245ce80d118061a046008277223e2fd48788c0d0ac22fec05682b305f62b045fe83a507c62ab2056c2c701922e740688c030d02300413b911f17ea43c46068561019e2fdc056911118a62fec85b82b3180e06245df80e50c662fc40ca821f177918ce02a8033032218cc0fa42c7858e444a8b5c27b18f145a6159814897cf425461f42c784ee2f9c163911f22c22fd45fd915785662b128a8c6590161426e159915299032f4c24f8bce858f0b1c13b80c322d6062c640909b22d214b435d511b97ae100c5e74c81a23608ec11e8c770a5a320288dd11f18823114296913ea13745448b5818903160b1c8888277223e314c0b980c300aa02c432887510cda1a3c88d901f0a5a455c8b68143000e03940fa909b17ad45b68b5915703160acc5fd511b979a311463b80e5223545468a890f10d771aec6065151a2d6062c13b911f22da45448b2d13f22c945468b5916d027e054c163911104ee447c6298173016e02ec02a80b10ca21d44336868f0dce455c5ff901f181a454460083ab0ac20ebc0f983c1011e08040548b9ca2db0b1c13b80c30a5a2ffa8b5cc07093e45a480f8c00a2d30b1c5ff5167a1ba127c6265165988208f46405163877e44e41828c74858f0b1c5f3827722c342545fc42c7858e2fea8afc3c10775455e8a18276858f09dc88f8bf521e2444c8888277223e314c8ab817300aa44fc05886510ea21a3c15982c703de08048af42c7a1e2444c159911104ee447c629915702e6015489f80b10caa1cbc35e8be7016e02fc0c6911f227e071413a9135058d457e5f3915d816e095a8adc1cb04a609d416c82c6876715841d9513f847644fa8acc4b5067216f42e38486a273194c39f86d905ee00ac02a835d22720d028abd0f1080e30328aad09518e1))) (q (q (ReplayFast.packedGroup 6 0x31a232fc17d083a16f420c85c50a76090c60680ad0ac22b3c289865e893b090c0be841d181a04f411e841507ea01f40568055028202c4329873f0db21a0c64481930a2645fc0e08c2718f104f60be841d048604f424e911f0dd6310224ec17d083a04f4606841508320fd42e285bd0a760ad40a08ad10a26165461242b587b60ad48c243db846e090461242c7a18230ea09ec243027a447c5f38c40827b05f420e8c0d082a106420785c50b7a14ec09e91871fc61844307808b078a0fbc558413d84860fd403e80ad028204fc1ed82c7027a449c62082d305ca30fa09ec17d083a303420a83f5174604f45d043db82fa1074606841507ea311c617813d848204f2163c03105fe0f1404986490e7e1b64163424382fa02b42e485bd0586090c06380cf019203445fb8fe305662e74041849d0c0641641ed8c0117fe2fcc23d858905462efc6068aa784f218ce2b08a588c07103c20c8c8c893b090c06480d1173a020c0678bf71fc60acc06380ad00ca17142de8339093a41642c48ffd0c6614ec34083bb18620f742898603072e2a9a82cc061018912760be841509393ff619c85c50b7a162429d8c01181a2fcc2b0848486033254652856106013f8e5fa9127173932b65d691271891127612180d10192033c0be840f0596325462f8bad224e426c6244301867217142de849d1861090e18082432261325e2c4906096eb19043a886d10635090e121817d0602101c60684150b11090e0be80ad0602105426084c301120efc18282f707760f0480f8243047605dc03e80550162193c329874f0e7e191437c86d916ea320c01a8c7118b232141ed8205012932161b7842a98e302241df8305003e0eec3078c21018a035c7fe4b7580aa0cfc301c36706ba3212180cc0106020fd420190a88603090c180909b18010c06180817d2152156e20c841d19250c06121823b00fa05dc02a80b10ca61cfc36c86510ea20acc0be84b50c0631c484d8b7509420c0419f44a186ce325a180c68f00fa002c18081f50ab61282643c0b904ad31c60be8c7121da3272638c243047601f40bb80550162194c39f86d90ca21d44347866d02fa0eac1638c2b80aa0b2c19f834506ce141c2c68cac8597103c20e8ca4858f0154163424382ee05f403e8243011210541df802b059607fc1d090dd080e43cc62842cb882a02241df802b03fe105404483bf05ee0e8402a90dd05961b6439f8653016243cc89f42439856090c2018c008487450c1214c57a23e0bfc165c055067e0d9c62542c786c60cfa121cc2b048605dc0be83a5027a0b1c0be817700fa2fcc12180550162021c05686110c1a07ec0ff8201031a065c1658419098242dc26c42cb8c9e1d3c33e8c591832075416542c7848601f40bb80550162194c39f86830db20ce415a8c2f2192316c0ea81bd00160d1215ac07d00aa02c4329873f0db20bfc15a833f06ce30ca15ac2ff00aa02c4329873f0db20b1a09ec08700fa0154058817d015a085489381fb03fe080400e818d027a315c15a8c8a98af18443068419098203145cfc0df09b10ad632887510c5e193c3a7864500fa015460c8ba900660ad209ec07d00aa02c432887510c5e193c3a78645173e00cc6218c2f17420bfc09e4c4380aa144c0e88660973f19443a8862f0c9e1d3c322807d00aa306c5cf82ff006204f609e8090874b090c03e817700aa02c4329873f0db2311c6118c43188a11ec1d24c4380aa42c2615c17d21da30325d2c2ff174a0d9c6564ba580aa0cfa5b9c6530e7e1a0c6288087212e30e4161855f015a01548a281d1031e07fc0dd801d004e09d413c812717ad2b065608c8b07ee31cc6464ac187fe0fe46398c948b1f08d411f8c24874b0e945e1451180aa30b46228c59010e07fc0ea818d03790e96072827921490b2665783a5047a101c03e805503260b24289858f0cc10b36288807d02ee0acc16645118192034456042cd995e08f480f8c8f080e022402a80b10c9e1d3c32282cd18c216546508681081610cc5d742cda03e14446578c8f080e08f402a80b10ca61cfc36c8b7300c2195439786bd015a30846508ba52302141c0e5827505992e9604482f7077e02e489a4b73995e323c2038055186a144c1a1458f83aa3182288d01f191e0d741b18c871fd23282287c509159d127629d84858a262b3a0bec17d180d0e9661a91550dd50b260568c7105a50b1e2898344856b465404883a5027b04f4006417da2de02b4888817d090a0b2415a80c901a20b1c5fe86ea856b05f48b79111090a0b24606823d011210140bc807d00aa02c4327874f0c8a0ad43758c550b2a31ec82c82c68867081462142b5a2de101403e817902fa444424282c9181a08f402a80b10ca61cfc36c80ad18420ad4287901f15a62ffc2c09176856b02b4610807d02f208f424e82b50866143e63d909518dd10ce80f8bff174a144428785bd0c0618342c0858f1fc6174c5b98b71212a17fa164c17900fa0acc164806712990b2611d806103ce407c0448405015a0154309860f0162194c32a873f0e5e1b6435e8c2b226e0b248af909d0d023fa4205822b077603144d984330496315c555835d18b1427684e8c5ea2bf2b4c80f840500aa16042ca917518b144de202823b00aa02c432a872f0d7a318c164909d849a253282cc2050816310e8af91949857101402a80b10caa) (ReplayFast.packedGroup 6 0x1d443734243848609ee1fa83f907fa0fdc64b42438486108405686110c1a09ec1ddc4d909810ed604380c4874b02241dd42f780aa0d8c1da427b82ee090c03e80550832107420a855f0162194c39f86d904f630b432f8c2e84f701f40bb8055016219443a886e70d1e193c3a78645082a106405e813904f60d8c2ad8c8b0d0a0ec41d6856100062e8213dc07d02ee015405886510ea21b9c347866d0c9e1d3c31f841d0832105409c827b19161a1437c83ac84f701f40bb80550162194c39f86d90ca21d44336813904f60acc8b9814884f701f40bb80550162194c39f86d916e60e942898215217e45fc0e88c1a848704e403e8055048609ec5d7840918fa30a463b817900c6407c63c85890abe3034058864f0ca21d3c3a8863f0dce320c17b800b18ea0d543304baf87f60fdc856440984f6090c09c85890abe32245f9901f00fa05dc02a80b1027210245d791570caa1cbc38986510ea21b9c0bb813900fa317a5d7c35500c601f40bb805505ee002c330c3530a0e01a43304409827231a48ab901f0caa1cbc38986510ea21b9c0bb813900fa2dcc5d784b9098a312c2048427075932262e285bd192614ec8638b5c95470154058864f0e9e18fc03580010cc109ee121813900fa015405e83f5154631f463b8179203e106c63c855f181a02c432786510e9e1d4432286e71906000c644827b1881322689381fb174e08041e2809499070ecc1d68c41078a449c5d34c75a03e31e402a800305f601ac63a81d903a231fc27c8c1698bf1084308860f175e12e421183ad165e437489383ee975f326462683ad224e0f145d74aa38486015409c8c5f07ea01f40bb855f0162306432a872f0e26320c551837702ee0fd425d8ca6990705dc1fa8bbd897630d2551cc69203e195439787130ca21d443738139177a2dcc159834915452ef60bb83f5017a04e403e84bb177a32641d98c4c98d319443a8866d0c9e1d3c31f8177027201f402a8003001201ac0a481d1056644ba60cc139185a2b141598c45042a30640e8897c98bf05dc1fa80bd00fa105c20d8c8b185a08fc058864f0ca21d3c3a886450cda1a3c3738685075a000c1d58ba1988a449c0fd8ba904020252342c23f017202f403e83c107860f146418ba9224e012c6228685014d1be60bb807d00aa000c1d5806b188a074410a8c18848701f402a83f906c6090c2c4855f174231f40bc86f89743090c2c4855f06c60fe403e805502ee1be605886530e7e1b641da46df9846449c5d043b586720cfc1a182f705fe0efc8648c9c84870d8c1fc807d00aa090c63e8c2902f20ed4606855f0a2644f21dac3f9027201f402a841718f20bfc1da864da2f645fa1dac6d70db21d4439f86e70ca60eb405883c504722e9c8938c4084870fe403e805502ee090c2af80b10ca61cfc36c86510ea219b40bb836307f204e403e8055067e0d0c00481490566459c5b94243882e05dc05e836307f201f402a817d016208ec11f8c0118460bfc89381fb067e2e8410086df078a19348ca417d80aa194c39f86d9067e04f617f8c00827302b40be82430272031c06780c901a22fec5fb8b9d05a6020c60182e5081e1be209cc13902fa019409e83b5173f11ec60243b58b7a171c24190d918cd04f61218bfa827304f41218139076a16243758bfa876b04e419c813d00fa01542e285bd076a303429d8407093a0f6c36c873f0ca602c40a08bf717e6144c0ea8946876b04f42c44139867205f4056813d0982090c03e80550b7a171c09c8c710b12303431b8ad1047a30cc0588b9f076a31e2619c13521962fec5fec29705ad2e7e17f8061015a0154308860d0ca61cfc36c83450a0e071c0118b9f20b12b4688f85bd0b8e31041dac2d7052e120a09cc0ad076a04e45fe8c00827304f42c48c0d080e01f405683b515a2015424e86d90e7e194c058813902821b543a78645026a184c30883a11ffa3f8c045803101260e9c0b688bc893b101c19c8055093a0bdc17f83bf219212841a143bf81120efa568c23d0482157c1698c2318620b9404380df0df3417c062449d880e015419f834506ce144c61943b5827a1624606916700aa04f40be80ad0982130c12183390b1230341b18c5f076a101c2de85c50a7601f424e8ad0876b101c19c864f0ca61d3c39f86f90db210ac19f834307820bdc1da90c898bf0d8c121813d0b123034203817d015a1304261807d00aa0bfc19f86d50db21d3c39f86f90ca610ac1d38ad3093b05040588241191104f60be8419083a303409e8603093a165462c449d815a090c0be8419227204f6121817d083a303420c840f0b8a16f409e8c7b093a317c3758c310a76144c0ea8988893b02b4121817d081e04f463d82d305ca31ba09ec24302fa1074606849d027a1bac5f3c59518a904f60be841d081e1274606813d047a0d8c20a841907ea01f402a8c270ac22f9c058814115a5309e02a8c5b185e43240ea90b897cf194c39f86d90cbf0d8c02a865e893b090c0be8415093a2f9c63c909518d12f9e5f3849d02fa1074606813d047a0d8c1fa80b9018201f402a82ff0ac2309c0e3818d03ea420c3484c278a0e45fc36b82570ea2080434781f297cf05f420a8c0107ea01f40be841d181a04f411e805502822b3e05886530e7e1b641b1865f85fe0cfa24ec24302fa04f420a80ad093a197c63c82d305ca)) (q (ReplayFast.packedGroup 6 0x5dc0bc8c0d0b2a31546128c610596144c20a8b5b0ac2309a165c055184a304c166851303a218b20bec091015e0ad403e80ad00aa02c40be86530e7e1a0c16582d7181a09d487390d68597024405782b502fa0d8c04882b502720b2c1a1915718510d0e03e81d51546144c60642cba2ae315215ac3db181905f63078613012202f421080af058e07ec0ff8197045e00ac03e80550162193c329874f0e7e18fc36c817d05960ad45d28c9c85970ce41de83dd0b2a2ec2163c2c718a105f66128c1318c6063c62140af86c602440568055083a05f405781790ab630d463082d305ae075416c8275059645f462642cb817a07fc0fd818d0402406a0bec0910596079c0be8bc1047230920bec2cb015a05f416b827505a6105c03e80550162194c39f86830686460c617434380fa015456742cb82fa105c05e8363012201f402a82cb03fe065c1a18405046630bc607803303b601ac31f874f0daa1932202c09100aa309462d8c1305fe00cc0e8806b0c7e1d3c36a833e868702f41b180ad05a60b6416581fb0402105c02a80b10ca61cfc36c8683059a161434c850703aa45fc61742cd815a0b5c13a80bd184a304c0e890ae859730ec611823303aa45ec551417d882e02f41b1809100fa015416682cb03fe065c0be8c2918aa305c11981d50066190a0bec363012201f402a858f02f90b3620b809100fa015409ed141027a02c2165c4170593024403e80551876310411a817d82fa02c2048c139015a024403082c907ea0b342c48405181a100c1658ca1192a31c426042cd87ea0fe41fe83f7175e4184260852d18e2322a164c091015a1be41a18091223e018409c80ad05920b342c48c0d17ea300c06f8c21018a21242b08c00859b300c2068bfe8597037c33042c9812201f4056833905960b0c16b82750592162460684a101ca2b4411e90a485930b2c04880ad05ae0a5c1a1911f027201f402a82cd181a4564164840f082a312464a823d080d0d161a280b089430b2c04880ad05ae0a5c1a1911f027201f402a8bd11786308411e8bcf080f02c435e834588121942166c3390b7a171c20342cb8686024488f813900fa02b402a82cb0b12459405886510ca61d4439f86e70db22e7c1a28ba1059a1304638865f09420bfc35e8c2a868b01f402a8091223e0b2c2c4916506890b2e1a18091223e01f402a860316e6459405882cb18f6103c63e42cb8ca21d44373834316e6024488f813900fa19f4166840f082a0b2c35e8c9496e710742088ca08c070d0c048911f02722dcc8b28602973f310463d8c0d18421af463c4b73882231ec8ab8c488687024405683430df305dc619434386864584048434381220d0c88f813916e62e7c37c4ba18ca61cfc36c86510ea21b9c3368091223e04e403e80ad00aa0b342608c71067e197c0049168859b04e403e8caf189a0b3435e8c9886870d0c048911f00c204e403e805516e6459405886510ea21b9c5cf8c41181a1af463c808922c52e7e048911f02722b141598bf496e716241a1c09122c20d0a427c41b18cd1af617f83b285930b246264407883a121a1a1c343080e05dc2ad841918ed101e1a18091223e101c09c86bd0df3310463b8c0d203e45aa35ec091223e101c8b2807d00aa02c432a872f0e260d0c09c84bb22ae313420c8c448687101c048813900fa01541b186bd02ee05d42ad8c0d1796105463c82ff19061ba439f86d906851af6048911f080e459409c807d00aa02c430186510ea21b9c35e8c7d181a105463c82ff19051af6048911f080e459403e80550162195439786bd0ca61cfc36c86510ea21a3c33686030172018409c867d056605240048007230207bc283820122b519f688f8c4d082a197e329873f0db2447c62b8c4686870d0c632460380fa01541a2c0b10caa1cbc38983448687018414881cb0a0e0d0a203c091223e04e420e841b0ab6101c2c1cc7722ae31122adc17702f231f2203c4170122447c03e8055027a02c45fd823b17e904f68bd86530e7e1b6409e9180812302b404882d305ca2fe2121c179180d06b611c90668123090c0488c7b01be04e405681ad0b1230342038c7700c6407c63c80c5093b021c8a58848880f303432f8c28835b090c0488c7b185204e42e285bd081a104463b853b0d0a3032048c243027217242de809107ea06b42c4840717fe407c23d82a32236303486a82790b05101e0568339080e18dc6108ca4835b43bc2028caf080e100c8a68c888123024412181ad02ee01f402a85890abe02c4329873f0db2303424e8065173e2ffa0d6c1390b8a16f42078419083a0b2c301855b186102461218139015a02440d68c3101be213c330c853018906b60bb807d00aa090c04885890abe02c432a872f0e2604e40d6915700c602b43308ca1189a037c1da466182ee0d1609c84ba835b04e42e285bd0a763224342813922ae2dca048c177048604e403e8055017a0d142af80b10c9e1d3c322867d0cc230642068c31158a0acc6248cad042a07fc0fd8031183a0054013818d040207440d6809101fe054c0868bb68cc305dc03e8055016219543978713027217142de83390a762ef409c86610d0b144c5ae4661a31e32921a2c177048601f402a84170822106c64a8c31191a0bfc11f80b10ca61cfc36c917b0689090e1218bfa8cbf17142de83390ab7144c29d8b5c8813) (ReplayFast.packedGroup 6 0xfdc869406f86aa01ba057c03f00ba41f2056cc0307ee02c40698bf680cf2f645fd8c0100ce02b413b80bb0b8a16f405781ff005605cc1d9817e82e709dc05d80af03fe07ec1009127042a019c056807d02e61714307823f0c0613fa057c2770b9216f413d82a300ce02b405b80bf059602bc1c482c90b9216f415182cb0c2618440b68bf5056630342b088bd220621b2057c2cb016e02fc0be803f0b062fd415991530b8a16f4299860f0c2230e45eb8cb104f2295c05783e90a820e1452743b38c0614cc7f642b597ea2f148ab427b84ee062403380bb02fe0f6c15a8bf482fb184430783ef17ea0acc13d80af94b229541d38a50815b2fec13b80ad0186162464e90c90b7a171429d86130c2246245ae82b3027e311c47f912702d902b61d98277018616242de85c50a7602dc05f86130c2217240be82a3080e02b4893816d015e09ee5f98279177d02be00380af086630b45c1850904f630da219c0af02fe09ec86840af94ae29f409f88aa815b16f42e2853b059602b413d80af185a308c61b82b30ac2143a203c5bd0b8a14ec00386130c222e6461c8bd7192609ec13c8cb10a1a295c53e912d027e449c0b688aa8767300413b80c30b1216f42e2853b0b9205f415183b30116449c60680ad015e426c36f40af84f202bc1598bc2815b02b4202c2b30c650b2e0038b8505660b2a1d9c5bd0b8a14ec6068bf30c1e18441f784a1093a10ca0bec2770186162405d8189080a0ad41ed817d189909de1d9800704ee2df21edc40703fd0ece1ed8007171609de06d8277010e0ecc0ff43db80fa019c13b808703fe00740fd8201224e08540bb83db0ab614442af462d8b022a32301c0db003a00542c1c38b00e1157e003823f171d156e06f840d0189144613b808703fe00741ed801501b603141a48070847f001c5cc84031706016411f44a18c1e18441f7827917a22e6c5e683c50a262cea219c43314f912762898c8d17520f14538443395120e9c53543db80fa05dc0338637217609dc04381ff003a07ec1009127042a10cc242840707b5121606f840f018910ce0338277010e07fc202840781b60eca202c5bd0b8a14ec0038b8317322e347f8868480cf09dc04381ff000e162405c806707662df2033c2770b12106c05c808703fe001c03383b31715019e03e806718e609dc04381fb040207fc89382152176162456080b907660f6e003823f171d0ece00e8343802a01b211fc00717062e445c08b77047e00e41e280cd05ef41cc04a406785ee2f94876806685ef43b42ad42cd893e320413c8c34815f09e45e68bd7015e1212165c00717062dec5538b98859300fc03840ad8b8a16f4622853b015a2a2a13bc27717b10ad61599153195e127c8ab4277980209dc5fa8bfb2136303213dc39320a601c213bc589083610748c6417f800e2dfa0bec5c50b7a311429d80ad225101de022807682a300fc83e4147a2324194172829e815f02bc5eb413d98b630ec2b08c62827345048348c3a8123184c3088090815f15845e140ad98a2144c6114007800e444a048c08520fe054400d80e9018a035c0b8406782f605fc5e98ffb17d9001e09c800700ce25f2004d14915e9001e00386bb21de001e0488139027a001c004817d12f9002600380af015a0b5c09e80090462051c639827500fa30c414b8bd101ca05d48524147827a002411880ad000e0b5c13a80af00fa01540ea90670d0e1c5432b80b102f22dcc2c44009827a02bc0038c73015a0b5c13a82d305b201546248087212e41d40ff8c31040206340ea82332035001e09e80af012204e403e805504ee09ec88f9069016219443a8866d0d1e1b9c0038147056a455c63d8c0d18ee407c63c849d0ac20ecc1d8800900160f040a281f102a608041028ba701b202a215ac147000e02bc13b807d00aa04f4048827b223e41a405886510ea21b9c327874f0c8a04e415a8c7b181a1af463c80890d02102c2198ba6856b0ad40a3c27b223e30fc13d911f188209dc09e809120d204e4309860d028e45241788af4828f447c03e82750522438a003c0af04ee01f402a813d012209ec88f9069016219443a8868f0cda0b240038c7b0822163429685070a3a31dc8a78c7e800f02bc09c807d0566202c0a48147000e038c0a981ef040208141018c73176e2eb460e8589009a02e405142c9a23e3124208858d0a5a141c28e8c45229e313a15ac13922ad09ee5f9813d027207544be427782ee2fea057c27b015d05f60ea90d6815f02bc13b813d81222fda057c0af015a05f416b813d0b120a2c427413d812204f42c480ad05ae09d403e8055083a106c6168c8f03aa08cc0bc90e901624284622417d815e04e40be911f0b12106c2c1417d815e05f42c4809100fa015420e841b0ab630b463b823f03aa02c4329873f0d0645ec6168055216a14420bec091027b316420d8588815f024409c85c50b7a0ce409e80af0dd6303429d85950d0a3092057c13d015e447c09c809102f902be048813d015e01f402a855f056a02c40bb8be718190ad6329873f0db20bda09ec589015f04e404880af223e04f4375817d82fa09de2ca8c0c82fb4484562413d815e02b420e813d0ab62ff4851413d883a02bc19c80ad0b7a171c13b8417012201f402a813d082e02bc88f8363059102be1b183390842024409c85c50b7a02bc29d82b502fa)))) (q (q (q (ReplayFast.packedGroup 6 0x62c24246e78316400a372c4492085107620e858a8dc7098415b46df872201ca36ec4ef0ba11b6635787528dab41dc0d646d186060d4a34cc0431ffd1a4634c86908d9b0f940534229830e08fa112c2290c3a0892365c3830d2d1afe06c83e3014d1af618483070ba11aee0208ffe81630554058464d8c9a157a35cc4f308d11a9e07391468d3343940d642a18bd60a6a058c0e301610a6614c85c305410476072811c85ef01ec17b469780c6403a058c23b01611a4e0688c848d1f12d4837468780c6411a342c53d20291a0e03d91948cff01340da406b80aa01aa2b3c6050acd15a630285688acb18142b245638c0a158a0a1c07d028506ee02c81ba812b01ec04a41f180fe07c20a2c07d02890d0602d8340875f02041d7433f80b60cfa0e0c059038106f602c81bc837f01640df411d80ae04721d6c08107590ec604083b0812701ec049409780f6025a33ec4271f9509c62eb827084df175c13742738bae09ca22ec5d508b911862ea846088bf175422f445b8baa116a136c5d704d907d603f81f48be3174c2f842b78c120ada252c6070949128e30384a28577182415d42b98c120ae22fac5d30be911662ea845883e701fc0f9467b80be2f2233cc7470e45199e3a386668ab71d5c2ad46758eae1bca338c7570ce919b63a7913289771d3c25d466b8e9e1b92330c6cd0d95197e36686b88cb31b3435346578d9a19ea32ac6cd0cd5194e38e871a8ca31c74388464f8e3a1c1a326c71d0ded190e38e86788c6f1ce439646338e721c92317c7390de918ae39c86e28a1f1d84287460b8ec21c9a301c7610e4100363a8800c8b771d44368458f8ea219fa2c1c75f0c15157e3ae860a8ab71d54305452d8eb6182a288c7590c15143e39d85ba801b18bc00644bb8c5600320d6c059035912e62eb90b28943178c2ff41f9810e07e224ec04d204107de04381f68157020c05540a78106029a0e2c06103890ee604483b8877b02241de41c980c207220e3c061038d072e03081ca8867021c7f041fd810e07f21a9c06306a5049e02f812680eb017403a40a581060292051c083014502a604180a880e30174038414b810a052a0a7c085029d01b61d0806c83ff021c0ff4407800e436a0e6c061039910160038b9887b7001c5ca43bb800e2e4a1d9c00717210eae0038b8e8687001c5c64301800e2e1a179c00717090bb60038b82859b001c5c042cb800e2dea163c00716f10ad60038b7684ef001c5be4243800e2e5a11fc05f20f1086e35181ef8e721a5a0b4c5790c41059e0b4861f02cd06362be822682a336840aa8df0816301fc0bb82b30162050a0a4c01b00520d4a0a3c07d029202c60fa86930ce101be179861905d901b600485c90b7a01b47fd814680db01b400482d7030e062c87f406d801201b482f806f01b602c4043834303fd02c6037800900da417c0a880b10c2618440b680db179228d20a8c00920be0542058c0b121da30342b08bf481632f64004806f00da417c05886130c2205b406d81ef093e06343be41ef817a16240f740b18012090c03780db0b7a1724036829f030e417c04080c507ea2fcc6038bf5173a016411c849f0ac23034639841b059a300c5ff80b1078a0bfc32c83ad015b1afc377406f827201b600482e5221e0b4a004c00902fe086c056805d0c261844036907d016e01ba10dc0e9220641220fdc22d01ae096a0f7c2cb189904e60038b88815b010404286130c224412037c17120fd00265ec8bfb180200240bf806f22860acc056860f01ba01842e28feb00e20e4c27e406f801207bc0bf911f00de0b1c15980ad056a018403686110c1a02dc05c83ba80df31cc03740ad8c22183c020803f0dba011443683f1117222f41d388b480df00240fd81ef02fe05dc88f813918a6162405c841d047e2fd410d8bf7007e02b432886530ea21cfc336868f0db20eac2c281fb04360184283851d00de09dc1a08c8d0b3a3242166cc03019a2e7213bc3ff07ee32320f7c00903de05fa10dc05b17fd07ee20d852c83df184c0be80db223e0184307825720da08b20bec043204500265ec800917f504f602e804300e1019e05886550e5e1c4c25d4009980204f405d8067001217242de81ef03120a8c13b81fb02fa086c5f98bf7177e2fc413c81cf127d09de2e485bd05462fcc5fa8c0d177e09e420241ef83de09da165c561195d04f6600813d03df019c164817c831b2f24436417d810e184c307908903f505ce25c80b1220e1c4a09ec0670012163c0bb807d027a09dc0bf805d02fa020c06a80c5081e106485d82cb056606340b986510ea21a3c0f78193213630e20f7c0d5007e020c308860f03de07d41008561014e0fa47fa859d19610b2e8608c5082fb2fcc033858f02f906361808c8c827b04f48908ad28013300403382cb21e2183c309808703f607fc0cb822f031a009c00e8009083a031406a817e80132fdc0bf80d5018a104420d90bb17e601f40bb858f015a194c39f86830c1a184c17885c90b7a0ecc1518009093e0b3460f81cf03750ece03e81770b1e02b4329873f0d0645ec0e08275024d0b2e6008bf300ce163c0be82c9815e05fa0bec05902ee01f4309860f04562fd4159819317ee05f45ce8205019626bc0f783a921d509ee32a80b084ef019c0bf80af047f184c307822b17ea0acc5fb8bc502fb26b41028b9c82e7) (ReplayFast.packedGroup 6 0x95c12481b91e463c5c40785870ac23ca2104c2090db221aa3b3c55309f91b66365820a864b008c0e2420b8c4a1282104c6cb0f5e0824192820b0ede1fcc09f8087010a3a140f487f684172edc36587af04120c9436c8767041615d43f085d30c12160c32c8c1921ed082e2e98083010e008c042813f04c618247428d8b1c7a082c2c1865f057209e40e28e808ecf1dfc3be87670d96022404385790eee1ef43c04767894e1db43df82630bba174c30485830ab619643a184b904de17c40d480fb0a7a11ac2e584fe8db31ebc10486cb064a1d9c3e481e90ae2098c04180210022021c36c8db302aa043c70a47c9908618242ee85d30f92156c3a184930be51f0621884d88f7b07a41d38f568f63020c0108011010a044c0b7432597fe216a104c7af0f621ef410485d30c120c947f387430ab61efe2b88780864b130c2e9860917fa12bc05e80b30112020c2b5857710760fc419283ee84132fec104420f89620fba104c6cb0f7a17742e986090106021c3bd848b0eda17cc3a1869f0ab612e410782091b651ef63b782bf0fe11ec636587b10f821fca3d8c7af0ba618242ba8bfc8f5f1ec43de87b10d961efc3d784af18591ebe3df87af185b1da43e0c13f010a39d23d7c5d30106021415f8bff02de1f0407d8fe70f5e30ae3a1869f21ed1ef63d782630f7a124c081826f0d4a193c22d84470f7d0c961928440985309bc613c6590e9a17ca612c083010e308e2bd822a984330043ca4c1f84be03fc1374c1d84be09ba5ffc2bf010602145ff4c1b8ae2203a5e0c4a714b11fc630485d317821f4c3f88bbc983303fc3f047f58bba176c3fa4c178d4212e23b3c7670eda17740d584b90cb21d3460046cb8d960ab2609c5dd1807174c6014c0f8e8a30025e9c08717a6303c0aa8de8981f020c0438d98980f02ec04482d70011300e8858c018a9617c25ffc4ab02d9213e2e9848b0abe1444327884e97fb442c7f3483b8ae220ea365c6cb17f70afc38a4bf9874e158a5fbc10304de2f9c5fac48d17e7111c22d47f18106021407d810302de12bc3f846cb804600841348625176e2fcc0108011021a02f4012844914b2178c53e84830c221b2c2fd4bf38042004408680b31ffe2edc3ef8bf30fda1f4c3f8826104de1a943278dd517ee111c3f947df97ea040407f87de97eb1db4081877a97e72fd40108011021a201c5f9877a97eb0084008810d004607140598fff176e2fd43b38de71982375413c81d51bde0b946f54bf58042004408680b31ffe2edc5fa87d704be09bc352864f1baa202c2238bf788b604b46604bf5804200440868bf38046071405980111ffe2edc05d8087010a0b5c5fa8bf31bb52fd60428bf704f22fd44294bf7999604b47124bf5827e37825f9cdd90566374a5f8c45b17db09bc5f3c6590e111c5604180210022021438a816697cb004401181b497bb096c1124bd98a5a2f5e31d859e8db31824043808505762f7436c47378e6e14b25e9c087010a39ca5e8c22b179f02cc12d4bcd89c217425e5c75b0ac92f262b6857310752f16304855a8f9315b42ba87c8856f182415b4ba58cb22e925e0c5710fed2efe22083ee977b098480542818bba098c1628280976f008405d8126976318f422d4baf8166095a5d6c63b0a5921b6436851097532b0422c4ba78c3e0bd25d2c74d0be12e860ce81c6856f15c40f487530d5e0ada0d1c1a3034a17425cfc195038d2e7606f843e8e230c0c3884b9b819632ca5ccc44709452e5e1a3802c850b017c1424b95878a0f0c6bc4b938ba6442c7e947518ea215925c8c5a1171f18ec3a44b8d8c4619b62f182a70bfd0a16031847e84fb09f42d7828481270f14049423d893e0eb20fac04d022505060ba80e5028500162018561047a03341e280930c8a1a3433583af07620014005866d028207d25c5c6530abd03d607a90489713014401641918322081c88b4b878a0615e42bd80aa882702e40e3801500e10c2e209830a970b035c0534b83a05a1b125c0c4b1014205c25bfc2f50dd613625bec6250c41045e25384688223045c009811096f7155c8024b7988d22dde2e584fc96e71754296430b86160d4a5adc57b0c41293e2eb852c87ab293c1ea4ad18a5a18ec2d24acf81b2029a560c64f0abd2a9e197846e8acf15c43a9860b0acd2a8e2f5848695130ca453ec44908d929ae194847094b311242354a57865e140a359c6b3205a43da52ac3150a092946321855e949f182c3784a35865240a24d6c4e5005922d603e80810e8e111c386c70d10db1c0c22d484f8e8a116c2d685f29093109c2b983d28e471394391476191d60b723afc24b04251d76083815c8eb718dc29647598b0616a42f94757a21617ba3aac26105751d463a2872a8e9f442c2f94747888e1292336c081080619b239fc01303691cee30e861f07d11ce602580a48cb7196c322472f895605c2396c03f0149135e2be83f089a3135c30b84d08e4f036c0228ff48e4b0604093472389c600b2390c0cd00760f3404a452981be095a291c5230a52174238ec2210c410c36187830d0ba11c6e20683528e2b044c257816c8d9b1124234422384461b32389c0df04b51c461c183528e0f017c0c380c48df319fc37bc02702191bd617486208de7062409346c18d820b6a1c4c38900e1163e2568620835f19042c781ae8ddf0acc0bb81428dd7)) (q (ReplayFast.packedGroup 6 0x3b0a1f0c2e91ff2095a1efc0b506aa030421e8c1b18c608c41ef84cb099a001c27c83e10c421a1434d8c1918720b043c6879784961e5a61ccc630036003c0864c19848a075461d4685800e188400d800f18c2018c02f8bf1025a396a1efc4cd06aa018c7dc837106ee3e947da83df09a51336342836306ce3b742668ed48d0b1a14031812d1d951a16031805f1cd239ac1bb84cd1ccd08c660d8c6306aa018c02e82310d0a30646af8c391aba35841b58d5509f23424325862717e234c40e787a498333064629c05d19f5306602e835f19f1192e26c801f803e003c23384a9066d08c660c8355018202d421e82310c9506f6119818f041a06f219ec0b5001e314a0dec2f7012a0cf432490e50379192e02e864b19f51f3e160810c8d37006c0078c608c97018c02e8cf700ba0d6467a42d98892045a118cc1b18c60a145cd83e11fe608c400d800f003a19fc1608c7c8463318c60d828507820f8c1f082d9046202d434d825b00c60174325469b85b209146318c1b050a0f041f183e104622e6c7f987cf049f30bc15842319736093c34d82309737018c02f90448d37132c00e87af0cfd093e031805d049e3fcc174864b9a6e34c41b28d3485b30f841f183c118360a1402e84f918f608c41278ff305d233ba127c05d18ea0c02118c2d9048a08c415e822e846331fc02e8b9b003a07f4640823119d6018402e8039012a192c34d824f1907073c676423180c2017411982311a21320602e8cb298ff017400e820103fa31fc65a8203197131f6197811498f7318c1f08c1b050a0f6463d8ff30e2613e41f18c7c98ff08141068d0298fb0cbc3e7c05d0036003c00e8115058207f43e78c7d197634141038d2698fb092c4114c7b817e0b4c00443df803e003c1ef8467066d31e61f0843c98ef45b41794c758182018402e801f077e01b603683aa984f309c87b4c71895a1b32634c5af04dd319e3a1869f183930e603180611e8230e479f4c6398c601740318ccd00be37740968e2e98c7318c1b38df298c701746604c61857e04321adc35b1aad317e333813298b7138427f4c598b9616fc2414c0d981a348a62bc55909c2140a29cc69f04e514d629c85bf0a6931561ae8f8098a7059405144f589ea188238ec3e70e392a9e22484ad154d31462be80a107e5313e3a1869f04d930ae61585f498973304624ccb302aa338a622cd3f18870d8c1b78f7c83c7179415281e29883040c2304c3f8d3e1b0c61ec24d05bd30ee031806100ba346c77481db1e4130e6031806100ba0d7c1bb8d1a986f093440d4c35839e074469a4829908220a2619c1d5025e37fa618ccdb0256331a617c5e3108130b60308e9a9843018402f805d184233640978dd69843018402e812d02563312420c06300be20ae2248482905320a4248848d105520a642084971051306e14280c1017e130260cc05d19e1305e6f681291c8130360e78d3697030b045c04bfd8d3e09ba5fdcced03ae33ba5f8c0b504b52f8e0ec81e11d292f1e70d8cc703b2380a42fcbe721ed216e0ea81d11dfd1fbe3cc87ef037220ba421c57b0a0920ee2708536867f0be41ac833e901f044c086880d895e11a23f0c03f0fc1200600b801f004a00ac7e8846c8dd31b4c37447f7a01a0d4a20dc41b06a51fd62b0880e8fe73ab40ea8e9c8fe302e42c547ed860a0ee208ec17502391f8e22783130ba1070611c81c08fc3035403847d3866a013428147c9858205b439780e920911c3e31b870e8f7f1efc3b581030ef11efe08080ff0fb91c2e03081c7004603120adc70b02b51ef62ed85ee8f6711242f585d08f5f189c80b479f808201ca3cac5ad0b5e2fc226ac4ab09a91e4e2c28c0c8f0305b40b58047014d1d9e27087668eef15dc047852d0c5e0f5a33ec5eb08f91936326867c8edf160426e85628d170b042be80a104551a2618f832d005917fe2eb8c16836f1b2c0db86250bfe178c0dbc689036e051c15e86cb017a020c043857b0b0e08ac11682450352008c0e2868b10be1fe43d1886503721604797468b8fea17c43a187490d3e1a2c25c87d30fc63f243c946898d9614f4344876f03c61ddc3bec85f0a861e8a3b7c6890ede1dde2a5853f0f391dbe344876f0bc61e8a3b7c53d0a86217c3b6c62520091a2634485e110d61d8e2a587a88db313841a685368d1306dc3048147057a020c04386890ba6152c2bd879f045a1e4c2b681a9182d1a26365853d03c606dc3048147057a020c04387f904c615ec432822d0fce15b40d482098bae08220dbc6cb036e14f43ca85430a96203440983a98bc2078e31285fc836f1b640d487ed028e0af410086cb180e2edc0598089010600840088087004607143ca8fff1d6a09a43eb825f0af6203c115824503c606dc0dc880d09c20ea466e8e6300d2154c40043a98fae1d8c04180210022046c2f385d10892201c089880b020635dc1d383a91992032401882f683c7394c0f18d1502521a2434f82708db3051c15e8083010e15ec11642098a2240b4136414784121b6440986cb0fda17745db876d058630842ee85d30f66306c04380850e861d04354855b0c0e16d43028c3d178e2f8c13f8239032605d407281468edb082436587ed0f662edc05980230f2a09240e2825704f3396478e82791ec91b6610487ed0d96189419285e30bfa154440687b3017a02cc04480870f2a) (ReplayFast.packedGroup 6 0x2efa807c5b91851402e2ee85db1515402621384291431400e26e85810ac93ff6213859e97d3174c5f44a2b8aee28aa7fcc5d720152d7e303860516bd1d663a687589b6736cc1f84ff58ea640c47eb47ed865e1fb27d3c56d1f4d3fc62a485f49fdb16b42524beb97d6128a7d6c56d1f593fae7f5856f0ae2272a7f5c9e10aee2cf24e4c56d13913f9e2ba89a69fc706ac1364fe189ca13843fb4fdd895e1b32676c57919d93f2e3038b609f9306ac7404e538bba394a763c6071d8d3ee62ad86c305bd3ed673a89009f5b15d44f04fa78aea278a7d2c5790a053e0e19784689efb0c141de49c98ae615d44e44ca5889232927b2c5dd151931f663e85a90b6a30a2638c32f18e114e629c85f49eaf03ec52c4f298bd213a42e84f2380d204ca78bc2b11d6d0cc619883f298fb174c63e4ee98ba61d3a3abc5d30ead3b7607d8c1c98fb394c28885af18f92cee2ed8b3a991332240fe4ed58ae2156a31cc6390be1026e258809a991313946444e9d8cb23a72763c44717513b0e8168e9d8b5e09b25f6c10319c111865f68460935b180c3a043338a0a13fc19989ac98bf317c3624bcd8bd62f325d4c5d51751313e6278fd29d371c2432a81329d0b179c1a6847c9d03097c136411b8236160a4cac5710ade265273ac48b1ce7041c6704e6b80920292734c48b19c31e546704e678b72117a72dc0d90149396635286590c9e160c2d9845e9ca7175c3a74e4f872a01141ce4e3d8ce21b0a627c25f189d38562708deb8bce1742188c31101ee40341df4ddd895a0f64205846908960efa6ecc40b0881374e29c85f29b670efc20583f296fb0af45be4da18852132241ac01f106920c600f88309037007c40d4d9998ae14126c5c02703fd33de0618cf69b0b04d43aa4d798052005c0894c0f981e1caa6bbc10304dd34de31186209a63113c0164d23a23a17ca189c313077d32be30284dd0bb61cf46574bbd8c12175c5de41a5834a065c27f4cf783fe00ac1df47bd8a7e1ef267ac5cb0b7e11f2676c3270ecd060618a84fc81df0604077814a99c317cc66ec74317df1a7c3808bee99b716e422d4cc98206116a657c7430be132b62ad85110e8640b463485f0994315442708ca0994f2b0422f4ca58bc611f2650c5e10a6114e629c8742993b11442e84c998b96048c07c4c978246114407c4c95983a324e5c182de91d70b7c47585f0992300740ff4c8f84a208ba0d0c755034212e2646c5811699322e264859b05bd32260cb8502990b0c9c2814c6798ce3f4a3b0c7611fa532061998c7f8366140a63ed02d04dd16de2e985d5146d0aee2db82ba98f709345684c51816e07fc013814a97df116c5f5c5b904dd2fa688585f497c7181452447c989561f223f9cbe30fe51f3e21087ce850b00e4142400d80b20032175c36905d51a3e08c868e8a370fdc28d4bdf896231423b7c56d0edd1c96077872484470364111468381921a0a5edc007201114ee03e808117d6407c5f4807f17be447c5ed908517de17142de853a8307053c014907f01860efc0c1800898f3188c2504c75802a07f22b3c07d00fe1d5229dc5130a762182109c7e90426219a1e9c7450be1084e2b58c75042615ec3e842138c0a175c040807f0ace020403d807f1fba084c2ca852d0c5e0f4a63ac579107d318e7ee821298c306540e44c538b4a2e3c2fa4c3b882e163261cc18b098107060c981c098333e447ce85611eb1273e2ba89ce9717129c23547cf86c61332396cb1f0b022c8237ec5e909c214c21fec0d50e590bde06683fd05ed1b5e274802c8a370bec1e183ac8837146c20d442b81de41aa1f0c5e70a610cfe2df85c50b960c660cf81c685f3012c051403b86d60f3401d80cd07f20be419f86d7217a16ec37e8319091a10aa00fc05f003e0f843e783671c891f3e02f805d19a91e5e22384588f1b1c5c2644169896205a237ac0fb17811a6e11882b08d0b2e2c264401f8d0a04a400f4685803e04ac629464b85be132432986c88c7b23ac2fa43e1803e0f84094806300be04bc73444f584960b7a266c4cd06de0dcc7db44cd9f420de47d343e187c2007a006c07f032600321f0c06300ba357c02e806300be04ac67043df895e29621adc4fd067b172c23742eb86c20d6a142c20d012908c617586f4837b18f42fa411b8cb209ca00fc01f096a0a12067c5f1207a09ba029c3771f0d007e1aa8c63183608c426683df06c60d741b3801f00a613641aa836306ba0d9c00f84cd000e02d400d800f02361a1431080cf18c2096208dc0c1016a3e0c38983e10879007e00f8fad09963ea2029c2311836133426c823107be0d9c1ae8ec704620f7c1b383691dbe318c60d823107be0d9c27a806100be014c72e8e5509f2075472780cf067a3614106878c819f006c00787ce80a708c41ef83671d5608c41ef8367185a08c41ef811b019e0f8c1008052819f08c40ea8c63019e1a6c3cb411b86aa3062067c1d50f19014e1b383c11b4608cc0ea80cf06ce014c01880950c92439427c8e93031e06f408d81ba89eb133427a836706ba001c1aa86210d0a3b1a27ac36706d20d741b180071f8213d47d443df98c6306c11884cd00c6017c1ef864b06ee04b4733464b80c60d547d9836f0c963e8a1efc06307be3b2a60cc0c1016a10f21efc23106f6018c1ef8ecc8d0b030405a8c7887bf08c41b8806307be))) (q (q (ReplayFast.packedGroup 6 0x3952149c57b0f5d067e0e581c70526067a8c7c02703f9463615f816ca313013c0865187a1c604328c2c18304ed454617f83ff0681448e05b80c30879445e25384d88573098c15c5103a09e136287ec043036a15ec27e50338c461362811c4e121f906760ce81c4a00f0104089438981be0e224b2c44909011bb68c5858a85070c1482f405780ae01641414695a05e40fa346c623200919ae2e785c30901191622884828763401c81143ad8c4617ea0f9d033094502b603290cb2205025e289850b1f1500162b6857312c9000e17f83ff00b602040ba9151224602b48538647075a445c09f80968003158411b8403078a0014102800300020ebc0f886950dd900161e282050ac208dc0698403000a0254322868d0cd607cc09f83b0a307067c0e44791810e020c11287908c9b15cc3265181a05e05628bfc0d305bd45f60838c1c9dbb3b74236517b893240d27d5c35d1f5545e6257902a971f2e3c2f851778b9a16fc14f4bb1976217ba13fc263058a09fa86ec4e100c6018486e51758af60cf4281517386521d9a8b8c1a303fd436e05090da990315f46404a578af2295a142c0cb050945262bd9148a1f3407c0044c338ba643e21f6c1d118650fae1f6861b07d545be02190389927324c87b516d808201c28b5c10721ed0cde0278336a2d340bc87b503581fe30a222dc4470202116c81a903ea2cf15b42b98b3ca2cb07fc1164c8f8132323a8b1c04500e54586042808302d9457e041808907e1456e0918c58a2b3048c8abc4831e6612028aac123053d32764e88c9ca2a70acc24f880a81ab0354053514f89c60c8c27e514d8a0a13fc2718336905b126424d882c853b17342df829c8a5714ac2e8472f857e1cba8a5c18b05a514de2f48536889b1134824514989ca06c427f41a5834a07fa8a2c17102da03a40fa4a8f951e2c02179c2f30981425e2f59096a2873c4c6b481d11e913f7e0f48fde842307a4108513f923a12544924c17982e33c20a6c301029a0ad27a9c32f07e53bee10182da88970c8c225846e9b7f18640b847b78f2201a43db4db7811244fa6d6cdad1ea636fc1038f089b5b36b4101820d1b6d36b66d682051df531de180800918ee0b328a0c0b304a5445616289f4a14744540b642f3816e428a0a6d075029a081417950a98b9a0664854473f804e1cfa870cb9b02da05c4042912f01d243840278009227f0c14016513d8772105423f5127a24e2a942478ab4a24f122c8935139877a138c1828502a26f37cc89ace45226704a467d4a47948e267263bd07518ed44c63438482a25f00ac013904920f6030c896c3bf001116de2eb85b6a2530c2c82f847c9e6710641a94e259e662792547cad5058a2a3a4adc95b1306108c4b34d519aa2389268ac5e913a21742683c1ab0341216e68a8d0710b63b9a893c495154144860d584b8a23b062c23f511b816e0b4a7b7c2890905291e50281e9148d3cce5b881e915a932762f58c9c937b26fc24589bc93a30994799429980c20a6235fc04b0d7d270e4e189dd09122742696c0c306a532be2e98cae9a2b34546964f3384ce00b26a9cf6f1aa607547995119803e1e62889cf611f3e0acc7455111856204e2883c423099134560ed81cf1a2944166a491039ed6075479650ff8d1243c62f5845104ce1742877c4af1fa200b4084846a9ccb1174732420f8142083a56bcad715be2bb42448af695af2b5c247848b15b539965918b5109122daa6a8ce6502523542696cf1d10b634b2875c04f022543a60928aa2a1cf12ac69b50e381d603b42e850dd8aa2178429b50cba1963c740ec8d2ca1b712c426b50d78ba203c424150c98846432214cc05f017e0b4c14c50d5813205b2869c0c501321f22868c57315a1405680a85f0a197075c0f08d14a1930c5c2448fa8a183124458a50bf89061bcc23e4e4f873a393c7ff47b5803e1ed2844c34d073517f615385fc8e1b1c3425146fba1121d4a204c4090df541062f08623208110b621a842d01893f5e257846a8e1f1c3c7eb50bb81f641127fac6051fe91b5e2f385d109cf139c36b4395869a0e5285ccec30a2142de844869c9aef097c6bb45558aaa401266dc48d020614447fc870319b541a612f860520d1275e303860513ad2e0e16e8b8304dd42d634f8664a16713742ef85810a2b06e428a50b18902120c20c84c087a310941e850af808e044a856c25f17ed42a627e80510369428e061843a981f176c607876ea143155c3b6509d8492168284dc31518ad425e22785d0a12b152c1248c52a11340c425150838c0e1814596507d809605ba83cc1ab12f941de34484fc8e630cb428046038a2a180c39850738bc641be2a885faa0db097c834c1031ff1419e2c28f74a0c30924494505f882a0ee2829c6050ab50f8627083e097eb040c5fa5047869a0e72822c25f1ff11b3e2498bec897712ec367504389c214021f0c34d07c128ae22c862f0e09266e3028e52932b2654515899aa07b111c7eb4fcb802a00ac19b4b558c0e18145aa47598c0a3f2a3a7c7590cb209b42da85af0e9d40a6814856f0ae2271a814cb330aee276a3a8c7510be12d1630386051689408e80f847ca043152c29f897e88bb117480dc4991695273e2b689ce88bb122c2478b1c837b06f422e501784be177413f4ad795ae2ba280ac5db14892b5e24a8ad6977f020c04480b3017a) (ReplayFast.packedGroup 6 0x36e2682c627057e0bba681cb9506de357a680c57d087933a603081ae99cf097c81a4cd18ada400a666c57b0a0528d62df85c1146932fe0ed837e997b185c30a83e907e232ee06c80a2841f15f41074cb98b9a16fc14d43dd87ba3df265bc2bf05e132d665a8f55040e3c2a65ac20d040a3bf25c4c6171b7d06be0ca8b88831f10f460684410afa1eba035c1d1031e00cc0d7806a994316044c64045808a3ffa624c39317f51b7e02286de981b10f425484408a5f149c29785d08a5714942954bfb81ba01d25e7c1872239104e1c5852108260d4a5e3c07f0476430a5c4c6bd171101ae068806a828304748438140977f154c2bd8c56972b2e546ac83631f512e561ab835d1ac926ce4dc89ab058a26ca5bbceb919e204b47204a6b825a04bc6ea4997932e081c1018d82932f35fc1028e4c912f122c508848b020e2322445c125110b17ac240486b90d6222c081888490d703fc080899690ab2e547144839907238c41e48d7c90730f341e18d7a9067005c1a9482191d2040c44b481fa19644123f9c7f317f633f23fcc1030fbf040444e41d383a6076468743af978e0ebc66881d51c1d0ebe1d781d71989000e60687f900061f7c60687f900063412405ca79157a0b1457747f9981a07740ef81d31a251f7e0eb8d008f8b0d8c1ab8d5a8f6f036c03b47a981b601d23cec1071cce3fe23bec56f1fe91db62248dea8ed30e0427e42b784c60b1415b4765887e0e7a3b1c56d0c6b041c7fc40018ec600021a0c579068105460448083010a054473b453581060214257918c8a130ca43b3861b0d99133607f8c7c87530ca45bb8116868312b4197915e8567129c53540cb8c0e1824405402584c22fda000c86b000200940108011004614f415987f7200a185c065810f8892412a065c0bb0a7a004401080bd200a1894065832505a6130408787df07520d02159c2b30a7a4014192c6170c324582159c5e1019602ec29e82b3089217ec858861723250ace19280b304b60aca1d4c089010a37bc6fa8ddf22a637c2159c0110042043c3ef83410566008c29e83a9036a309430c9004875f07640f08e028753004405980710106021c1128cc10f6e07b46934341810e37a2192c53d0ed90ace1a6800083db081c1028dfe819714f434680ca83c715f47f240cb8efa00041a688330a9a1e8a056c08f07ad006629e83690999000600080b310d6032c0f1801904b6309200cc7a90032032c059825303be078402a8089010601e40088087004602140da80ad1dfe3c1473f8f031b4e3bcc0e3829105160ffc17f83690192141c7268f01068205d411d863483c718640f141eb9b2a39bc0aa8de483c714f4802414581760b4a00cc0cb054e0062056c0b30022008c12981b50005006600c80bb017a02cc19280cb0a7a02cc12d80ad0f51032e29e81e30d960ea40db400383b207840ef8ee4800307ac0f680030a7a1df42f283ad0a7a34740f180bd0b0e008c0e3808300420044043800105660ebc25884ad036a045406581450f890ace2bc85088003008c0e380bd016610fc000879d103e215441c824d084e34ca000c00105663492284cbbf064e457a000c0870a6a022479e8083010a142c28480011d0514d629a850b0a123c6229acf5d0a1a3c6a159c50d1ac507b60f581ed000509ee0aa8d9683db02cc29e825b03c61df20f5c0030a7a1bf405e8588800714f429a8002828b020c0438085028a07b42868d2b1a1207ac66641ed8106021c0428d111a0233140f5c20718921da2001c1b7179e000a0a2ccbf0a1a32da001c00301760b5a065c083010e023665c808d196a080c65d408d840a081c68240038112020c03c8087010a353468e8ca10eca1fe44328821176e204c15982c519ce34a465e8d4f1a5e337c0f581e903da032c1ff82ff02ea0394001827b21020e9c84f808d0289328668e8ca110c602f42c680230392340c8d44ca1817a162465042b3810e021469582b319d1340e2868d029a9b020c04381470af60af411545358166006405d80bd064a162429a4d278106021c6b98d71040635d268ec0b300223ffa681c0bd0b16008c0e480891a3a021c6818d250a122172681cd110ac2349265cccb91a06083469342b3856635328d4cd630a16346a199c5790665469e185871b07dd4696015802904d1468e2bc84fc867b12b4197833d14ad3246302856f0ab50ed61168c91076931fe2bd833518fd4686116919f81ae02928cec4e50362295a6eec32f17be377486d4fb18c0a15b47744f838bba2e947404f4387c61ce25a4c49916913cfe4768103113514562ef85148ea313742c0853f0ea13c9e7d88a589e4315ec8284eef8c0e14426d8c57b09fd34362568f82993b32740164c0d9b6230346864db19b6207540e88f0a9b633bbc0ed8f2680033cfc7a18f21000236c28cdc6130c1e089c63b519982ea33528cbc61b0c3a05b2374c4ab02950ebe30d861f0455035617d83af0dd20c6a01fc03f01a9465689683050011464e2248a5908d2013c80e51919782129c7d8c04f08d130062ee8c009e5b15e42824f1d895e11ba5bac195052e071201ac03505f60f245ba8f11819201aa13fc5df037209fa773cee71e223dac0e78f2c9dcf3b9c0ee81d31e393b9e77f81d71dcd3d162ea855a9e7b3ec479e85091e893ec6286850b1f612e3e5c785a4864b0c940624e5583aa)) (q (ReplayFast.packedGroup 6 0x292c44e8a3f0ba6126c5128a510dca15cc51744a38bd620ac5e080fb098643dc2eb84490c1217ac25189030936237437288e30ae61a82251c69f0d8619643a686a50c8640fc16e8b6307de0b0c2f8852f0a7e2d720a8c2c10c3e184c0a88e571782128c34bc0210219054616086190c3e04dc26984b5027608740a88a391256227451f87f9049a40fc71e82de82a318640a884910d2e2dec46e469797ae0934573897c82a32d1c55888ee82771864309861f058204dc09d815109462af42488b7b1555128e34685eb0892395c5e082d91082464c2408e7f1a220e0c25e89d10d2d05461608011004202f43b987d7021a03fc0a88bd30fea16246fc413b903204ea184c5cd193104ee74185eb05820af430982990276112472b8bc11a22043441389d101ce456c7468318827704dc1608309027604446f64309916e124c45f421d8c260af440a8e450612255c30c861f05822fac5e080fb043a2a74580826f0d3a40c44678af5027e134c25a84a30b5a033a4abc25d04be09843d98a4c904f43c4086421d800214f418486130c3e0af4160881517d60b645e08e570c3a043c8a484ff0646206c016821d093a347487882b10eda072440f89568613138440a82d90612187c15e8bc11cae209c2df88410892043c39180e7090239ee7998c589c8b0af450b4beb85b22f0472b84490bc63cf43464815902a3562573c13f020e3bd2569d14920ed1da61c38768902b04dc16082bd0c3212d440a8ae7092612445798b7b15b1205640a8a93141a2314558c13f01fe2faa40ac8cf088e1fe454e8a17027e42dc87b41f3827e111c0f982b88a4704fc5f5442d9ae6281a200c9f51162041c53c417380fa127c20081728807100c852413b81fe04044fe41378c3e1864269842d0c3e186426c82c1097e41fc7a68f43057a39ec03e813f027604dc57a80ff1be643dc08886a50892045c72b91930cd23fa4725810d1c8a04cc7698da301d603242918bd7102a429413a82c5156110b630f861909b20b0425f8f4d1e862b1407f8df30222112408b8fe91da610b41d38ad295630b4475f4815846a0b4c75f442d903220542168ab08a47184c1ff84031d963b842918fee97d7056433b8673205a40c45f54f4d9e860b046ac84bf20fe28fc503813f1cf53d0e1608f4311393cf673f91931e793d0e160861f0c26186447a88c104c2134c25e8f3f11de112408b8e57178203ec086826f01ce03ac32c874d1e8617444158519200a240c7e98c291162176c5e688fe8a3314643884f438bb2178c2f989029e7f1fe442f4f3d890234441c1810d083203ac34b46958d2a43da42fc85f17e53ca68c090f69e373cfc08080ff146d196e88a8a06812b196c04a4e8d8c263a3276dc2c505712b8e571831715b53abe7578ea90b263b6a757c59d0b223aba78cc5cd06313c462ea85d712413c2e30c8b7a9e0b15b45934f018b9a099c83b4efd84ce1a2259bcb3711c639d4595452f8c2614bc15145fd8aa217f277ad1691b5d3bce4608abd1cea2b52778c56d22012b262b68ac89dcb15b44804e958a060e0c27f4e8f8ada2922746c52f053d3a0e15e82b09cff178c8c984829cdf0b043098c7f230d399e24a89e68f8b0d843e242118ae20842647c2bf191d36fe3138dbe9cb7130c1f7414da11a05320a2c625028939660188f109caf11248c84e4b81b23d0a720c05d22dd38c615e91648e9f175c3a74e298baa3962707c61321c137d62ba90949be304ac89947c189521f026abc4e31fc1340e1328f2885cf013481c42e385c60b9c3104b959a062e541b3835f06b2355a681cd031be20dc41b58d5c9be33e841bb8d549a07340c7d14c45988a3e1a26fc32707d112ee26f84ba9bd7071c5cf84e509fd37a62b98ffc9bbf138487685309a0b070c0d34b7f8c4e12ac15f8b7f1a091bee09f86fa97232e442f84dd5895613626e0c4e114ad2ec60808bb09b7f12ac2694db98aea1442681cd031f6536be08381589b4f2d8c09f89029b032dbc2c08b709ac7179c24149979ac6265c6c0430da34a0c326cbc48301ce42fa6cac543216509c6130827086330c6414f470f874e1c3c2b14d8381fe4112436c5d510d935fe2ee8d7d8ba6443239ec60904c61cf233cc6790a29336e2eb8cda9af703fc08188c49aeb12e41398d7381fe040c45b42ab8c4e188c1554d71864e3cb25cbc8850cfa048c5cb4d638116265c725820d1cad357e10682051de92086410810101fe28ca6adc3bf07d5353e1db8d4f072d356630f861909a5353e20583b8847b100411e4d4d82da011c0b54d33809a01240b74cd183d23342698c0ed1a6134ae27e84e31b652946528903e9a53011c72d4d27808e0292641cd27190633bc0e88e949907076c6414d279d1e33ac0ea8e8c9a3b010c0394c938e4614020e9c1d31e9a3c540e88d6c83a7074c69281df1de11cc627085530e612f5e07f8c9287df0fbc5eb8b5898d3113c1a7848297af28fc2ed8b5d09c217646348531069a2f5a634c5db16ba154c5ebcb15093631a21f7cb59147e15fc4be854b18d2124c5a38449022e31c419483ef165e2c5435184250ae62f5a634c97d0a9617d43a1869f07de2d1c0818c6887df2f0407d90f715890c161f983ef060a0efa689c5a917d134460148017021922560808103112934264ee842713952d262498b48996b32d46e08daf0406) (ReplayFast.packedGroup 6 0x15c0c086130c3e04ec1e588bf115e098416290ad17063d5c47643cb8c320af42f385fc830319b447d415d8206217a09dc8b31122233446482610cda22445fb88c5089229643668e7f200a013c41383510a3102562ee80ce80af04ec28a809504c2182402b813721ee1a7481886af030205741e580cf0b5a0fbc09f8ff90eaa12942ae8b688797152409d415da1ee19643a6815c830304dc16088fd0a2a015c04a90f70cb21d3409d815d892a3fc209dc515012a015c160861f0276057408788dc82bb43dc3528643207e2c5430f810e8277145402b809521ee1a94321813b02ba40fc1e5415d80ae145409d815d058239a404a818121ee19643a6877b0ef2234c45282db11d210b443c43cb9cd22d1a140c4270b49057615e82c10276145404a80570c3e057408788c309762b620aece6915dd04ee28a8095026e0b0415e861f02762b6c57888c9021e2b9c574413b826e215c28a809500ae43dc32c874d0276057409f8b11108e060453d82db16a610b44bb415d8a2a015c04a90f70cb21d3409b88570582235c3bf818111520b6c47b842d10f504ee09b82c102ba04ec47e415d8a2a015c04a90f70d3a1abc1308edb026e215c588884707de29ec06782db204104ee28a8057012a43dc34e82610d4a190c8188609026e187c7fc815d01162c74087813b07961d1c5a5413b8a2a015c04a90f70d3a098481881370582187c0878b370c3e18741938d2b09ae14f41d08fed019d025609d8515026e025455f860700ae187c0878aa50a922b240acc5d3195904ee28a8137012a2afc30382c11176015c30e8ab519c2449c09d8553158e25142ed8ac9180504ee56485d30a2240b438182730f3a06a452a40958a2a015c04a81590502122c5598607079e294c2ee825f192a04ec7fc43cf82b2025402b85150502122c1e78ab70bb6250c2a2824d11d50f3e04a80570a2a04dc0ac82810916200c40382db224d056604a851500ae0af47348a9281a30c0c79940958a2a015c15e8599093202546338a4c812b0b0402b8515057a166424c8c7d1166080413a863d1532176c6e985f30e861d2c33886690ca600ce099813102b2057c26480d1006604741e780948c7b17ac15e80570bda166c1588dec8b37138473745998a2a015c24c828185020b7c69186c30b2f16bc5fe428198fa166463e85f50e96194c14042258346089228aca07026e290c0a88057147e12ee24c86090ba640fc52886770cae1d1438f85f50b2e13220a8c2c11139015e25d805702a228e225dc05705821f7a184c8951461054630f8f5680af015c07d82c1057a187c309815109761124237810f08960cd428a881b061203fc44f451581fe1dd2184c44913a21ecc5e68723061241fc061818506a643a225dc2bd02a20b046bd415181fe0542216c5db0a8a17c217ec55318b50b6e2a982da84c73c3c7b481cf1e55054607d81370582187c0a88a5911fa122c4774151826e0b0447e82c104c6015c3c3878b116205442fa85f30a7a176c47f82db8c2618748a4876709c243fa0a8c1510c12174c3a1874b0e9a156c329866119150ae62708ccc84c703ec2f681370c3e098c52c8e648503166c26442638bda0af410ec2b11d7107ce2b68be882a303ec30f8a5903e627fc3038137140205442e9821d0a221a143a2842708521ef44fd89f919da280a10ec2c11de107ce160815103e6041c45c860710e6152c5f4856d117907ce16082bd01fa05444a1854b0c7a30f20a8c2c101f6187c52c813702a235cc4fe4151891622ec0838a0080af054422982c100ae10b20a8c61f0582015c07d815114b222da0a8c61f00ae03ec07f8a5913f9041626e851481fb22cc07f89f680af17742e9813705820af4304826302a207cc44b828106aa3ba42f98fb10ae61d0c3a087010d52087402b80fd020e041450787d91416111c3cb8ced0e7a0bf425d8a1285030af4160813702a207cc44b85dd0be63ec43a58653043a041c5088da11411087616082bd119507ce0a8860901f6187c15e85d314b207cc3a18c01129d07ce2ad856d15d50546162876102560a0209bc2c1043a1f5c3fa8137057203ec5e082db02a21fe4477415181f62f040f982c504c6054408386ab0d861d0c619897483e70b1430f8619113a28fc51c81f3096a134a16dc0fb17823c6a15cc7f5043a04dc16282630fae0b0416d8a4b04de1a743578da705710b6e3fa821d026e1d6416085d30302196c162889d147e04fc15c865f0d62160c36182da8cb7177416285f10e861ac415c889d027e28fa0c0c2c504c62e0a09bc7f50c3e1f5c40a8ad50bba04dc503825f019e043c2a48aaa826f08743fa82c10fae0af409b881515aa18742db818102222062287c4bd09a506062ee87590cb6202c562825f088e3074067869d0d4a14f4287864f09b6060422f48198fae205415e813705a20aa470f4815858203ec5e0842c8feb04dc16087f514b90b6e2cc82da8feb2a0445889f50d2a03ec5e0840082a3098c34f86b104de0ae407d813f178205423ebc137057a2e323b9c56d1e89148e25f888a8947332c0968dda82a32d1c0838a3e8277166406741378276087409b82c10c3e18640a884a30ee6134c25a852311de124c48145238a46124c5b18ae71495148e51c8523168d1dce160852f8ff223bc07f8a388947395c5e0810d04ce039c07d86090946))))) (q (q (q (q (ReplayFast.packedGroup 6 0x208c05a805f00ba094c3da824719de38fc0968eaa8b37018c030859b025a3c240e88f248b37018402f8e4d03a239422c9c08d1b5a04b44cb424f84f2006c12781f48abf018402e8063016a096c3f940c18a7e157a031c593003e018c3cc85570f41018e2c987a12232018c02e839b064e0e7405a80c10d1a10fa2ccc2c51df63f322c9c2790bda0ac22afc5db0abd16462c08a488abf15b42c08b90812b097c04a455d858202842be822e85ab0b042bd90e68533129c0874279853202d412d8823017e018402f82d50ff61e9412682788aab15b42c0859e8a8b076c690452b8aae1a32293c04f20f9147628e8d671f563eda292c5db0bba24e228ec7cf0f8a358228cc429084e2a7a28acc5d15a10d6e2bc832f095a0d6a25dc1a91ae109be714826f0b6a16e465340f781ee05aa244c557065217ec30a861716f1121e871846505cd116e272819509fd0fe62c8859d1ee909c68248166818f031c68e425d80f602046c742378bd6120c62c85c70b9e03ca0d7cfd108dd03ce84b8c9c818f2e7c063819501e6147429290fc81e706bc12e80f2835f416c1388b9e81e72e7c06381950a4e43f2063cb9f09c20e440218b9f070a031c02e81950002416c77e85e901e643c40d740f38b8a433c29840e19226092c4aa4093806e055404940c7818e010c0598ffe818f0c7c070905b032a071c2928237018e010c02e868907f22dd407980091a290fe634481c70a4a2f5487840e1832a038211bc19521e603860e2819501c2071a063c0c71bee04ac76f40e1870a1bf2063c3851d9a413c76c83f91812010c0ca805d02fa416c7ff80af1d5a09d405980c71b4a2e7c03d868901c2099c07380e901da391c73e852b02ea3b8c11b90a487cf0f9c39c442d8bb61d420f8c193047207c2209d19919c50c260968ee085b7175c083811a84e3154c37e425d8826148401581c683db02dc061844083cb39ec8004151891e122c4df413b83da35ba09bcfc30b263dc207ec937127a122c49940d5a212079202bc185082a412401483be807b15cc3a940339a1a172c52b402580ae0b040128903026e015c012815100662b2c07f80d48067015c01280fd02a200cc01e813b187e25ea01ec03d027e015c0128ad4807b0544019810708a6015c16080250bae36bc33b86730cae40b438190310d5e04ec30385831de609c401e8754827745ac561403380ae0b04012815102760af430f861300660c244a582b101fe37b412e826f0d4a19a416d810f15510976224825d04be296c2f583190246043402786cc8613009407e805702a20c244bd824d17ad0c260ae81508067015c5a8802582a204ec16082bd0c3e1864100842d0612116c012860701fe05740888ded054e09d42438cdb17ea123438487010caa195c32c8717006635d2243cb7b1542125c6f9402586120b0430c861f027610b407e81510222121c1aa854502a20b0430c861f027610b4184845b004a0444243848900d22fd40818e9a804b21cc0128878890f121c24681031be5121e5bd88d288b70b0430c861f027610b40a8848708b63c2c46a445b91ca0444081845a890f0c2430c861f058204ec2168151090e2acc7858b0b097625aa243c2c10276054408386190c3e10b40888f0b08b62c52184c1370582186430f813b085a03f40a88309157e25dc4788b43187e45aa184c6190c3e10b418488bb156a041c0888b7b154a116e2488df2861318640ae88e70206217c2488b7b11ad057609f80ff1e5103f60a8813b00ae04dc16082bd0c3e186430e80fd152e2bc44648af7027e10b45748b7b22d6041c223869d0d4a40c4321864f0e8e1d7422f83a101160c541f88ae281fb03f415e86190582015c5798a95118e05445bd8ad90976254207ec61f057a015c09d80fd02ba2bb457d860702a2175c0878adf0a8210a41848bd90b022bf2184c56d15f9057609d80fd057a186430f82c1085a2bba07ec48d04020af4160815102ba03f45f987090e02195438b90ad0c0e175c5fa87090c9e195c32c855f020643dc1398033116506065f38bf282a304ec09b82c1057a187c30c8181085a05445068a0f112228441e789f682a3186430f82c102760604216813706120542216c42d20090c2618489251246246449083cf891a116a184c619061228044fe8b7b13f212241e74309849a0b7c3618671061110b62248a590d9a39fc2438d1107063cca184c30916f610b2184ca3b061240fa216c42d143a286c246851484ff0b14360827e890f178c2248518829f053c83f80ef01ee00a40618353090d12de1818f6e860b187c30e83048303015c525413b80ae060409d8a4a878f061483f413b8302015c56a805703022d8c09d85550d29035634a8b56807b111c5f98b990e8e117c24484b70aba0f1c01e80d48aab03fc09d4519a326120228ac45b143512ee07f90f7216a0b6e24b8f2282770b0409d805711e6060630c90728277179c02b81370582186409d906f11f504ee30c82c100ae060409d85550f0a1e0c16d413b8582186415e813700ae184c30f813b0976145428c88d30a8b125c43c83cf11a514662f3861f0b36296228ac48d1e7e230225dc89b0aaa224c437842d892e0f3e12683cb8852192a0c0c6190c26187c15e82c1026e015c09d81810796226c447888d0aaa0b1444982dd092e1b243298da08797186415e82c1026e) (ReplayFast.packedGroup 6 0x227435585830cb223fc8be896e913b14f441488310a7e070c545483198e60f823eac5dd1f611f3e3028b451f6a2da21d4c8290f9e14f42bd83a90862070c29f854b000a1f5c3ea889512de21f441889388fab152c49547cf8faa0af441481c30bda14f444a87a108921b94544810f055a28d46cb861706921f3a44bcced0f411f5644b81c30bda14f4154914903921c4c74b8ea103ae1f5244bc1c3105214f444ad1491123071436c488f9cbe04b469d427b9bce09ec738487389262d3242fc49916cd1f2e3e581b490af18145a2848b16d1213e25788478bce0d342248d9714b12106014883d889e42fa41dca87091629e241bc2bf179e0bc241ac60515191b662f386d886b70cbc1ad4461820e1182418c25f0c6920be1568d1d027120a62a4854b12b90bae27087f4803300641758d5506da3572123c2470e9d209e0d48826848f06a41238827862a410a411c1111add05360a691949037177412f8103092630a240cc3230cad20561608b5a90230c848d1480b81ae349a3bcc7791075201e2b98f049007012402681708b13112400084e11a0643c42c447dd8a961f723fdc53f0fbd1e862a587a08d13042408586888ff311443d245898b121bf619186fc8b13138429e904309fa3c842c447f5865e468a3e2c1a90fb50d6e257853d0af20d6c79681090f891fbe255862720551f7e2b6857316711eae081884e8d5718145b641c38a96070c3ea459b8a7e25ba299c2ef09a6166c26c41c38a7a17a427081c30fbe1aac27d853321111aae3ef81c309c217a4000853d0f561aac1a684510246120a3d5c76700a21eaa3f2c0ed21d5070e29e904318b6183c27080010fbe1cc418f8655038603ca1a5cc5b0c36185482184d909a60e046ef41c383860d2a3efc54912b91f7629f89268f7b00ac3de47db8a0214142e590268eef152c29f877712fd1f662bd86aa8faf18144c647bd8052005c828857b0f791e8629f87a112fd1f5629f89888a67010c7ff80c7212614ca2c4c0010a7a13f4307861b0b111bf62708335073d104620684110df91f3e5ce82f48f97004c19a87c78f0e1f1629e914f000213f42e585c50b7e16223e1c7a502191efe22485228f6b1ed424047bd800214f431e865f09f91ee609182a28f6b062c85847ab8bd206d422d86d88f4b17ac8ac47a1924e21f473a896e8f3319543d9478b8bd611243b8477d8b9a1df23c3c0010a7a141427f8783866a197a3bfc5cd0efd1df62df877c8eff42a427f477d9bd60a7a3bdc4e303c91de6063839a8eef122c4b747758026029a3b8c5d10c2211aa3b5c06d02991d8609f877c873f14e4334432b86560e7c02084708ebb0094116458985ce11ba11bc123046d14de0e18536869717a42998537069616223aac2cf01891d461228b8e8e7b109c5814723884e1dda38fc49317611c2625484d88dd70ab425246e9814212c40b640b5892602d234ac627196d12965ff86951b7d07f60d181fc82b7056c25243c58dd21bac1e283c31b851bae7bf83cd1b8d1ba66e48f8f07923e02373d04923191b5e56784d880c70b0403141fb83f6089a360c24b1721121e392816a8153035c054400f801e121a0d7c00f035d08de007823681e7003c07942e7801e0b9a355c00f15a51a760078f008d2b003c5bf4689801e324a33bc00f1a61139e00784e68ce7003c36b4671801e2e5a334c00f1a29197e00787228cb7003c6db4657801e43ba32ac00f13a1193e00790d28667003c199463d801e1a222fec00f0dcd166e00786ea890b003c24240c5801e031221bc00f086d00b6007802c8a73003c7e844dfa2461352152c05d17d1091e5d485ad1dd1044e2be8b7c80c715f4050822c80bf176c6be405d8c0a2c8200fc55909fd007627685d08037037c82c400f803a007c007801b21ba20ba00dc06321420072007c00f003a306c0318c790c4a141c5bd82a4801f003c00e801b185e044c02f805d048e308489a42a5803e018c00e82a50fdd093e12f80fb019d007600e87a4817f189c15f82f4803b007441a40b58206309a052c56f17f1007600e8c1a80c315e426f401d814a093c05f801d001e06d405a825700c1093e25384ab0f061dac3b887790f7e152c2498c2a817f018c5cd829280c3018402e8c82814b093c29c800f0036054c0868063173602fc05a806100ba15ec15987af0f7e1ba425480a50b3514e600780630036054c086824f173606a42bd82b30f5e1efc25485391022200c3ea84931ce514e630485390fca1f743ed854b092615cc5f445398c1217fc2b9883d106e152c2498538849f02d412b81530036003c00e81b5021a093c2fe82b30f7d093e007824f0036054c086806100ba02d412b801d036a000c0d587cb0aa60acc3e187c70f72176c2498fb08bfb018402e8dfb198607546ff459b9982379c0e881ea849f054c12782990f7d093e0a980b504ae018402e801b001e00740da824f021a157e7018cc703a237fa13cc5dd171d093e12487aa848f01846108e0a825333640e78cd680c7018c2af82790aae0ac2031c06300be0174094824719f644dc616824f03a23a4a123c857105212642f1883082532fc4031805d0252208c1268cee8253091c03182791736006c2fe863d0252193c2cd8e19228e0b54158464f80c6007c61b463d80c2017c72a8e5c8bfb018c411824d025a017c71f424780c6)) (q (ReplayFast.packedGroup 6 0x260a44ac72d1d7909ee5838427163507ae0f581d104f5224e2138a609123129c3d743599a360d6468c436b86d6347c1b88f3686d70ddc1b58d188ac306e413d45458a8a30d468581d51e11151679285451dd914766908f3906de3d1a1b6c36d1a410d8e6908f4106c63d1a1bcc3f307490dce2b08fc686db3ce41ae8f408033006428e435f86e60d7c1bc836d1a790d7e6a4836f1f090d5e622835718aa350a029c0531a860d7c69f405386ce014a43ec32f087104de09b8fc71ee616547e0484f92ce0e9c4bd479983d2166a1abcc4306ae34f22c7cf8d1e5e14347ce456b838e0a7a1b9cf971a860dcc7c0444b8ad6163c4e442ef85ea0bbc8ae82d68887197c3cc41af867a0d0419784ad0af2112c6d98049035e467405180b901b20efc22148478bb62d2241ed17100c520a62b98a6c904f297c24a8a68903703ec5444811810e1fee0418bd08f970c5c02e47ab968a35f23b1c087010608b23a0c55311211bee2f685588d531f84393822e8c7315648a445998c0a3b52235c56d1af90b162bc8c571e59093e1628599049e126c249849914c629dc14c8a84849f16641628493169e093c1628499093616642358299164111ae2ee80fd0be21d0c34f86fb11f1093e16284930b322d3c2cc85dd01fa1124257846b049e29222ccc599058a124c53c82c50932126c2cc80fd0c72129c0878a648c7331c43028a6114d20ca42b782471afa176c541459981fa121e302856d1afd0b163d58a8d058a1eac07e85dd0bde1d0c34f876314910b1624387cb01fa17742f7874d0cc21d0435487430d621a7c3d58a491d0203f42cc86391f920b122ccc9110b322522243c7ab149203f42ee85ef0e861a7c3d58d77169e17b407e85dd0bde1d0c34f82af090d1f9677789788f9703f42ee85ef0e861a7c3d589530f9626d47e48a488f971eac4a980fd0bba17bc3a4862b0e861a7c5248d77183a3a0457580fb035212bc8ba833d062a0ca457287cb15b91f762b690528fab18142e985108f9f13843b646398bba3a0431c81cf202d121e7408c1d035203ec25782c122ea121c1949163182d1f2e034842506fd1f167a289208f5703f40f9c60503e51e863f0879f02e11e7619e8a570ef7042c084865e8eef0cf452b810b02120d0432f465b97be196c1074763983e2402391c429138d1c7e2c08de88e1f040408188928df7307c52446d989c21dea35ec5d71921033615e90d481270334049442d8ada10b2199c5f306650f862a983e08d57154c36c464d8c4e3752232c4650fc918d62ab8a348bff184470745f389c6204212ec07d04b916ae30486fa8b3718145e5457f8ade1c3a29fc5dd19cd142630485fe82a305444e142c5858a26ba266c4251f9d05464de8151092a273225dc5d10d7a119419b443181fa35f21fcc5b30c0a2d1438f890087531d645f4439580520d3c41e4247869a179c2248d9714f904de1fc8136838b12ac39780e9231903de30d860f0ba2438c07b40fd8a7e152c0e281c31272070c0e280fd106a20a42a5853d0a7e133414c83951266091c48b439581fa20a414c843081fb14fc2a581c5038624e40e181c501fa20ec1ca860514ee2fb452443958ba6070c0e280fd105233b41ca853f0a96133425d85110e060ea453f8a7717ea292225dca670f5627a21d4c53d10520f842bf81c301fa071429f854b099a20ec2e987530c16156c3a181c30a7a17cc2d58563074e27b41238a72872b20ec4f78bed14e903f6414832b01f907160e288290a120ea20e2c54b0fae20a41d48ced0a7a14fc2a584cd0976070c2e987530c16166c36c83e1112a15fc0e2819520860c5431a848b12e2257c1ca896a8c6b258c4878981128a3f7c4bb459b8a9620a429f84cd17250ea629e88290a7e152c26684bb0386261c30287dd0d560ea2266c56d130e33b400244bb81fa152c41481c309761f5c4278431172512ee07e84ab0a9620a425d810f0b3512ee40d87dc8863152c414853d0566124c2cd43a98bba20a429e87770752313c25d87fa87531ddc774432b895e043a159c3e1069a20c48498e4e843f087c5c240fd88621f7407e83a9105214f427084cd094e0acc8268a350656461a266c431149215b430281c30a96245c4908493172510c62188829038614f429f854b0c9a10c407e8829094e070c42344318862152c2cd854b0a7e070c43e89871272097c3028762886320a467681c30bda0444156854b000a10c4266887920d221fa266c25f0c6a25c407f84cc8c6b041c5da8634886320a4676854b000a070c2e9853d10e224cc49d8605158210c2266c605208903f607e84cd0fb903f607e854b0a7e20a40e1853d099a193637287df0d55133641480fd22e6186c0878828872b0e9c32640fd81fa0e5407e854b124a122c49043959492152c0e187d5122d03f63d080fd19da20a207ec7a10a960ea441481c30a7a001407e825f0f3a0e5444a8315099a25b443d8b550c6913362e9848b10f2242c4af8b450e4503f600285ed10e203f4266479d8f9e394a355c3291272261c30287c488630b6c413879c875320a435583270a7a468c2728d710af20ea421884ad0f9510c641486ab0862225a355c3a913921aac29f875910520ca429e889d0f8a20c452247c58ba6160c12f86590f8a09b2355c8290a7a1aac41887dc8d57152c29f83a9139220a42e9853d1062) (ReplayFast.packedGroup 6 0x1af449d45a581fa000c19483d7015a17d43a182a50e9218ec28a869f1356266c29f887e8a2b247c524871f124d0d8e07e836305ee27244ca874f13ae2fa21ebc55320850d8e4e485d30bea1d0c1b183d70e9e269c35e89a287af26442cc8a4886c724142cc893a84c70ab413142f78bba27243eb8d7c854b2494449896284f3036c117419d8ba629a44b78a850e9617c2032c6bd1509000e17b82790af602b412780fd0006019441382bd0bda174c2b98a87092a109c02e852d15a218bc3a84065800602b403289ad01fa17742f884cd0e85019613c82f70ae603f42ee85f10e8619d42bd824f057a0194212805d180501962f683d6800709e42bd824f057a17b46cc83351192067418a80ad08720bdc07e85f50e9218ac001806514d2297c1b1856d14d9019600180fd0bea1d2431582790af6093c15e85ed1b320cd4464819d062a02b421c851505ee0a94032889706c710a41bf8c5303b60754775406580ca15b4582406581fa17d43a1869f1d021d2431585ed0af6366418a843908520df41bf833900ca07441b142a58bba000c0568fb11665000e07e85f50e8619d413c857b049e0af417b80ad10ee1f942b982a50bea1d2431d87430cea17b42118003048a16923f2c5ed14c210943f248778ae6145443b889780ba394a43bc5ed04f214542bd8d9901fa17d43a185730e9218ac34f831505ee17747408425197e2e3a28ac2f7049e09e415e80ad0a2a27a44f789e71faa125421187430cea15ec07e85ed0fcb15cc3a88c528a2b02b417b824f04f20af407e85dd0be21d0c33a851512d615ec07e85ed137615cc1eb4751848a000a3a5c56f12ad145628a80fd0bba17c43a58653201213221ebc751000708bc113808b0fc206741eb909b0005145607e85dd0be202b417b8279049e0af451387490c761d0c33a857b01fa17b449789bb18a60914524822f044e155404587e1033a29041eb8003062a2efa17bc515112e02b407e8877092a17d43f2874b05ee24c243bc05d12b215cc44f47e58bba145412f8897000a1f948bd88768fcb03f42ee85f10e861d142e986bd0fc9225e05680fd126e258c2ee85f10e86224e35e89808a2b02b407e913f124a247448f85f50e960bde329910684f302b44c98515048a03f42e98279092a017417b8a5f1126434217bc49500ba0bdc6bf4279815a10e444b89930a2a02a412280fd04f226644d28a69115229840d58425011e36aa4ccc5dd0be21d0c34f8fc92052266213cc96b125e27bc4dd8278932703f405689c9112e264c4d7496f8bb617745414515912e02b407e89c90a2a264c4b789999332125402e8d7f134126664d28d7f0c0e27524b7c0ad087203f412481ab18223c1c4b784951afe224a4b7cc1112de35fc530496f982210944b7499388721d3c4c982a50852327c5f44993934a26fc4e38e53084a327a28ac43901fa174c4d7896b137614541248993092a26624ddc4252012287a3a7c1ab0e9d26be07e8995932a26ba497c573144d227e5f48d7f126e1254497489781fa02b447e85ed055a227c44b805d1afe24ba44fc8fd08722fa4152889f18d926de0868bc0916315ec11740ad894e043c2f682ad094e093c31380ad057a2d6c2e3813922c611a2056c0fd13921d6405688b0936b28942128a2e935f2f8c5f449ad8ada15cc5828495166526ae2b6857311c5261e2478b4512f335fc53c48b19afe29c2056c7591afe299421285d31afe14b431788b113560b6418a80ac92df35fc534496b944e125450c4957a0a61d0a471ca4911c2307c53644cd8ba6420c2ad42f78ae615d447189ba8483090417b43d38b520f4a22cc459099907ee5d081fa92ab17ac2e88483051a00224a9c1ff119125462498950899b2bbc4e98b2b099a2c3a4a8c873085a2d3a4a6c5531062411a4a4c5590f3e090c25d479189da1e4432f49478936124c58749458ab21402385c33506461ecc22184ed0176450438549438ada3f9a4a0c49311dd24460b581710092029a070c91101c124e64c1848d12e5017e02f8be88f2302ec385c087016602f43858fff0f21248e04387918002020c3c8405f80be2d220d3c1a70ba12466043808301662f723c8ccb500061e420d3c1a70a7122064408967011e244a488c24d1221245e2a18b64843f012410f4911849226da39bc5d30e6d243e60089ad1b29242e4a28949128e1c7c4a049099e923c4c8a181cf21ea3dca47ec5750ae62422472c17111ca05aa47dc5810b3523ae06388eb00e123ce69484d88cef00b433b80e709010fa66d980471976028c1f480b9062523c611d82391e6123b609d8dfc91d7446c14d48e980be21ca473c49b17d1239602580a691c712544e348d7811e318a46accf3025a390a467cda31d26083475548cd9bb20fc2053c171014e02dc82448cb991a2d3a464d1a1044d231e3e681e9102509ee59a827a911f223c7bc47939b021e4a462d00b0be1230e23b829e86f318443078009232a0de21e7c975129a26144be83cf1105031620f80c49127224c52f48c19e660d4c457c8af090114761038d0886d70dac28e48bd89b2134c45dc0df081e10f21d8d01f217e00a41d848b98b0a074a1b9cfbf06e63d8242ac18508fd07ae0f58c4a907320e442a8e26916f07fc8cd48b39986073c66248af818608fa44fc429084a258a44ec4690c36140a44bc49b092e))) (q (q (ReplayFast.packedGroup 6 0x1a244238b49082603045c88a49100e02d417b41258e3e1fba062c007017e017c2bd82bf044e3094117809f1742000c2c2857b191e17ac1678ccd09fe0c7c7be8383071a195415181250012174423a80c4859f17ac2e687b907a1017e0018463059e02fc00380fd13921d6402f8bff086e1932231c525048a02fc07e89c908c61d3c42384131721149605f8695051f1d6407e89c900bd0a062e585c51e3102fe2928245000e02fc19483d7051e03f414084f18af6333412885cb09ca11b46938e308503272427887330e860a042f84525817e001c194852907ae0a3c07e85250e8617c432bc5db10bd14a600380bf01fa0ca42fa87430a4a1d442bd8ccd04a213947188d271511149600380bf065213c40d2c57b057a069411344f18eb2174c22640bf800e01dc05f44b79f3a104e24988ca817f0a3c05f885701fa104a05fc0fd017e201c5f68e8e817f344c05f444d9392156a147c00705320a3c03b8006851f0a3c07e8759082723a41f0c493100d0b8e3ac89c901fa23a2147c00705321a220d2cccd09ca07fa05fc3f917d101de1f0894d0e62433a003c077000617b4003828f057e104c05f857b1b32399419a8323034a020c10b8657004e0b8a209c64d117636fa147c007017e09442f6857b1b321ce415e8003034a104a05fc00700ee000c2f68413017e20b483a828e869f112419187a5050d0a3e2f5844922ba321c85884c1024619f414784e109e20d3c44e833500590a3e2ac835306461f6a143c3350646110a05fc413000e129c313852909b1001e0018413000e0afc05f857b044e08bc043809f0a7e0c8c32b865509ca1f8414340bf895e01dc00185ed017e20b43668a59066a0c8c08484430c1e44e48b18c76817f02fc14740078826000c2f6844d0af60af4113822f0a4a316c04383fd09c22efc63f83230e72195405c8c51074a001a226c41300ee000c2f6844d105a112425b81a789c2069c44e44b788921af42ac861b0fb613fc8a783350f4a1e42226c00308262f0472b82d90dce043401081a68827251c03bc44d057e104c00180fd0bda1a2425787510af609446cc8077066a0c8c89c81a50106085c32a82e3024612dc37e87ce896f15641218231096d0b8e1e8802d1b6213c42ac41a58af636641288077045a0b8c2ac81a48dfb002417281388d1303f434444638a521932140c5db05022cea226c41300061134270875104a2333439c80770dfa0b8e2bd82bd045a021c2708ccd0bd231fc19186551c62447c89c806d0346118c17146fd8ea215ec15e844d09c2333420982510e721e5411646898eb22fa440386cf1d1d113620985ed0ea215ec15e82511b32156439c81a504590a061408b668827000c3be84e108260afc3a8857b044e08bc6668c25013e1f843ca83230caa0a1e0bf87b2834f458c2708f7d18ee1bf483a84f0817f12bc15f85e909c202fc5ff8695050e0b3c1459075038a00fc344860f034e2f342268d4c8827000c3be84e10ea215ec15e8227045e333461283fd0e72012c05c879506461fb432a8c51000f424c3b680070602002482a90d9082642623cacfcb03fd1a263138621227231da278c2651a090a3e15f84af0c4e02fc5ff8695050e0a3c14590750ab21d2c27889450b961a2478e44f18c1e0cd427881a68efb17b4292875181fa1d3e4e483a88e9713fc2e286208d7b112452c8f270d791c7e89c80088dcf2f0472b84490d7b34443e145a58ab23664025914c8a4b15ec15e82270ab245240ff44b78efa13fa0e2c4ab038a1b9a171c2e304620a6a235c85520910c1e18384b686970ab409c400388d6000c1a580ad095e03f4292883517d216947ab81588b4b27bc1958e66869711ac056834b01fa20d441d8be88697000c12780fd09560d2c2bd85a486972724235883501fa1af46be85d92016154c1a546bd97d2261c53242f78ada0bda317cc7f103116963d78c8f0b8a1454666453f895e33343bd91748a4b000c12785ed0dd5145625586270fde36fc3269103081e10f41c6824288d7177407e85d30be21d143ac851106c715b41b143d18af6139432f809f1c610d8e2b98b3e85ef15cc55642ef8c4e0afc2f682ad05dd0a9619483d684c7041c3ca8cdd0bdd06762d98be880cb03f45f440038006019453c8835015a067407e89f503e7041c0ac419d906a02b407e85d3115a22344518871033a221c2888d7d03563b0a0cec8a7088e0e9c0ce8c0f115506762bd84e105fa33344508315091e28ac1e840ad8ada20a2032c0fd0bba000c03288070f55019607e85dd0be21d0c34f82a522fa01942b6857311c1019615280fd0bba17c43a1869f22fa1d143ea89008007000c19483d7015a03f403281f3093206720f9c5dd04c6000c19480fd0be21d0c34f82a503e617742f887430d3e3f244e489d71af90a962ee80fd14922f8c235426380060ca41eb80ad01fa14942f887430e920a9431d85150c5e1a7c19480fd05ee07ce66685cb1db90196001832907ae02b407e85ed06c633342e585c50b7e460c2d28263048a17d43a187490d3e18ec29f86bd00ca07cc53689ab050101960328a688d7b27c40608a488a7f17d43a4863b0e861a7c33a86bd0e3e15b448782810a7e237a38fc8e30ae60a0235ec53f11ee243c47c467583e629222d2c00306520f5c05680fd0bea1d0c3a482a50c7614542d2862f9262) (ReplayFast.packedGroup 6 0x2e0407486e8841f083c86d8327088109be2ea826e82bf03fc0af8c1e8dc7140c30785d08b1315b42b98b0481f3172c2e680f88a7f0b4429f8588827704ec47646c5802a1bda360c65f23451af640181b48d63005c0bf87e100e202e406e905d06f11a762e990b918051a262ba909c899f160c74e8d7c843711242f18fdd1fae0c8c4608d96842309240d5821104364482141c2831fd2133a179cff305e515864d089c111121584483467d836606c4016429d8b7e1734025829c8cd33b0467981d91d31075e6a981d703c2076478f41d79a5e075c68b417182e205b407490068c6b406423f46298c4a32da301cea303ae3a621dac6190c2a095488783b48bf315446d845ef9a8e127c67245e98af2321208dc5d7023516c61a685e71b2d146e24c849312d9102623c847303350f0e1e184090a35169636c8fa48b37438c0fa43c387ee0f0c34943ed825e0fb40968dd68b2744dc53585931be233522c9ca6b1981162646a8ebe80773aa46cd8ea500763a9a29fc5931365128e6a884a3025e04ac66f4539989240ca13cc0af04f201d2299c6150bf2141202dc5791fb1015602a805b1a7d14a621287228a4f0cbc7964053867a014a292c617174d148646388648a2b0004044808718322192266c7130d1512de7578ed91dc61654756446588260fe408b4437886e18f2231c57b22c911762e585c509c6029a22cd149005a06cc19940a78bd61954053802c886f071c14a442b8af606cc20ac3351b31104e2bd84e50362140a1fcc5cb18fe14e21f0cd1110010a562f5829487a70cbc29f43d184ce325a1c8c329022d0e365e2873287132dc47128b6f09ba166a1b1c32f05890bd65ec859f0b6216a43014207840e3d42171c575175a4272169c783016903ce2c285d51196302a028c4fd09fe014407942cf8962428a152c5d50bae28e20afd02f02bd0a6e4668438827735bc09d820d1c250a561339154851f10e471a42818c2a187417a425f895e042c2938f1c84b7124462042599b0237447b182051eed08762458a3883f7021c041822a83e703741f941a581420b042588b81034a05b20d3c4932035069607490ea833f44ac215816a833b061426f4187892a2fa20b9c18722c905662e986c30d8a0f4c2ad415180521fe2092c6350911047e80f8009083230e4306861103161364309914b05ca14cc00085c908f616f416b829f00220e24121838718f214842ac40f788921ed205fc4150749027e2a988308133154c3bc407782f205ca035c5e70b11017e132869c8097067c151400784be098449640038bda000c003805300be012c2708c7f199a0c8c2bd89190caa0bf46d887cf004a1aa4888404b80a6138402f8ccd0af60bf400380251f96459402587951192089c04c825a80bf014c02f82a5000e03f4001805300be27243a8875904aa11240d3882d178203ec0ac87ea80bf014c03b800701fa251c4e4805f0bea1d0c3a487010c76067422c4053817e01ac02982c1013e0ca438a853e813f02fc02982c10af6001c00185ed01ee333448c85bf09ca049409181ff0cbe027c11640f7817e014c1608007000601ac196831f1232195434480fd0bda161415881fb096d014e03580bf0656014c14740a782460c62035c053017e001c2f6862900d6029c2f68003017e014c03584af01fa1d44366882d14b217ac19a83230212047a053c4af0af60b042ac874a80d717b4029800701fa01ac22e85f50e861c043ac857b17d21f7c2ed80a7062a3662053c8070f2e3ec42b98b2c80d727243ac8be90bda054456b80a7108e1b02029c0bf095601ac08785ed000602fc035800701fa014c48c853f06460cd42248bc10f4a0692029c5ed000602fc035800701fa17ac16c87bf1782395c1918f7d021203dc0d28023016602f43fb82d300e2096421e882b00121c2c144829500a6216c3cd41a5864617ac08fc6550cbe252207bc5ed01fa0692035c0bf0956001c00185ed03e601ac16087b101ee0c7c1968655023e07ee2f5857b070607ec158829b179e0b4a035c2e3000e000c2f6875100d603de66684e5056203da035c0bf0ea20b0400385ed03e612ac001832d0f6201ac08fcdb10cbe36c42df857b056204940fd8cb9023e0b4a035c57b04020d541c8838d05623c3c7c98d4500d607ec79541f3928e02fc07e85ed0e9e15ec6cc857b058212ac81290eb0b4a05c20d2c55905623e620c3c04712a502fe0c381f3017e000c07e85d306c6069454480fb0eb205642ad87432029069607e882d0d7a18441a7875914fa03ec47381a483e7001c2f6821c830f02fc253810f030e02fa0d2c1591449061e3738002824b0ac414040c58b8a140a05fc0c501fa0f8405f40c581fa031405f40f7838e17ac1408cb9030e0b4a062c8071d1e1f7c13185db0ae63ec447040c18b520fe205fc7591afa176c47f8a4503e62d3202fcbe90b52017a053c8cb091e1cb202fc5ef0e861d5c26687cb1689001e0018007017e017c27083d70aa61cc417e8db10c36183c18f83290bd2138415f87b10cd2195423280f7014e05aa02fc00700be0ca47ee80be816b172c3bd8f1c80bf02fc07e80c100be091417284a50169017e05f805f01820b0c2bd8c8f057e03f41178227034a02bc0f38ba10a2a254407e85f50a8a1d0c3a486b10c76242c371892a818302fc02f857b024a031412280fd016b)) (q (ReplayFast.packedGroup 6 0x136411b423d813a010c7ff80b30cbe1f6405b80af018e1aac0258327065243ac11e8b6f01fa09c44108df6847b27247ff87f1016e02bc8248759047a176c218423d82ce360478d8df8813b031c3558043009602741c2822b047a09047ff82af0fe2085a120c043070a08ac1278b6e847b010c04e83850456012c7ff817d055a41740374237969204da115c021004e08da10bce97012f025c2c7420f951e3ac20f1c917130503ce2a18966813b031c079829500521aac021804b015e3ffc0be80b901ba1cfc012857b0456356c0f383b903ae14942c3810f228a03b404e8d811e36388a04ec0fd013a38820ebc0af049e05165b78e97078a259c0dc8a6e81e700a401080c70086012c07985eb0246195415180af02fa0ac401381ff05c2308c39f40f380960ab2030c58501fa2dbc6c08543110224e46e7404ba00a18042f18625009601843228123054d018602590050c1a18542f186010d1a03cc22d8145018e0e6c030863d08fe0a445db4145a0460cfc27f40f3a00a185407986ab01f2010c0be8fff0fe2037425b40f98a0a13fc19680450166197a079c04b200a183430a85e309121a340308cf509fe07d4025839d0d1a0e6c19385e3200a18543068061065a189430c8cf5059a2b3c3898489171209041e7406187360cb4193839d081e10fc05986350c7a197c23a819b09fd012e02590050c3218542f186250c02018416180f3090219ac800845109fe13f4166832d054e418c15140f3854211dc80286190c1a185431285e30c020a4409182890ba213940798087002202cc3fd8fff04a606d449140f389ca18048028615069a1d6480f804b068e178c24486190c2e1834312865f0c7a14cc0d482b51c8219f40fa804901e609541f8844d13920904361891509ea03e2030d0050c4a18041538145200a018411e804b0bc61224300811103ae40041488669070a14cc0be821683af0d1c30090050c32183430a86250bc613fc27e8385041e11dc2514145a00a189411e86150096178c300861905a20a3414584812002114427e82cd070a09543f94061a00a185480f804b0c32185c30685e3091218940f181d705a2051415a87690b3643c403082cd1221075e0f1804b200a186430b860d0c2a178c150832500be0ad427e90f119d2075a15ac5cb200213943388ffb1a650a868028625054e18020ebc1e3047a012c80286190c2a18942f1838509e60ad40eb848104aa1144166423d8096401430c86170c2a1894300823d03c60b3c27e85cb200213947fd8d3305410b3e0f181a90bc6122478890050c4a1d6430a804b0c32185c18a832709e60ad4240844508a20b3447288fd01f61444816870304e6117c51c42cd90221f6215ac347200a186430686150c4a178c3008477041d078e02590050c2a1894300850503c63a5419685cb05430a9c1928670847b178c244823d0bc612240258601200a185431282d1051a044480084fd070a164a11ec1110a5e37ba07cc87512360b6c4a7404b809611ec07c804d0086164a07cc6010bc6401431286150c1a18641a384730096083c1a486170d1a08f407c80ed01d2406435d876481f340143128601009618542f1860d0c320d1c239820f09fa102423d868d01f242c2120c52f075d08f6802860d009610240da42178c063b0207cc0bb030a03e4016420f865a13cc2e890a9054e204432a404b88f60d341a490050c3218542f186250d1a14140f18e951ae20e142e6804b203230e439c83b503fe45940e382a30a7d012e1c190050c1a1854312860108f211cc23d8381070a411c20c820f0652085c74a82a70b9a30e4025421789e6166a107c383200a186430b847908e611ec0b581852161078e2728e94834b0f946808ace831b103487d40ed82220434076846883071994099416f82de079c6c24179882645242ab8fca81eb1c3c46980ff1435034e43c80ff1241027678d8821085a2262036c655054100e62e280e90af600e42f98db109fa0c9c03690c507c61f8418083b30b3a090a036c61300da1edc845406d8b8a16f4121806d0742407c1ec83bf080e0ecc20b83610a621cb4202406d80121dac5f08138807303d401c81b103fd00e607a911f01d2060c29d86130b9217142de85c7078215ec10086e3064e0c843549185059a0bb402c809d045e0ad4036803907b242145ed83b3080a05e4120409da23e0bb402c808707820f7404e83e3042e00241d583b306020fdc06982330b2a101420d85fd06860f6c17f823d02f20d1207ac5c51902184c074857b01ea08b45c3818d0e4e05fa07ac6130c2215ec27c915f01ea069411584d70c620fca0d2c5c5190202747ff817e81eb1714640817f016e3ffa074c2c1014206945c086e901d203d40f182cf20f644bc061837903fe133207acb8105821ba407480f500c637740fa40f5841e18345c082c10dd203a404283110cfa0c8486d87e319ee03d2188cb8105821ba407481a506221572107c60d17020b0437480e9010a17042e185bf1902083c1998ccd0bee0c9c33985588623443c824420f841e2e0416086e901d2021433e832121b633dc824420f8b7e32045c082c10dd203a40d280630d1606c4389865a834b069422084f921b606c40d982c117021ba40748311101d069610783d3058202840d2841308c51106220820f811202cc05e8bff041d11062f982c108b2) (ReplayFast.packedGroup 6 0x37340438f61010a3a2c0108f9904ea0474072865d214e423c0068e39006e0a2c7cf91130dde08ec0c88153228e3c4a01bc0851d16047433190710cba191c853817501ca02247df80831b9a021c7b080b300f2008c7a48239035a242433f86bb040235a40f880c90d060e8c852400d84ea0214745811d0cc641c432e864701ca02247df80831b9a021c7b08f9902aa00dc04981411f82444c1458f49001a070417f82fb0a0e3eec7f78fae80a313f487885eb00a20c1c0164033865e06bc019804d01d90a8e180803904a90a862d7829f838617c2076c0ed08e10a5e0d585088203125c2488b4a81a7034c080810310dd0a56027810d09da438a08bc4a70b8e045c5c58f2722c64074602428194b2185c250427989562052137c1251fba085410d4259835203ec19e800284a700cc001418183023072115c013045509061948464847b138419f4237892e441a119c4e90a6d086627085f88087010c475421586520d3a07bc2d901ed053e1e3814e83f315d43af41f38d9a399204cc09907ad078e223895d00c6124409a870c83c3296430b900483bf15bc0eec5d3099d029626e80a483a715b460941c7863e1d9a02dccbd00b506fe3f0807522c607ca06ac249035603547f141bb80962c5a0d2c58113c1065e158856a82df295c001404b8aae012a0b6c1b90b3e0bd439a85a70cf104ee083826e826f0a2415640f9894e134a063c04d0df1028605090510e35028638d8fef061e140a04ec4e30a05026e05e858c812f15dc288408b8fea0cbc1a080b480ef3c6c411406d820203fc4f5406382da353406c81a480bf45fc2644059886a026a02ac4b1058202840b78062806b18b454540319a3a09e2015c56d0aea276a005c0550d56006c022804b052a04e474b80590062002c0e187bd16de1434036805f125200d46e2802b005a01345448d6f020625ca02fc00b00aa3a5c02586ab03862dbc286850b008a076402f406d80aa0a5400d805900161ef433e8218806b015402286ab0016070c0258e9716de1434285803500bf34fc6a583490b1500d600580551d2e012c35581c316de142c13a835500ee16147ad402b8bd60664461819a801700c402a8e9704ea01141aa8d490056002c6e580771eb100c6022813900aa006c02c82950bd6012432f87d920a206d432a819b053e11dc1ce86bf0735002e01580451a920154355801b00b23a5c13a8355032e449421b8dcb1f0a00c472c8215006a18fc3208f6b1f2242442dd8233037e06ec005831b07820edc61d80968057017c02a8045103e016409c85eb0036022c00a802b2292066c0368c8708ee1c1c06f839c8117016402a82950d56006c04581b308ba1f62045c0550d56016421b8f85008a207c00d81b5190e01342c58a891c423e7446584571f31017e02a801b00b20a542f59177053e1f64132805f036a186c30e804d0d7a043c2978e2080b3015474b8275008a02140438079010602240008dcb1a923d647c88e89019208e402c809d1cc63e740ba80e5080501de36a8e5880b3011402a86ab01163a5c04380011eb208e46a480831b9603240428e8901123e4402c804b013a025c28a847b1f323e6c24c8076813b02f402a86ab0b15022e0448001017a021c42e858b1831015600d804506aa06540458507069a1d0413a8055013a02140438083011200046e58d491eb23e447c58e89019245441ff86db217a404408e8e63052e3dec0bb8bc6813b022c270801b032a1d04022813921e20d3431e809f0731022e5cf801a80c318dc5b9401b9ae2000c025801b0116141430d810f12e617544c582b316de160426e80611226459c3cc894a8117012c6b8800300360acc5b78061065225cc4b383151316160426e897b026e213c223857f011622043b781350e561c0c22f80fb02cd006e1598d710006012c6c080450036161407c401b9ae2000c0258b5f16de0184063804522ba321c2c581d31bd6006c30a861b021e13641528543013903e607c813b1ada076c78a413b83c2077468740f99eee34e40ef8f0c80c3012c6b88003008a45244218db1062a0ca426d84e116de071c07c808b00c204de8b3898b12ce213c2c083d50ac503e62bd9149004a36c427081c70006136c8b3822d03ce01844b985d5131623ec5b740619b0222e2022c04b00c235c40018045018f021c04180c701b715ec3ae40c78002020c0438baf196a1f32022c0c7026e0cb41c280610096011406d82ad056208ac07c86150c36187488182f120d618d209bc0610a0a186c0878d711086012c00183d722ce16dc6c08388818f018406381370a020f5c19f4137818e02bc0308d710006012c1c7832d008a036c0798433026e185430d828109b203847b38eff1e9e14746dd413789fe316c22d845d039103ce01288b0818f02bc0308d710006012c35580c71ffe011428085051086186c087804104ae3b9c4b989131252040c0fc813a818f2dbc05c80dd01b6161c773821712ce0e141db83c4813b2724296863717b23424171898b109e1dba030c09d00863ffc059865f047a13f430d810f0c3a18543ec82190d82272406386ab0172161c06e817d015e012c11b84d902e201842ed813710ae300c28d40619b0203cc0308fc481e7342412c80f3084e078a11bc09d00863ffc059865f047a13f430d810f0c2a031c35580b90b0e03740be804b16de)))) (q (q (q (ReplayFast.packedGroup 6 0x6e42ef82ed05e20b0c835827d08a203c435685d10c66136c28b84ed0672047202dc03b015e04a40464049807602bc0948c832076035c05480a305f2004c2d2915d024d00ee07d803b0f52164c01d903b00b6178c024820b0f520b9407d86250bc617ec81d915d190e049c014845100ea44b41a980f50ba213ac2768231172a037c606405b807615ec02d8e310c4a178c2fd903b004e104c379812701861c44652852e80b703ec3d48592807703cc09480fb0076016c0438c7500e5023607d808680b700ec094903b231e016a01dc1290c4a178c2fd903b0076012402d80fb0bc6004c039854500ea0234435407588a2038c53e405b824e02dc03a8c828093173c07891a5035e42fa01dc0fb0bc600ec4358dad0256265a01dc44914fa120c0688480803b40ec0e586250bc617ec018903b028600740bc803b058e016c0728049217e05fc24140498092431481d85e302f2114407782bd014602dc0c840ef84161894077906b05e103be81d85e302f2164a072c05b2076178c0bc803b01ca03bc85f85cb01ca082c17482c70c4a035c12b8b5b0af60f9c28140ef81ae020c81d85e302f20b1c312801308a219148cf80a308fa04842be84850e3a10745ca872d1bf1016e81d820b0bc605e401d82c70292064c174805b0af609441168d8b217e064422480c3031e04040f580ef10a904062c9818909a223740808df280b740ec10585e302f200ec163814903260ba431285fb190e45740c8801308a219140b3847d0e4a13b427581eb04620b1c18984c100b6132c5ca883911a1064e81d820b0d96178c0bc88410c4a17ec27781670cfa45740c8416788a2435a0a4d03b0bc605e401d80e502ce11fc23e85cf0291059e2f1903b02f2059c39f86f30b25059e312903b004a0bc40c582d68293178c31285fb2076082c0bc82c70dba13e42288d6f0e4a11d4093906b01860bc415e8d5903ee07b42c58b950e5a158470e82051c2d00ee3d491630fc234745fd803b039e379200ec5e3006240ec0558167003902ae688811106a63ccc22488ae803b00c400e81430bc640ec53e859308ee11ec0c98025015640ec31285fb0326052418582c7035a009c07885d109de118a0d6c6252076049c061818f16b60fac26884b283270b1c0c9812701860c341a9419380521cfc1a98c8701c9052605b80b90292049a055d03b041606ec23b801d061618942f185fb035a028c0558cbb01ae1cec0c941bb8026005c0d7cd2d024d06b610584770c4a178c2fd8025032643142c28cc103a201a43968e0083270b1c07282f120d605fe07886dc803b18942f185fb20761c4418180bd018610640bf82c7003a06460938592803b114424080f1003905fe362804f0ced050e2f180310286458c176817f0606379c0c8918882ff178c81d817e8287178c018903b028605fe6f38179819204420a1c14302cf01d403980b91065050e18581430e360d4c79980c302ce044411f896482cf38146628e0b1c12381c706812d098a375c1e18725093e37820a1cd111bcd038e27687708127458c3cf8470806300d4018408781c61512018c031214240ec10d8143012605e421c816702fe2d34081808682ff10a439e4087891a021c0348b1e82f30afc25586250c9a050c8508dbf097a10f406f81c12076072c3d085e30bf60bcc27b8c8282cf2cc40dd84391696109403481030202021a0a1d0a1025f189415f812f0b8e05a2049c625057e40ec01a8b7b0bc617ec29e8a2100d2086c519849102ee05a45148425062e0dfc37087010f2e28f201ac62520e500c685081430a0e40ec2f1821b006206bc0d58035025e024c6bc8d9702f23ccc11f8480825f0afc31281690962064a049d03b0a0e178c0e080930db2120c24085d1234a3cca049c20b20761c940b380af025e18a4835873f012504be8ae80d703590236097808c806b42840188507089e05e431285e3057e171c0b484510b9e172c81d821b006a166c25d90af0a0641248cb40358a0e113c0bc803508a209c4057859282f31894061915d06a620da01ac4510c4a40ec23b812722ba20da018d03b0a0e086c074817903920afc2bd803102fe16140ea8069020235ac69081b900690756283903b14ca1cb40dc8e9e8383171c308819282ff05fc16a41af938a40ec283821b13a601a481d86250bc617ec10d82bf0922040c0bb8169035e12ac6df864d097a14e445e843d01b245140e58c82835f10e42948086835b1c9411f81270eea059a0c9c20b20761ac42de82bf076200240cf91308323039c0f290e282ef18443d083ba8283178c0a04143828629220aac2bf207612ac326816b18921c942c941438b02141c2c2812920763a7c0dc89f482833f742248fd707060322094d03b039504761b6835906e20d9c79a40eda1ee2b32071c0e507da038c095812881cb157c45981db03aa37ea071c3ed186103262248d96807700ec75540b199fe0c2472440939d2633ac0978de481131b7c3cf8a7c810f35943cf8e3480f312e4566403799361d6a006cf9904ea0214043808301123a2c7b08dcd001a39b4148828d1e923e7c889819302ee00dc71c80e302aa02c40a183730cde439404d8507038100de7cc800d1cda0a240438f6105220a3447880852226020c6e68021195209d401b86a703ea12bc22486b90f6500de7a48f1312121a440c8400d8106) (ReplayFast.packedGroup 6 0x36257800b0892021439283df021604240b0806f0bc63f7424185ff0606028c01682e70c2a0032037c3df02c2042408580850086002c22480a70152179c273806f1fee04e43b682690332068c06d406f8016029c054806f049e0b440558a8f18c902ae04283df0216042427385e702c2002c224876d04d20664112406fa0ca01ba054c3df00861e7c05480b5014e010c05980aa816b0b641ef8109008607b482440b3808602a42ac80a706bd02ae2c288948153002c392808500861b6431c862e814f002c15640a3804a2d6a04dce611a8604b47c94073855a3e5a021c329008501c6168820e8043008c01080a2808701c453e8043009a3f74372800b0892344440780e700e6026c1db913c81371b3430b866d055e2ddc1238c610d9a185c33682af0dca075a039c04314fa1124026880f01ce01c400586cd0c2e19b41578b7701ba1a62038c01d00e21b3400582ad0a4901c653e8043009a002c224817d00e60074156807080e729f4021817d009a1b3430b800b089219b41578071901e039c5bb40438d9a185c00580a70cda002c12386cd0c361b9453e8fdd0136202c3ae81cd014e344403883b720be0ee46a7804308fd01c6405800300e201cc06f86ba814f026c7ee86e509e1026e01286cd0c363f743728a7d0c2e002c11783fd1a4e02dc11f8b77013600741568b76813719b4157407185520512021c0b90cf500c6021813880333474121400d83461d72005c0710136002c2bd80250ec6003409182870031003600680710f66026c36c401981563662005c00d00e21ecc27982d909de06cc04d800b09c613942248e150af602ac0128d1d0152029c55380b50cfa40346ab80b30002032c0fd843b003209145e480310e5a1cda05ac5eb029e0f42054c4f30af612bc05a869b03f5029e04d800d00e21ecc35386d88137003403887b3089238542f58a8906523f7404d86a701ee0a7204dc3291fba2a24372800d00e21ecc272857b004a05ca005c00d00e21ecc272857b004a026c3728a8906523f74054800a813717ac006844900e2385418c81230f66139427180ab0ab210ac053823d1aae218c04d821680e3184408785c518fe00e4306857b001a0094224878b08d20c8c7be800901c601c44aa828d06a2221408f8c39031607ec846864f11e5038e004844901ae01c609c905700e1035e00485c501c502ae006844901560cbc191832901ae18342e284a120e63df400480e392aa0a3434340d78af602ac006802508921ecc70a84f30ec60852068c013021902ae00685eb004a11243668fdd206e29f430d86170c2217ec3d986c5015313bc0b9400d8b9a099c0068c7f1fba043453e40839fba0432006c2670b9200340418286801b02a41338449001a148c5e087c90219003613382650b9200942bd82870652459400084f9001a204481d8535105a212c40987e702ba1e12054c5cd18fd028e0168715021901ce00182b11d2e3acc7488cf11d6a36740e883c912cd00c65898a231552057446d40298246099c01385eb032d004e00983290221004e228812304ce00a40098021004e17ac322867702a200c408f8e14806300c40a885eb0052008400980270cee048c322841900e60444133873f09f61f3c012908b18721834725911680e711441338029225a3852018c01300e6048c0148021004e17ac32286770db200c2050cbe5003502362c18ff90cb20984139894b035626c2043c6cf139d01d62f5834d0132154c676822b063e0cb41198045201a18f482380b3087d01b68b380e91f59016e2f3839480930074156403b895214ac2bc81be806b04440578170803b007401d80350092016c55389750c4a178c2fd855712ba1544024903b00b62a9c069888300da12a42488075126a25dc60e84290d4a194c2644075830224fa036c95d09222eec2bc903b022606fc667800708c20dbc1ae8e35014238ba02dcc710221012602484c30c4a178c2fd855712ba10e424b8429193e016a031c0ab02f1016e81d8005127e360c44140498c4a178c2fd80490aae26144ba85e305b22f0408b82948093114c08881030c4a178c2fd903b0aae25742488bb9009224c4002906c809312442298425062e38d47158c49224640940c8403580760074024803500b6040c81d86250bc617ec4c28dbf02aa12fc11f864d189230143f78dbf096a1894255850f02aa0afc2ab829309ee25740f188bd00c612444868161119d016e81d862500b6178c2fd8b4b1266257c0aa85730fae42ea02dc5e30bf605042a8821a809318942f185fb0aae18942f185fb003a40ec0248551043625d2024c2bf003a257424b8177007618940b48049207624c485689608093040c229895d092e130c31285e30bf614f481d83c108460c5c62087050c560df419c884100920cdc147404992ba0f042618439219100ee00e892a806b18942f185fb0aae1544097401d806a0072018c6c5021a438c80f811f116d007685080310c4a40ec2f185fb003a03ec094803b1a3a13e453e882101ea10040dc82ed06d60474206871b20a222640c785810fe23d2c69283711e7500ee07d803b0092035c2978a5907ce29f2024c03b01f618942f185fb2076016c0248a5914fa0f9c05b812701e201d2024c05b025200ec0578545009240ec41080f5010e124403688a4810f046431285e30bf6082c05780250a7a)) (q (ReplayFast.packedGroup 6 0x9e434a821f007d02ae07e848b1cea19d2050c0fd0ce9021e02287430e02070c0438be90b6633245a2409f8352156c74784b905ed01e603c8a42813b15cc05340999d1e313c4a14097808a231203dc575052d015e7fc85b910d90146191809c807312a401c8292807701143a185d30ab6181c01d4045808a0144005829904a606a403d89c500ae289203dc1c3093617d202bc29f0b52174c0558db880a3011400581c300a2277c12985750352029c5214051838617d424a8051008a002c14f85a90ba631c41298075161206a44e28097144901460e185f50cae0a7a022c29f0bb6070c2fa8873038617d44a3834d00a20094022857b09c201ec11581c7102219f2028c1c31f4e0a7c2ed85f500a221cc0e1829f0b5216bc02285f5014e06a42e98511205a017c56884e100f6015c247837713a603544ba4057938a3f8c4ae405183863e9c0ac8045133e13d450b4045808a070c0d385f4808b070c2fa829f0bb6176404f894710e60d3402b80450aa6138404c801b065a0284119824309f60142022c5530089015e0e1829f0bb617d4439894701020d3425280b5128204fc088852f00ae378a04fc1c30bea02d40e1829f0bb617d44398947057a189c2d680cb013e1932065c9470102174c2498b4f11de15b42d58761096a2cac7ed8e84812f02ac04b40b589262af2018c5c900623052059c5791ea502ae8168745054209b2054c1a9014f07742d485b52199023e28c8acc80cf2cf44e581e9155d017e89d89b9049a2452029ca2500ba25744e281ab0aea1a7201fc57b00721c7a01dc05316c600ec58a803f21422bd201fc03f147e014c5b185e500762c544268557024a0eb45a38b590206123404286650d861c5c09882df05ba017c26484c702f608d41fd80668103014c5b1803b00962c52029ca3f010223d401d8b1500a603f40478b471036014c07e8f83150200ec58a82730cb21d342f885db1cb601d45ae408180a603f4040405380a641e44ec408180a627640408e5b0be21d0c34f87450aea174c13685b50a21020602989d90aea00ec58a8b5901020cac5a3408189160ea2029c0530a9625f2029c053168e020407488f50147124c131408f820e39d413983ef1749020600181a9165e1d640ef8b6080a700ec0218b14807725f401d8b630a9e02042fa87430d3e014c04781a91d0228fa047c05312fa00ec5b1854f010217d43a1869f000628fc7e489d901d2307c47a405392fa00ec5b1854f01022a040478a3f0146000c2bc80a711ea098c5a3816f00a60cbc25684e300160fa2053c03b16c6028c001808f16ba25f42a780810bea1d2431d80e913b2431c34440a3947e25f401d8b630a9e02042fa87430d3e028a047ca3f12fa00ec5b1854f010217d43a1869f011e028e0d484b91589023e270897d00762d8c2a780810bea1d0c1aa800302de0b145a38315020606f42cb900e807700ec2a8868d011e00ec2a8897d00d2178404082eb075a2cbc5ac82370e32199c09980fb03c100ee4be8b5d0a8e00ec2bc857b165e2d844ec84250b0209242d187330e523344562403b803a28fc57a897d049a01a45ae854701020f2c5ac8623014610842128b2f007612a415186211a6a09548c582210609028e57a897d049a175c051875915a1028e2b68b60811f28fc5a3808116b210a43c6808582062fba040c97d06aa214c860849b092e2d1c5b18b59003a188c253844918f2395c16c8af520e631c41918b5d05060934562827f1502195406b821480ff08141068ef680fb16044c5407b8bd2000a038c4ab0c4e46340ce81c480ab03ec02a406f945a226c047899c80af3fec115846a807f1fa440b807d00fe159c35b8651034206a401f807d0102094c4288747108900fe0378825007e01c43d6807100ae00fc03e807b01fe055c32186c9187a1e3a038c07b00fe092c0fc81ef0d8e0b7a01fc03f0f1201f4040807b10a21fa40ad8447108a002c0af87fc80af1e2401fc869007e015c3e8881700fa01fc3f48d070f4d015e0748859107e219c040807b10921bc430586af0ae601f403f85690576205a01fc03f0582021429d912f03fe14ec7fd808100fe2f0c623868f00ae313201fc623010201ec03f803f0a7642ac5d18c470d02015c26a403f80de084c051807121ce029c01f81631ff6164c1c9868c807f4104054803f0d7e2b3c00b8d4f00fa020473b40a990c201f403d807f1b1209742198c3b1b0e364c289850b1b1a0e1c6c840a7895640ca051c6230f8201c63f480850146040c03887ff092222d440440a380f601fc053881d0f76028c40240a78956188c52c82d902ca058c26c8fe904b9028e2b386b503de07e2042c21321cd01c6359856680df0074434401180221a5a016c5d70d0900360768a42801311247eb806f00160024157824f00e10026224880d0646002c042800d095e03343ac844900120424037802504be010c01680a31b2e0b9c0d1883d0af6452414980030f0e089c0c6806d04f60ab41228c6b15a1028e2f38449004a003412f810900160214016804300de18e2042c44901762ffc5db81b70bce42c2004c00d0086002c2248c070b7a365c1d8800920ba08a48b68481059609dc08f85fd02ea4264180406f895e002c22485e314b200746cb806f05a243e2037cfdd095e296400584490bc6365c181810901460c94173821904dd) (ReplayFast.packedGroup 6 0xadc07a413d9dee36a41028f028267082400240718692107a001c00300e1033600180cc8067000c01940678006019a037c00300dd04c600181a480fb000c03e408d8006023203bc00300ed04be0018b6e825b000c4ad412b80061482094c00304f5038600180e0824f000c78d41218006360208fc003151d04760018b5e8233000c7d6411780063faa089c0030fcd04160018a9a8203000c57b40ff80062ca207ec003139503de0018a2c81eb000c50a40ef80062812076c00313e503a6001898e81cb000c3d140e380062772069c0030f99033e0018b008183000c5a040b580062b52056c00316d5029e0018b508147000c55740a1800626c204fc0031575027600189a8812f000c45f40958006240a043c00312cd01e6001899c80db000c4944055800624f2022c0390006459a01dc00316e100462888753205a1abc02a400d800601b2003c00313c900165258003800a000c3ac800b013d000e00280110086001c805800500221b9400181a9139200ea003c00500221b940228002800b001c0068005012a021c30280fd00f23a3c521821d17d101e60068005012a021c2bd8079035203f42b680a6810f15ec03c81a901fa3d9452485f10e861a7c0538f8304e629dc056810701d222b203cc2fd01c901163a081950d55001607e80970e8600142e987dd0d9e292201dc0fd1afa029c5f1400581fa174c04b8743000a2d14077400581fa001c04b87490c7618cc5a5800d000a232c53c803b01d237a45928105164d00ee2c288cb001a17b408882ad0a5e388a006c087000e01143a1869f01fa00ec050809d0936122c0298079159a003403a826b22d6115447b8caf11f102860228743010e00ec34f85d30fba2ae444c90f6813b01143a18087007603f42e982630eb23b942ad408781460284051809d010d028e00381a6813f01143a185d31f4e156a04ec759008a1d0c34f85d301d2027c001403b9d1e038a003c03b18e2001c04acfa7007600142e980950e861a7c2ad85b50c0a278c7f18be2812b03f402280970be217d467685a901d9001e01d8039049e01143a1800701d203f4060803b0072093c0228743000e03a407e85d31dca3a3c05180658fba2d3a01dc003035200143ac803b012a15cc0328c1313e901962b98064812b29c40e98b3e80cb03f40ee403b808a1d0c2e9803b0fba2cfa01dc5730075001e3728006800b001407e85d30fae263448a85710b3235f43a185dd008a24fa002c0050086001a002c00512ea1f5c4c6848b0ada0192003c00b002100160028007001631c447e803a800f001c00280450e86174c3ee8970800f1b3c3eb8005008a1d0c74787c4800b093c002800705de2612003c92b000e02d404e86e50129027604e8002816b014c072854901ed0256676900b01fa034c0674005849e02543eb8039000606a449585d3000e09b432c80050b05025604a815301e90256521893710f602d45a5810701fa025204ec1a9013a25a207bc1a91f0624fa07ac24f110600fc4c240f3876e2a8a078c4ad0661038e2e98be30ab503062e980c10ab503760858f1c81530c5c02940719fd62d7c4ce8a47113628b483088d6807f12ac14980e9015201c43f0803f057e04e40cf8c04815303a425582930af6007405482fd00061e4a054cbff048212ac14982c90151033655d8bbd146d032e5ca839700a502a6160914480ab12e487b81a900a9026630280cc8067292c1308ad4805717ac7b785d08023039468e802b01ca004439f803305b20cd44db4033802200cc4e485ed055a03f42e9843901ba02642fa8c6d221500462f682ad0272093c019802b01ca014c0658439015213e42ac835700221f3c2e7846c802306c4008849d07f2147a054c43901fa014c6a48f9706ee0262019c02b095a00ca04cc0e5035202ac07e85f50e861a7c62780e3106a02b46be405997ca06d42ac81990ce500ae004802b00a6016424d899f136a37d449540598056272407280fd015100ae197857901ca06a42f68053049e00ac3f78059027a0d2a015c0e906b600ac5218f83150d00ae0158759030d00ae04c8495005503be4e7855a81db014c24789cf12f1039600180e51b821bec29340e5800615e407e85ed00a6366418a80e501da181424785f50ee61d0a076ca7900a603f42f680030af2366418a848701cb29245a780fd1eca17c43a1870104b5038e2d785dd04da27d206ec49b00a5017602e805281b7150402940d7892e014a06ac42500a5027607e809c819b15b402b40b581fa02d2065c57b1122301c120882e80bb15042a48b6e80a7014c00e805d01aa014c065902303522a4450485090ada2b7202eca2500ba15b4590405d8bae01742ad86c30199035658f8a25164215b406a8a6500ba293c3198d9512b90356590850700a628942eb895d0e5a150c2b687dd0e661684126903b15c1032e30d861d0c1e18545ad895d164228945558211138902ae8048a4280a72c8c2e9805d01fa032c029855b1afe1d0c0228a8c80a72c8c05580530196162401c824f008a1d343308add019b30f44ae40b59f06096404a40ab9646014c59185d300ba032c58c80cd14c601143a1855b0b1203a446c80ab0169033652480fd00ba35fc7c180950b1206a407d80e9067a23640558b0c819703f42e9805d0ada1f746be87430bba011453240b580162c3201fc0390c4e))) (q (q (ReplayFast.packedGroup 6 0x7c0098093055a026a011c00b00061bac005800f003e000c16882af023e1e7c447402181b63aea00fc01300062edc010861d004a014400f832f0f3a08fc5d980c3077e0fc200fc0210c26002c011801f0f9e04dc010800301ce008c00f85e70c32003c005802902c608fc37980c909be02041db8038805300843098023003e000c5db80e70bce197c8c3402380421874007800b0829007e0058003004218745db80e7001e197c00f40218026008419783350006039c392823f021a02dc01140278006002c156402380121e02010c6cd0027003c0018449095e119c009889d0b7e138403140138026013407384670105005e00184490bce1f3c87180ee8027002c00786d908ce186c27e8503094e184422485590bce358c09e848121c60b9c1a880bb0981003e14c8a89000611242d8800b025e2a2407d80430dca000c04080130bae003c1398c1d013a06ac02a4013822e009c03680ed0a8616440b6400f8c0e002c02186e5022e1a82005c00b024a178c0018449001e018c064880d0da20c8c061823f22ad003e00e8003054e0a02005c5e3000641cc2a884e100b61854306861903c21f4c27e84ff0042003a001c003024a004c2a88151001631c42248089002e0b647ee83e114fa10e404080fb01960edc799888b1392052c045808f177a02aa00bc00300260494044855102a2002c00e825518e217ac2248335064613b427c912918ee110c01187f70056128414086190041004e00185eb001611242fd81e10c2a183430b86190efe453c3668f2700422f3410a40038016112400180170652458c0148017065e000c009800b1782129c313804f0dae04245ff85ff050d00a6197811706460ca40a98129076600a42708d0320ea0e7c0da811301a604ac07281ab1df100a6094803b0c0a04bc2ac80db1ace328c034807d17b1005e7ee82d9000617ac0058449002e00a4017861b0af2043c0f9846f021a461c09184e1010e07f40168080805f112400585eb00063f7400b85030a0a138453e8fdd00060434091822b02a20e2c0908585016100a630780c4802f1cfc0da810d03361844237400388920cd406e8e57002e002c00186e5021e01d430b86110c3e0204097811d08960ef401d81210b0a01c405283a7006d000e19a8029009a0b1472b800b023203ec023803b0c0a10e4094806f011a000a016c03b0c0a04642ac802d00cd004e00580131cae00c4020804d008e042c022802f084202cc158812d00d233c2022c0131cae002c03a81210b0a0ac407082551ed900be19a803b0c0a00bc00b8453023201141e084ad0af203c46e091a707e20a6c097840b01be32242c3806100a601fc18e81550da633bc6598ceb0c920a1203fcea51d92367c6af813080c33b3c03f8130808b10e40378ec519f2160c0a78661008900c60098029866a29f2009c01317822a9c030812908723c5a009c5eb00161124018810901d6004c01484e10e7e1b8a014c0290061022e76b8ed1093e39e2043c449017e03ca018c06100161124086808706821e7404581a9056200c402c408781f600ec302800b022e001403bc5d7177a160c05081050cc213d2030c449072201d454483290052203a022c68500c2038a019c097020e027a013c0f51485006e25880c10ae612ac25780a7010200cc2ea80cf096203043038133035201dc074801b008a009a03bc0a71cca02a4763407181fa021c07b82110145019e01d812908723d7c7de83a700cd018627a8100808b109c0564039887204a40a28f8e804f14f463d40158af601c406c82bd00ee1d8c1208027044e079c0408039007e0124022812f00761374303857b0b0a048400a856500c203fa013c0d90af60af403b876304820204038803f007204bc0248245008a162c00a8121010e03fc05185430b4217541c64015857a00ec1d28121074e38cc0b98015004e045203bc049000a06a413980390102048401d812f0d4618dc05280c080e3012425e8071017203642178699017a090401f8111010200e47358077173e00ec1fa8201098604842c28e371c22334c0a68e2d09f20c7c04883bd03b238cc1d38086829b0f3439086ff0d2501c606c842f007216140a684e3077a01c20a6c42f0af6140c74a831f077a107a06cc12f0ab2036c048c57b007e01240908585196222440888e3a80931bd4024801d024d01266df80fb057e189c02482f10e5e193425582bf02d60614313850f01221fbc86f822280931cbc32680d90c4e12ac2878bff0eaa012425241459f2a127c743402d81b603444bf8927028200b2035c53d028a01ac2f083ad02a501ae194904f00d6054c29e82ad01f101ae1978329028a14f4208843d01be03640a6806a82af45e41574153865221f20a2c32901b603444c440f9a09e04e475d8001028a35140a98f89081a0c0c3689013178211245bb847b01ce03e4173861518b5051682781391d76000409f81451a7e103418186d120262f0472b844916ee11ec33b8fe91a0602046a087250bdd014e19d805282ab0d74029415386d2014a0a7c37100a505261ba8052828b0d94029406980d2014a0a1c49100a505062148052827f0dec02940d18a9a014a018c5bd0061013e02780d0816712b4059413d8bce31a207ac42701ed01be2eb806f175501fe09e807f1b6a080c6de407f80fe081a077c19b04d101e607680ef00f2) (ReplayFast.packedGroup 5 0x6c0a18a388017000400440038002000c00581030046175c4ba824d05be01943614003802200040068921003a005c012801300d2000a006c5d5001a008200ec0010a5e002a006c00f140e09343048e8f1f71000e0008003005233ea005c011001a0084012801d001e01a4068800b0f3e33f200ec0010026009c001400b849a034400587a91c35003600e8017001e004400080130019007600080170046007424680010046026400f4029815e2e2430b86190069001e00386ec800717ec00140278c46000a012c5e30005008e0038aee8043001c50b401f800e2bfa00ec00715f1006e2ab800280333d1439940178d1a000a00ac5510005004e0a180d71695003e0078013130a1f5c495898d0ada336a009c0030096003c001862320e6262400989690ae600543eb8b72802b036c06a863b0aaa2632009c003000e188c8398989002215e425481bf0b0a32842028d37000225d4012814300be09547ba40118096000a007c00112e900360348c5f1879002e0348cce8013000c4ba804b0016002406a8b2b0006108431187088013000c003804b15de093406880090aa230f4363863b1196168a005c00715de09345a5814101ae192a004c003000e1a345a581411d5a1c4c76c4007803a000a002c103010a060a001c001000a00340038033001600240078015009200340038003012e027c09d811d062a046c0d482b8801f047400480490bae000c046400d800e000c0938bbc800f001c08180a6800f0024003803f0017000c5de8acd019a04742468056800f001c074807b016900260018009014e00142ea803b0c0a160c32c809522d602d2004c0030012029c06080b5001602d40028bbd01f60b0400d811d0baa00f4818816b026a00ec81e8080801316dc05a8003001a0024002400d816a002e07480070076084400240098c120042001c56d007500060058003055a003c005800117822a9c00f400198e2002c0068013001e00840848019001200043e382d30c1e005c02e40098016003c00c82d9025210e4224802102120024006804d004e3e5c637805880330084005800d001e000c27c84fb004600a40a9806b01f20aac00c8156805301cc3cf82ad1a8604fc7c940238016003c00184210252193415782d1023e3aec0a48f788043003406380098016003400780030892002424e879f055a0082006c00f00160d8c007800d0026002c00184490046395c0868093055a03ac010c1391c2a04bc2ac80208047002c0078027003f10e40948eb6801b1ddc005800f0012000c01d800d0046007c15784390eee04a407d8c6b0c0a01dc03c401f8016003c01180090006051c3ce81290872)) (q (ReplayFast.packedGroup 1 0x140054001801e00040018015148900062c88021049a141c0069067000216440108543049a141c006800719560024524856d00321682006c0010006) (ReplayFast.packedGroup 0 0x200440a1800a8003003c000801100d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28186 : (runProg 6 (evenMask 217) (s28186,get4 s28186 0) p28186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h56 h63 h64 h76 h80 h84 h87 h90 h93 h107 h108 h109 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s28186 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4376 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,(R (R Z5333 u90 90) u93 93),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R (R Z6328 u16 16) u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7094,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4919 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5487 u63 63) u109 109) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6600,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3498,(R Z7322 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z453 12),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u1 Z1674 1),(R (R Z5652 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6793,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3708,Z7513,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5174 u84 84) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1845,Z5976,Z1845,Z1845⟩,⟨(R u56 Z2826 56),Z6905,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R Z4108 u117 117),(R Z7743 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4464,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1116,(R Z5358 u90 90),Z1116,Z1116⟩,⟨Z2030,Z6400,Z2030,Z2030⟩,⟨(R u126 (R Z3210 u122 122) 126),(R Z7135 u28 28),(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨Z293,Z4954,Z293,Z293⟩,⟨Z1392,(R Z5522 u93 93),Z1392,Z1392⟩,⟨(R Z2316 u46 46),Z6680,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3566,(R (R (R Z7434 u16 16) u28 28) u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z5078 u84 84) u90 90),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u114 Z1744 114),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2649,(R Z6814 u108 108),Z2649,Z2649⟩,⟨Z3784,Z7581,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z853 65),Z5210,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z6052,Z1871,Z1871⟩,⟨(R (R u56 Z2900 56) u64 64),(R (R Z6940 u16 16) u80 80),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨(R Z4182 u84 84),Z7798,(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4562,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),(R Z5398 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2081 u120 120),Z6460,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3352,(R (R (R Z7192 u16 16) u28 28) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u126 Z1546 126),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z6733 u16 16) u80 80),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3614,(R (R Z7459 u16 16) u80 80),Z3614,Z3614⟩⟩,⟨⟨Z615,(R (R Z5104 u84 84) u93 93),Z615,Z615⟩,⟨Z1788,(R (R Z5752 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u56 Z2672 56),(R Z6842 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3858,(R Z7614 u108 108),Z3858,Z3858⟩⟩,⟨⟨Z943,Z5253,Z943,Z943⟩,⟨Z1924,Z6180,Z1924,Z1924⟩,⟨(R u121 Z2956 121),Z6990,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4228,(R Z7844 u108 108),Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4707 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1242 57),Z5447,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2162 u46 46),Z6524,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3427,(R Z7252 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z387,(R Z5008 u117 117),Z387,Z387⟩,⟨Z1633,(R (R Z5597 u63 63) u127 127),Z1633,Z1633⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6757,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3653,(R (R (R Z7485 u16 16) u80 80) u108 108),Z3653,Z3653⟩⟩,⟨⟨Z683,(R (R Z5140 u84 84) u109 109),Z683,Z683⟩,⟨Z1824,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1824,Z1824⟩,⟨Z2735,Z6867,Z2735,Z2735⟩,⟨Z3881,(R Z7683 u108 108),Z3881,Z3881⟩⟩,⟨⟨Z989,(R Z5308 u117 117),Z989,Z989⟩,⟨Z1962,Z6252,Z1962,Z1962⟩,⟨(R u121 Z3046 121),Z7055,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4284 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4391 u93 93) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1083,(R Z5340 u90 90),Z1083,Z1083⟩,⟨(R u7 Z1997 7),(R (R Z6344 u16 16) u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7102,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4925,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1370,(R Z5499 u117 117),Z1370,Z1370⟩,⟨Z2253,Z6628,Z2253,Z2253⟩,⟨Z3509,(R Z7360 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z473,(R Z5062 u84 84),Z473,Z473⟩,⟨(R u65 Z1695 65),(R (R Z5662 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2619,Z6799,Z2619,Z2619⟩,⟨Z3715,(R Z7518 u108 108),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1851,(R Z5992 u28 28),Z1851,Z1851⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6920,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨(R (R Z4119 u63 63) u127 127),(R (R Z7750 u28 28) u108 108),(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4474,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,(R Z5368 u90 90),Z1125,Z1125⟩,⟨(R u56 Z2047 56),Z6416,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7147,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z297,Z4959,Z297,Z297⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5530 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2388 126),(R Z6696 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3572,(R (R Z7439 u16 16) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5086 u84 84) u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u114 Z1752 114),Z5715,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2656,Z6820,Z2656,Z2656⟩,⟨Z3803,Z7587,Z3803,Z3803⟩⟩,⟨⟨Z864,Z5220,Z864,Z864⟩,⟨Z1885,Z6076,Z1885,Z1885⟩,⟨(R u57 Z2938 57),Z6952,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7808 u108 108),(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4636 u109 109) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u56 Z1195 56),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6476,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3375,(R (R Z7201 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z335 7),Z4984,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1577 u63 63),(R (R Z5568 u93 93) u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6738 u28 28),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3618,(R (R Z7467 u16 16) u80 80),Z3618,Z3618⟩⟩,⟨⟨Z625,(R (R (R Z5111 u84 84) u93 93) u117 117),Z625,Z625⟩,⟨(R u107 Z1796 107),Z5769,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u56 Z2683 56),(R Z6846 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3862,(R Z7628 u108 108),Z3862,Z3862⟩⟩,⟨⟨(R Z967 u84 84),(R Z5264 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,(R Z6196 u28 28),Z1931,Z1931⟩,⟨(R u121 Z2960 121),(R Z6996 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4731 u63 63) u127 127),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5457,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6548 u28 28),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3437,(R Z7274 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z418 65),Z5016,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1643,Z5610,Z1643,Z1643⟩,⟨(R u121 Z2548 121),Z6772,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,Z7494,Z3665,Z3665⟩⟩,⟨⟨(R Z700 u80 80),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1828,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1828,Z1828⟩,⟨Z2744,(R Z6879 u108 108),Z2744,Z2744⟩,⟨Z4056,(R (R Z7693 u28 28) u108 108),Z4056,Z4056⟩⟩,⟨⟨Z1032,(R Z5316 u90 90),Z1032,Z1032⟩,⟨Z1971,Z6268,Z1971,Z1971⟩,⟨(R u121 Z3059 121),(R (R Z7070 u16 16) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4414 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1098 u30 30),(R Z5345 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2013 71),Z6359,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3198 126),Z7106,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z268,(R Z4939 u90 90),Z268,Z268⟩,⟨Z1375,(R Z5509 u93 93),Z1375,Z1375⟩,⟨(R u12 Z2257 12),Z6648,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3521,(R (R (R Z7401 u16 16) u28 28) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5069 u84 84) u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),(R Z5680 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2630,Z6806,Z2630,Z2630⟩,⟨Z3739,(R Z7529 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u1 Z817 1),(R Z5193 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1860,Z6012,Z1860,Z1860⟩,⟨(R u56 Z2884 56),Z6930,(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨(R Z4124 u84 84),(R Z7757 u28 28),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),(R Z5375 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2067,Z6432,Z2067,Z2067⟩,⟨Z3322,Z7158,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4965 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5541 u63 63) u93 93) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2394 126),Z6712,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3591,(R (R (R Z7444 u16 16) u28 28) u80 80),Z3591,Z3591⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),(R Z5091 u84 84),(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨Z1756,Z5733,Z1756,Z1756⟩,⟨Z2660,Z6832,Z2660,Z2660⟩,⟨Z3826,(R Z7601 u108 108),Z3826,Z3826⟩⟩,⟨⟨(R u114 Z897 114),(R Z5233 u93 93),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1895,Z6100,Z1895,Z1895⟩,⟨(R u57 Z2942 57),Z6964,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4196,Z7822,Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1222,(R Z5420 u93 93),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6492,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3384,Z7216,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z341 7),Z4991,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z5580 u63 63) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6746,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3633,(R (R Z7474 u16 16) u80 80),Z3633,Z3633⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5119 u84 84) u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u107 Z1808 107),(R (R Z5788 u63 63) u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u114 Z2694 114),(R Z6852 u108 108),(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3868,Z7636,Z3868,Z3868⟩⟩,⟨⟨Z973,Z5275,Z973,Z973⟩,⟨(R Z1945 u46 46),Z6216,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7036,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4906 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1312 u28 28),(R (R Z5463 u63 63) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6560 u28 28),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3446,(R (R Z7294 u16 16) u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z427 65),(R Z5029 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1656 u80 80),(R Z5625 u109 109),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u114 Z2592 114),(R (R (R Z6783 u16 16) u28 28) u80 80),(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨Z3671,Z7500,Z3671,Z3671⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5153 u84 84) u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1833,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1833,Z1833⟩,⟨(R u62 Z2781 62),Z6887,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨(R Z4066 u93 93),(R Z7723 u108 108),(R Z4066 u93 93),(R Z4066 u93 93)⟩⟩,⟨⟨Z1046,(R Z5322 u90 90),Z1046,Z1046⟩,⟨Z1975,(R (R Z6296 u16 16) u80 80),Z1975,Z1975⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7076 u16 16) u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1107,(R Z5352 u90 90),Z1107,Z1107⟩,⟨(R u71 Z2021 71),Z6376,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3203 126),(R Z7124 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z287,(R (R Z4948 u90 90) u117 117),Z287,Z287⟩,⟨Z1388,(R Z5516 u93 93),Z1388,Z1388⟩,⟨(R u12 Z2261 12),Z6664,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3545,(R (R Z7414 u16 16) u80 80),Z3545,Z3545⟩⟩,⟨⟨Z493,(R (R (R Z5074 u84 84) u90 90) u93 93),Z493,Z493⟩,⟨Z1734,(R Z5689 u117 117),Z1734,Z1734⟩,⟨Z2642,Z6810,Z2642,Z2642⟩,⟨Z3760,Z7571,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z845 65),(R Z5201 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1867,Z6028,Z1867,Z1867⟩,⟨(R u56 Z2891 56),(R (R Z6934 u16 16) u80 80),(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨(R Z4142 u84 84),(R (R Z7764 u28 28) u108 108),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4536,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2077 u120 120),Z6448,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3333,(R Z7168 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4971 u93 93) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1470 u30 30),(R (R Z5547 u93 93) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2425 u63 63),Z6719,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3596,(R (R (R (R Z7449 u16 16) u28 28) u80 80) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z603,(R Z5097 u84 84),Z603,Z603⟩,⟨Z1765,(R Z5743 u117 117),Z1765,Z1765⟩,⟨Z2664,Z6838,Z2664,Z2664⟩,⟨Z3830,(R Z7608 u108 108),Z3830,Z3830⟩⟩,⟨⟨Z926,(R (R Z5246 u63 63) u127 127),Z926,Z926⟩,⟨(R Z1920 u117 117),(R Z6155 u108 108),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2947 57),Z6980,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4214,(R Z7827 u108 108),Z4214,Z4214⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4671 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5427 u93 93) u117 117),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R Z2157 u46 46),Z6508,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3390,(R Z7238 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z364 71),(R Z4998 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1606,(R Z5590 u109 109),Z1606,Z1606⟩,⟨(R (R Z2506 u80 80) u108 108),Z6751,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3645,(R (R Z7481 u16 16) u80 80),Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5127 u84 84),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1820,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1820,Z1820⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6859 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3876,(R Z7650 u28 28),Z3876,Z3876⟩⟩,⟨⟨Z980,(R (R (R Z5291 u63 63) u109 109) u127 127),Z980,Z980⟩,⟨Z1951,(R (R Z6236 u16 16) u80 80),Z1951,Z1951⟩,⟨Z3018,Z7041,Z3018,Z3018⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨Z194,(R Z4911 u84 84),Z194,Z194⟩,⟨Z1358,(R (R Z5472 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u107 Z2232 107),Z6580,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3456,(R (R Z7302 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z436,(R Z5038 u117 117),Z436,Z436⟩,⟨(R u1 Z1663 1),(R (R Z5637 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 Z2602 114),(R (R Z6788 u16 16) u80 80),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3689,Z7507,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1837,Z5960,Z1837,Z1837⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6893,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,⟨Z4082,(R (R Z7737 u28 28) u108 108),Z4082,Z4082⟩⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R (R Z5328 u90 90) u93 93),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u7 Z1984 7),(R (R (R Z6312 u16 16) u28 28) u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3115,(R (R Z7081 u16 16) u80 80),Z3115,Z3115⟩,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4382 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,(R (R Z5335 u90 90) u93 93),Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R (R Z6332 u16 16) u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3124,Z7096,Z3124,Z3124⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1365 u28 28),Z5489,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6604,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3501,Z7325,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z5056 u63 63) u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u65 Z1689 65),Z5658,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6794,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3710,Z7515,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z745 71),(R Z5176 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1847,Z5980,Z1847,Z1847⟩,⟨(R u56 Z2828 56),Z6906,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z4114,(R (R Z7744 u28 28) u108 108),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4466 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1118,(R Z5361 u90 90),Z1118,Z1118⟩,⟨Z2041,Z6404,Z2041,Z2041⟩,⟨(R u126 Z3302 126),(R Z7136 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z294,Z4955,Z294,Z294⟩,⟨Z1393,(R (R Z5524 u93 93) u109 109),Z1393,Z1393⟩,⟨(R Z2318 u46 46),Z6681,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3568,(R (R Z7435 u16 16) u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u107 Z535 107),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u114 Z1746 114),(R (R Z5707 u63 63) u127 127),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2651,Z6816,Z2651,Z2651⟩,⟨Z3787,Z7582,Z3787,Z3787⟩⟩,⟨⟨(R u65 Z854 65),Z5211,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1874,Z6056,Z1874,Z1874⟩,⟨(R (R u56 Z2903 56) u64 64),(R (R (R Z6942 u16 16) u80 80) u108 108),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,⟨(R Z4184 u84 84),(R Z7799 u108 108),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4576 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2082 u120 120),Z6464,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3353,(R (R Z7193 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z331 71),Z4979,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1553,(R (R Z5564 u93 93) u109 109),Z1553,Z1553⟩,⟨Z2454,Z6734,Z2454,Z2454⟩,⟨Z3615,(R (R Z7461 u16 16) u80 80),Z3615,Z3615⟩⟩,⟨⟨Z620,(R (R Z5105 u84 84) u93 93),Z620,Z620⟩,⟨(R Z1790 u43 43),(R Z5761 u109 109),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2673 56),(R Z6843 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3859,Z7617,Z3859,Z3859⟩⟩,⟨⟨Z958,Z5256,Z958,Z958⟩,⟨Z1925,Z6188,Z1925,Z1925⟩,⟨(R u121 Z2957 121),(R Z6993 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4234,(R Z7845 u108 108),Z4234,Z4234⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4708 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5450 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2167,Z6532,Z2167,Z2167⟩,⟨Z3428,(R Z7255 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5011 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1634,Z5601,Z1634,Z1634⟩,⟨(R u121 (R u114 Z2541 114) 121),(R (R Z6764 u16 16) u80 80),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3656,(R (R Z7488 u16 16) u80 80),Z3656,Z3656⟩⟩,⟨⟨Z684,(R Z5141 u84 84),Z684,Z684⟩,⟨Z1825,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1825,Z1825⟩,⟨Z2740,Z6868,Z2740,Z2740⟩,⟨(R Z3918 u93 93),Z7687,(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩,⟨⟨(R Z992 u28 28),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1963,(R Z6255 u28 28),Z1963,Z1963⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7058 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4296 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4392 u93 93) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1086,(R Z5341 u90 90),Z1086,Z1086⟩,⟨(R u71 Z2007 71),(R (R Z6345 u16 16) u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7103 u108 108),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z247,Z4927,Z247,Z247⟩,⟨Z1372,(R (R Z5502 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2254,Z6632,Z2254,Z2254⟩,⟨Z3512,(R Z7393 u108 108),Z3512,Z3512⟩⟩,⟨⟨Z484,(R Z5063 u84 84),Z484,Z484⟩,⟨(R u65 Z1698 65),(R Z5664 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2620,(R Z6802 u108 108),Z2620,Z2620⟩,⟨Z3733,Z7520,Z3733,Z3733⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5188 u84 84) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1854,Z5996,Z1854,Z1854⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6922 u28 28),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨(R (R Z4120 u63 63) u127 127),(R Z7752 u28 28),(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4486,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1126,(R (R Z5369 u90 90) u117 117),Z1126,Z1126⟩,⟨Z2052,Z6420,Z2052,Z2052⟩,⟨Z3317,(R Z7148 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z298,Z4961,Z298,Z298⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5531 u63 63) u93 93) u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2390 126),(R Z6699 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3574,(R (R (R Z7440 u16 16) u80 80) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u12 Z550 12),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1753,(R (R Z5716 u63 63) u127 127),Z1753,Z1753⟩,⟨Z2657,Z6822,Z2657,Z2657⟩,⟨Z3805,(R (R Z7593 u28 28) u108 108),Z3805,Z3805⟩⟩,⟨⟨Z875,(R (R Z5221 u63 63) u127 127),Z875,Z875⟩,⟨Z1888,Z6081,Z1888,Z1888⟩,⟨(R u57 Z2939 57),Z6954,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4190 u90 90),Z7810,(R Z4190 u90 90),(R Z4190 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4644 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u56 Z1197 56),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2117 121),(R Z6480 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3378,Z7203,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z337 7),(R Z4987 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1578 u63 63),(R Z5570 u93 93),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2482,Z6739,Z2482,Z2482⟩,⟨Z3619,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5113 u84 84) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1797,(R (R Z5773 u63 63) u127 127),Z1797,Z1797⟩,⟨(R u56 Z2684 56),(R Z6847 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3863,(R Z7629 u108 108),Z3863,Z3863⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z5266,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1934,Z6200,Z1934,Z1934⟩,⟨(R u121 Z2961 121),(R Z6999 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4246⟩⟩,⟨⟨⟨Z164,(R (R Z4732 u63 63) u127 127),Z164,Z164⟩,⟨Z1296,Z5459,Z1296,Z1296⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6549 u28 28),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3439,Z7275,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z421 65),(R Z5017 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1650,(R Z5613 u117 117),Z1650,Z1650⟩,⟨(R u114 Z2587 114),(R (R Z6779 u16 16) u80 80),(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3666,Z7496,Z3666,Z3666⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5149 u84 84) u109 109),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1829,(R (R Z5852 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2772,(R Z6880 u108 108),Z2772,Z2772⟩,⟨(R Z4058 u90 90),(R Z7695 u28 28),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩,⟨⟨Z1038,(R Z5317 u90 90),Z1038,Z1038⟩,⟨Z1972,Z6272,Z1972,Z1972⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7071 u16 16) u80 80),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R (R (R Z4312 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4416 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1100 u30 30),(R Z5347 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2016 71),Z6360,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3199 126),Z7107,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z269,(R Z4940 u90 90),Z269,Z269⟩,⟨Z1376,(R Z5511 u93 93),Z1376,Z1376⟩,⟨(R u12 Z2258 12),Z6652,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3522,(R (R (R Z7407 u16 16) u80 80) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5071 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1704 65),(R Z5685 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z6807,Z2632,Z2632⟩,⟨Z3754,(R Z7562 u108 108),Z3754,Z3754⟩⟩,⟨⟨(R u1 Z823 1),(R Z5196 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1863,(R Z6016 u108 108),Z1863,Z1863⟩,⟨(R u56 Z2885 56),Z6931,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨(R (R Z4128 u84 84) u90 90),(R (R Z7759 u28 28) u108 108),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4508,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),(R Z5377 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2069,(R Z6436 u108 108),Z2069,Z2069⟩,⟨Z3325,Z7162,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z318 71),(R Z4966 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1461,(R (R Z5543 u93 93) u109 109),Z1461,Z1461⟩,⟨(R Z2396 u109 109),(R (R Z6716 u16 16) u80 80),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3593,(R (R (R Z7445 u16 16) u28 28) u80 80),Z3593,Z3593⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R Z5092 u84 84),(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨(R u114 Z1757 114),(R Z5734 u117 117),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2661,Z6834,Z2661,Z2661⟩,⟨Z3827,Z7603,Z3827,Z3827⟩⟩,⟨⟨(R u114 Z909 114),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1897,(R (R Z6112 u16 16) u80 80),Z1897,Z1897⟩,⟨(R u57 Z2943 57),(R Z6972 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4200 u93 93),(R Z7823 u108 108),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4648 u63 63) u109 109) u127 127),Z88,Z88⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5421 u93 93),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2136,(R Z6496 u28 28),Z2136,Z2136⟩,⟨Z3385,(R Z7217 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z344 7),Z4992,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6747,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3635,(R (R (R Z7475 u16 16) u80 80) u108 108),Z3635,Z3635⟩⟩,⟨⟨Z652,(R (R Z5123 u84 84) u117 117),Z652,Z652⟩,⟨Z1814,(R Z5818 u109 109),Z1814,Z1814⟩,⟨(R u114 Z2695 114),Z6854,(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3873,(R Z7639 u108 108),Z3873,Z3873⟩⟩,⟨⟨Z974,(R (R Z5276 u63 63) u127 127),Z974,Z974⟩,⟨(R Z1948 u46 46),Z6224,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7037,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4907 u84 84) u93 93),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5465 u109 109),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),(R Z6564 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3451,(R (R Z7295 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z428 65),(R Z5034 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1657 u80 80),(R Z5630 u109 109),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u114 Z2596 114),(R (R Z6784 u16 16) u80 80),(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3672,Z7501,Z3672,Z3672⟩⟩,⟨⟨Z705,(R Z5155 u84 84),Z705,Z705⟩,⟨Z1834,Z5918,Z1834,Z1834⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6889,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨(R Z4068 u93 93),(R Z7728 u108 108),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨Z1047,(R Z5325 u90 90),Z1047,Z1047⟩,⟨Z1976,(R (R Z6300 u16 16) u80 80),Z1976,Z1976⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R (R Z7078 u16 16) u80 80) u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4340 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4422,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,(R Z5353 u90 90),Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z6380,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3207 126),Z7126,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z288,(R Z4950 u90 90),Z288,Z288⟩,⟨Z1389,(R Z5519 u93 93),Z1389,Z1389⟩,⟨(R u12 Z2262 12),Z6669,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3550,(R (R (R Z7419 u16 16) u80 80) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z5075 u84 84) u90 90),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1735 u50 50),Z5691,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2645,Z6811,Z2645,Z2645⟩,⟨Z3762,Z7577,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5204 u90 90) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1868 u108 108),Z6036,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2894 56),(R (R Z6935 u16 16) u80 80),(R u56 Z2894 56),(R u56 Z2894 56)⟩,⟨(R Z4144 u84 84),(R Z7766 u28 28),(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4540 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1143 7),(R (R Z5390 u90 90) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2078,Z6452,Z2078,Z2078⟩,⟨Z3335,Z7172,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z324 71),(R Z4972 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1472 u30 30),(R Z5549 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6720,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3609,(R (R (R Z7451 u16 16) u28 28) u80 80),Z3609,Z3609⟩⟩,⟨⟨Z605,(R (R Z5098 u84 84) u117 117),Z605,Z605⟩,⟨Z1768,(R (R Z5746 u63 63) u127 127),Z1768,Z1768⟩,⟨Z2665,(R Z6839 u28 28),Z2665,Z2665⟩,⟨Z3833,Z7611,Z3833,Z3833⟩⟩,⟨⟨Z938,Z5247,Z938,Z938⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6156 u108 108),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2948 57),(R Z6982 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4215,(R Z7828 u108 108),Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4672 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5429 u93 93),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R Z2159 u46 46),Z6512,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3422,Z7241,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z366 71),Z5000,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5591,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6753,Z2507,Z2507⟩,⟨Z3647,(R (R Z7482 u16 16) u80 80),Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5136 u84 84),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1821,(R (R Z5828 u109 109) u117 117),Z1821,Z1821⟩,⟨Z2723,Z6861,Z2723,Z2723⟩,⟨Z3877,(R Z7651 u28 28),Z3877,Z3877⟩⟩,⟨⟨Z982,(R Z5294 u117 117),Z982,Z982⟩,⟨Z1954,Z6244,Z1954,Z1954⟩,⟨(R u57 Z3020 57),Z7044,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4270 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4914 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1359,(R Z5481 u109 109),Z1359,Z1359⟩,⟨(R u107 Z2233 107),Z6584,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3458,(R (R (R Z7303 u16 16) u80 80) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z440,Z5040,Z440,Z440⟩,⟨(R u1 Z1666 1),Z5645,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u114 Z2605 114),(R (R (R Z6789 u16 16) u80 80) u108 108),(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3690,(R Z7508 u108 108),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5170 u84 84) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1838,Z5964,Z1838,Z1838⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6895,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨Z4084,(R Z7739 u28 28),Z4084,Z4084⟩⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5329 u90 90) u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1986 7),(R (R Z6316 u16 16) u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7082,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4383 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1079,(R (R Z5338 u90 90) u93 93),Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R (R (R Z6336 u16 16) u80 80) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7099,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4921 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1366 u28 28),(R Z5490 u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6616 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3503,(R Z7333 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z458,(R Z5058 u84 84),Z458,Z458⟩,⟨(R u65 Z1692 65),(R Z5659 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u114 Z2612 114) u122 122),Z6795,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3712,Z7516,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1848,Z5984,Z1848,Z1848⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6913 u108 108),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z4116,(R Z7746 u28 28),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4467 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1123,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1123,Z1123⟩,⟨(R u56 Z2042 56),Z6408,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3303 126),(R Z7141 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z295,Z4956,Z295,Z295⟩,⟨Z1427,(R Z5525 u93 93),Z1427,Z1427⟩,⟨(R Z2320 u46 46),Z6688,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3569,(R (R Z7436 u16 16) u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z5081 u84 84) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1749,Z5712,Z1749,Z1749⟩,⟨Z2652,Z6817,Z2652,Z2652⟩,⟨Z3789,(R Z7584 u108 108),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z856 65),Z5215,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,Z6060,Z1876,Z1876⟩,⟨(R (R u56 Z2904 56) u64 64),(R (R Z6944 u16 16) u80 80),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,⟨(R (R (R Z4186 u63 63) u84 84) u127 127),Z7800,(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4587 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1182,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1182,Z1182⟩,⟨Z2083,Z6468,Z2083,Z2083⟩,⟨Z3372,(R (R (R Z7198 u16 16) u80 80) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4981,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1554,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1554,Z1554⟩,⟨Z2459,Z6735,Z2459,Z2459⟩,⟨Z3616,(R (R Z7463 u16 16) u80 80),Z3616,Z3616⟩⟩,⟨⟨Z621,(R (R Z5108 u84 84) u93 93),Z621,Z621⟩,⟨(R Z1791 u43 43),(R (R Z5764 u109 109) u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2675,(R (R Z6844 u28 28) u108 108),Z2675,Z2675⟩,⟨Z3860,Z7622,Z3860,Z3860⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5257 u63 63) u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1928,Z6192,Z1928,Z1928⟩,⟨(R u121 Z2958 121),(R Z6994 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4236,Z7848,Z4236,Z4236⟩⟩⟩,⟨⟨⟨Z141,(R Z4716 u117 117),Z141,Z141⟩,⟨(R u121 Z1276 121),(R (R Z5453 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,(R Z6536 u28 28),Z2171,Z2171⟩,⟨Z3433,(R Z7261 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z398 1),(R Z5013 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1637,(R Z5604 u117 117),Z1637,Z1637⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6769 u28 28),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3661,Z7490,Z3661,Z3661⟩⟩,⟨⟨Z695,(R (R Z5144 u84 84) u117 117),Z695,Z695⟩,⟨Z1826,Z5845,Z1826,Z1826⟩,⟨Z2741,(R Z6874 u108 108),Z2741,Z2741⟩,⟨Z3966,(R Z7688 u28 28),Z3966,Z3966⟩⟩,⟨⟨(R Z996 u28 28),(R (R Z5312 u63 63) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1966,Z6260,Z1966,Z1966⟩,⟨(R u121 Z3048 121),(R (R Z7068 u16 16) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4404 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,(R Z5342 u90 90),Z1088,Z1088⟩,⟨(R u71 Z2010 71),(R (R Z6348 u16 16) u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3195 126),Z7104,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z265,(R Z4937 u90 90),Z265,Z265⟩,⟨Z1373,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1373,Z1373⟩,⟨(R u12 Z2255 12),Z6636,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3517,(R (R Z7398 u16 16) u80 80),Z3517,Z3517⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5065 u84 84) u109 109),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1700 65),(R Z5668 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z6804,Z2623,Z2623⟩,⟨Z3737,Z7521,Z3737,Z3737⟩⟩,⟨⟨Z811,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z811,Z811⟩,⟨Z1856,Z6004,Z1856,Z1856⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6925,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R Z4122 u84 84),(R Z7753 u28 28),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4488,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1127,(R Z5371 u90 90),Z1127,Z1127⟩,⟨Z2058,Z6424,Z2058,Z2058⟩,⟨Z3318,Z7151,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z305 7),(R Z4962 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5538 u93 93) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2391 126),(R Z6700 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3577,(R (R Z7442 u16 16) u80 80),Z3577,Z3577⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5088 u84 84) u93 93),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u114 Z1754 114),(R (R Z5728 u109 109) u117 117),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2658,(R Z6829 u28 28),Z2658,Z2658⟩,⟨Z3806,(R Z7595 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z885,(R (R Z5227 u93 93) u109 109),Z885,Z885⟩,⟨Z1893,Z6084,Z1893,Z1893⟩,⟨(R u57 Z2940 57),(R Z6955 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4191 u90 90),(R Z7812 u108 108),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4645 u63 63) u109 109) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 Z1200 56),(R Z5418 u93 93),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 Z2119 121),Z6484,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3380,Z7204,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z338 7),Z4989,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1579 u63 63),(R (R (R Z5571 u63 63) u93 93) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2488,Z6741,Z2488,Z2488⟩,⟨Z3620,(R (R Z7472 u16 16) u80 80),Z3620,Z3620⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u107 Z1799 107),(R (R Z5782 u63 63) u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2685 56),Z6849,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3864,Z7632,Z3864,Z3864⟩⟩,⟨⟨(R Z969 u87 87),Z5270,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1937,Z6208,Z1937,Z1937⟩,⟨(R u121 Z2962 121),(R Z7032 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4248⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4904 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5460 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6551 u28 28),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3443,(R Z7288 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z422 65),Z5019,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1653 u80 80),Z5615,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u114 Z2589 114),(R (R Z6780 u16 16) u80 80),(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3668,(R Z7497 u108 108),Z3668,Z3668⟩⟩,⟨⟨(R Z702 u80 80),(R Z5150 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1830,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1830,Z1830⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6883,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨(R Z4060 u90 90),(R Z7696 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨Z1041,(R (R Z5319 u90 90) u109 109),Z1041,Z1041⟩,⟨Z1973,Z6284,Z1973,Z1973⟩,⟨Z3071,(R (R (R Z7072 u16 16) u28 28) u80 80),Z3071,Z3071⟩,(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4418 u63 63) u93 93) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1103,(R Z5350 u90 90),Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R Z6364 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3201 126),(R Z7108 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z270,(R Z4945 u90 90),Z270,Z270⟩,⟨Z1381,(R (R Z5513 u93 93) u109 109),Z1381,Z1381⟩,⟨Z2259,Z6656,Z2259,Z2259⟩,⟨Z3524,(R (R Z7412 u16 16) u80 80),Z3524,Z3524⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1712,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1712,Z1712⟩,⟨Z2635,(R Z6808 u28 28),Z2635,Z2635⟩,⟨Z3756,Z7566,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z840 65),(R Z5197 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1865 u108 108),Z6020,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2888 56),(R (R Z6932 u16 16) u80 80),(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨(R (R Z4136 u84 84) u93 93),(R Z7760 u28 28),(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4510 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),(R (R Z5378 u90 90) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,Z6440,Z2071,Z2071⟩,⟨Z3326,(R Z7163 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z319 71),(R Z4968 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1464,(R Z5544 u93 93),Z1464,Z1464⟩,⟨Z2401,Z6717,Z2401,Z2401⟩,⟨Z3594,(R (R (R Z7447 u16 16) u28 28) u80 80),Z3594,Z3594⟩⟩,⟨⟨Z599,(R (R Z5094 u84 84) u109 109),Z599,Z599⟩,⟨(R u114 Z1758 114),Z5736,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2662,(R Z6835 u108 108),Z2662,Z2662⟩,⟨Z3828,Z7605,Z3828,Z3828⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5243 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z6131 u28 28),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u57 Z2944 57),Z6975,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4206,Z7824,Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4656,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5423 u93 93) u109 109),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2140,Z6500,Z2140,Z2140⟩,⟨Z3386,(R Z7223 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z361 71),(R Z4994 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R (R Z5586 u63 63) u93 93) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2504 u80 80),(R (R Z6749 u16 16) u80 80),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3642,(R (R (R Z7479 u16 16) u80 80) u108 108),Z3642,Z3642⟩⟩,⟨⟨Z657,(R Z5125 u84 84),Z657,Z657⟩,⟨Z1818,(R (R Z5819 u109 109) u117 117),Z1818,Z1818⟩,⟨Z2700,Z6856,Z2700,Z2700⟩,⟨Z3874,Z7641,Z3874,Z3874⟩⟩,⟨⟨Z976,(R Z5285 u109 109),Z976,Z976⟩,⟨(R Z1949 u46 46),Z6228,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7038 u16 16) u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4258 u90 90) u93 93)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4908 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1341,Z5466,Z1341,Z1341⟩,⟨(R u107 Z2228 107),Z6572,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3452,(R (R (R Z7297 u16 16) u28 28) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1658 u80 80),(R (R (R Z5631 u63 63) u109 109) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u114 Z2598 114),(R (R Z6785 u16 16) u80 80),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3675,Z7504,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1835,Z5930,Z1835,Z1835⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6890,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z4072,(R Z7729 u108 108),Z4072,Z4072⟩⟩,⟨⟨Z1049,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1049,Z1049⟩,⟨Z1977,(R (R Z6304 u16 16) u80 80),Z1977,Z1977⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z7079 u16 16) u80 80),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4431,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1113,(R (R Z5355 u90 90) u109 109),Z1113,Z1113⟩,⟨(R u71 Z2023 71),Z6384,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3208 126),Z7127,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z289,(R (R (R Z4951 u63 63) u90 90) u127 127),Z289,Z289⟩,⟨Z1390,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1390,Z1390⟩,⟨Z2308,Z6672,Z2308,Z2308⟩,⟨Z3563,(R (R Z7421 u16 16) u80 80),Z3563,Z3563⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z5076 u84 84) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1737 u50 50),(R (R Z5692 u63 63) u127 127),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2646,Z6812,Z2646,Z2646⟩,⟨Z3763,(R Z7578 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z849 65),(R Z5206 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1869 u108 108),(R (R Z6044 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2897 56),(R (R (R Z6936 u16 16) u28 28) u80 80),(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨(R Z4172 u84 84),(R Z7768 u28 28),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4546,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1145 7),(R (R Z5392 u90 90) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2079 u120 120),(R Z6455 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3337,(R Z7178 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4975 u93 93) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u126 Z1541 126),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2432 107),Z6722,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3610,(R (R (R Z7452 u16 16) u28 28) u80 80),Z3610,Z3610⟩⟩,⟨⟨Z606,(R Z5100 u84 84),Z606,Z606⟩,⟨Z1771,(R Z5748 u117 117),Z1771,Z1771⟩,⟨Z2666,(R Z6840 u28 28),Z2666,Z2666⟩,⟨Z3835,Z7612,Z3835,Z3835⟩⟩,⟨⟨Z940,Z5248,Z940,Z940⟩,⟨(R (R Z1922 u109 109) u117 117),Z6172,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2954 121),Z6985,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4216,Z7835,Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4696 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1235,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1235,Z1235⟩,⟨Z2160,Z6515,Z2160,Z2160⟩,⟨Z3424,(R Z7244 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5001 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5594 u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R Z6754 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,(R (R (R Z7483 u16 16) u80 80) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5137 u63 63) u84 84) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1822,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1822,Z1822⟩,⟨Z2729,Z6864,Z2729,Z2729⟩,⟨Z3878,Z7672,Z3878,Z3878⟩⟩,⟨⟨Z983,Z5296,Z983,Z983⟩,⟨Z1957,Z6245,Z1957,Z1957⟩,⟨(R u57 Z3022 57),Z7046,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4916 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1362 u28 28),(R Z5483 u109 109),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6592,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3488,(R (R Z7305 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z447,(R (R Z5041 u63 63) u127 127),Z447,Z447⟩,⟨(R u1 Z1669 1),(R Z5648 u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R u114 Z2607 114) u122 122),(R (R Z6791 u16 16) u80 80),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3691,Z7510,Z3691,Z3691⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1839,Z5968,Z1839,Z1839⟩,⟨(R u126 Z2818 126),Z6896,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4092 u109 109),(R Z7741 u28 28),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5330 u90 90) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),(R (R Z6320 u16 16) u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3119 u122 122),Z7083,(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R (R Z4367 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4384 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127),Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R (R Z6340 u16 16) u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7101,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4922,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1368,(R (R Z5493 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u107 Z2241 107),Z6620,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3505,(R Z7357 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z459,(R Z5061 u84 84),Z459,Z459⟩,⟨(R u65 Z1694 65),Z5661,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z6796 u28 28),Z2613,Z2613⟩,⟨Z3713,Z7517,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5183 u84 84) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1850,Z5988,Z1850,Z1850⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6919,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨(R (R Z4118 u63 63) u127 127),(R Z7749 u28 28),(R (R Z4118 u63 63) u127 127),(R (R Z4118 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4468 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,(R Z5366 u90 90),Z1124,Z1124⟩,⟨(R u56 Z2044 56),(R Z6412 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3306 126),Z7146,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z296,(R Z4958 u109 109),Z296,Z296⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5527 u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),(R Z6692 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3570,(R (R Z7437 u16 16) u80 80),Z3570,Z3570⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z5083 u84 84) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u114 Z1750 114),(R Z5713 u117 117),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2655,Z6818,Z2655,Z2655⟩,⟨Z3801,Z7586,Z3801,Z3801⟩⟩,⟨⟨Z859,(R Z5218 u117 117),Z859,Z859⟩,⟨Z1879,Z6068,Z1879,Z1879⟩,⟨(R u57 Z2935 57),Z6948,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R (R (R Z4187 u63 63) u84 84) u127 127),Z7801,(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4624 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1193,(R (R Z5413 u90 90) u117 117),Z1193,Z1193⟩,⟨(R u57 Z2089 57),Z6472,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,(R (R Z7200 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z334,(R Z4983 u109 109),Z334,Z334⟩,⟨Z1574,(R Z5567 u93 93),Z1574,Z1574⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6737,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3617,(R (R (R Z7464 u16 16) u80 80) u108 108),Z3617,Z3617⟩⟩,⟨⟨Z623,(R (R Z5110 u84 84) u93 93),Z623,Z623⟩,⟨(R u107 Z1793 107),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2676,(R Z6845 u28 28),Z2676,Z2676⟩,⟨Z3861,(R Z7623 u108 108),Z3861,Z3861⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5261,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1930,(R Z6195 u28 28),Z1930,Z1930⟩,⟨(R u121 Z2959 121),(R Z6995 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4238 u117 117),(R Z7851 u108 108),(R Z4238 u117 117),(R Z4238 u117 117)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u121 Z1277 121),Z5454,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2180,(R Z6544 u28 28),Z2180,Z2180⟩,⟨Z3434,Z7273,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z415 65),Z5014,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1641,(R Z5609 u109 109),Z1641,Z1641⟩,⟨(R u121 Z2547 121),Z6770,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,(R Z7491 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R Z699 u80 80),(R Z5146 u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1827,(R (R Z5846 u63 63) u127 127),Z1827,Z1827⟩,⟨Z2743,Z6876,Z2743,Z2743⟩,⟨(R Z4052 u84 84),(R Z7692 u28 28),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨Z1023,(R Z5315 u90 90),Z1023,Z1023⟩,⟨Z1968,Z6264,Z1968,Z1968⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7069 u16 16) u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4408 u93 93) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1095,(R (R Z5344 u90 90) u109 109),Z1095,Z1095⟩,⟨(R u71 Z2012 71),Z6352,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3197 126),Z7105,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z267,(R (R Z4938 u90 90) u93 93),Z267,Z267⟩,⟨Z1374,(R (R Z5508 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2256,Z6644,Z2256,Z2256⟩,⟨Z3519,(R (R Z7400 u16 16) u80 80),Z3519,Z3519⟩⟩,⟨⟨(R Z488 u76 76),(R Z5066 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1701 65),(R (R Z5671 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2625,Z6805,Z2625,Z2625⟩,⟨Z3738,(R (R Z7527 u28 28) u108 108),Z3738,Z3738⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1857,Z6008,Z1857,Z1857⟩,⟨(R u56 Z2881 56),Z6926,(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨(R Z4123 u84 84),(R Z7754 u28 28),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨Z35,Z4494,Z35,Z35⟩,⟨Z1128,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1128,Z1128⟩,⟨Z2061,Z6428,Z2061,Z2061⟩,⟨Z3319,(R Z7154 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z314 7),Z4964,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5540 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2393 126),Z6708,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3589,(R (R Z7443 u16 16) u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u12 Z561 12),(R Z5090 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u114 Z1755 114),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2659,Z6830,Z2659,Z2659⟩,⟨Z3823,(R Z7596 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R Z887 u50 50),(R (R Z5231 u93 93) u117 117),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1894,Z6092,Z1894,Z1894⟩,⟨(R u57 Z2941 57),Z6957,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4192 u90 90),(R Z7813 u108 108),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1203,(R Z5419 u93 93),Z1203,Z1203⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6488,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3382,(R Z7211 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4990 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1585,(R (R Z5577 u93 93) u117 117),Z1585,Z1585⟩,⟨(R Z2501 u108 108),(R Z6744 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3632,(R (R Z7473 u16 16) u80 80),Z3632,Z3632⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5117 u84 84),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u107 Z1805 107),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2686,Z6850,Z2686,Z2686⟩,⟨Z3866,(R Z7633 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z971,(R Z5273 u117 117),Z971,Z971⟩,⟨Z1940,Z6212,Z1940,Z1940⟩,⟨(R u121 Z2963 121),(R Z7033 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4905 u84 84) u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5462,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2187 u122 122),(R Z6552 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3445,(R (R Z7293 u16 16) u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5020 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1655 u80 80),(R (R Z5616 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u114 Z2590 114),(R (R Z6782 u16 16) u80 80),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3670,Z7499,Z3670,Z3670⟩⟩,⟨⟨Z703,(R Z5152 u84 84),Z703,Z703⟩,⟨Z1831,(R (R Z5868 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u62 Z2780 62),(R (R Z6886 u16 16) u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z4064,Z7703,Z4064,Z4064⟩⟩,⟨⟨Z1044,(R Z5320 u90 90),Z1044,Z1044⟩,⟨Z1974,Z6292,Z1974,Z1974⟩,⟨(R Z3092 u64 64),(R (R Z7073 u16 16) u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z6368,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3202 126),Z7117,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z271,(R Z4947 u90 90),Z271,Z271⟩,⟨Z1384,(R Z5514 u93 93),Z1384,Z1384⟩,⟨(R u12 Z2260 12),(R Z6660 u108 108),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3531,(R (R (R Z7413 u16 16) u28 28) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5073 u84 84) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1723,Z5688,Z1723,Z1723⟩,⟨Z2637,Z6809,Z2637,Z2637⟩,⟨Z3759,Z7567,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z843 65),(R Z5198 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1866 u108 108),Z6024,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2890 56),(R (R Z6933 u16 16) u80 80),(R u56 Z2890 56),(R u56 Z2890 56)⟩,⟨(R Z4138 u84 84),(R Z7761 u28 28),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4514,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1139 7),(R Z5380 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2074,Z6444,Z2074,Z2074⟩,⟨Z3328,Z7166,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z320 71),(R Z4969 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1469 u30 30),(R Z5546 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2403,Z6718,Z2403,Z2403⟩,⟨Z3595,(R (R (R Z7448 u16 16) u28 28) u80 80),Z3595,Z3595⟩⟩,⟨⟨Z602,(R Z5095 u84 84),Z602,Z602⟩,⟨Z1760,(R (R Z5737 u63 63) u127 127),Z1760,Z1760⟩,⟨Z2663,Z6837,Z2663,Z2663⟩,⟨Z3829,Z7607,Z3829,Z3829⟩⟩,⟨⟨Z922,Z5245,Z922,Z922⟩,⟨(R Z1919 u109 109),Z6152,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2946 57),(R Z6978 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4208,Z7825,Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4670 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5426 u93 93),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2151,Z6504,Z2151,Z2151⟩,⟨Z3388,Z7227,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z363 71),Z4995,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5588,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6750,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3644,(R (R Z7480 u16 16) u80 80),Z3644,Z3644⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R (R Z5126 u63 63) u84 84) u127 127),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1819,(R Z5821 u109 109),Z1819,Z1819⟩,⟨(R u114 Z2706 114),Z6858,(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3875,(R Z7646 u28 28),Z3875,Z3875⟩⟩,⟨⟨Z977,(R (R Z5288 u109 109) u117 117),Z977,Z977⟩,⟨(R Z1950 u46 46),Z6232,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7040,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4910 u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1352,(R Z5469 u117 117),Z1352,Z1352⟩,⟨(R u107 Z2230 107),Z6576,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3454,(R (R Z7301 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z431 65),Z5037,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1659,Z5636,Z1659,Z1659⟩,⟨(R u114 Z2599 114),(R (R Z6786 u16 16) u80 80),(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3677,Z7505,Z3677,Z3677⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5165 u84 84) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1836,Z5956,Z1836,Z1836⟩,⟨(R u62 Z2792 62),(R Z6891 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z4080,Z7732,Z4080,Z4080⟩⟩,⟨⟨(R (R Z1070 u87 87) u93 93),(R (R Z5327 u90 90) u93 93),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u7 Z1981 7),(R (R Z6308 u16 16) u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3102,(R (R Z7080 u16 16) u80 80),Z3102,Z3102⟩,(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4452,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,(R Z5356 u90 90),Z1114,Z1114⟩,⟨Z2024,Z6392,Z2024,Z2024⟩,⟨(R u126 Z3209 126),(R Z7128 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z290,Z4953,Z290,Z290⟩,⟨Z1391,(R Z5521 u93 93),Z1391,Z1391⟩,⟨Z2310,(R Z6675 u108 108),Z2310,Z2310⟩,⟨Z3564,(R (R Z7422 u16 16) u80 80),Z3564,Z3564⟩⟩,⟨⟨Z531,(R (R Z5077 u84 84) u90 90),Z531,Z531⟩,⟨(R u114 Z1741 114),(R (R Z5701 u63 63) u127 127),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2647,Z6813,Z2647,Z2647⟩,⟨Z3764,Z7579,Z3764,Z3764⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1870 u108 108),Z6048,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R u56 Z2899 56) u64 64),(R (R Z6938 u16 16) u80 80),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z7792 u108 108),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4551 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2080 u120 120),(R Z6456 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3351,(R (R Z7191 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z327 71),(R Z4977 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u126 Z1542 126),(R (R Z5559 u93 93) u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u107 Z2434 107),Z6724,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3613,(R (R (R Z7457 u16 16) u80 80) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z609,(R (R (R Z5101 u63 63) u84 84) u127 127),Z609,Z609⟩,⟨(R Z1787 u43 43),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u56 Z2671 56),(R Z6841 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3854,Z7613,Z3854,Z3854⟩⟩,⟨⟨Z942,Z5251,Z942,Z942⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z6176 u16 16) u80 80),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2955 121),(R Z6988 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4224 u109 109),(R Z7838 u108 108),(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4704,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1239 57),Z5443,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2161 u46 46),Z6516,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3425,(R Z7248 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z370 71),Z5007,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5596,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),Z6755,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3651,(R (R (R Z7484 u16 16) u80 80) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5138 u84 84),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1823,(R (R Z5833 u109 109) u117 117),Z1823,Z1823⟩,⟨Z2732,(R Z6865 u108 108),Z2732,Z2732⟩,⟨Z3879,Z7680,Z3879,Z3879⟩⟩,⟨⟨Z986,(R (R Z5297 u63 63) u127 127),Z986,Z986⟩,⟨Z1961,Z6248,Z1961,Z1961⟩,⟨(R u57 Z3033 57),(R (R Z7053 u16 16) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4917 u84 84) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1363 u28 28),(R (R Z5484 u109 109) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6596,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3489,Z7309,Z3489,Z3489⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z5050 u63 63) u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u1 Z1672 1),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u114 Z2608 114) u122 122),(R (R Z6792 u16 16) u80 80),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3696,(R Z7512 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z725 7),(R Z5173 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1844,(R (R Z5972 u16 16) u80 80),Z1844,Z1844⟩,⟨Z2825,Z6903,Z2825,Z2825⟩,⟨Z4096,(R Z7742 u28 28),Z4096,Z4096⟩⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z5332 u90 90) u93 93) u109 109),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1990 7),(R (R Z6324 u16 16) u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7084,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,(R Z4375 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28186 ok28186)
